// Included in namespace lean, inside namespace machine, after Machine.
static unsigned lambda_depth(expr const & e) { return Machine::lambdas(e); }

#include "convert.inc"

// The step functions of a recursor receive the fields and then one recursive
// result per recursive field. A loop is only needed if some result is used.
bool Compiler::uses_recursion(Recursor const & r, Val const * minors) {
    for (size_t j = 0; j < r.rules.size(); ++j) {
        unsigned k = r.rules[j].recursive, n = r.rules[j].fields + k;
        if (!k) continue;
        Val const & minor = minors[r.rules[j].minor];
        if (minor.bind >= 0) return true;
        expr const * e = &minor.e;
        for (unsigned i = 0; i < n; ++i) {
            if (!is_lambda(*e)) return true;
            e = &binding_body(*e);
        }
        for (unsigned i = 0; i < k; ++i) {
            unsigned const limit = 40000;
            unsigned budget = limit, found = occurrences(*e, i, budget);
            fuel -= std::min(fuel, (limit - budget) / 8);
            if (found) return true;
        }
    }
    return false;
}

static Val apply_rule(Compiler & c, Recursor const & r, unsigned j, std::vector<Val> const & fixed, std::vector<Val> const & fields) {
    expr const * e = &r.rules[j].rhs;
    int env = -1;
    for (auto const & v : fixed) { env = c.extend(env, v); e = &binding_body(*e); }
    for (auto const & v : fields) { env = c.extend(env, v); e = &binding_body(*e); }
    return {-1, *e, has_loose_bvars(*e) ? env : -1};
}
// Parameters and motives only label types. Step functions keep their values.
static std::vector<Val> fixed_arguments(Recursor const & r, std::vector<Val> const & args) {
    std::vector<Val> fixed;
    for (unsigned i = 0; i < r.params + r.motives; ++i) fixed.push_back(Compiler::junk());
    for (unsigned i = 0; i < r.minors; ++i) fixed.push_back(args[args.size() - 1 - fixed.size()]);
    return fixed;
}

// Other code can refer to a closed term too, and to the closed parts that it
// reduces to. So these become closed terms again, which are evaluated once for
// all. A long chain of such terms is only followed for a while and not again,
// because the code for each of them would start over with the next one.
Compiler::Head Compiler::look(Block & b, Val const & v, std::vector<Val> & args) {
    if (!is_closed(v) || conversion) return expose(b, v, args, Mode::Peek);
    if (!inside) patience = spent + (hurried ? 200 : 1000);
    if (spent > patience || (inside && m.tedious.count(v.e))) return {Kind::Case, v};
    unsigned long before = spent;
    flet<unsigned> deeper(inside, inside + 1);
    Head h = expose(b, v, args, Mode::Peek);
    if (h.kind != Kind::Ctor && h.kind != Kind::Prim && h.kind != Kind::Literal && h.kind != Kind::Lambda && spent > before + 200)
        m.tedious.insert(v.e);
    return h;
}

// What a term does first, without the arguments and projections around it.
static expr const & origin(expr const & e) {
    expr const * f = &e;
    while (is_app(*f) || is_proj(*f) || is_mdata(*f)) f = is_app(*f) ? &app_fn(*f) : is_proj(*f) ? &proj_expr(*f) : &mdata_expr(*f);
    return *f;
}
// Whether a projection of a closed term gets its own code. This ends long chains.
// Also, all branches of a match can go on with the same state of an unrolled loop.
bool Compiler::separate(expr const & whole, unsigned projections, Mode mode) {
    return projections > (hurried ? 4 : 20) ||
        (branches && mode != Mode::Peek && Machine::weigh(whole, large_state, nullptr) > large_state);
}
// Whether v is clearly a type or a family of types.
bool Compiler::is_type(Val const & v) {
    if (v.bind >= 0 || is_junk(v)) return false;
    expr const * e = &v.e;
    while (is_lambda(*e) || is_mdata(*e)) e = is_lambda(*e) ? &binding_body(*e) : &mdata_expr(*e);
    if (is_sort(*e) || is_pi(*e)) return true;
    expr const & f = get_app_fn(*e);
    if (!is_constant(f)) return false;
    auto const & info = m.fact(const_name(f)).info;
    if (!info) return false;
    expr const & sort = Machine::codomain(info->get_type());
    return is_sort(sort) && !is_zero(sort_level(sort));
}
// The function that such a projection gives, if it is short. Its code is better
// where the arguments are known. The step of an unrolled loop is not reduced for this.
bool Compiler::short_function(Block & b, Val & v, std::vector<Val> & args) {
    if (args.empty() || is_lambda(origin(v.e))) return false;
    std::vector<Val> inner;
    Head h = look(b, v, inner);
    if (h.kind != Kind::Lambda && h.kind != Kind::Global) return false;
    size_t size = Machine::weigh(h.val.e, large_state, nullptr);
    if (size > large_state) return false;
    std::vector<Val> parts = inner;
    unsigned range = h.val.env < 0 ? 0 : get_loose_bvar_range(h.val.e), i = 0;
    for (int env = h.val.env; i < range && env >= 0; ++i, env = envs[env].parent)
        if (has_loose_bvar(h.val.e, i)) parts.push_back(envs[env].value);
    for (Val const & w : parts)
        if (!is_closed(w) || (size += Machine::weigh(w.e, large_state, nullptr)) > large_state) return false;
    args.insert(args.end(), inner.begin(), inner.end());
    v = h.val;
    return true;
}

Compiler::Head Compiler::expose(Block & b, Val v, std::vector<Val> & args, Mode mode, std::optional<expr> * closed) {
    unsigned projections = 0; // of closed terms
    while (true) {
        spend();
        if (closed && !*closed && args.empty() && v.bind < 0 && v.env < 0 &&
            (is_app(v.e) || is_constant(v.e) || is_proj(v.e) || is_let(v.e))) *closed = v.e;
        if (v.bind >= 0) {
            Binding const & x = bindings[v.bind];
            if (mode == Mode::Peek) {
                int shape = x.data ? v.bind : x.shape >= 0 && within(&b, x.region) ? x.shape : -1;
                if (shape >= 0) { v = Val(bindings[shape].value); continue; }
            }
            if (!x.delayed || has_operand(b, v.bind)) return {Kind::Variable, v};
            if ((x.once && single_entry(&b, x.owner)) || (mode == Mode::Tail && x.owner == &b)) {
                Val next = x.value;
                v = next;
                continue;
            }
            return {Kind::Variable, v};
        }
        expr const e = strip(v.e);
        auto sub = [&](expr const & s) {
            Val r = closure(s, v.env);
            if (v.env < 0) r.depth = v.depth;
            return r;
        };
        switch (e.kind()) {
        case expr_kind::BVar: v = sub(e); continue;
        case expr_kind::MData: continue;
        case expr_kind::Lit:
            if (!is_string_lit(e)) return {Kind::Literal, {-1, e, -1}};
            // Without the prelude the name can stand for something else.
            if (auto const & string = m.fact(name("String")).info; !string || !string->is_inductive()) throw Unsupported();
            v = {-1, string_lit_to_constructor(e), -1};
            if (m.inner != Machine::Term) m.constants += Machine::weigh(v.e, max_constants, nullptr); // not part of e
            continue;
        case expr_kind::Sort: case expr_kind::Pi: return {Kind::Junk, v};
        case expr_kind::FVar: case expr_kind::MVar: throw Unsupported();
        case expr_kind::App: args.push_back(sub(app_arg(e))); v = sub(app_fn(e)); continue;
        case expr_kind::Lambda: {
            if (args.empty()) return {Kind::Lambda, {-1, e, v.env, v.depth}};
            if (!functions.empty() && !conversion) if (auto f = function(b, v)) return {Kind::Variable, variable(*f)};
            Val a = inside && !conversion ? ground(args.back(), false) : args.back();
            args.pop_back();
            int env = extend(v.env, bind(b, a, binding_body(e)), v.depth);
            v = closure(binding_body(e), env);
            continue;
        }
        case expr_kind::Let: {
            int env = extend(v.env, bind(b, ground(sub(let_value(e))), let_body(e)), v.depth);
            v = closure(let_body(e), env);
            continue;
        }
        case expr_kind::Const: {
            if (e == *g_nat_zero) return {Kind::Literal, {-1, mk_lit(lean::literal(nat())), -1}};
            Constant_ const & info = m.constant(const_name(e));
            v = {-1, e, -1, v.depth};
            if (length(const_levels(e)) != info.universes) throw Unsupported();
            if (info.op != None) {
                size_t need = info.op == Succ ? 1 : 2;
                if (args.size() > need) throw Unsupported();
                return {args.size() == need ? Kind::Prim : Kind::Global, v, &info};
            }
            switch (info.kind) {
            case Constant_::Definition:
                if (args.size() >= info.arity && inlines && ((info.inlined && (large || !info.large) && (conversion || !too_deep(v, info))) ||
                        std::any_of(args.begin(), args.end(), [&](Val & a) { return unfinished(b, a); }))) {
                    enlarged |= info.large;
                    --inlines;
                    v = {-1, m.instance(info, e), -1, v.depth + weight(info)};
                    continue;
                }
                return {Kind::Global, v, &info};
            case Constant_::Ctor: return {args.size() >= info.arity ? Kind::Ctor : Kind::Global, v, &info};
            case Constant_::Lift: return {args.size() >= info.arity ? Kind::Lift : Kind::Global, v, &info};
            case Constant_::Other: return {Kind::Global, v, &info};
            case Constant_::Rec: break;
            }
            if (args.size() < info.arity) return {Kind::Global, v, &info};
            Recursor const & r = *info.rec;
            auto fixed = fixed_arguments(r, args);
            if (r.k) {
                if (!reflexive(b, r, v.e, args)) return {Kind::Case, v, &info};
                Val minor = fixed.back();
                args.resize(args.size() - info.arity);
                v = minor;
                continue;
            }
            std::vector<Val> inner;
            Val const major = args[args.size() - 1 - r.major];
            Head h = look(b, major, inner);
            auto part = [&](Val const & v) { return is_closed(major) && !conversion ? ground(v, false) : v; };
            int rule = -1;
            std::vector<Val> fields;
            if (h.kind == Kind::Ctor && !r.nat && inner.size() == h.info->arity) {
                if (h.info->induct != info.induct) throw Unsupported();
                rule = h.info->index;
                for (unsigned i = h.info->params; i < h.info->arity; ++i) fields.push_back(part(inner[inner.size() - 1 - i]));
            } else if (r.nat && h.kind == Kind::Literal && is_nat_lit(h.val.e)) {
                nat const & n = lit_value(h.val.e).get_nat();
                rule = n.is_zero() ? 0 : 1;
                if (rule) fields.push_back({-1, mk_lit(lean::literal(n - nat(1))), -1});
            } else if (r.nat && h.kind == Kind::Prim && h.info->op == Succ) {
                rule = 1;
                fields.push_back(part(inner[0]));
            } else if (r.nat && h.kind == Kind::Prim && h.info->op == Add && inner[0].bind < 0 &&
                       is_nat_lit(inner[0].e) && lit_value(inner[0].e).get_nat() == nat(1)) {
                rule = 1;
                fields.push_back(part(inner[1]));
            }
            if (rule < 0 || static_cast<size_t>(rule) >= r.rules.size() || r.rules[rule].fields != fields.size() ||
                uses_recursion(r, fixed.data() + r.params + r.motives) || !inlines) return {Kind::Case, v, &info};
            --inlines;
            args.resize(args.size() - info.arity);
            v = apply_rule(*this, r, rule, fixed, fields);
            continue;
        }
        case expr_kind::Proj: {
            unsigned index;
            if (!to_proj_idx(proj_idx(e), index)) throw Unsupported();
            v = {-1, e, v.env, v.depth};
            std::vector<Val> inner;
            Val const whole = sub(proj_expr(e));
            // The code for a function that casts would not know the types.
            if (is_closed(whole) && !conversion && separate(whole.e, ++projections, mode) &&
                    std::none_of(args.begin(), args.end(), [&](Val const & a) { return is_type(a); })) {
                v = {-1, update_proj(e, whole.e), -1, v.depth};
                if (short_function(b, v, args)) continue;
                return {Kind::Proj, v, nullptr, true};
            }
            Head h = look(b, whole, inner);
            if (h.kind == Kind::Ctor && inner.size() == h.info->arity && index < h.info->fields) {
                if (h.info->induct != proj_sname(e)) throw Unsupported();
                v = inner[inner.size() - 1 - h.info->params - index];
                if (is_closed(whole) && !conversion) v = ground(v, false);
                continue;
            }
            return {Kind::Proj, v};
        }
        }
        lean_unreachable();
    }
}

void Compiler::tail(Block & b, Val const & v, std::vector<Val> args) {
    size_t from = b.suspensions.size();
    std::optional<expr> closed;
    Head h = expose(b, v, args, Mode::Tail, &closed);
    // Closed computations are shared by all executions of this block.
    if (closed && h.kind != Kind::Literal && h.kind != Kind::Ctor &&
        h.kind != Kind::Lambda) {
        b.emit(Tail);
        b.emit(global_word(m.global(*closed)));
        b.emit(0);
    } else tail_head(b, h, args);
    close_suspensions(b, from);
}

std::vector<Operand> Compiler::operands(Block & b, Constant_ const * info, std::vector<Val> const & args) {
    std::vector<Operand> r;
    for (size_t i = 0; i < args.size(); ++i)
        r.push_back(info && info->use_of(i) ? Operand() : atom(b, args[args.size() - 1 - i]));
    return r;
}

void Compiler::tail_head(Block & b, Head h, std::vector<Val> & args) {
    auto arg = [&](size_t i) -> Val const & { return args[args.size() - 1 - i]; };
    auto ret = [&](Operand const & o) {
        if (o.evaluated || (o.cls == Operand::Const && ((o.word & 1) || (o.word & 7) == 6))) { b.emit(Ret); b.operand(o); }
        else { b.emit(Tail); b.operand(o); b.emit(0); }
    };
    auto call = [&](Operand const & f, Constant_ const * info) {
        std::vector<Operand> ops = operands(b, info, args);
        // Calls consult earlier results. The machine treats tail calls
        // separately, since recording their results needs stack space.
        if (!ops.empty()) {
            bool last = !b.nested && !(b.parent && !b.function);
            b.emit(Share);
            b.sites.push_back({b.code.size(), false});
            b.emit(last ? 1ULL << 32 : 0);
        } else b.emit(Tail);
        b.operand(f);
        b.emit(ops.size());
        for (auto const & o : ops) b.operand(o);
    };
    spend();
    if (args.size() > 200) throw Unsupported();
    switch (h.kind) {
    case Kind::Variable: {
        Operand f = fetch(b, h.val.bind);
        if (args.empty()) return ret(f);
        return call(f, nullptr);
    }
    case Kind::Literal: case Kind::Lambda:
        if (!args.empty()) throw Unsupported();
        return ret(atom(b, h.val));
    case Kind::Ctor: {
        if (args.size() != h.info->arity) throw Unsupported();
        if (h.info->fields == 0) {
            unsigned g = m.global(const_name(h.val.e));
            return ret({Operand::Const, true, global_word(h.info->arity ? g + 1 : g)});
        }
        std::vector<Operand> ops;
        for (unsigned i = h.info->params; i < h.info->arity; ++i)
            ops.push_back(h.info->use_of(i) ? erased_operand(h.info->use_of(i)) : atom(b, arg(i)));
        unsigned dst = b.next;
        b.emit(Make); b.target(dst); b.emit(Data | (static_cast<Word>(h.info->index) << 4)); b.emit(ops.size());
        for (auto const & o : ops) b.operand(o);
        b.fresh();
        return ret(local_operand(dst, true));
    }
    case Kind::Global:
        return call({Operand::Const, false, global_word(m.global(const_name(h.val.e)))}, h.info);
    case Kind::Prim:
        return ret(prim(b, h.info->op, arg(0), h.info->op == Succ ? junk() : arg(1)));
    case Kind::Case: {
        Recursor const & r = *h.info->rec;
        std::vector<Val> extra;
        for (size_t i = r.major + 1; i < args.size(); ++i) extra.push_back(arg(i));
        std::vector<Val> rest(extra.rbegin(), extra.rend());
        if (r.k) {
            // Expose the shape of variables that block the conversion test. What
            // is learned holds for the rest of this block and for closures it
            // creates, but not for code that a surrounding block runs earlier.
            std::vector<std::pair<int, Binding>> known;
            struct Restore {
                Compiler & c; std::vector<std::pair<int, Binding>> & known; size_t equations;
                ~Restore() { c.equations.resize(equations, {{}, {}, nullptr}); c.refined -= known.size(); while (!known.empty()) { c.bindings[known.back().first] = known.back().second; known.pop_back(); } }
            } restore{*this, known, equations.size()};
            bool agree = false;
            while (!(agree = reflexive(b, r, h.val.e, args)) && known.size() < 8) {
                expr maker;
                std::optional<int> id;
                for (unsigned i = 0; i < r.indices && !id; ++i) id = opaque_scrutinee(b, arg(r.major - r.indices + i), maker);
                for (unsigned i = 0; i < r.params && !id; ++i) id = opaque_scrutinee(b, arg(i), maker);
                if (!id) break;
                Constant_ const & info = m.constant(const_name(maker));
                Operand s = strict(b, variable(*id));
                std::vector<Val> fields;
                for (unsigned i = 0; i < info.fields; ++i) {
                    unsigned dst = b.next;
                    b.emit(Field); b.target(dst); b.operand(s); b.emit(i);
                    fields.push_back(variable(runtime(b, local_operand(b.fresh(), false))));
                }
                Val shape = structure(b, maker, info.params, fields);
                known.push_back({*id, bindings[*id]});
                ++refined;
                bindings[*id].shape = shape.bind;
                bindings[*id].region = &b;
            }
            // Otherwise compare the values of the indices, as far as the machine
            // can. Then the major premise has the type of the constructor.
            if (!agree) {
                Open open;
                if (!reflexive(b, r, h.val.e, args, &open)) { b.emit(Stuck); return; }
                for (auto const & pair : open.values) {
                    // Their evaluation counts as part of the comparison.
                    auto side = [&](Val const & v) { return cheap(b, v, 0) && v.env >= 0 ? strict(b, v) : atom(b, v); };
                    Operand x = side(pair.first), y = side(pair.second);
                    size_t start = b.code.size();
                    b.emit(Same); b.operand(x); b.operand(y);
                    b.suspensions.push_back({b.code.size(), start, 0, b.next});
                    b.peak = std::max(b.peak, b.next + 1);
                    b.emit(0);
                }
                // The same cast often follows again.
                if (equations.size() < 16) equations.insert(equations.end(), open.indices.begin(), open.indices.end());
            }
            return tail(b, arg(r.params + r.motives), rest);
        }
        auto fixed = fixed_arguments(r, args);
        Val const * minors = fixed.data() + r.params + r.motives;
        if (!uses_recursion(r, minors))
            return branch(b, r, [&](unsigned j, std::vector<Val> const & fields) { return apply_rule(*this, r, j, fixed, fields); },
                          arg(r.major), extra);
        for (size_t i = r.params + r.motives; i < fixed.size(); ++i) fixed[i] = delay(b, fixed[i], false);
        std::vector<Val> key(fixed.begin() + r.params + r.motives, fixed.end());
        int self;
        Val f = match_loop(b, const_name(h.val.e), key, self) ? variable(self) : loop(b, const_name(h.val.e), r, fixed);
        rest.push_back(arg(r.major));
        args = rest;
        return tail_head(b, {Kind::Variable, f}, args);
    }
    case Kind::Lift: {
        Operand q = strict(b, arg(5));
        unsigned dst = b.next;
        b.emit(Field); b.target(dst); b.operand(q); b.emit(0);
        b.fresh();
        std::vector<Val> rest(args.begin(), args.end() - 6);
        rest.push_back(variable(runtime(b, local_operand(dst, false))));
        return tail(b, arg(3), rest);
    }
    case Kind::Proj: {
        if (h.stopped) {
            Operand f{Operand::Const, false, global_word(m.global(h.val.e))};
            if (args.empty()) return ret(f);
            return call(f, nullptr);
        }
        unsigned index;
        if (!to_proj_idx(proj_idx(h.val.e), index)) throw Unsupported();
        Val whole = closure(proj_expr(h.val.e), h.val.env);
        std::vector<Val> inner;
        Head t = look(b, whole, inner);
        if (t.kind == Kind::Case && !inner.empty()) if (auto f = split(b, t, inner, proj_sname(h.val.e), index)) {
            args.push_back(inner[inner.size() - 1 - t.info->rec->major]);
            return tail_head(b, {Kind::Variable, *f}, args);
        }
        Operand s = strict(b, whole);
        unsigned dst = b.next;
        b.emit(Field); b.target(dst); b.operand(s); b.emit(index);
        b.fresh();
        return tail_head(b, {Kind::Variable, variable(runtime(b, local_operand(dst, false)))}, args);
    }
    case Kind::Junk: b.emit(Stuck); return;
    }
}

void Compiler::branch(Block & b, Recursor const & r, Rule const & rule_value, Val const & major, std::vector<Val> const & extra) {
    Operand s = strict(b, major);
    unsigned dst = b.next;
    std::vector<size_t> targets;
    b.emit(r.nat ? NatCase : Switch);
    b.operand(s);
    b.target(dst);
    if (!r.nat) b.emit(r.rules.size());
    for (auto const & rule : r.rules) {
        targets.push_back(b.code.size());
        b.label(0);
        if (!r.nat) b.emit(rule.fields);
    }
    std::vector<Val> rest(extra.rbegin(), extra.rend());
    for (size_t j = 0; j < r.rules.size(); ++j) {
        b.code[targets[j]] = b.code.size();
        auto mark = b.mark();
        std::vector<Val> fields;
        for (unsigned i = 0; i < r.rules[j].fields; ++i)
            fields.push_back(variable(runtime(b, local_operand(b.fresh(), r.nat))));
        flet<unsigned> deeper(branches, branches + 1);
        tail(b, rule_value(j, fields), rest);
        b.reset(mark);
    }
}

// A recursive result of a surrounding loop that still waits for arguments.
bool Compiler::partial(Block & b, Val const & v, int & self) {
    if (v.bind >= 0 || v.env < 0 || loops.empty() || !is_app(v.e)) return false;
    expr const & f = get_app_fn(v.e);
    if (!is_constant(f)) return false;
    Constant_ const & info = m.constant(const_name(f));
    if (info.op != None || info.kind != Constant_::Rec || info.rec->k || get_app_num_args(v.e) != info.arity) return false;
    std::vector<Val> args;
    for (expr const * p = &v.e; is_app(*p); p = &app_fn(*p)) args.push_back(closure(app_arg(*p), v.env));
    auto fixed = fixed_arguments(*info.rec, args);
    std::vector<Val> key(fixed.begin() + info.rec->params + info.rec->motives, fixed.end());
    return match_loop(b, const_name(f), key, self) && bindings[self].owner->arity > 1;
}

// A recursive function over the major premise. Directly nested lambdas of all
// step functions become extra parameters, so accumulators need no closures.
Val Compiler::loop(Block & b, name const & n, Recursor const & r, std::vector<Val> const & fixed) {
    std::vector<Val> minors(fixed.begin() + r.params + r.motives, fixed.end());
    unsigned extra = 8;
    for (auto const & rule : r.rules) {
        Val const & minor = minors[rule.minor];
        unsigned skip = rule.fields + rule.recursive;
        unsigned depth = minor.bind >= 0 ? 0 : lambda_depth(minor.e);
        extra = std::min(extra, depth > skip ? depth - skip : 0);
    }
    Block c(&b, true, 1 + extra);
    int self = runtime(c, {Operand::Self, true, 0}, true);
    loops.push_back({n, minors, &c, self});
    Val major = variable(runtime(c, {Operand::Arg, false, 0}, true));
    std::vector<Val> more;
    for (unsigned i = 0; i < extra; ++i) more.push_back(variable(runtime(c, {Operand::Arg, false, 1 + i}, true)));
    branch(c, r, [&](unsigned j, std::vector<Val> const & fields) { return apply_rule(*this, r, j, fixed, fields); }, major, more);
    close_suspensions(c, 0);
    loops.pop_back();
    return variable(runtime(b, close(b, c)));
}

Val Compiler::structure(Block & b, expr const & ctor, unsigned params, std::vector<Val> const & fields) {
    expr e = ctor;
    for (unsigned i = 0; i < params; ++i) e = mk_app(e, *unknown_type);
    int env = -1;
    bool weak = false;
    for (size_t i = 0; i < fields.size(); ++i) {
        e = mk_app(e, mk_bvar(nat(static_cast<unsigned>(fields.size() - 1 - i))));
        env = extend(env, fields[i]);
        weak = weak || fragile(fields[i]);
    }
    bindings.push_back({&b, true, false, {-1, e, env}, true, weak});
    return variable(bindings.size() - 1);
}

bool Compiler::unfinished(Block & b, Val & v) {
    if (!fragile(v)) return false;
    std::vector<Val> args;
    Head h = expose(b, v, args, Mode::Peek);
    if (h.kind != Kind::Variable || !args.empty() || fragile(h.val)) return true;
    v = h.val;
    return false;
}

std::optional<Val> Compiler::constructor(Block & b, Val v) {
    expr const & f = get_app_fn(v.e);
    if (!is_app(v.e) || !is_constant(f)) return {};
    Constant_ const & info = m.constant(const_name(f));
    if (info.op != None || info.kind != Constant_::Ctor || !info.fields || get_app_num_args(v.e) != info.arity) return {};
    std::vector<Val> fields(info.fields);
    expr const * p = &v.e;
    for (unsigned i = info.fields; i-- > 0; p = &app_fn(*p)) {
        fields[i] = info.use_of(info.params + i) ? junk() : delay(b, closure(app_arg(*p), v.env), false);
    }
    return structure(b, f, info.params, fields);
}

// Lean compiles structural recursion to a recursor whose step functions return
// a pair of the value and the table of earlier values. If one projection of
// such a loop only needs that same projection of the recursive results, loop
// over it alone. Everything else is poisoned. Touching it abandons the attempt.
std::optional<Val> Compiler::split(Block & b, Head const & h, std::vector<Val> const & args, name const & s, unsigned index) {
    Recursor const & r = *h.info->rec;
    if (r.k || args.size() != h.info->arity || failures >= max_failures) return {};
    auto const & info = m.fact(s).info;
    if (!info || !info->is_inductive() || length(info->to_inductive_val().get_cnstrs()) != 1) return {};
    Constant_ const & ctor = m.constant(head(info->to_inductive_val().get_cnstrs()));
    if (ctor.kind != Constant_::Ctor || index >= ctor.fields) return {};
    // The recursive results have this structure type too only if the motive
    // does not depend on the index.
    if (!returns(b, r, args, s)) return {};
    expr maker = m.pattern(head(info->to_inductive_val().get_cnstrs()));
    auto fixed = fixed_arguments(r, args);
    if (!uses_recursion(r, fixed.data() + r.params + r.motives)) return {};
    // Position of the field behind each recursive result.
    std::vector<std::vector<unsigned>> sources(r.rules.size());
    for (size_t j = 0; j < r.rules.size(); ++j) {
        expr const * body = &r.rules[j].rhs;
        while (is_lambda(*body)) body = &binding_body(*body);
        for (unsigned k = r.rules[j].recursive; k-- > 0; body = &app_fn(*body)) {
            expr const & a = app_arg(*body);
            // Only the same recursor, not one of a mutual or nested family.
            if (!is_app(a) || !is_bvar(app_arg(a)) || !is_constant(get_app_fn(a), const_name(h.val.e))) return {};
            size_t i = bvar_idx(app_arg(a)).get_small_value();
            if (i >= r.rules[j].fields) return {};
            sources[j].insert(sources[j].begin(), r.rules[j].fields - 1 - i);
        }
    }
    for (size_t i = r.params + r.motives; i < fixed.size(); ++i) fixed[i] = delay(b, fixed[i], false);
    // The projection of step function j at the given fields.
    auto step = [&](Block & c, int self, unsigned extra, unsigned j, std::vector<Val> const & fields) {
        auto const & rule = r.rules[j];
        std::vector<Val> values = fields;
        for (unsigned source : sources[j]) {
            // The recursive call is shared unless it still waits for arguments.
            Val call{-1, mk_app(mk_bvar(nat(1)), mk_bvar(nat(0))), extend(extend(-1, variable(self)), fields[source])};
            if (!extra) { bindings.push_back({&c, true, false, call}); call = variable(bindings.size() - 1); }
            std::vector<Val> parts;
            for (unsigned i = 0; i < ctor.fields; ++i) {
                if (i == index) { parts.push_back(call); continue; }
                bindings.push_back({&c, false, false, junk(), false, true, true});
                parts.push_back(variable(bindings.size() - 1));
            }
            values.push_back(structure(c, maker, ctor.params, parts));
        }
        int env = extend(-1, fixed[r.params + r.motives + rule.minor]);
        expr e = mk_bvar(nat(static_cast<unsigned>(values.size())));
        for (size_t i = 0; i < values.size(); ++i) {
            env = extend(env, values[i]);
            e = mk_app(e, mk_bvar(nat(static_cast<unsigned>(values.size() - 1 - i))));
        }
        return Val{-1, mk_proj(s, nat(index), e), env};
    };
    size_t depth = loops.size();
    try {
        unsigned extra = 8;
        for (unsigned j = 0; j < r.rules.size(); ++j) {
            Block c(&b, true, 1);
            std::vector<Val> fields, rest;
            for (unsigned i = 0; i < r.rules[j].fields; ++i) fields.push_back(variable(runtime(c, local_operand(c.fresh(), false))));
            int self = runtime(c, {Operand::Self, true, 0}, true);
            Head t = expose(c, step(c, self, 1, j, fields), rest, Mode::Lazy);
            while (t.kind == Kind::Variable && rest.empty() && bindings[t.val.bind].delayed)
                t = expose(c, Val(bindings[t.val.bind].value), rest, Mode::Lazy);
            // The step function of a definition by structural recursion takes the
            // changing parameters after the table.
            bool waits = t.kind == Kind::Global && t.info->kind == Constant_::Definition && rest.size() < t.info->arity;
            extra = std::min(extra, t.kind == Kind::Lambda ? lambda_depth(t.val.e) : waits ? t.info->arity - static_cast<unsigned>(rest.size()) : 0);
        }
        Block c(&b, true, 1 + extra);
        int self = runtime(c, {Operand::Self, true, 0}, true);
        Val major = variable(runtime(c, {Operand::Arg, false, 0}, true));
        std::vector<Val> more;
        for (unsigned i = 0; i < extra; ++i) more.push_back(variable(runtime(c, {Operand::Arg, false, 1 + i}, true)));
        branch(c, r, [&](unsigned j, std::vector<Val> const & fields) { return step(c, self, extra, j, fields); }, major, more);
        close_suspensions(c, 0);
        return variable(runtime(b, close(b, c)));
    } catch (Unsplittable &) {
        ++failures;
        loops.erase(loops.begin() + depth, loops.end());
        return {};
    }
}

Operand Compiler::force(Block & b, Operand const & o) {
    unsigned dst = b.next;
    b.emit(Force);
    b.target(dst);
    b.operand(o);
    b.suspensions.push_back({b.code.size(), b.code.size() + 1, 0, dst});
    b.emit(0);
    b.fresh();
    return local_operand(dst, true);
}

// Name the delayed values with several uses before code that returns to this
// block. What that code names is lost, and the next use would start over.
void Compiler::hoist(Block & b, Val const & v, unsigned depth) {
    if (v.bind >= 0) {
        Binding x = bindings[v.bind];
        if (!x.delayed || x.owner != &b || has_operand(b, v.bind)) return;
        if (x.data || x.once) hoist(b, x.value, depth + 1);
        else fetch(b, v.bind);
        return;
    }
    if (depth > 2) return;
    unsigned range = v.env < 0 ? 0 : get_loose_bvar_range(v.e);
    if (range > 40) return;
    for (int env = v.env; range > 0 && env >= 0; --range, env = envs[env].parent) {
        spend();
        unsigned budget = 2000, n = occurrences(v.e, get_loose_bvar_range(v.e) - range, budget);
        walked += 2000 - budget;
        if (n) hoist(b, Val(envs[env].value), depth + 1);
    }
}

Operand Compiler::strict(Block & b, Val const & v) {
    spend();
    if (v.bind >= 0) {
        int id = v.bind;
        if (!has_operand(b, id)) {
            Binding x = bindings[id];
            if (x.delayed && (x.owner == &b || (x.once && single_entry(&b, x.owner)))) {
                Operand r = strict(b, x.value);
                b.set(id, r);
                return r;
            }
        }
        Operand o = fetch(b, id);
        if (o.evaluated) return o;
        Operand r = force(b, o);
        b.set(id, r);
        return r;
    }
    std::vector<Val> args;
    std::optional<expr> closed;
    Head h = expose(b, v, args, Mode::Strict, &closed);
    if (h.kind == Kind::Literal || h.kind == Kind::Lambda) {
        Operand o = atom(b, h.val);
        if (o.evaluated || o.cls != Operand::Const) return o;
        return h.kind == Kind::Literal ? Operand{Operand::Const, true, o.word} : force(b, o);
    }
    if (h.kind == Kind::Ctor && h.info->fields == 0 && args.size() == h.info->arity) {
        unsigned g = m.global(const_name(h.val.e));
        return {Operand::Const, true, global_word(h.info->arity ? g + 1 : g)};
    }
    if (h.kind == Kind::Variable && args.empty()) return strict(b, h.val);
    if (closed) return force(b, {Operand::Const, false, global_word(m.global(*closed))});
    if (h.kind == Kind::Prim)
        return prim(b, h.info->op, args.back(), h.info->op == Succ ? junk() : args[0]);
    hoist(b, h.val);
    for (auto const & a : args) hoist(b, a);
    unsigned dst = b.next;
    size_t index = b.suspensions.size();
    b.emit(Push);
    b.suspensions.push_back({b.code.size(), 0, 0, dst});
    b.emit(0);
    auto mark = b.mark();
    ++b.nested;
    tail_head(b, h, args);
    --b.nested;
    close_suspensions(b, index + 1);
    b.reset(mark);
    b.suspensions[index].resume = b.code.size();
    b.fresh();
    return local_operand(dst, true);
}

Operand Compiler::prim(Block & b, int op, Val const & x, Val const & y) {
    if (op == Succ) {
        Operand a = strict(b, x);
        unsigned dst = b.next;
        b.emit(Op); b.target(dst); b.emit(Add); b.operand(a); b.emit(immediate(1));
        b.fresh();
        return local_operand(dst, true);
    }
    if (op == Land) {
        // Read a few bits of a large number without building the shifted value.
        for (int side = 0; side < 2; ++side) {
            std::vector<Val> inner;
            Head h = expose(b, side ? y : x, inner, Mode::Peek);
            if (h.kind != Kind::Prim || h.info->op != Shr) continue;
            // Like Lean, reach a stuck first operand before anything else.
            Operand first = side ? strict(b, x) : Operand();
            Operand a = strict(b, inner[1]), k = strict(b, inner[0]), mask = side ? first : strict(b, y);
            unsigned dst = b.next;
            b.emit(WindowOp); b.target(dst); b.operand(a); b.operand(k); b.operand(mask);
            size_t next = b.code.size();
            b.label(0);
            b.emit(Op); b.target(dst); b.emit(Shr); b.operand(a); b.operand(k);
            b.emit(Op); b.target(dst); b.emit(Land); b.operand(local_operand(dst, true)); b.operand(mask);
            b.code[next] = b.code.size();
            b.fresh();
            return local_operand(dst, true);
        }
    }
    Operand a, c;
    if (op == Mod && g_nat_max_size >= LEAN_NAT_MAX_SIZE_DEFAULT) {
        // Like Lean, reach a stuck dividend before evaluating the divisor.
        unsigned budget = 32;
        Term t = leaves(b, x, budget, true);
        c = strict(b, y);
        a = residue(b, t, c);
    } else {
        a = strict(b, x);
        c = strict(b, y);
    }
    unsigned dst = b.next;
    if (op == Beq || op == Ble) {
        b.emit(Compare); b.target(dst); b.emit(op); b.operand(a); b.operand(c);
        b.emit(global_word(m.global(name{"Bool", "true"})));
        b.emit(global_word(m.global(name{"Bool", "false"})));
    } else {
        b.emit(Op); b.target(dst); b.emit(op); b.operand(a); b.operand(c);
    }
    b.fresh();
    return local_operand(dst, true);
}

// The evaluated parts of a sum of products and powers.
Compiler::Term Compiler::leaves(Block & b, Val const & v, unsigned & budget, bool powers) {
    std::vector<Val> args;
    Head h = expose(b, v, args, Mode::Peek);
    if (h.kind != Kind::Prim || (h.info->op != Mul && h.info->op != Pow && h.info->op != Add) || budget == 0 ||
        (h.info->op == Pow && !powers)) return {None, strict(b, v), {}};
    --budget;
    Term r{h.info->op, {}, {}};
    r.parts.push_back(leaves(b, args[1], budget, powers && r.op != Pow));
    r.parts.push_back(r.op == Pow ? Term{None, strict(b, args[0]), {}} : leaves(b, args[0], budget, powers));
    if (v.bind < 0 && v.env < 0) r.exact = Operand{Operand::Const, false, global_word(m.global(v.e))};
    return r;
}

// The value of t. Closed parts are shared.
Operand Compiler::exact(Block & b, Term const & t) {
    if (t.op == None) return t.value;
    if (t.exact) return force(b, *t.exact);
    unsigned dst = b.next;
    Operand x = exact(b, t.parts[0]), y = exact(b, t.parts[1]);
    b.next = dst;
    b.emit(Op); b.target(dst); b.emit(t.op); b.operand(x); b.operand(y);
    b.fresh();
    return local_operand(dst, true);
}

// Some value congruent to t modulo m. All operations work on small numbers, or
// else the exact value is computed as in Lean, which refuses numbers beyond a
// size limit. Exponents are bounded and a power never occurs inside the base of
// another one, so all small factors together have less than 32 * 63 * 2^16 bits.
Operand Compiler::residue(Block & b, Term const & t, Operand const & m) {
    std::function<bool(Term const &)> sum = [&](Term const & s) {
        return s.op == None || (s.op == Add && sum(s.parts[0]) && sum(s.parts[1]));
    };
    if (sum(t)) return exact(b, t);
    std::vector<size_t> refused;
    size_t done = 0;
    unsigned first = b.next;
    std::function<Operand(Term const &)> reduce = [&](Term const & s) {
        if (s.op == None) return s.value;
        unsigned dst = b.next;
        Operand x = reduce(s.parts[0]), y = reduce(s.parts[1]);
        b.next = dst;
        b.emit(ResidueOp); b.target(dst); b.emit(s.op); b.operand(x); b.operand(y); b.operand(m);
        done = b.code.size();
        b.label(done + 2);
        refused.push_back(b.code.size());
        b.label(0);
        b.fresh();
        return local_operand(dst, true);
    };
    reduce(t);
    for (size_t at : refused) b.code[at] = b.code.size();
    b.next = first;
    Operand r = exact(b, t);
    b.code[done] = b.code.size();
    return r;
}

bool Compiler::cheap(Block & b, Val const & v, unsigned depth) {
    if (depth > 4) return false;
    if (v.bind >= 0) {
        if (has_operand(b, v.bind)) return true;
        Binding x = bindings[v.bind];
        return x.delayed && cheap(b, x.value, depth + 1);
    }
    if (v.env < 0) return true;
    std::vector<Val> args;
    Head h = expose(b, v, args, Mode::Peek);
    if (h.kind == Kind::Literal) return true;
    if (h.kind == Kind::Variable && args.empty()) return cheap(b, h.val, depth + 1);
    if (h.kind != Kind::Prim || h.info->op == Beq || h.info->op == Ble || h.info->op == Pow || h.info->op == Gcd) return false;
    for (auto const & a : args) if (!cheap(b, a, depth + 1)) return false;
    return true;
}

// A definition that waits for more arguments is a value like a function and can
// be expanded where it gets them. The arguments it has are named. The step
// function of a structural recursion with parameters has this form.
std::optional<Val> Compiler::waiting(Block & b, Val const & v) {
    expr const * f = &v.e;
    unsigned n = 0;
    for (; is_app(*f); f = &app_fn(*f)) ++n;
    if (!n || !is_constant(*f)) return {};
    Constant_ const & info = m.constant(const_name(*f));
    if (info.kind != Constant_::Definition || info.op != None || n >= info.arity) return {};
    std::vector<Val> args;
    bool named = true;
    for (expr const * e = &v.e; is_app(*e); e = &app_fn(*e)) {
        Val a = closure(app_arg(*e), v.env);
        args.push_back(delay(b, a, false));
        named = named && args.back() == a;
    }
    if (named) return v; // loops are recognized by their step functions
    int env = -1;
    expr e = *f;
    for (unsigned i = n; i-- > 0;) {
        env = extend(env, args[i], v.depth);
        e = mk_app(e, mk_bvar(nat(i)));
    }
    return Val{-1, e, env, v.depth};
}

// An operand for a value that may never be needed.
Operand Compiler::atom(Block & b, Val const & v) {
    spend();
    if (v.bind >= 0) return fetch(b, v.bind);
    expr const & e = v.e;
    if (is_sort(e) || is_pi(e)) return Operand();
    if (is_nat_lit(e)) return {Operand::Const, true, m.literal(e)};
    std::vector<Val> args;
    if (v.env < 0) {
        if (!is_lambda(e)) {
            Head h = expose(b, v, args, Mode::Peek);
            if (h.kind == Kind::Literal) return atom(b, h.val);
            if (h.kind == Kind::Ctor && h.info->fields == 0 && args.size() == h.info->arity) {
                unsigned g = m.global(const_name(h.val.e));
                return {Operand::Const, true, global_word(h.info->arity ? g + 1 : g)};
            }
        }
        return {Operand::Const, false, global_word(m.global(e))};
    }
    int self;
    if (partial(b, v, self)) {
        Operand f = fetch(b, self), n = atom(b, closure(app_arg(e), v.env));
        if (f.evaluated) {
            unsigned dst = b.next;
            b.emit(Make); b.target(dst); b.emit(Partial); b.emit(2); b.operand(f); b.operand(n);
            b.fresh();
            return local_operand(dst, true);
        }
    }
    std::optional<expr> closed;
    Head h = expose(b, v, args, Mode::Lazy, &closed);
    if (h.kind == Kind::Variable && args.empty()) return fetch(b, h.val.bind);
    if (h.kind == Kind::Literal && args.empty()) return atom(b, h.val);
    if (h.kind == Kind::Junk) return Operand();
    if (closed && h.kind != Kind::Lambda && (h.kind != Kind::Ctor || h.info->fields)) return {Operand::Const, false, global_word(m.global(*closed))};
    if (h.kind == Kind::Global && args.empty()) return {Operand::Const, false, global_word(m.global(const_name(h.val.e)))};
    if (h.kind == Kind::Lambda) {
        unsigned n = lambda_depth(h.val.e);
        Block c(&b, true, n);
        expr const * body = &h.val.e;
        int env = h.val.env;
        for (unsigned i = 0; i < n; ++i) {
            env = extend(env, variable(runtime(c, {Operand::Arg, false, i}, true)), h.val.depth);
            body = &binding_body(*body);
        }
        tail(c, closure(*body, env), {});
        return close(b, c);
    }
    if (h.kind == Kind::Ctor && args.size() == h.info->arity) {
        if (h.info->fields == 0) {
            unsigned g = m.global(const_name(h.val.e));
            return {Operand::Const, true, global_word(h.info->arity ? g + 1 : g)};
        }
        std::vector<Operand> ops;
        for (unsigned i = h.info->params; i < h.info->arity; ++i)
            ops.push_back(h.info->use_of(i) ? erased_operand(h.info->use_of(i)) : atom(b, args[args.size() - 1 - i]));
        unsigned dst = b.next;
        b.emit(Make); b.target(dst); b.emit(Data | (static_cast<Word>(h.info->index) << 4)); b.emit(ops.size());
        for (auto const & o : ops) b.operand(o);
        b.fresh();
        return local_operand(dst, true);
    }
    if (h.kind == Kind::Prim && h.info->op != Beq && h.info->op != Ble && h.info->op != Pow && h.info->op != Gcd) {
        bool easy = true;
        for (auto const & a : args) easy = easy && cheap(b, a, 0);
        if (easy) {
            int op = h.info->op;
            Operand x = atom(b, args.back());
            Operand y = op == Succ ? Operand{Operand::Const, true, immediate(1)} : atom(b, args[0]);
            if (op == Succ) op = Add;
            unsigned dst = b.next;
            Word f = op == Add ? global_word(m.global(name{"Nat", "add"})) : global_word(m.global(const_name(h.val.e)));
            b.emit(Lazy); b.target(dst); b.emit(op); b.operand(x); b.operand(y); b.emit(f);
            b.fresh();
            return local_operand(dst, false);
        }
    }
    if ((h.kind == Kind::Variable || h.kind == Kind::Global) && args.size() <= 200 && b.next < max_locals / 2) {
        // Suspend the call itself. Nested calls then have the structure of the
        // expression, like the terms in Lean's caches.
        if (auto id = known_call(b, v)) return fetch(b, *id);
        Operand f = h.kind == Kind::Variable ? fetch(b, h.val.bind) : Operand{Operand::Const, false, global_word(m.global(const_name(h.val.e)))};
        std::vector<Operand> ops = operands(b, h.info, args);
        unsigned dst = b.next;
        b.emit(Make); b.target(dst);
        b.sites.push_back({b.code.size(), true});
        b.emit(Apply); b.emit(ops.size() + 1); b.operand(f);
        for (auto const & o : ops) b.operand(o);
        b.fresh();
        name_call(b, v, local_operand(dst, false));
        return local_operand(dst, false);
    }
    Block c(&b, false, 0);
    tail(c, v, {});
    return close(b, c);
}

Operand Compiler::close(Block & b, Block & child) {
    Word address = finish(child);
    if (child.captured.empty()) {
        auto known = m.anonymous.find(address);
        unsigned g = known != m.anonymous.end() ? known->second
            : child.function ? m.add_global(Function, address, child.arity, 0, expr(), false)
                             : m.add_global(Constant, address, 0, address, expr(), false);
        if (known == m.anonymous.end()) m.anonymous.emplace(address, g);
        m.parts.push_back(g);
        return {Operand::Const, child.function, global_word(g)};
    }
    unsigned dst = b.next;
    b.emit(Close);
    b.target(dst);
    b.emit(child.function ? Closure : Thunk);
    b.emit(address);
    b.emit(child.captured.size());
    for (auto const & o : child.captured) b.operand(o);
    b.fresh();
    return local_operand(dst, child.function);
}

// Assign registers, compute live sets and append the block to the program.
Word Compiler::finish(Block & b) {
    for (auto const & r : b.refs) if (r.cls == Operand::Self) b.self = true;
    size_t captured = b.arity, self = captured + b.captured.size(), local = self + (b.self ? 1 : 0);
    if (local + b.peak > max_locals) throw Unsupported();
    auto number = [&](Block::Ref const & r) -> Word {
        switch (r.cls) {
        case Operand::Arg: return r.index;
        case Operand::Captured: return captured + r.index;
        case Operand::Self: return self;
        case Operand::Local: return local + r.index;
        case Operand::Const: break;
        }
        lean_unreachable();
    };
    for (auto const & r : b.refs) b.code[r.pos] = r.tagged ? (number(r) << 3) | 4 : number(r);
    std::vector<Word> image = {static_cast<Word>(b.arity), static_cast<Word>(b.captured.size()), static_cast<Word>(b.self)};
    image.insert(image.end(), b.code.begin(), b.code.end());
    std::vector<size_t> addresses; // words relative to the start of the image
    for (size_t at : b.labels) { image[at + 3] += 3; addresses.push_back(at + 3); }
    for (auto const & s : b.suspensions) {
        Word dst = local + s.dst;
        bool live[256] = {};
        auto it = std::lower_bound(b.refs.begin(), b.refs.end(), s.resume,
            [](Block::Ref const & r, size_t p) { return r.pos < p; });
        size_t count = 0;
        for (; it != b.refs.end() && it->pos < s.end; ++it) {
            Word r = number(*it);
            if (it->use && r < dst && !live[r]) { live[r] = true; ++count; }
        }
        image[s.pos + 3] = image.size();
        addresses.push_back(s.pos + 3);
        addresses.push_back(image.size());
        image.insert(image.end(), {static_cast<Word>(s.resume + 3), dst, static_cast<Word>(count)});
        for (Word r = 0; r < dst; ++r) if (live[r]) image.push_back(r);
    }
    // Reuse equal blocks. Suspensions of the same term at different places are
    // recognized as equal by their code.
    Word hash = image.size();
    for (Word w : image) { hash = (hash ^ w) * 11400714819323198485ULL; hash ^= hash >> 29; }
    enum : char { Plain, Address, Call, Object };
    std::vector<char> kind(image.size(), Plain);
    for (size_t at : addresses) kind[at] = Address;
    for (auto const & s : b.sites) kind[s.at + 3] = s.object ? Object : Call;
    auto range = m.blocks.equal_range(hash);
    for (auto it = range.first; it != range.second; ++it) {
        Word start = it->second;
        if (start + image.size() > m.code.size()) continue;
        bool same = true;
        for (size_t i = 0; same && i < image.size(); ++i) {
            Word w = image[i], old = m.code[start + i];
            same = kind[i] == Call ? w >> 32 == old >> 32 : kind[i] == Object ? w == (old & 255) :
                (kind[i] == Address ? w + start : w) == old;
        }
        if (same) return start;
    }
    Word start = m.code.size();
    for (size_t at : addresses) image[at] += start;
    for (auto const & s : b.sites) {
        Word site = std::min(m.sites, 4095u);
        image[s.at + 3] |= s.object ? (site + 1) << 8 : site;
        ++m.sites;
    }
    m.code.insert(m.code.end(), image.begin(), image.end());
    m.blocks.emplace(hash, start);
    m.finished.emplace_back(hash, start);
    return start;
}

Word Compiler::compile(expr const & e0, unsigned & arity) {
    expr const & e = strip(e0);
    arity = lambda_depth(e);
    Block b(nullptr, arity > 0, arity);
    expr const * body = &e;
    int env = -1;
    for (unsigned i = 0; i < arity; ++i) {
        env = extend(env, variable(runtime(b, {Operand::Arg, false, i}, true)));
        body = &binding_body(*body);
    }
    if (arity) tail(b, closure(*body, env), {});
    else {
        // A closed term must not be replaced by a reference to itself.
        std::vector<Val> args;
        Head h = expose(b, {-1, *body, -1}, args, Mode::Tail);
        tail_head(b, h, args);
        close_suspensions(b, 0);
    }
    return finish(b);
}

// Constants without a usable definition: primitives, recursors and Quot.lift.
Word Compiler::wrapper(name const & n, Constant_ const & info, unsigned & arity) {
    arity = info.op == Succ ? 1 : info.op != None ? 2 : info.arity;
    if (arity == 0) throw Unsupported();
    Block b(nullptr, true, arity);
    std::vector<Val> args;
    for (unsigned i = arity; i-- > 0;) args.push_back(variable(runtime(b, {Operand::Arg, false, i}, true)));
    Kind kind = info.op != None ? Kind::Prim : info.kind == Constant_::Rec ? Kind::Case : info.kind == Constant_::Lift ? Kind::Lift : Kind::Junk;
    tail_head(b, {kind, {-1, mk_constant(n), -1}, &info}, args);
    close_suspensions(b, 0);
    return finish(b);
}
