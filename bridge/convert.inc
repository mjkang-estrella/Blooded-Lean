// Included in namespace lean, inside namespace machine. A sufficient condition
// for Lean's conversion test on two terms of the same type, decided during
// translation. Rule K needs it to discard a cast. Each step below is a
// reduction or congruence of the kernel. Variables stay opaque, and anything
// unclear counts as different. Rule K can also collect pairs of values that
// still have to be compared at run time.
//
// Both terms must have the same type by construction. Lean compares proofs by
// their types, which are not known here. The proofs inside of constructors with
// equal data have equal types by typing. A function could compute with a proof,
// so among its arguments only the same proofs agree.

// A Nat as base + offset. A literal has no base.
struct Offset { std::optional<Val> base; nat offset; };

static optional<nat> literal_value(Compiler & c, Block & b, Val const & v) {
    std::vector<Val> args;
    auto h = c.view(b, v, args);
    if (h.kind == Compiler::Kind::Literal && args.empty() && is_nat_lit(h.val.e)) return optional<nat>(lit_value(h.val.e).get_nat());
    return optional<nat>();
}

// Expose the head and look through delayed values. Nothing is emitted, so no
// evaluation is duplicated.
Compiler::Head Compiler::view(Block & b, Val v, std::vector<Val> & args) {
    while (true) {
        if (conversion == 0) throw Unsupported();
        --conversion;
        Head h = expose(b, v, args, Mode::Peek);
        if (h.kind == Kind::Variable && bindings[h.val.bind].delayed) { v = Val(bindings[h.val.bind].value); continue; }
        if (h.kind != Kind::Prim || h.info->op == Succ) return h;
        // Arithmetic that needs no knowledge of variables.
        int op = h.info->op;
        auto x = literal_value(*this, b, args[1]), y = literal_value(*this, b, args[0]);
        auto done = [&](nat const & n) { args.clear(); return Head{Kind::Literal, {-1, mk_lit(lean::literal(n)), -1}}; };
        if (x && y) {
            if (op == Add) return done(*x + *y);
            if (op == Sub) return done(*x - *y);
            if (op == Mul && x->is_small() && y->is_small()) return done(*x * *y);
            if (op == Div && !y->is_zero()) return done(*x / *y);
            if (op == Mod && !y->is_zero()) return done(*x % *y);
        }
        if (y && y->is_zero() && (op == Add || op == Sub)) { v = Val(args[1]); args.clear(); continue; }
        if (x && x->is_zero() && op == Mod) return done(nat());
        return h;
    }
}

Offset Compiler::offset(Block & b, Val v) {
    nat n;
    while (true) {
        std::vector<Val> args;
        Head h = view(b, v, args);
        if (h.kind == Kind::Literal && is_nat_lit(h.val.e)) return {{}, n + lit_value(h.val.e).get_nat()};
        if (h.kind == Kind::Prim && h.info->op == Succ) { n = n + nat(1); v = Val(args[0]); continue; }
        if (h.kind == Kind::Prim && h.info->op == Add) if (auto y = literal_value(*this, b, args[0])) {
            n = n + *y;
            v = Val(args[1]);
            continue;
        }
        return {v, n};
    }
}

static bool same_levels(levels const & a, levels const & b) {
    levels const * x = &a, * y = &b;
    for (; !is_nil(*x) && !is_nil(*y); x = &tail(*x), y = &tail(*y)) if (!is_equivalent(head(*x), head(*y))) return false;
    return is_nil(*x) && is_nil(*y);
}

static levels without_first(levels const & l) { return levels(tail(l)); }

bool Compiler::convertible(Block & b, Val v, Val w) {
    std::vector<Val> xs, ys;
    auto agree = [&](size_t from, Constant_ const * info) {
        if (xs.size() != ys.size()) return false;
        for (size_t i = from; i < xs.size(); ++i) {
            Val const & x = xs[xs.size() - 1 - i], & y = ys[ys.size() - 1 - i];
            if (info && info->use_of(i) == Constant_::Proof) {
                if (info->kind != Constant_::Ctor && (is_junk(x) || !(x == y))) return false;
            } else if (!convertible(b, x, y)) return false;
        }
        return true;
    };
    auto opaque = [&] { bindings.push_back({&b, false, false, {}}); return variable(bindings.size() - 1); };
    while (true) {
        if (xs.empty() && ys.empty()) {
            if (is_junk(v) || is_junk(w)) return false;
            if (v == w) return true;
        }
        Head h = view(b, v, xs), k = view(b, w, ys);
        if (is_junk(h.val) || is_junk(k.val)) return false;
        bool number = h.kind == Kind::Literal || k.kind == Kind::Literal || h.kind == Kind::Prim || k.kind == Kind::Prim;
        if (number) {
            if (h.kind == Kind::Literal && k.kind == Kind::Literal) return lit_value(h.val.e) == lit_value(k.val.e);
            if (h.kind == Kind::Prim && k.kind == Kind::Prim && h.info == k.info && h.info->op != Succ && h.info->op != Add && agree(0, nullptr)) return true;
            // Compare x + m and y + n. The views were reduced to a head already.
            auto unfold = [&](Head const & t, std::vector<Val> const & args) -> std::optional<Offset> {
                if (t.kind == Kind::Literal) return is_nat_lit(t.val.e) ? std::optional<Offset>({{}, lit_value(t.val.e).get_nat()}) : std::nullopt;
                if (t.kind != Kind::Prim) return std::nullopt;
                Offset r;
                if (t.info->op == Succ) { r = offset(b, args[0]); r.offset = r.offset + nat(1); return r; }
                if (t.info->op != Add) return std::nullopt;
                auto y = literal_value(*this, b, args[0]);
                if (!y) return std::nullopt;
                r = offset(b, args[1]);
                r.offset = r.offset + *y;
                return r;
            };
            auto x = unfold(h, xs), y = unfold(k, ys);
            if (x && y) {
                if (!x->base || !y->base) return !x->base && !y->base && x->offset == y->offset;
                if (x->offset == y->offset) return convertible(b, *x->base, *y->base);
                return false;
            }
            if (h.kind == Kind::Prim && k.kind == Kind::Prim && h.info == k.info) return agree(0, nullptr);
            // The other side may still unfold to a numeral.
        }
        if (h.kind == k.kind) switch (h.kind) {
        case Kind::Variable:
            return h.val.bind == k.val.bind && agree(0, nullptr);
        case Kind::Lambda: case Kind::Junk: {
            if (!xs.empty() || !ys.empty()) return false;
            expr const x = strip(h.val.e), y = strip(k.val.e);
            if (is_sort(x) || is_sort(y)) return is_sort(x) && is_sort(y) && is_equivalent(sort_level(x), sort_level(y));
            if (x.kind() != y.kind()) return false;
            if (is_pi(x) && !convertible(b, closure(binding_domain(x), h.val.env), closure(binding_domain(y), k.val.env))) return false;
            Val fresh = opaque();
            int e = extend(h.val.env, fresh), f = extend(k.val.env, fresh);
            v = closure(binding_body(x), e); w = closure(binding_body(y), f);
            continue;
        }
        case Kind::Ctor:
            return h.info == k.info && agree(0, h.info);
        case Kind::Global: case Kind::Case: case Kind::Lift:
            // The levels of recursors in computation rules are not instantiated.
            if (h.info == k.info && same_levels(const_levels(h.val.e), const_levels(k.val.e)) &&
                    (h.kind == Kind::Global || !has_param_univ(h.val.e)) && agree(0, h.info)) return true;
            break;
        case Kind::Proj:
            if (proj_idx(h.val.e) == proj_idx(k.val.e) && proj_sname(h.val.e) == proj_sname(k.val.e) && agree(0, nullptr) &&
                convertible(b, closure(proj_expr(h.val.e), h.val.env), closure(proj_expr(k.val.e), k.val.env))) return true;
            break;
        case Kind::Literal: case Kind::Prim:
            return false;
        }
        // Unfold a definition, the one defined last first.
        auto definition = [](Head const & t) { return t.kind == Kind::Global && t.info->kind == Constant_::Definition; };
        bool p = definition(h), q = definition(k);
        if (!p && !q) return false;
        if (p && q) {
            p = h.info->height >= k.info->height;
            q = h.info->height <= k.info->height;
        }
        v = p ? Val{-1, m.instance(*h.info, h.val.e), -1} : h.val;
        w = q ? Val{-1, m.instance(*k.info, k.val.e), -1} : k.val;
    }
}

// Terms often repeat a cast. The answer only depends on the block if something
// is known about variables there.
bool Compiler::decide(Block & b, Val const & v, Val const & w) {
    if (refined) return convertible(b, v, w);
    auto known = decided.insert({Question{v.e.raw(), v.env, v.bind, w.e.raw(), w.env, w.bind}, {false, v.e, w.e}});
    if (known.second) known.first->second.agree = convertible(b, v, w); // false if this runs out of steps
    return known.first->second.agree;
}

// Reduce a conversion to equations between values that the machine can check.
bool Compiler::obligations(Block & b, Val const & v, Val const & w, std::vector<std::pair<Val, Val>> & open) {
    if (decide(b, v, w)) return true;
    std::vector<Val> xs, ys;
    Head h = view(b, v, xs), k = view(b, w, ys);
    auto rigid = [](Head const & t) { return t.kind == Kind::Ctor || (t.kind == Kind::Global && t.info->kind == Constant_::Other); };
    if (h.kind == Kind::Junk || k.kind == Kind::Junk) return false;
    if (!rigid(h) || !rigid(k)) { open.push_back({v, w}); return true; }
    if (h.kind != k.kind || h.info != k.info || xs.size() != ys.size() || !same_levels(const_levels(h.val.e), const_levels(k.val.e))) return false;
    for (size_t i = h.info->params; i < xs.size(); ++i) {
        if (h.info->use_of(i) == Constant_::Proof) continue;
        Val const & x = xs[xs.size() - 1 - i], & y = ys[ys.size() - 1 - i];
        if (is_junk(x) || is_junk(y) || !obligations(b, x, y, open)) return false;
    }
    return true;
}

// Run a test with its own allowance, so that a failure does not use up the
// resources of the translation.
template<typename F> bool Compiler::probe(F const & f) {
    if (conversion) return f();
    auto before = std::make_pair(fuel, inlines);
    if (inlines) inlines = max_inlines;
    unsigned start = conversion = std::min(400u, conversions);
    unsigned long work = spent;
    bool r = false;
    try { r = f(); } catch (Unsupported &) {}
    conversions -= std::min<unsigned long>(conversions, start - conversion + (spent - work) / 32);
    conversion = 0;
    std::tie(fuel, inlines) = before;
    return r;
}

// A run time variable of a type with one constructor that keeps v from
// reducing. Quotients count, their classes are the values of Quot.mk.
std::optional<int> Compiler::opaque_scrutinee(Block & b, Val v, expr & maker) {
    std::optional<int> r;
    probe([&] {
        while (true) {
            std::vector<Val> args;
            Head h = view(b, v, args);
            Val next;
            if (h.kind == Kind::Lift) {
                next = args[args.size() - 6];
                maker = m.pattern(name{"Quot", "mk"});
            } else if (h.kind == Kind::Case && !h.info->rec->k && h.info->rec->rules.size() == 1 && !h.info->rec->nat) {
                next = args[args.size() - h.info->arity];
                maker = m.pattern(h.info->induct);
            } else if (h.kind == Kind::Proj) {
                next = closure(proj_expr(h.val.e), h.val.env);
                maker = m.pattern(proj_sname(h.val.e));
            } else return false;
            std::vector<Val> inner;
            Head t = view(b, next, inner);
            if (t.kind == Kind::Variable && inner.empty() && !bindings[t.val.bind].poison && has_operand(b, t.val.bind)) {
                Constant_ const & info = m.constant(const_name(maker));
                if (info.kind != Constant_::Ctor || !info.fields) return false;
                r = t.val.bind;
                return true;
            }
            v = next;
        }
    });
    return r;
}

// True if every result of the recursor has the given structure type.
bool Compiler::returns(Block & b, Recursor const & r, std::vector<Val> const & args, name const & type) {
    return probe([&] {
        std::vector<Val> rest;
        for (unsigned i = 0; i <= r.indices; ++i) {
            bindings.push_back({&b, false, false, {}});
            rest.push_back(variable(bindings.size() - 1));
        }
        Head h = view(b, args[args.size() - 1 - r.params - r.motive], rest);
        return h.kind == Kind::Global && const_name(h.val.e) == type;
    });
}

// Rule K for a recursor whose only constructor has no fields. The major
// premise has the type of the constructor if the indices agree. Without a place
// for open equations the answer is definite.
bool Compiler::reflexive(Block & b, Recursor const & r, expr const & rec, std::vector<Val> const & args, Open * open) {
    int env = -1;
    for (unsigned i = 0; i < r.params; ++i) env = extend(env, args[args.size() - 1 - i]);
    // The first level of a recursor that can return data is its own.
    levels ls = const_levels(rec);
    if (length(ls) == length(r.lparams) + 1) ls = without_first(ls);
    if (length(ls) != length(r.lparams)) return false;
    for (unsigned i = 0; i < r.indices; ++i) {
        // Two proofs agree if their types do. By typing the types can only
        // differ in the previous indices.
        if (r.sorts[i] && is_equivalent(instantiate(*r.sorts[i], r.lparams, ls), mk_level_zero())) continue;
        expr target = r.targets[i];
        if (has_param_univ(target)) target = instantiate_lparams(target, r.lparams, ls);
        Val x = closure(target, env), y = args[args.size() - 1 - (r.major - r.indices + i)];
        if (is_junk(x) || is_junk(y)) return false;
        if (x == y) continue;
        // The answers of a conversion test must hold everywhere.
        if (!conversion && std::any_of(equations.rbegin(), equations.rend(), [&](Equation const & q) {
            return q.left == x && q.right == y && within(&b, q.region); })) continue;
        if (!probe([&] { return open ? obligations(b, x, y, open->values) : decide(b, x, y); })) return false;
        if (open) open->indices.push_back({x, y, &b});
    }
    return true;
}
