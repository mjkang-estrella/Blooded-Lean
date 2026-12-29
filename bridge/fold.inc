// Included in namespace lean, after the kernel's Nat primitive definitions.
// Compile a closed Nat.rec.{1} with constant Nat motive. Only two de Bruijn
// indices are legal inside its step. Neither Lean pointers nor binders escape.
namespace fold {
static expr * rec;
static expr * nat_type;
static thread_local bool active = false;
constexpr uint64_t limit = 1ULL << 31;
constexpr unsigned max_words = 64;

struct Program {
    type_checker & tc;
    uint64_t words[max_words];
    unsigned used = 0;

    bool emit(uint64_t word) {
        if (used == max_words) return false;
        words[used++] = word;
        return true;
    }

    bool literal_value(expr const & e, uint64_t & out) {
        expr v = e;
        if (!is_nat_lit_ext(v)) {
            // Ask Lean to evaluate the actual instance, never erase it by name.
            if (!is_app(v) || !is_constant(get_app_fn(v), name{"OfNat", "ofNat"}) ||
                has_loose_bvars(v) || has_fvar(v) || has_mvar(v)) return false;
            v = tc.whnf(v);
            if (!is_nat_lit_ext(v)) return false;
        }
        nat n = get_nat_val(v);
        if (!n.is_small() || n.get_small_value() >= limit) return false;
        out = n.get_small_value();
        return true;
    }

    int opcode(expr const & fn) {
        struct Op { expr * primitive; unsigned code; };
        Op const ops[] = {{g_nat_add,0}, {g_nat_sub,1}, {g_nat_mul,2}, {g_nat_div,6},
            {g_nat_mod,7}, {g_nat_land,9}, {g_nat_lor,10}, {g_nat_xor,11}, {g_nat_shiftRight,13}};
        for (auto op : ops) if (fn == *op.primitive) return op.code;
        // For ordinary infix notation the selected instance matters. Ask Lean
        // to establish equality of the closed binary function to the primitive.
        if (!is_app(fn) || has_loose_bvars(fn) || has_fvar(fn) || has_mvar(fn))
            return -1;
        auto const & head = get_app_fn(fn);
        if (!is_constant(head)) return -1;
        auto const & n = const_name(head);
        if (n == name{"HAdd","hAdd"} && tc.is_def_eq(fn, *g_nat_add)) return 0;
        if (n == name{"HSub","hSub"} && tc.is_def_eq(fn, *g_nat_sub)) return 1;
        if (n == name{"HMul","hMul"} && tc.is_def_eq(fn, *g_nat_mul)) return 2;
        if (n == name{"HDiv","hDiv"} && tc.is_def_eq(fn, *g_nat_div)) return 6;
        if (n == name{"HMod","hMod"} && tc.is_def_eq(fn, *g_nat_mod)) return 7;
        return -1;
    }

    bool compile(expr const & e, unsigned depth = 0) {
        if (depth >= 24 || used >= max_words) return false;
        scope_rec_depth guard;
        check_system("blooded: compile step", true);
        if (is_bvar(e, 0)) return emit(15);
        if (is_bvar(e, 1)) return emit(14);
        uint64_t v;
        if (literal_value(e, v)) return emit(16 + v);
        if (!is_app(e)) return false;
        if (app_fn(e) == *g_nat_succ)
            return compile(app_arg(e), depth + 1) && emit(17) && emit(0);
        if (!is_app(app_fn(e))) return false;
        int op = opcode(app_fn(app_fn(e)));
        return op >= 0 && compile(app_arg(app_fn(e)), depth + 1)
            && compile(app_arg(e), depth + 1) && emit(op);
    }
};

// Skip dependent Nat.brecOn machinery and partial applications before
// invoking the guarded fallback, so unrelated inner folds stay eligible.
static bool candidate(expr const & e) {
    if (!is_app(e)) return false;
    auto p = &app_fn(e);
    for (unsigned i = 0; i < 2; ++i) {
        if (!is_app(*p)) return false;
        p = &app_fn(*p);
    }
    return is_app(*p) && app_fn(*p) == *rec && is_lambda(app_arg(*p)) &&
           binding_body(app_arg(*p)) == *nat_type && !has_fvar(e) &&
           !has_mvar(e) && !has_loose_bvars(e);
}

static optional<expr> evaluate(type_checker & tc, expr const & e) {
    buffer<expr> args;
    if (get_app_args_at_most(e, 4, args) != *rec || args.size() != 4) return none_expr();
    if (!is_lambda(args[0]) || binding_domain(args[0]) != *nat_type ||
        binding_body(args[0]) != *nat_type || !is_lambda(args[2]) ||
        binding_domain(args[2]) != *nat_type) return none_expr();
    auto const & inner = binding_body(args[2]);
    if (!is_lambda(inner) || binding_domain(inner) != *nat_type) return none_expr();
    auto info = tc.env().find(const_name(*rec));
    if (!info || !info->is_recursor() ||
        info->to_recursor_val().get_major_induct() != const_name(*nat_type) ||
        info->to_recursor_val().get_major_idx() != 3) return none_expr();

    auto const & rules = info->to_recursor_val().get_rules();
    if (length(rules) != 2 || head(rules).get_cnstr() != const_name(*g_nat_zero) ||
        head(rules).get_nfields() != 0 || head(tail(rules)).get_cnstr() != const_name(*g_nat_succ) ||
        head(tail(rules)).get_nfields() != 1) return none_expr();
    Program p{tc};
    uint64_t steps, acc;
    if (!p.literal_value(args[3], steps) || steps < 8 || steps > 65536 ||
        (get_max_rec_depth() && steps > get_max_rec_depth()) ||
        !p.literal_value(args[1], acc) || !p.compile(binding_body(inner))) return none_expr();
    check_nat_size(tc.env(), sizeof(size_t));
    if (!blooded::ready()) { blooded::count(blooded::stats.traps); return none_expr(); }
    for (uint64_t start = 0; start < steps; start += 256) {
        auto len = std::min<uint64_t>(steps - start, 256);
        check_system("blooded: Nat.rec", true);
        // Charge one heartbeat per interpreted instruction. No C++ exceptions
        // cross the ABI. At most 16,384 instructions run between interrupts.
        for (uint64_t i = 0; i < len * p.used; ++i) inc_heartbeat();
        check_heartbeat();
        auto result = blooded_fold(p.words, p.used, start, len, acc);
        if (blood_last_trap_code() || result > limit) {
            blooded::count(blooded::stats.traps);
            return none_expr();
        }
        if (!result) return none_expr();
        acc = result - 1;
    }
    check_system("blooded: Nat.rec", true);
    if (blooded::profile) blooded::stats.fold_steps.fetch_add(steps, std::memory_order_relaxed);
    return some_expr(mk_lit(literal(nat::of_size_t(acc))));
}

// Run the ordinary evaluator with the shortcut disabled for shadow and
// declined folds. This also prevents quadratic retries on every prefix.
static expr run(type_checker & tc, expr const & e) {
    flet<bool> guard(active, true);
    auto result = evaluate(tc, e);
    if (!result) {
        blooded::count(blooded::stats.fold_fallback);
        return tc.whnf(e);
    }
    if (blooded::mode == blooded::Mode::blood) {
        blooded::count(blooded::stats.fold_delegated);
        return *result;
    }
    auto trusted = tc.whnf(e);
    blooded::count(blooded::stats.fold_compared);
    if (!is_nat_lit_ext(trusted) || get_nat_val(trusted) != get_nat_val(*result)) {
        blooded::count(blooded::stats.mismatches);
        std::fprintf(stderr, "blooded mismatch in Nat.rec\n");
    }
    return trusted;
}
} // namespace fold
