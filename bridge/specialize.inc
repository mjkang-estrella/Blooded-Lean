// Included in namespace lean. Specialize f x table by reducing the real Lean
// definition with a fresh, opaque Nat for x. No theorem or function name
// authorizes a reduction. A program is cached only within a single check.
namespace specialize {
using Code = std::vector<uint64_t>;
struct Entry {
    expr fn, table;
    Code code;
};
struct Cache {
    type_checker * owner;
    std::vector<Entry> entries;
};
static thread_local Cache * current = nullptr;
constexpr uint64_t limit = 1ULL << 62;

struct Compiler {
    type_checker & tc;
    expr const & input;
    Code & code;
    unsigned budget = 4096;
    bool uses_input = false;

    bool compile(expr e, unsigned depth = 0) {
        if (depth >= 256 || budget == 0 || code.size() >= 2048) return false;
        scope_rec_depth guard;
        while (budget) {
            --budget;
            check_system("blooded: specialize", true);
            e = tc.whnf_core(e);
            if (e == input) {
                uses_input = true;
                code.push_back(14);
                return true;
            }
            if (is_nat_lit_ext(e)) {
                auto n = get_nat_val(e);
                if (!n.is_small() || n.get_small_value() >= limit) return false;
                code.push_back(16 + n.get_small_value());
                return true;
            }
            if (is_app(e) && is_app(app_fn(e))) {
                int op = fold::Program{tc}.opcode(app_fn(app_fn(e)));
                if (op >= 0) {
                    if (!compile(app_arg(e), depth + 1) || !compile(app_arg(app_fn(e)), depth + 1))
                        return false;
                    code.push_back(op);
                    return code.size() <= 2048;
                }
            }
            auto next = tc.unfold_definition(e);
            if (!next) return false;
            e = *next;
        }
        return false;
    }
};

static bool candidate(type_checker & tc, expr const & fn) {
    auto info = tc.env().find(const_name(fn));
    if (!info || !info->is_definition() || info->to_definition_val().get_safety() != definition_safety::safe ||
        !is_nil(const_levels(fn))) return false;
    auto const & body = info->to_definition_val().get_value();
    if (!is_lambda(body) || binding_domain(body) != *fold::nat_type || !is_lambda(binding_body(body)))
        return false;
    auto const & rhs = binding_body(binding_body(body));
    return is_constant(get_app_fn(rhs), name{"List","brecOn"});
}

static Code prepare(type_checker & parent, expr const & fn, expr const & table) {
    // A separate checker prevents symbolic locals and speculative cache
    // entries leaking into the ordinary computation.
    auto info = parent.env().find(const_name(table));
    if (!info || !info->is_definition() ||
        info->to_definition_val().get_safety() != definition_safety::safe) return {};
    type_checker::state state(parent.env());
    local_ctx ctx;
    auto x = ctx.mk_local_decl(state.ngen(), name("x"), *fold::nat_type);
    type_checker tc(state, ctx);
    Code code;
    Compiler compiler{tc, x, code};
    if (!compiler.compile(mk_app(fn, x, table)) || !compiler.uses_input) return {};
    return code;
}

static optional<expr> run(type_checker & tc, expr const & e) {
    if (!current || current->owner != &tc || !is_app(e) || !is_constant(app_arg(e)) ||
        !is_app(app_fn(e)) || !is_constant(app_fn(app_fn(e))) || has_fvar(e) ||
        has_mvar(e) || has_loose_bvars(e)) return none_expr();
    auto const & fn = app_fn(app_fn(e));
    auto const & table = app_arg(e);
    if (!is_nil(const_levels(table))) return none_expr();
    flet<bool> guard(fold::active, true);
    auto & entries = current->entries;
    auto found = std::find_if(entries.begin(), entries.end(), [&](Entry const & entry) {
        return entry.fn == fn && entry.table == table;
    });
    if (found == entries.end()) {
        if (entries.size() >= 16 || !candidate(tc, fn)) return none_expr();
        entries.push_back({fn, table, prepare(tc, fn, table)});
        found = entries.end() - 1;
        if (found->code.empty()) blooded::count(blooded::stats.plan_declined);
        else blooded::count(blooded::stats.plans);
    }
    auto const & code = found->code;
    if (code.empty()) return none_expr();
    auto input = tc.whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(input)) return none_expr();
    auto n = get_nat_val(input);
    if (!n.is_small() || n.get_small_value() >= limit) return none_expr();
    check_nat_size(tc.env(), sizeof(size_t));
    check_system("blooded: evaluate", true);
    for (size_t i = 0; i < code.size(); ++i) inc_heartbeat();
    check_heartbeat();
    if (!blooded::ready()) { blooded::count(blooded::stats.traps); return none_expr(); }
    auto value = blooded_eval(code.data(), code.size(), n.get_small_value());
    if (blood_last_trap_code() || value > limit) {
        blooded::count(blooded::stats.traps);
        return none_expr();
    }
    if (!value) { blooded::count(blooded::stats.eval_declined); return none_expr(); }
    auto result = nat::of_size_t(value - 1);
    if (blooded::mode == blooded::Mode::blood) {
        blooded::count(blooded::stats.eval_delegated);
        return some_expr(mk_lit(literal(result)));
    }
    auto trusted = tc.whnf(e);
    blooded::count(blooded::stats.eval_compared);
    if (!is_nat_lit_ext(trusted) || get_nat_val(trusted) != result) {
        blooded::count(blooded::stats.mismatches);
        std::fprintf(stderr, "blooded mismatch in specialized reduction\n");
    }
    return some_expr(trusted);
}
} // namespace specialize
