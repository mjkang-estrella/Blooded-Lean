// Included in namespace lean. The bridge owns both the source Nat and its
// exported words. The Blood ABI never observes a Lean object or a GMP handle.
namespace packed {
struct Stats {
    std::atomic<unsigned long> tables{}, compared{}, delegated{}, declined{};
    ~Stats() {
        if (blooded::profile)
            std::fprintf(stderr, "packed word_tables=%lu extract_compared=%lu extract_delegated=%lu extract_declined=%lu\n",
                         tables.load(), compared.load(), delegated.load(), declined.load());
    }
};
static Stats stats;
struct Span { size_t offset, size; };
struct Tables {
    struct Entry { nat key; Span span; };
    type_checker * owner;
    std::vector<Entry> entries;
    std::vector<uint64_t> words;

    // An owning reference makes physical identity a sufficient cache key.
    // A different representation of the same number can only cause a miss.
    std::optional<Span> intern(nat const & n) {
        if (n.is_small()) return {};
        for (auto const & entry : entries)
            if (entry.key.raw() == n.raw()) return entry.span;
        static_assert(GMP_NUMB_BITS == 64 && sizeof(mp_limb_t) == sizeof(uint64_t));
        size_t len = nat_size_in_bytes(n) / sizeof(uint64_t);
        if (entries.size() >= 32 || len == 0 || len > 65536 || words.size() + len > 262144) return {};
        check_system("blooded: copy digits", true);
        Span span{words.size(), len};
        words.resize(span.offset + len);
        mpz_t tmp;
        mpz_init(tmp);
        n.get_big_value().set(tmp);
        size_t count = 0;
        mpz_export(words.data() + span.offset, &count, -1, sizeof(uint64_t), 0, 0, tmp);
        mpz_clear(tmp);
        if (count != len) {
            words.resize(span.offset);
            return {};
        }
        for (size_t i = 0; i < len; ++i) inc_heartbeat();
        check_system("blooded: copied digits", true);
        entries.push_back({n, span});
        blooded::count(stats.tables);
        return span;
    }
};
static thread_local Tables * current = nullptr;

// Only called on an exact binary Nat.land in reduce_nat. Let the kernel
// normalize each operand in its usual order. Never retain the shifted prefix.
static optional<expr> run(type_checker & tc, expr const & e) {
    if (!current || current->owner != &tc) return none_expr();
    auto const & left = app_arg(app_fn(e));
    if (!is_app(left) || !is_app(app_fn(left)) || app_fn(app_fn(left)) != *g_nat_shiftRight ||
        has_fvar(e) || has_mvar(e) || has_loose_bvars(e)) return none_expr();
    scope_rec_depth guard;
    check_system("blooded: extract", true);
    auto base = tc.whnf(app_arg(app_fn(left)));
    if (!is_nat_lit_ext(base)) return none_expr();
    auto x = get_nat_val(base);
    if (x.is_small()) return none_expr();
    auto shift = tc.whnf(app_arg(left));
    if (!is_nat_lit_ext(shift)) return none_expr();
    auto k = get_nat_val(shift);
    if (!k.is_small() || k.get_small_value() > UINT_MAX) return none_expr();
    auto mask = tc.whnf(app_arg(e));
    if (!is_nat_lit_ext(mask)) return none_expr();
    auto m = get_nat_val(mask);
    if (!m.is_small()) return none_expr();
    auto span = current->intern(x);
    if (!span) { blooded::count(stats.declined); return none_expr(); }
    if (!blooded::ready()) { blooded::count(blooded::stats.traps); return none_expr(); }
    auto v = blooded_extract(current->words.data() + span->offset, span->size,
                             k.get_small_value(), m.get_small_value());
    if (blood_last_trap_code() || !v || v > (1ULL << 63) || ((v - 1) & ~m.get_small_value())) {
        blooded::count(blooded::stats.traps);
        return none_expr();
    }
    return some_expr(mk_lit(literal(nat::of_size_t(v - 1))));
}
} // namespace packed
