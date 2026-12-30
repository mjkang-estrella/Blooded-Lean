// Included only by Lean's instantiate.cpp, abstract.cpp, replace_fn.cpp and
// expr_eq_fn.cpp: the same traversals without a hash table node per subterm.
#pragma once
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <new>
#include <set>
#include <utility>
#include "kernel/expr.h"
#include "kernel/replace_fn.h"
#include "runtime/alloc.h"

extern "C" lean_object * lean_expr_mk_mdata(lean_object *, lean_object *);
extern "C" lean_object * lean_expr_mk_proj(lean_object *, lean_object *, lean_object *);
extern "C" lean_object * lean_expr_mk_app(lean_object *, lean_object *);
extern "C" lean_object * lean_expr_mk_lambda(lean_object *, lean_object *, lean_object *, uint8_t);
extern "C" lean_object * lean_expr_mk_forall(lean_object *, lean_object *, lean_object *, uint8_t);
extern "C" lean_object * lean_expr_mk_let(lean_object *, lean_object *, lean_object *, lean_object *, uint8_t);

namespace blooded {
using lean::expr;
using lean::expr_kind;

inline uint64_t range(expr const & e) { return lean::get_data(e) >> 44; }
inline bool has_param(expr const & e) { return lean::get_data(e) >> 43 & 1; }

// Results by subterm and depth. The keys belong to the input. A result is
// owned by the term under construction, which outlives the table.
class Seen {
public:
    struct Entry { lean_object * key, * value; uint64_t offset; };
private:
    enum : size_t { few = 4 };
    Entry first[few];
    Entry * table = nullptr;
    size_t size = 0;
    unsigned bits = 0;

    size_t limit() const { return size_t(1) << bits; }
    Entry * probe(lean_object * key, uint64_t offset) const {
        uint64_t h = reinterpret_cast<uintptr_t>(key) >> 3 ^ offset * 0xC2B2AE3D27D4EB4F;
        for (size_t i = h * 0x9E3779B97F4A7C15 >> (64 - bits);; i = (i + 1) & (limit() - 1)) {
            Entry & t = table[i];
            if (!t.key || (t.key == key && t.offset == offset)) return &t;
        }
    }
    void grow() {
        Entry * before = table, * old = table ? table : first;
        size_t n = table ? limit() : size_t(few);
        unsigned next = table ? bits + (bits < 12 ? 2 : 1) : 5;
        auto t = static_cast<Entry *>(std::calloc(size_t(1) << next, sizeof(Entry)));
        if (!t) throw std::bad_alloc();
        table = t;
        bits = next;
        for (size_t i = 0; i < n; ++i) if (old[i].key) *probe(old[i].key, old[i].offset) = old[i];
        std::free(before);
    }
public:
    Seen() {}
    Seen(Seen const &) = delete;
    ~Seen() { std::free(table); }
    Entry const * find(lean_object * key, uint64_t offset) const {
        if (table) { Entry * t = probe(key, offset); return t->key ? t : nullptr; }
        for (size_t i = 0; i < size; ++i) if (first[i].key == key && first[i].offset == offset) return first + i;
        return nullptr;
    }
    void insert(lean_object * key, uint64_t offset, lean_object * value) {
        if (table ? 8 * size >= 5 * limit() : size == few) grow();
        *(table ? probe(key, offset) : first + size) = {key, value, offset};
        ++size;
    }
};

// An owned object, or null for no change. It is freed if an exception passes.
class Own {
    lean_object * r;
public:
    explicit Own(lean_object * r): r(r) {}
    Own(Own const &) = delete;
    ~Own() { if (r) lean_dec(r); }
    explicit operator bool() const { return r; }
    lean_object * take() { auto t = r; r = nullptr; return t; }
    lean_object * take(lean::object_ref const & old) { return r ? take() : old.to_obj_arg(); }
};

// `Rule` has `same`: the subterm does not change; `closed`: a borrowed result
// that needs no copy; and `leaf`: an owned result for a term without subterms.
// A `general` rule has an owned result, or null, for any term instead.
template<class Rule> class Replace {
    Rule rule;
    Seen seen;

    // An owned result, or null for `e` itself.
    lean_object * apply(expr const & e, uint64_t offset) {
        if (rule.same(e, offset)) return nullptr;
        if (lean_object * r = rule.closed(e, offset)) {
            if (r == e.raw()) return nullptr;
            lean_inc(r);
            return r;
        }
        bool shared = !is_likely_unshared(e);
        if (shared) {
            if (auto t = seen.find(e.raw(), offset)) {
                if (t->value) lean_inc(t->value);
                return t->value;
            }
        }
        lean_object * r = nullptr;
        if (Rule::general && (r = rule.any(e))) {
            if (r == e.raw()) { lean_dec(r); r = nullptr; }
        } else switch (e.kind()) {
        case expr_kind::BVar: case expr_kind::FVar: case expr_kind::MVar:
        case expr_kind::Sort: case expr_kind::Const: case expr_kind::Lit:
            if (!Rule::general) r = rule.leaf(e, offset);
            if (r && r == e.raw()) { lean_dec(r); r = nullptr; }
            break;
        case expr_kind::MData:
            if (Own b{apply(mdata_expr(e), offset)}) r = lean_expr_mk_mdata(mdata_data(e).to_obj_arg(), b.take());
            break;
        case expr_kind::Proj:
            if (Own b{apply(proj_expr(e), offset)})
                r = lean_expr_mk_proj(proj_sname(e).to_obj_arg(), proj_idx(e).to_obj_arg(), b.take());
            break;
        case expr_kind::App: {
            Own f{apply(app_fn(e), offset)}, a{apply(app_arg(e), offset)};
            if (f || a) r = lean_expr_mk_app(f.take(app_fn(e)), a.take(app_arg(e)));
            break;
        }
        case expr_kind::Lambda: case expr_kind::Pi: {
            Own d{apply(binding_domain(e), offset)}, b{apply(binding_body(e), offset + !Rule::general)};
            if (d || b) r = (e.kind() == expr_kind::Pi ? lean_expr_mk_forall : lean_expr_mk_lambda)(
                binding_name(e).to_obj_arg(), d.take(binding_domain(e)), b.take(binding_body(e)),
                static_cast<uint8_t>(binding_info(e)));
            break;
        }
        case expr_kind::Let: {
            Own t{apply(let_type(e), offset)}, v{apply(let_value(e), offset)};
            Own b{apply(let_body(e), offset + !Rule::general)};
            if (t || v || b) r = lean_expr_mk_let(let_name(e).to_obj_arg(), t.take(let_type(e)),
                v.take(let_value(e)), b.take(let_body(e)), let_nondep(e));
            break;
        }
        }
        if (shared) {
            Own keep{r};
            seen.insert(e.raw(), offset, r);
            keep.take();
        }
        return r;
    }
public:
    explicit Replace(Rule const & r): rule(r) {}
    expr operator()(expr const & e) { return expr(Own{apply(e, 0)}.take(e)); }
};

struct Special {
    static constexpr bool general = false;
    lean_object * any(expr const &) const { return nullptr; }
};

// `value(i)` for the variable `first + i`, i < n, and later variables move down.
template<class Value> struct Instantiate: Special {
    uint64_t first, n;
    Value value;
    static uint64_t index(expr const & e) { return range(e) - 1; }
    bool same(expr const & e, uint64_t offset) const { return first + offset >= range(e); }
    lean_object * closed(expr const & e, uint64_t offset) const {
        if (!is_bvar(e) || index(e) >= first + offset + n) return nullptr;
        lean_object * r = value(index(e) - first - offset);
        return offset == 0 || range(TO_REF(expr, r)) == 0 ? r : nullptr;
    }
    lean_object * leaf(expr const & e, uint64_t offset) const {
        uint64_t i = index(e);
        if (i >= first + offset + n) return lean::mk_bvar(lean::nat::of_size_t(i - n)).steal();
        lean_object * r = value(i - first - offset);
        return lean::lift_loose_bvars(TO_REF(expr, r), offset).steal();
    }
};
template<class Value> Instantiate<Value> instantiate_rule(uint64_t first, uint64_t n, Value value) {
    return {{}, first, n, value};
}

struct Levels: Special {
    lean::names const & names;
    lean::levels const & values;
    bool same(expr const & e, uint64_t) const { return !has_param(e); }
    lean_object * closed(expr const &, uint64_t) const { return nullptr; }
    lean_object * leaf(expr const & e, uint64_t) const {
        auto f = [&](lean::level const & l) { return lean::instantiate(l, names, values); };
        if (is_constant(e)) return update_constant(e, map_reuse(const_levels(e), f)).steal();
        if (is_sort(e)) return update_sort(e, f(sort_level(e))).steal();
        return nullptr;
    }
};

// `value(i)`, i < n, are variables; the last one becomes the innermost.
template<class Value> struct Abstract: Special {
    uint64_t n;
    bool meta;
    Value value;
    bool same(expr const & e, uint64_t) const { return !has_fvar(e) && !(meta && has_mvar(e)); }
    lean_object * closed(expr const &, uint64_t) const { return nullptr; }
    lean_object * leaf(expr const & e, uint64_t offset) const {
        if (!is_fvar(e) && !(meta && is_mvar(e))) return nullptr;
        auto & name = is_fvar(e) ? fvar_name(e) : mvar_name(e);
        for (uint64_t i = n; i-- > 0;) {
            lean_object * v = value(i);
            if (expr::kind(v) == e.kind() && static_cast<lean::name const &>(lean::cnstr_get_ref(v, 0)) == name)
                return lean::mk_bvar(lean::nat::of_size_t(offset + n - i - 1)).steal();
        }
        return nullptr;
    }
};
template<class Value> Abstract<Value> abstract_rule(uint64_t n, bool meta, Value value) { return {{}, n, meta, value}; }

// A Lean function of type `Expr → Option Expr`.
struct Closure {
    static constexpr bool general = true;
    lean_object * f;
    bool same(expr const &, uint64_t) const { return false; }
    lean_object * closed(expr const &, uint64_t) const { return nullptr; }
    lean_object * leaf(expr const &, uint64_t) const { return nullptr; }
    lean_object * any(expr const & e) const {
        lean_inc_ref(f);
        lean_object * some = lean_apply_1(f, e.to_obj_arg());
        if (lean_is_scalar(some)) return nullptr;
        lean_object * r = lean_ctor_get(some, 0);
        lean_inc(r);
        lean_dec_ref(some);
        return r;
    }
};

// Exact equality, with names and binder kinds. Unchanged parts are shared.
class Identical {
    std::set<std::pair<lean_object *, lean_object *>> done;
public:
    bool operator()(lean_object * a, lean_object * b) {
        if (a == b) return true;
        if (lean_is_scalar(a) || lean_is_scalar(b) || lean_ptr_tag(a) != lean_ptr_tag(b)) return false;
        if (lean_is_array(a)) {
            size_t n = lean_array_size(a);
            if (n != lean_array_size(b)) return false;
            for (size_t i = 0; i < n; ++i) if (!(*this)(lean_array_get_core(a, i), lean_array_get_core(b, i))) return false;
            return true;
        }
        if (!lean_is_ctor(a)) return lean_is_string(a) ? lean_string_eq(a, b) : lean_is_mpz(a) && lean_nat_eq(a, b);
        unsigned n = lean_ctor_num_objs(a);
        if (n != lean_ctor_num_objs(b)) return false;
        // Expressions and levels store a word of data, then at most one byte.
        size_t head = sizeof(lean_object) + n * sizeof(void *), size = std::min<size_t>(lean_object_byte_size(a), head + 9);
        if (std::memcmp(reinterpret_cast<char *>(a) + head, reinterpret_cast<char *>(b) + head, size - head)) return false;
        if (!done.emplace(a, b).second) return true;
        for (unsigned i = 0; i < n; ++i) if (!(*this)(lean_ctor_get(a, i), lean_ctor_get(b, i))) return false;
        return true;
    }
};

inline char const * setting() { auto s = std::getenv("BLOODED_KERNEL"); return s ? s : "original"; }
static const bool blood = !std::strcmp(setting(), "blood"), shadow = !std::strcmp(setting(), "shadow");

// The table stays out of the frames of Lean's functions, which nest if a
// closure substitutes again.
template<class Rule> __attribute__((noinline)) expr substitute(expr const & e, Rule const & rule) {
    return Replace<Rule>(rule)(e);
}
template<class Rule> __attribute__((noinline)) void compare(expr const & e, Rule const & rule, expr const & r) {
    auto beats = lean::get_num_heartbeats();
    if (!Identical()(r.raw(), substitute(e, rule).raw())) {
        std::fprintf(stderr, "blooded mismatch in a substitution\n");
        std::abort();
    }
    lean::set_heartbeats(beats);
}

// `original()` is the result of Lean's own code.
template<class Rule, class F> expr choose(expr const & e, Rule const & rule, F const & original) {
    if (blood) return substitute(e, rule);
    expr r = original();
    if (shadow) compare(e, rule, r);
    return r;
}
template<class Rule, class F> expr replace(expr const & e, Rule const & rule, F const & f) {
    return choose(e, rule, [&] { return lean::replace(e, f); });
}
}
