#pragma once
#include "adapter.hpp"
#include <optional>
#include <vector>

namespace blooded {
static bool compact_cache() {
    auto setting = std::getenv("BLOODED_CACHE");
    if (!setting) return false;
    if (!std::strcmp(setting, "standard")) return false;
    if (!std::strcmp(setting, "compact")) return true;
    std::fprintf(stderr, "Invalid BLOODED_CACHE (expected standard or compact)\n");
    std::exit(2);
}
static const bool compact = compact_cache();
constexpr size_t slots = 2048;
static_assert((slots & (slots - 1)) == 0 && slots >= 2);
constexpr size_t warmup = 512;

struct CacheReport {
    std::atomic<unsigned long> hits{}, replacements{}, tables{}, peak{};
    ~CacheReport() {
        if (profile)
            std::fprintf(stderr, "cache recent_hits=%lu replacements=%lu tables=%lu core_map_peak=%lu\n",
                hits.load(), replacements.load(), tables.load(), peak.load());
    }
};
static CacheReport report;

// Each set retains two expressions. Equality, never just the bucket index,
// is required to reuse a result. A hit protects the entry on the next fill.
class Recent {
    using Entry = std::optional<lean::expr_pair>;
    struct Set {
        Entry entry[2];
        unsigned victim = 0;
    };
    std::vector<Set> sets;
    Set & bucket(lean::expr const &key) {
        return sets[lean::hash(key) & (sets.size() - 1)];
    }
public:
    lean::expr const *find(lean::expr const &key) {
        if (sets.empty()) return nullptr;
        auto &set = bucket(key);
        for (unsigned i = 0; i < 2; ++i) {
            auto &slot = set.entry[i];
            if (slot && slot->first == key) {
                set.victim = 1 - i;
                count(report.hits);
                return &slot->second;
            }
        }
        return nullptr;
    }
    void put(lean::expr const &key, lean::expr const &value) {
        if (sets.empty()) {
            sets.resize(slots / 2);
            count(report.tables);
        }
        auto &set = bucket(key);
        auto &entry = set.entry[set.victim];
        if (entry) count(report.replacements);
        entry.emplace(key, value);
        set.victim ^= 1;
    }
};

// A separate scope avoids changing the layout of upstream type_checker::state.
// Nested checkers never share entries, even when elaboration uses many workers.
struct Window {
    lean::type_checker *owner;
    Recent core;
};
static thread_local Window *window = nullptr;

// The first entries remain in Lean's ordinary map. Keep projections and
// lets there too: they often anchor long chains of recursive computations.
// Only divert new application reductions, and only under the owning check.
using Map = lean::expr_map<lean::expr>;
inline bool use_window(lean::type_checker *tc, Map const &map, lean::expr const &key) {
    return compact && window && window->owner == tc && map.size() >= warmup && lean::is_app(key);
}

inline lean::expr const *lookup(lean::type_checker *tc, Map const &map, lean::expr const &key) {
    if (use_window(tc, map, key)) {
        if (auto *hit = window->core.find(key)) return hit;
    }
    auto it = map.find(key);
    return it == map.end() ? nullptr : &it->second;
}

inline void remember(lean::type_checker *tc, Map &map, lean::expr const &key, lean::expr const &value) {
    if (use_window(tc, map, key)) {
        window->core.put(key, value);
        return;
    }
    map.insert(lean::mk_pair(key, value));
    if (profile) {
        auto peak = report.peak.load(std::memory_order_relaxed);
        while (peak < map.size() &&
               !report.peak.compare_exchange_weak(peak, map.size(), std::memory_order_relaxed)) {}
    }
}
} // namespace blooded
