// Included only by Lean's type_checker.cpp. No Lean pointers cross the C ABI.
#pragma once
#include "blooded.h"
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>

namespace blooded {
enum class Mode { original, shadow, blood };

inline Mode parse_mode() {
    auto s = std::getenv("BLOODED_KERNEL");
    if (!s || !std::strcmp(s, "original")) return Mode::original;
    if (!std::strcmp(s, "shadow")) return Mode::shadow;
    if (!std::strcmp(s, "blood")) return Mode::blood;
    std::fprintf(stderr, "Invalid BLOODED_KERNEL (expected original, shadow or blood)\n");
    std::exit(2);
}
static const Mode mode = parse_mode();
static const bool profile = std::getenv("BLOODED_PROFILE") != nullptr;

struct Stats {
    std::atomic<unsigned long> checks{}, check_ns{}, eligible{}, delegated{}, compared{},
        fallback{}, traps{}, mismatches{}, fold_compared{}, fold_delegated{}, fold_steps{}, fold_fallback{},
        plans{}, plan_declined{}, eval_delegated{}, eval_compared{}, eval_declined{};
    ~Stats() {
        if (profile)
            std::fprintf(stderr, "blooded checks=%lu check_ns=%lu eligible=%lu delegated=%lu "
                "compared=%lu fallback=%lu traps=%lu mismatches=%lu fold_compared=%lu fold_delegated=%lu fold_steps=%lu fold_fallback=%lu "
                "plans=%lu plan_declined=%lu eval_delegated=%lu eval_compared=%lu eval_declined=%lu\n",
                checks.load(), check_ns.load(), eligible.load(), delegated.load(),
                compared.load(), fallback.load(), traps.load(), mismatches.load(),
                fold_compared.load(), fold_delegated.load(), fold_steps.load(), fold_fallback.load(),
                plans.load(), plan_declined.load(), eval_delegated.load(), eval_compared.load(), eval_declined.load());
    }
};
static Stats stats;
inline void count(std::atomic<unsigned long>& n) {
    if (profile) n.fetch_add(1, std::memory_order_relaxed);
}

// Inclusive time in type_checker::check, accumulated across workers.
struct CheckTimer {
    using Clock = std::chrono::steady_clock;
    Clock::time_point start;
    CheckTimer() { if (profile) start = Clock::now(); }
    ~CheckTimer() {
        if (!profile) return;
        auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start);
        stats.check_ns.fetch_add(ns.count(), std::memory_order_relaxed);
        count(stats.checks);
    }
};

struct Thread {
    bool ready = blood_thread_enter() == 0;
    ~Thread() { if (ready) blood_thread_leave(); }
};

inline bool ready() { static thread_local Thread worker; return worker.ready; }

template<uint32_t Op, typename F> inline auto operation(F original) {
    return [original](lean_object* a, lean_object* b) -> lean_object* {
        if (mode == Mode::original && !profile) return original(a, b);
        if (!lean_is_scalar(a) || !lean_is_scalar(b) ||
            (lean_unbox(a) | lean_unbox(b)) >= (1ULL << 31)) {
            count(stats.fallback);
            return original(a, b);
        }
        count(stats.eligible);
        if (mode == Mode::original) return original(a, b);
        auto x = lean_unbox(a), y = lean_unbox(b);
        auto registered = ready();
        auto encoded = registered ? blooded_nat(Op, x, y) : 0;
        if (!registered || blood_last_trap_code() != 0 || !encoded || encoded > (1ULL << 62)) {
            count(stats.traps);
            count(stats.fallback);
            return original(a, b);
        }
        // Below 2^62, a Nat is an immediate scalar on the supported 64-bit host.
        auto result = lean_box(encoded - 1);
        if (mode == Mode::blood) {
            count(stats.delegated);
            return result;
        }
        auto trusted = original(a, b);
        count(stats.compared);
        if (trusted != result) {
            count(stats.mismatches);
            std::fprintf(stderr, "blooded mismatch op=%u x=%zu y=%zu\n", Op, x, y);
        }
        return trusted;
    };
}
} // namespace blooded
