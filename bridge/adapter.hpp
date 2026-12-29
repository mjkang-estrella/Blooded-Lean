// Included only by Lean's type_checker.cpp. No Lean pointers cross the C ABI.
#pragma once
#include "blooded.h"
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <vector>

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
    // Times are inclusive and accumulate across worker threads.
    std::atomic<unsigned long> checks{}, check_ns{}, delegated{}, compared{}, declined{}, traps{}, mismatches{},
        steps{}, units{}, code_words{}, collections{}, copied_words{}, peak_words{}, host_ops{}, outrun{}, reused{}, stale{};
    ~Stats() {
        if (profile)
            std::fprintf(stderr, "blooded checks=%lu check_ns=%lu delegated=%lu compared=%lu declined=%lu traps=%lu "
                "mismatches=%lu steps=%lu units=%lu code_words=%lu collections=%lu copied_words=%lu "
                "heap_peak_words=%lu host_ops=%lu outrun=%lu reused=%lu stale=%lu\n",
                checks.load(), check_ns.load(), delegated.load(), compared.load(), declined.load(), traps.load(),
                mismatches.load(), steps.load(), units.load(), code_words.load(), collections.load(),
                copied_words.load(), peak_words.load(), host_ops.load(), outrun.load(),
                reused.load(), stale.load());
    }
};
static Stats stats;
inline void count(std::atomic<unsigned long>& n, unsigned long k = 1) {
    if (profile) n.fetch_add(k, std::memory_order_relaxed);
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

} // namespace blooded
