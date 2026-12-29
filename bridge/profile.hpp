#pragma once
#include "adapter.hpp"

namespace blooded {
// Bill time to the innermost instrumented section. Flush at outermost exit,
// since worker threads can outlive the shell's final statistics report.
enum Stage { whnf, core, recursor, unfold, natural, arithmetic, outer_find, core_find, power, stages };
static const bool trace = std::getenv("BLOODED_TRACE") != nullptr;
struct Totals {
    std::atomic<unsigned long> calls[stages]{}, nanos[stages]{}, iota{}, hits{}, beta{}, wide_shifts{}, shift_bytes{};
    ~Totals() {
        if (!trace) return;
        std::fprintf(stderr, "reduction whnf=%lu whnf_ns=%lu core=%lu core_ns=%lu recursor=%lu recursor_ns=%lu "
            "unfold=%lu unfold_ns=%lu natural=%lu natural_ns=%lu arithmetic=%lu arithmetic_ns=%lu "
            "outer_find=%lu outer_find_ns=%lu core_find=%lu core_find_ns=%lu power=%lu power_ns=%lu "
            "iota=%lu hits=%lu beta=%lu wide_shifts=%lu shift_bytes=%lu\n",
            calls[whnf].load(), nanos[whnf].load(), calls[core].load(), nanos[core].load(),
            calls[recursor].load(), nanos[recursor].load(), calls[unfold].load(), nanos[unfold].load(),
            calls[natural].load(), nanos[natural].load(), calls[arithmetic].load(), nanos[arithmetic].load(),
            calls[outer_find].load(), nanos[outer_find].load(), calls[core_find].load(), nanos[core_find].load(),
            calls[power].load(), nanos[power].load(), iota.load(), hits.load(), beta.load(),
            wide_shifts.load(), shift_bytes.load());
    }
};
static Totals totals;
struct Profile {
    unsigned long calls[stages]{}, nanos[stages]{}, iota{}, hits{}, beta{}, wide_shifts{}, shift_bytes{};
    Stage current = stages;
    std::chrono::steady_clock::time_point last;
    void enter(Stage next) {
        auto now = std::chrono::steady_clock::now();
        if (current != stages)
            nanos[current] += std::chrono::duration_cast<std::chrono::nanoseconds>(now - last).count();
        current = next;
        last = now;
        if (next != stages) return;
        for (unsigned i = 0; i < stages; ++i) {
            if (!calls[i]) continue;
            totals.calls[i].fetch_add(calls[i], std::memory_order_relaxed);
            totals.nanos[i].fetch_add(nanos[i], std::memory_order_relaxed);
        }
        totals.iota.fetch_add(iota, std::memory_order_relaxed);
        totals.hits.fetch_add(hits, std::memory_order_relaxed);
        totals.beta.fetch_add(beta, std::memory_order_relaxed);
        totals.wide_shifts.fetch_add(wide_shifts, std::memory_order_relaxed);
        totals.shift_bytes.fetch_add(shift_bytes, std::memory_order_relaxed);
        *this = {};
    }
};
static thread_local Profile local;
struct Scope {
    Stage previous;
    explicit Scope(Stage stage) {
        if (!trace) return;
        previous = local.current;
        local.enter(stage);
        ++local.calls[stage];
    }
    ~Scope() { if (trace) local.enter(previous); }
};
} // namespace blooded
