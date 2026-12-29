# Measuring the first kernel path

Measurements on 2026-12-29 used Linux x86-64, AMD Ryzen AI Max+ 395,
Lean 4.33.1, Blood 0.0.26, and two Lean threads. The machine was shared
with other work. Treat small differences as noise.

## What the counters mean

Set `BLOODED_PROFILE=1` to print counters on stderr at process exit.
Leave the variable unset for timings. The added atomics affect the hot path.

- `checks` and `check_ns` count calls to `type_checker::check` and sum their
  inclusive elapsed nanoseconds across threads. This excludes work outside
  those calls and may overlap other checks. It does not measure time in Blood.
- `eligible` counts small operands at the nine instrumented operations.
- `compared` counts shadow comparisons. `delegated` counts results consumed
  in blood mode. `mismatches` counts disagreements in shadow mode.
- `fallback` includes larger arguments and runtime failures at these nine
  operations. `traps` includes registration errors, declined calls, malformed
  return values and reported traps. Other Lean operations are outside the counts.

## A038098 proof prefix

The local input includes lines 1–420 of the previously verified
`OeisA38098.conjecture1.R1.H3.lean` through the end of `testL`, followed by
`end SunBlock`. This exercises the original Mathlib imports and two
`decide +kernel` declarations. The full proof is much larger. The benchmark
does not compare against historical full-file timings.

To repeat with the same external source and prebuilt Lean 4.33.1 dependencies,
provide the proof path and a formal-conjectures checkout with the corresponding
OMA reduction already compiled. The script checks the prefix digest. It writes
only under this project's build directory.

```sh
scripts/sunblock.sh "$PROOF" "$FC" --profile
scripts/sunblock.sh "$PROOF" "$FC" --pairs 2
```

Official Lean and all three modes accepted this prefix. The shadow run
compared 899,325 results with zero disagreements or traps. The blood run
used 899,325 Blood results. Both took the original path for 446,022 larger
operand pairs. The original mode recorded 280 check calls and about 19.47
summed seconds in those calls.

## Wall-clock runs

The timing script warms each mode once and reverses their order on alternate
runs. It launches one process per measurement and includes imports. Both modes
use the same executable and compiler settings, with profiling off. Stock Lean
uses different linkage and is a correctness control.

| A038098 pair | Original (s) | Blood (s) |
| --- | ---: | ---: |
| Original first | 32.402 | 32.132 |
| Blood first | 31.920 | 32.063 |
| Median | 32.161 | 32.097 |

The winner changed with run order. There is no demonstrated speedup. The
self-contained arithmetic example also showed similar medians across six
runs per mode (0.422 s original, 0.419 s blood). Running it with profiling
shows 12,288 Blood operations and no fallbacks.

The next experiment should measure time spent normalizing arguments and
unfolding recursive definitions. The operation count alone cannot tell how
much of the elapsed time is available to accelerate.
