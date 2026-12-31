# Kernel measurements

Measurements on 2026-12-29 and 30 used Linux x86-64, AMD Ryzen AI Max+ 395,
Lean 4.33.1, Blood 0.0.26, and two Lean threads. The machine was shared
with other work. Treat small differences as noise.

## What the counters mean

Set `BLOODED_PROFILE=1` to print counters on stderr at process exit.
The counters change once per run, collection or unit of code and cost little.
`suite.py` always sets the variable for the builds of this project, so its times
include them. Leave it unset for other timings.

- `checks` and `check_ns` count calls to `type_checker::check` and sum their
  inclusive elapsed nanoseconds across threads. This excludes work outside
  those calls and may overlap other checks. It does not measure time in Blood.
- `delegated` counts runs of the machine that gave a value in blood mode.
  `compared` and `mismatches` count comparisons and disagreements in shadow mode.
- `declined` counts runs without a result, after which Lean reduces the term. If a
  type checker has stopped using the machine, its further terms are not counted.
- `traps` counts runtime errors in Blood and threads that its runtime did not
  accept. It should always be zero.
- `steps` measures the work of the machine in units of one instruction. It includes
  charges for translation, collections, searches and long numbers. `host_ops`
  counts operations on long numbers that leave the machine's main loop. `units` and
  `code_words` describe the translated code.
- `outrun` counts runs that Lean's own reduction finished sooner. They are part of
  `delegated` or `compared`, but the value is Lean's. `reused` counts
  units of code that another type checker had translated before, and `stale` counts
  machines given up because a name now refers to something else.
- `collections`, `copied_words` and `heap_peak_words` describe the heap. The peak
  is the largest number of 8-byte words in use at the start of a collection, or zero
  if there was none.

`BLOODED_DEBUG=1` prints the reason for each declined term.

## Official Lean, `1459aa2` and the abstract machine

[suite.py](../scripts/suite.py) checks many files with several builds next to each
other. Each file runs with all builds in turn, and the order reverses with every
repetition. Exit codes and messages must agree. CPU time depends less on other
work on the machine than wall time does.

```sh
export LEAN_PATH="$LEAN_HOME/lib/lean:$IMPORTS" # of the proofs, prebuilt
scripts/suite.py --variant official="$LEAN_HOME/bin/lean:original" \
  --variant 1459aa2=.build/baseline-1459aa2:blood --variant new=.build/blooded-lean:blood \
  --timeout 300 --jobs 4 --threads 2 proofs.txt > proofs.jsonl
```

`proofs.txt` lists one path per line. Build commit `1459aa2` in another checkout
and copy its executable to `.build/baseline-1459aa2`.

### Verified proofs

[141 proofs](../benchmarks/results/2026-12-30-proofs.jsonl) of formal-conjectures
statements were checked once with each build. These are all verified proofs at hand
whose imports were built. All verdicts and messages agree. The new build is commit
`ee58b9c`. The later changes to the bridge, up to `1fff677`, make rare terms faster.
Counted once on 125 of these proofs, they add 0.04% to the number of processor
instructions in total and at most 0.6% to that of any proof. Repeated counts of the
same build differ by as much. One proof, in which 424 runs ended without a result,
now has a single one of them.

| | Official Lean | `1459aa2` | `ee58b9c` |
| --- | ---: | ---: | ---: |
| Finished in 300 s | 120 | 120 | 140 |
| CPU time of the 120 proofs, s | 7,697 | 7,287 | 2,568 |
| Wall time of the 120 proofs, s | 6,830 | 6,371 | 1,660 |
| Largest peak RSS, GiB | 20.0 | 20.1 | 8.8 |

Compared with official Lean, 50 of the 120 proofs need less than half of the CPU
time and 29 save between 9% and 50%. The median speedup is 1.37, the largest
21.6. The 20 proofs that only the new build finished took it 6 to 122 s. The last
one takes about 290 s alone and ran out of time next to others. Of 717,476 runs of
the machine 515 ended without a result.

Ten proofs of 8 to 47 s took 10 to 21% more CPU time than with official Lean.
Counted again with `a45290d`, all of them need 3 to 17% fewer instructions, so this
is noise from the shared machine.

[Ten proofs](../benchmarks/results/2026-12-30-controls.jsonl) that computed little
ran four times, one at a time. They took 185 s of CPU time with `857dca9`, 202 s with
official Lean and 199 s with `1459aa2`. The speedup over official Lean lies between
0.95 and 1.19. The proof at 0.95 needs 7% fewer instructions than with official
Lean. Peak memory is the same within 1.3%.

### Ordinary Mathlib files

[55 files](../benchmarks/results/2026-12-30-mathlib.jsonl) of Mathlib and its tests
were checked three times with each build. The table sums the medians.

| | Official Lean | `1459aa2` | `857dca9`, original | `857dca9`, blood |
| --- | ---: | ---: | ---: | ---: |
| CPU time, s | 252.5 | 254.1 | 251.2 | 223.6 |
| Wall time, s | 179.6 | 178.3 | 176.2 | 157.6 |
| Time in `type_checker::check`, s | | 31.7 | 29.5 | 16.3 |

All verdicts and messages agree. Three small files took 6 to 19% more CPU time than
with official Lean, but this is noise as well: counted again with `908b166`,
every file needs fewer instructions, 3 to 25% each and 14% in total.

### What limits further gains

Calls to `type_checker::check` take 22% of the CPU time of the new build on the 140
proofs that it finished. Elaboration, imports and other work take the rest and do
not get faster by a better kernel. In the proofs with the longest checks more than
nine tenths of that time are already spent in Blood and in GMP.

## Complete A038098 H3 file

The [full-file runner](../scripts/a038098.py) reads the verified
`OeisA38098.conjecture1.R1.H3.lean` and its prebuilt formal-conjectures
imports. It checks the source SHA-256 and replays all 2,747 lines through
`OMA.solution : OMA.R_OeisA38098_conjecture1_R1.H3`. The other goals of
the upstream reduction and the imported libraries are outside this run.
No source or compiled output is written to the external checkout.

```sh
scripts/a038098.py "$PROOF" "$FC" --modes stock original blood compact audit
```

Each selected mode launches a fresh process once, including import time,
with two Lean threads by default. There are no warmups. `stock` uses the
official executable. `original` and `blood` share a binary and the standard
cache. `compact` enables the smaller cache in blood mode. Wall seconds,
user and system CPU seconds and peak RSS in KiB are reported for each
process. Input hashes and results go to stdout as JSON lines. Lean
diagnostics go to stderr. To test a pinned build, pass `--binary PATH`.

The separate `audit` pass enables shadow comparisons and appends
`#print axioms OMA.solution` to a private copy. The runner requires the
expected three axioms, successful comparisons, no traps and no mismatches.
Its time includes extra checks and profiling. Use the unmodified stock run
for the independent verdict.

[All runs](../benchmarks/results/2026-12-30-a038098.jsonl) exited successfully.
Six builds of the abstract machine, from `ee58b9c` to `1fff677`, ran at different times
of the day next to other work. The table shows medians and ranges for them and
single runs for the others. An
[earlier series](../benchmarks/results/2026-12-29-a038098-full.json) took 1,612 s
with official Lean and 1,494 s with `1459aa2`.

| Build | Runs | Wall time, s | CPU time, s | Peak RSS, GiB |
| --- | ---: | ---: | ---: | ---: |
| Official Lean | 1 | 1,688 | 1,660 | 14.0 |
| `1459aa2`, blood | 1 | 1,440 | 1,438 | 12.3 |
| Abstract machine, blood | 17 | 71 (56 to 99) | 82 (67 to 110) | 7.3 |
| Abstract machine, compact cache | 9 | 65 (58 to 133) | 77 (68 to 143) | 7.3 |

Audits of six builds, `857dca9`, `a45290d`, `7830bae`, `20804ed`, `19212be` and
`1fff677`, compared 9,182 results each without a mismatch, trap or decline, and found
the three expected axioms. The compact cache no longer saves memory here, because
Lean's own reduction, which filled the caches, has little left to do.

## Final verdict

[verify.py](../scripts/verify.py) ran on all [141 proofs](#verified-proofs), with a
statement file for each and eight threads per checker.
[The results](../benchmarks/results/2026-12-30-final-verdict.jsonl) contain the time of
every step. Up to three proofs ran next to each other and next to other work.

| | con-leche | con-ron |
| --- | ---: | ---: |
| Accepted | 141 | 138 |
| Refused | 0 | 0 |
| No answer | 0 | 3 |
| Median time, s | 7.7 | 6.5 |
| Nine of ten proofs finished within, s | 85 | 90 |
| Longest accepted proof, s | 241 | 1,041 |
| Median peak RSS, GiB | 0.8 | 0.6 |
| Largest peak RSS of an accepted proof, GiB | 82 | 57 |

con-ron gave no answer for three proofs that con-leche accepted in 28, 159 and 238 s. It
used 80 GiB until the kernel ended it, did not finish in 62 minutes, and had only nine
minutes before a time limit. `--checkers con-leche` leaves it out.

The median time from the start to the verdict of both checkers:

| Proofs | Official Lean alone | Final verdict |
| --- | ---: | ---: |
| 120 that official Lean finishes in 300 s | 21 s | 36 s (119 proofs) |
| 21 that it does not | more than 300 s | 319 s (19 proofs) |

The two columns do not do the same work. The checkers also check the imported theorems
again that a proof needs, and compare it with the statement. Official Lean ran with two
threads and four proofs at a time. Where official Lean is quick, the final verdict saves
no time. Use it once at the end, and the fast build alone until then.

A038098 with its 28,544 declarations took 320 s with `--together`: 67 s to compile, 9 s to
export, 217 s in con-leche and 243 s in con-ron, with up to 17.6 GiB each. Official Lean
needs 1,688 s for the file without the imports.

## Compare separate builds

Save the unmodified build at revision `1459aa2` as `.build/baseline-1459aa2`.
Use [compare.py](../scripts/compare.py) for comparisons between two binaries in
`blood` mode. Both use the same file, imports, thread count and cache policy.
It clears inherited `BLOODED_*` options, checks the file and executable digests
before and after the run, warms both binaries, then reverses their order for
each pair. The two binary paths must stay fixed until the run finishes.
Linux `wait4` supplies CPU time and peak RSS with no polling. As with
`benchmark.py`, use only trusted inputs that should pass.

```sh
scripts/compare.py benchmarks/Packed.lean --pairs 6 --threads 2
scripts/compare.py benchmarks/Packed.lean --candidate .build/blooded-lean --trace-overhead --pairs 4
```

The second command uses a single executable with and without `BLOODED_TRACE`.
The `outer_find` and `core_find` sections measure the two normalization
cache lookups, including the compact table if enabled. `power` measures
Nat exponentiation after normalizing both operands.

Before optimizing these shifts, [four pairs](../benchmarks/results/2026-12-29-packed-trace.jsonl)
on two cores showed median wall times of 0.633 s without tracing and 0.857 s
with tracing. One traced run recorded 323,766 core and 79,442 outer lookups
and 7,001 large shifts with 82,147,984 bytes of results. Timers themselves
affect these short sections. Use them for finding work to eliminate, and keep
them disabled when reporting speedups.

## Earlier versions

The sections on the A038098 prefix, scalar operations, recursive reductions, the
compact cache and separate builds up to `d96c526` were measured with specialized
paths for single operations, Nat.rec folds, weighted lists and packed digits.
Commit `1459aa2` is the baseline for newer measurements. The abstract machine
replaced all of these paths, so their counters no longer exist.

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

## Scalar-only baseline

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

## Recursive reductions

The baseline trace recorded 40,448,278 calls to the normalization core,
10,475,921 beta-reduction groups and 1,448,663 successful recursor or
quotient reductions. The arithmetic callback section accounted for about
43 ms of instrumented time, compared with 15.90 s in the normalization core.
This motivated eliminating repeated expression work across calls.

Using the same proof prefix, the list compiler produced two programs. Blood
evaluated them 6,400 times. The separate shadow run compared all 6,400
results and 899,325 scalar operations with no mismatch or runtime trap.
The optimized run recorded 2,490,879 normalization core calls and 108,284
successful recursor or quotient reductions. This workload used the list
path and no Nat.rec folds. The Nat.rec path has its own benchmark.

| Timed input | Pairs | Original median (s) | Blood median (s) | Median paired speedup |
| --- | ---: | ---: | ---: | ---: |
| [A038098 prefix](../benchmarks/results/2026-12-29-sunblock-recursive.jsonl) | 2 | 34.449 | 7.692 | 4.48× |
| [Nat.rec](../benchmarks/results/2026-12-29-recursion-recursive.jsonl) | 6 | 0.377 | 0.167 | 2.24× |
| [Weighted list](../benchmarks/results/2026-12-29-weightedlist-recursive.jsonl) | 6 | 0.486 | 0.184 | 2.64× |
| [Scalar arithmetic](../benchmarks/results/2026-12-29-arithmetic-recursive.jsonl) | 6 | 0.389 | 0.397 | 0.98× |

The two A038098 pairs were 36.865 vs 8.310 seconds and 32.033 vs 7.073 seconds.
Each ratio uses the two wall times of that pair. No tracing was enabled.
The [separate profiles](../benchmarks/results/2026-12-29-sunblock-profile.json)
were run with both counters and timers. The original trace was captured
before adding the new paths. The timed comparison uses the same final binary
for both modes. The scalar control was about 2% slower on this run.

The results are specific to the measured input shapes. They do not establish
an overall speedup for the full A038098 proof or Mathlib. For a local check,
run the following commands after building.

```sh
scripts/benchmark.py benchmarks/Recursion.lean --pairs 6
scripts/benchmark.py benchmarks/WeightedList.lean --pairs 6
scripts/benchmark.py benchmarks/Arithmetic.lean --pairs 6
BLOODED_TRACE=1 BLOODED_PROFILE=1 BLOODED_KERNEL=shadow ./blooded-lean -j2 benchmarks/Recursion.lean
```

## Memory on Linux

Run `scripts/memory.py benchmarks/WeightedList.lean --pairs 2` to reverse the
order on the second pair. For a large Mathlib input use `--interval-ms 400`
to reduce sampling overhead. The command inherits the caller's Lean import path.
Use a trusted input that should pass. Any nonzero exit stops the measurement.

The kernel reports peak resident memory through wait4. The other fields are
independent sample maxima from smaps_rollup, in KiB. PSS divides shared pages
among processes. PSS_Anon includes anonymous allocations and copy-on-write
pages. PSS_File includes resident executable and mapped data pages. Sample
peaks can occur at different times and must not be added. Inspect wall time
separately with `scripts/benchmark.py` because reading page tables and waiting
for the next sample affect elapsed times.

### Compact cache experiment

`--compare-cache` fixes the kernel at `blood` and switches only the
`BLOODED_CACHE` policy. Each pair reverses the order of the previous one.
Both scripts clear inherited profiling, tracing and cache settings.
The wall-clock script warms both modes first. The memory script measures
every invocation.

```sh
scripts/sunblock.sh "$PROOF" "$FC" --memory --compare-cache --interval-ms 300 --pairs 2
scripts/sunblock.sh "$PROOF" "$FC" --compare-cache --pairs 2
scripts/memory.py benchmarks/Arithmetic.lean --compare-cache --interval-ms 20 --pairs 2
scripts/benchmark.py benchmarks/Arithmetic.lean --compare-cache --pairs 4
```

With profiling enabled, `recent_hits` and `replacements` count successful
lookups and evictions in the optional table. `tables` counts allocations
over the process lifetime. `core_map_peak` records the largest number of
entries observed in one ordinary core normalization map, excluding the
optional table. A separate A038098 prefix run recorded 443,167 entries
with standard caching and 6,873 with compact caching. The compact run
allocated 43 tables over its lifetime. A single table holds at most 2,048
expression pairs. Entry counts are a poor proxy for resident memory because
Lean expressions can share subtrees.

Median peak memory in MiB across two pairs per input on the shared host.

| Input | Standard RSS | Compact RSS | RSS saved | Standard anonymous PSS | Compact anonymous PSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| [A038098 prefix](../benchmarks/results/2026-12-29-cache-sunblock-memory.jsonl) | 7,428.1 | 7,099.6 | 4.4% | 875.5 | 584.0 |
| [Arithmetic](../benchmarks/results/2026-12-29-cache-arithmetic-memory.jsonl) | 560.9 | 493.4 | 12.0% | 132.3 | 64.3 |

The A038098 prefix saved 328.5 MiB of peak RSS. Sampled peak anonymous PSS
fell by 33.3%, while sampled file PSS stayed near 6,507 MiB. Mapped files
account for much of the resident footprint on this Mathlib input.

In separate timing runs, the [prefix](../benchmarks/results/2026-12-29-cache-sunblock-time.jsonl)
took 11.61 s with standard caching and 11.08 s with compact caching
(medians of two pairs). [Arithmetic](../benchmarks/results/2026-12-29-cache-arithmetic-time.jsonl)
took 0.845 s and 0.511 s respectively (four pairs). Other processes on the
host competed for resources. Compare modes within this experiment only.
The small prefix timing difference needs more runs on an idle host.
Compact caching remains opt-in because other proofs may repeatedly need
evicted results.
