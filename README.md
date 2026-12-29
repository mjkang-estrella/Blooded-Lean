# Blooded-Lean

An experimental build of Lean 4.33.1 that runs selected recursive computations
in Blood during kernel checking. It supports bounded natural-number folds and
repeated evaluation over a fixed list, alongside nine scalar operations.

## Try it on Linux x86-64

Install the official Lean release with elan. The build uses its bundled Clang,
linker, runtime and static archives. You also need Bash, Git, curl, GNU binutils,
tar, xz, coreutils and Python 3.10+.

```sh
elan toolchain install "$(cat lean-toolchain)"
scripts/bootstrap.sh
scripts/test.py
scripts/fault-test.sh
BLOODED_KERNEL=shadow BLOODED_PROFILE=1 ./blooded-lean tests/Valid.lean
BLOODED_KERNEL=blood BLOODED_PROFILE=1 ./blooded-lean benchmarks/Arithmetic.lean
BLOODED_KERNEL=shadow BLOODED_PROFILE=1 ./blooded-lean benchmarks/WeightedList.lean
scripts/benchmark.py benchmarks/Recursion.lean --pairs 6
scripts/benchmark.py benchmarks/WeightedList.lean --pairs 6
```

Set `LEAN_HOME` to the official toolchain directory if it lives outside the
default elan location. Bootstrap downloads the pinned Blood 0.0.26 release,
Lean source and header packages into `.build/`. The hashes and Lean Git revision
are checked locally. Run `scripts/build.sh` for subsequent builds. No system
packages are installed by either script.

## Choose the computation path

| `BLOODED_KERNEL` | Behavior |
| --- | --- |
| `original` (default) | Run Lean arithmetic in the locally rebuilt executable. |
| `shadow` | Compare both results, report mismatches and return Lean's value. |
| `blood` | Use the Blood result on supported inputs. This extends the trusted code base. |

Use **unmodified official Lean** for final verification. This executable is for
experiments with trusted source files. Keep its outputs separate from production
Lake caches. The commands above only check source files. The wrapper does not
install an elan toolchain or change the meaning of `lake build`. The version
information in the binary identifies its upstream Lean base.

### Optional memory saving

Use `BLOODED_CACHE=compact` to limit retention of application reductions
during a declaration check. This switch works independently of the kernel
mode. All modes default to `standard`, which keeps Lean's usual caching policy.
Evictions can increase runtime and change whether a proof fits a heartbeat
budget. See [measurements](docs/measurements.md) for the tradeoff.

```sh
BLOODED_KERNEL=blood BLOODED_CACHE=compact ./blooded-lean -j2 benchmarks/Arithmetic.lean
scripts/memory.py --compare-cache --pairs 2 --interval-ms 20
scripts/benchmark.py --compare-cache --pairs 4
```

## Where the replacement happens

[Lean patch](patches/lean-4.33.1.patch) → [C++ adapter](bridge/adapter.hpp)
→ [Blood arithmetic](kernel/natural.blood).

At weak-head normalization the bridge recognizes two closed computation shapes.

- [Nat.rec](bridge/fold.inc) compiles a constant-motive fold step once and
  runs [Blood bytecode](kernel/reduction.blood) in chunks of up to 256 steps.
- [List.brecOn](bridge/specialize.inc) asks Lean to unfold a fixed list with
  one symbolic Nat input. The residual arithmetic program can then serve
  many inputs within one declaration check.

For individual arithmetic operations, Lean reduces each argument to a
literal. When both are below 2³¹, the adapter
passes two integers and an opcode through a C ABI. The Blood implementation
uses [BLean's small_operation](https://github.com/querygraph/blean/blob/bccef604228d471ac95bc7340c908374f130a11d/kernel/natural.blood)
for add, saturating subtraction, multiplication, division, modulo, bitwise AND,
OR, XOR and right shift. This scalar path defers larger arguments to Lean.
The surrounding expression construction and numeral size checks remain in place.
No proof export or separate verifier process is involved.

The scalar operation is adapted from BLean. The two recursive paths were
developed here. Lean still handles all unsupported recursion, definitional
equality, type checking, environment updates and declaration acceptance.
The source patch is applied to a private copy. The build links the modified type checker ahead of the upstream archive.

## Validation and next steps

- [Reduction engine](docs/reduction.md)
- [Measurement notes and local results](docs/measurements.md)
- [Trust boundary and test strategy](docs/trust.md)
- [Phase 1 milestones](ROADMAP.md)

The project uses the Apache License 2.0. See [NOTICE](NOTICE) for source attribution.
