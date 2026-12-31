# Blooded-Lean

An experimental build of Lean 4.33.1 that evaluates closed computations in
Blood during kernel checking. A lazy abstract machine takes over proofs by
`decide +kernel` and similar reductions to a number or a truth value. Lean still
does everything else, including type checking and all terms the machine declines.

## Try it on Linux x86-64

Install the official Lean release with elan. The build uses its bundled Clang,
linker, runtime and static archives. You also need Bash, Git, curl, GNU binutils,
tar, xz, coreutils and Python 3.10+.

```sh
elan toolchain install "$(cat lean-toolchain)"
scripts/bootstrap.sh
scripts/test.py
scripts/fault-test.sh
scripts/plugin-test.sh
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
| `original` (default) | Use Lean's own reduction in the locally rebuilt executable. |
| `shadow` | Run both, report mismatches and use only Lean's own reduction. |
| `blood` | Use the machine's result on supported terms. This extends the trusted code base. |

This executable is for work in progress on trusted source files. Get the final
verdict from the [checkers that were proved sound](#final-verdict) or from
**unmodified official Lean**. Keep its outputs separate from production
Lake caches. The commands above only check source files. The wrapper does not
install an elan toolchain or change the meaning of `lake build`. The version
information in the binary identifies its upstream Lean base.

### Final verdict

```sh
scripts/checkers.sh # once, needs zstd
# Build the project of the imports with Lean 4.33.1, again after every change.
export LEAN_PATH=$(cd PROJECT && lake build >&2 && env -u LEAN_PATH lake env printenv LEAN_PATH)
scripts/verify.py STATEMENT.lean PROOF.lean THEOREM
```

`STATEMENT.lean` declares the theorem with `sorry` and is compiled by official Lean.
The fast build compiles `PROOF.lean`. The script exports both with everything they need
and hands the two exports to con-leche and con-ron, the checkers in the official Lean
4.37 release. They check all of it again, Mathlib included, and compare the theorem with
your statement. The proof may use Lean's axioms only and must leave the definitions in
the statement as they are. Both files are compiled in a sandbox, which needs bubblewrap
(`bwrap`).

Both checkers come with a soundness proof in Lean. An error of the fast build cannot
make the script print `VERIFIED` for a false statement. The verdict does depend on the
statement, on the `.olean` files it imports, and on this short script. See
[trust](docs/trust.md#final-verdict) for the whole list.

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

[Lean patch](patches/lean-4.33.1.patch) → [compiler](bridge/translate.inc)
and [bridge](bridge/machine.inc) in C++ → [abstract machine](kernel/machine.blood)
in Blood.

The kernel hands over a closed term when it compares it with a literal or reduces
a primitive Nat operation. The bridge translates the constants it uses and
passes arrays of integers through a C ABI. The machine evaluates the term with
its own heap, stack and garbage collector. See
[the machine](docs/reduction.md) for details.

Blood mode also replaces Lean's functions for substitution by [faster ones in
C++](bridge/replace.hpp).

The source patch is applied to a private copy. The build links the modified
kernel files ahead of the upstream archive. Only the final verdict uses an export
and separate programs.

## Validation and next steps

- [The abstract machine](docs/reduction.md)
- [Measurement notes and local results](docs/measurements.md)
- [Trust boundary and test strategy](docs/trust.md)
- [Phase 1 milestones](ROADMAP.md)

The project uses the Apache License 2.0. See [NOTICE](NOTICE) for source attribution.
