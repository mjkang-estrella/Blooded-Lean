# Blooded-Lean

An experimental build of Lean 4.33.1 that can run nine natural-number reductions
inside its type checker using Blood. The first milestone is a working, measurable
replacement path. Its speed remains an experimental question.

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
scripts/benchmark.py --pairs 6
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

## Where the replacement happens

[Lean patch](patches/lean-4.33.1.patch) → [C++ adapter](bridge/adapter.hpp)
→ [Blood arithmetic](kernel/natural.blood).

Lean reduces each argument to a literal. When both are below 2³¹, the adapter
passes two integers and an opcode through a C ABI. The Blood implementation
uses [BLean's small_operation](https://github.com/querygraph/blean/blob/bccef604228d471ac95bc7340c908374f130a11d/kernel/natural.blood)
for add, saturating subtraction, multiplication, division, modulo, bitwise AND,
OR, XOR and right shift. All other operations and larger arguments stay in Lean.
The surrounding expression construction and numeral size checks remain in place.
No proof export or separate verifier process is involved.

Only this arithmetic function is adapted from BLean. The existing Lean kernel
retains control of recursion, definitional equality, type checking, environment
updates and declaration acceptance. The source patch is applied to a private
copy. The build links the modified type checker ahead of the upstream archive.

## Validation and next steps

- [Measurement notes and local results](docs/measurements.md)
- [Trust boundary and test strategy](docs/trust.md)
- [Phase 1 milestones](ROADMAP.md)

The project uses the Apache License 2.0. See [NOTICE](NOTICE) for source attribution.
