# Phase 1

## Working now

- [x] Rebuild the pinned Lean type checker and relink the official release archives.
- [x] Use a single native process with a Blood static library.
- [x] Connect nine small Nat operations and preserve large-number fallback.
- [x] Compare modes on valid and invalid proofs and test injected failures.
- [x] Measure a prefix of the A038098 workload using precompiled imports.

## Before expanding the trusted surface

- [x] Measure normalization, recursor dispatch, unfolding and arithmetic time.
- [x] Batch supported Nat.rec steps and reuse partially evaluated list programs.
- [x] Compare resident memory and anonymous PSS with optional compact caching.
- [ ] Measure cache lookup time separately and isolate instrumentation overhead.
- [ ] Test stricter heartbeat and depth limits and cancellation during active reductions.
- [x] Replay the [complete A038098 H3 file](docs/measurements.md#complete-a038098-h3-file)
      against its prebuilt imports.
- [ ] Replay A256544, Erdős–Moser and an ordinary Mathlib corpus on identical
      hardware, imports and thread settings.
- [x] Test false recursive proofs, runtime error fallback and overloaded operators.
- [ ] Keep default verification on the official toolchain. Investigate any
      disagreement before expanding coverage.

The proposed experimental targets are at least 2× for a measured kernel hotspot,
1.5× end to end on computation-heavy proofs and at most 5% regression on ordinary
files. These are goals. No speed threshold is enforced in shared-runner CI.
