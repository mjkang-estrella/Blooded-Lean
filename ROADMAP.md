# Phase 1

## Working now

- [x] Rebuild the pinned Lean type checker and relink the official release archives.
- [x] Use a single native process with a Blood static library.
- [x] Connect nine small Nat operations and preserve large-number fallback.
- [x] Compare modes on valid and invalid proofs and test injected failures.
- [x] Measure a prefix of the A038098 workload using precompiled imports.

## Before expanding the trusted surface

- [ ] Profile time inside argument normalization, recursion, cache lookup and
      arithmetic separately. Count both operations and time spent in each group.
- [ ] Select a larger reduction boundary only if measurements justify it.
      Preserve heartbeat and numeral size limits, cancellation and expression sharing.
- [ ] Replay complete A038098, A256544 and Erdős–Moser proofs and an ordinary
      Mathlib corpus on identical hardware, imports and thread settings.
- [ ] Test invalid inputs, interrupted runs and multiple Lean worker counts.
- [ ] Keep default verification on the official toolchain. Investigate any
      disagreement before expanding coverage.

The proposed experimental targets are at least 2× for a measured kernel hotspot,
1.5× end to end on computation-heavy proofs and at most 5% regression on ordinary
files. These are goals. No speed threshold is enforced in shared-runner CI.
