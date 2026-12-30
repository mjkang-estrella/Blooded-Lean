# Phase 1

## Working now

- [x] Rebuild the pinned Lean type checker and relink the official release archives.
- [x] Use a single native process with a Blood static library.
- [x] Evaluate closed Nat and Bool computations with one abstract machine. It
      replaces the earlier separate paths for arithmetic, folds, lists and shifts.
- [x] Compare modes with official Lean on valid, invalid and random programs.
- [x] Decide casts by conversion or by comparing values, for every inductive
      proposition with rule K.
- [x] Review the machine for wrong results, hangs and wrong rejections, and keep
      the findings as tests.
- [x] Test injected wrong results and traps.
- [x] Replay the [complete A038098 H3 file](docs/measurements.md#complete-a038098-h3-file)
      against its prebuilt imports.
- [x] [Measure](docs/measurements.md#official-lean-1459aa2-and-the-abstract-machine) 141 proofs
      and 55 Mathlib files against official Lean and commit `1459aa2`.

## Next

- [ ] Recursion on accessibility proofs that cannot be erased, and string order.
- [ ] Study terms with free variables, where Lean's own reduction still runs.

Extending the machine to general conversion or type inference would need its own
trust argument. Upstream changes to Lean need a new patch and a full test run.
