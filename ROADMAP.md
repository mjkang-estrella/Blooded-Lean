# Phase 1

## Working now

- [x] Rebuild the pinned Lean type checker and relink the official release archives.
- [x] Use a single native process with a Blood static library.
- [x] Evaluate closed Nat and Bool computations with one abstract machine. It
      replaces the earlier separate paths for arithmetic, folds, lists and shifts.
- [x] Compare modes with official Lean on valid, invalid and random programs.
- [x] Test injected wrong results and traps.

## Next

- [ ] Measure large proofs against official Lean and commit `1459aa2`.
- [ ] Support `HEq.rec`, `True.rec` and other uses of rule K if real proofs need them.
- [ ] Study terms with free variables, where Lean's own reduction still runs.

Extending the machine to general conversion or type inference would need its own
trust argument. Upstream changes to Lean need a new patch and a full test run.
