# An evaluator with a proof

An environment machine written in Lean, with a proof that its results can be reached
by the reduction rules of the kernel. It shows that this is feasible. Nothing uses it.

| File | Content |
| --- | --- |
| [Spec.lean](Spec.lean) | Terms and the reduction rules as an inductive relation, 134 lines. This has to be read. |
| [Eval.lean](Eval.lean) | Code, values and the evaluator. Arguments are evaluated when needed and at most once, with Lean's `Thunk`. |
| [Sound.lean](Sound.lean) | The proof. |
| [Bench.lean](Bench.lean) | An unproved translation from `Lean.Expr`, to measure the speed. |

```lean
theorem eval_nat (hE : Std E) (hc : Cd E c t) (ht : Closed t) (h : eval n c [] [] = .nat k) :
    Red E t (.nat k)
```

If the code `c` stands for the closed term `t` and the evaluator returns the number `k`,
then `t` reduces to `k`. `eval_const` says the same for constructors such as `true`. The
proof has no `sorry` and uses the axioms `propext` and `Quot.sound`. The evaluator may
give up at any time, so there is no claim that it finds a result.

It covers beta, delta with universe levels, zeta, projections, recursors, literals and
14 operations on `Nat`.

Missing: a proof for the translation (the premise `Cd E c t`), casts along equations
(rule K), quotients, strings, mutual and nested recursors, a limit on the stack, and the
connection to a kernel. Verified kernels exist by now, see
[the final verdict](../../docs/trust.md#final-verdict). con-leche already has a relation like
`Red` with a proof that it is sound in set theory, which would be the better specification
for a faster evaluator.

`./check.sh` checks the proof with official Lean. `./check.sh MODULE` also runs the
evaluator on the theorems by `decide +kernel` of a compiled module.
