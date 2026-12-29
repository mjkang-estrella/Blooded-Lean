# What this prototype trusts

In `blood` mode a wrong answer from the machine can make Lean accept a false
theorem. The compiler in `bridge/`, the machine in `kernel/`, the Blood
compiler and runtime, and the patch all become part of the trusted code.
Final verification belongs to **unmodified official Lean**, starting from the
original source and trusted imports.

In `shadow` mode Lean's result is authoritative. Each machine result is compared
with it, and a disagreement is reported and counted. The default mode
`original` never starts the machine.

## Why results should agree

The machine computes the value of a closed term by the reduction rules of the
kernel: beta, delta, zeta, projections, recursors, quotients and the primitive
Nat operations. It adds no axioms and never looks inside a theorem or an opaque
constant. The points that need care are listed here.

- **Erasure.** Arguments whose type is a sort, a type former or a proposition
  are replaced by a word that declines when evaluated. Proofs never decide a
  result.
- **Casts.** `Eq.rec` reduces only if its two sides are the same term or evaluate
  to the same literal or nullary constructor. The proof itself is not inspected.
  With equal sides it has the type of `Eq.refl`, so rule K applies.
- **Unequal results.** Two different literals or constructors are never
  convertible, so `is_def_eq` may answer no without further steps.
- **Limits.** Primitive operations keep Lean's bounds on exponents, shift
  counts and numeral size. Where Lean refuses, the machine declines.
- **Reuse.** A recorded call is reused only for the same function and arguments,
  compared structurally after the hash. Values die with the type checker state
  that owns Lean's own caches.

The machine can succeed on a term where official Lean runs out of heartbeats,
memory or stack, and heartbeats are counted differently. Such a proof still
fails the final check. `BLOODED_KERNEL=shadow` finds disagreements, not
differences in resource use.

## The language boundary

Blood receives slices of integers and bounds-checks every access. It sees no
Lean object. The bridge owns all buffers. A malformed program traps, and a trap,
a failed registration of the thread or an unexpected result declines. Values are
forgotten after a decline or an interruption, because suspensions may be half
evaluated.

A crash, memory corruption by the C++ bridge or a miscompilation is beyond this
mechanism.

## Compact cache

The optional [C++ cache](../bridge/cache.hpp) changes which intermediate
expression pairs remain reachable during a call to `type_checker::check`.
It is trusted whenever enabled, in every mode. The first 512 entries of Lean's
core normalization map stay in place. Further applications go to a table with
1,024 sets of two entries. A hit requires expression equality. Eviction may lead
to repeated work under resource limits.

## Regression coverage

- [scripts/test.py](../scripts/test.py) runs every file with official Lean and
  all three modes, and requires the same exit code and messages. It checks from
  the counters that the machine took the terms it should take.
- `tests/conformance` was written from Lean's reduction rules without reference
  to this implementation. It covers recursors, laziness, sharing, quotients,
  casts, stuck terms, arithmetic boundaries and false statements that a typical
  bug would accept.
- [tests/fuzz.py](../tests/fuzz.py) generates well-typed programs from a seed.
  Its own interpreter and official Lean must agree on every value first.
- [scripts/fault-test.sh](../scripts/fault-test.sh) links a substitute that
  calls every proposition true. Shadow mode must report it and reject the proof.
  With an injected trap, blood mode must fall back and reject.
- Unit tests in Blood cover arithmetic beyond one word, a hand-written program
  and the collector.

Tests are not a proof of soundness.
