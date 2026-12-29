# What this prototype trusts

Lean 4.33.1 decides which expressions qualify for primitive Nat reduction.
The patch changes the binary operation callback after both operands have been
normalized. In addition, two optional [recursive shortcuts](reduction.md)
can supply a value directly to the weak-head normalization cache. The
recognizers, compilers, bytecode interpreters and their bindings all become
trusted in blood mode. In shadow mode the original reduction is authoritative.

The bridge passes integers and borrows instruction arrays for one call.
Lean retains ownership of all expressions. A foreign thread registers with the Blood runtime on its
first eligible call and leaves on thread exit. Inputs below 2³¹ imply a product
below 2⁶². All nine operations fit in a Lean immediate on this host. The
returned word is the answer plus one, so a legitimate zero cannot be mistaken
for the runtime's zero failure sentinel.

If thread registration fails, the function declines, Blood reports a trap, or
the result lies outside the encoding range, the bridge reruns the original
operation. A wrong in-range answer is still possible. In shadow mode the
original answer wins, even on disagreement. In blood mode such an error could
allow a false theorem. The independent run with official Lean must start from
trusted upstream imports and the original source.

Optimized evaluations consume heartbeats according to the number of
instructions. The charge, recursion depth and cancellation timing can differ
from Lean's normal reduction. Compilation or a check may itself exhaust the
budget. These exceptions propagate. A successful comparison does not guarantee
that tight resource limits produce identical outcomes.

## Compact cache

The optional [C++ cache](../bridge/cache.hpp) changes which intermediate
expression pairs remain reachable during a call to `type_checker::check`.
It is part of the trusted code whenever enabled, even in original or shadow
mode. The first 512 entries of Lean's core normalization map stay in place.
Further applications go to a lazily allocated table with 1,024 sets of two
entries each. Other expression kinds still use Lean's map. The outer
normalization cache, type inference and definitional equality tables are
unchanged. The limit applies only to the additional table.

Each hit requires Lean expression equality, as in the upstream map. Both
key and result are owning Lean references. A miss still queries the original
map before recomputing. The table belongs to the current check and thread.
A scoped binding restores the previous table on return or exception. A
different type checker bypasses it. The normal rules for cheap reduction
still apply. Eviction may lead to repeated work under resource limits.

## Regression coverage

- Blood tests cover boundary arithmetic and declines.
- The source tests cover all opcodes, large operand fallback, definitional
  equality, rejection of a false equality and 216 seeded arithmetic examples.
- A 4,096-element list exercises repeated reduction through `decide +kernel`.
  With compact caching the tests require both reuse and eviction in each
  patched mode on a valid claim and on its false counterpart. The expected
  verdicts are also checked with the official executable.
- Recursive tests cover chunk boundaries, intermediate overflow, a custom
  addition instance, fixed-list reuse, distinct tables, unsupported branching,
  24 seeded recurrences and deliberately false theorems.
- A separate test executable links a deliberately faulty C substitute. It
  returns 92 for 13 × 7. Shadow must report disagreement and reject the proof.
  The second run simulates a trap with a nonzero answer and checks that the
  original C++ rejection survives in blood mode. The same protocol exercises
  erroneous fold and list results.

The test suite checks observable behavior. It provides no proof of soundness
and does not exhaust the input space. A crash, memory corruption or nontermination
inside the foreign runtime is beyond the fallback mechanism.
