# What this prototype trusts

Lean 4.33.1 decides which expressions qualify for primitive Nat reduction.
The patch changes the binary operation callback after both operands have been
normalized. It leaves the reduction and type checking rules in Lean's hands.

The bridge passes unsigned integers by value. No object lifetime crosses the
language boundary. A foreign thread registers with the Blood runtime on its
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

## Regression coverage

- Blood tests cover boundary arithmetic and declines.
- The source tests cover all opcodes, large operand fallback, definitional
  equality, rejection of a false equality and 216 seeded arithmetic examples.
- A 4,096-element list exercises repeated reduction through `decide +kernel`.
- A separate test executable links a deliberately faulty C substitute. It
  returns 92 for 13 × 7. Shadow must report disagreement and reject the proof.
  The second run simulates a trap with a nonzero answer and checks that the
  original C++ rejection survives in blood mode.

The test suite checks observable behavior. It provides no proof of soundness
and does not exhaust the input space. A crash, memory corruption or nontermination
inside the foreign runtime is beyond the fallback mechanism.
