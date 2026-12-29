# Reduction inside Lean

The extra paths run at a weak-head normalization cache miss. The adapter
passes a borrowed buffer of integer instructions to Blood and keeps Lean
objects in C++. These paths run only in shadow and blood modes.

## Natural number recursion

For a closed, fully applied `Nat.rec.{1}` with constant Nat motive, the bridge
checks the recursor, constructor order, binder domains and arity. It accepts
a literal seed and count, and a step built from the index, accumulator,
numerals, successor and supported binary operations. Lean checks definitional
equality of overloaded arithmetic functions against their Nat primitives.
The compiler does not assume that a user-selected addition instance adds.

A postfix program holds at most 64 instructions. The interpreter processes
up to 256 iterations per call with the absolute starting index and the
previous chunk's result. Indices run from zero to count minus one. The
bridge checks interruption and charges heartbeat work between chunks.
The count must be in 8–65,536 and no greater than a configured positive
recursion depth limit. The executor declines intermediates outside 31 bits.
A decline restarts Lean on the original expression, including any earlier
successful chunks.

## Repeated computation over a fixed list

The second path targets definitions of the form `f x table` whose body
uses `List.brecOn`, where the input has type Nat and the table is a closed
definition. In a fresh Lean checker, a symbolic local takes the place of
the varying input. The checker unfolds the actual recursive definition and
eliminates constructors and projections. Compilation succeeds only if that
leaves an arithmetic expression over literals and the symbolic input.
Neither the name of the theorem nor particular weights are built in.

The cache holds at most 16 entries per type checker invocation, keyed by
the function and table expressions. A declined compilation is cached too.
The compiler is bounded by 4,096 visits, 256 levels and 2,048 output words.
A right-first traversal limits stack demand on right-associated sums.
Blood pops the left operand first. Every value must fit below 2⁶², and
multiplication is checked before it runs. A decline applies to that input
only. The checker returns to the original computation if the code cannot
be used. No compiled program persists across declarations.

## Diagnostics

Use `BLOODED_PROFILE=1` for the operation and routing counts. The fold
counters track completed folds, their iteration count and declines.
`plans` counts compiled list programs, while `eval_compared` and
`eval_delegated` count their uses. A plan can serve many calls.

Use `BLOODED_TRACE=1` to measure six nested C++ sections. Times are charged
to the innermost instrumented section on each thread. `core` includes
substitution and weak-head normalization bookkeeping. `recursor` includes
attempts that did not match. `iota` counts successful recursor or quotient
reductions, `beta` counts lambda application groups, and `hits` combines
the two normalization caches. Timing instrumentation adds overhead, especially
for small operations. The benchmark runner strips both flags.

The two bytecode formats share opcode numbering but use different stack
order and bounds. The two C entry points are not interchangeable. See
[trust limitations](trust.md) before using the experimental kernel.

## Masked shifts

On a closed `Nat.land (Nat.shiftRight x k) m` the kernel still reduces the
three operands. When `x` is large, `k` fits in an unsigned 32-bit count and
`m` is an immediate, [Blood](../kernel/packed.blood) extracts the selected
bits from at most two words. This avoids building a large shifted Nat and
keeping it alive in the normalization cache. Only the exact kernel primitives
match. A decline uses the ordinary reduction, as does shadow mode after
comparison. The result must be a subset of the mask.

The [bridge](../bridge/packed.inc) copies digits in least-significant-word
order using GMP export. Each check owns up to 32 entries with at most 512 KiB
of digits per entry and 2 MiB in total. The cache keeps owning Nat references
and uses pointer identity. No references survive the check. In the initial
[isolated comparison](../benchmarks/results/2026-12-29-packed-extract.jsonl),
the Packed example saved about 80 MiB of median peak RSS. The wall-time
improvement was smaller and inconsistent across pairs.
