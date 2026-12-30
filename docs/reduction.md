# The abstract machine

Proofs by `decide +kernel`, `rfl` or reflection ask the kernel to evaluate a
closed term of type `Nat` or `Bool`. Lean does this by rewriting expressions:
every beta step, unfolding and recursor step instantiates and hashes new terms.
In `blood` mode such a term is translated to a small instruction set once and
then evaluated by a lazy abstract machine written in Blood.

## Which terms it takes

The [patch](../patches/lean-4.33.1.patch) calls the machine in three places.

- `is_def_eq_core` compares a closed computation with a Nat literal,
  `Bool.true` or `Bool.false`. This covers `decide +kernel`.
- `reduce_nat` meets a closed application of a primitive Nat operation.
- `lazy_delta_reduction` compares such an application with a literal, and a `let`
  variable occurs in it. Lean would not compute it but unfold the operation, and
  then ask for a term that counts down from a large number.

A term is closed for this purpose if all its free variables come from `let`. The
kernel gives them their values, and so does the bridge before translation. The
certificates of `grind` keep polynomials in such variables.

Any type may occur inside the computation: lists, structures, functions,
subtypes, mutual and nested inductive types, quotients. The final value must be
a Nat literal or a constructor without arguments of a type without parameters.
Otherwise the machine declines and Lean's own reduction runs. It also declines
everything if `Nat` and `Bool` are not declared as in Lean's prelude, or if
`LEAN_NAT_MAX_SIZE` is set below its default.

## From expressions to code

The [compiler](../bridge/translate.inc) works on demand, one constant or closed
subterm at a time.

- Beta, let, projection and matches on known constructors disappear during
  translation. Small definitions are inlined. A long chain, where each definition
  calls the next one, would appear again in the code of every entry, so a definition
  inside too many others becomes a call. Definitions that take types as arguments
  may nest deeper, because their code is better where the types are known. If they
  also cast between these types, a call would decline, so their depth has no limit.
- If a match or projection reduces a closed term, its components become closed
  terms too, which are evaluated once for all users. Lean produces long chains of
  such terms when it unrolls a loop itself. The translation of one term follows
  them only for a while, and for a shorter time once a type checker has translated
  many terms. Inside the branches of a match that is not decided yet, a projection of
  a large closed term gets its own code at once, since all branches may need it.
  A short function is an exception, for instance one from a record. A call would
  suspend arithmetic that the code can do at once.
- Local functions with several uses are expanded, up to 64 times in total per unit,
  and become closures after that.
- A recursor becomes a local recursive function over its major premise.
  Lambdas shared by all step functions become extra parameters. A fold with an
  accumulator is a loop without closures.
- Lean compiles structural recursion to a recursor that returns the value
  together with a table of all earlier values. If only the direct predecessors
  are used, the compiler loops over the value alone. For this it expands the step
  function, a definition that may still wait for the table, where the table is an
  argument. If the step function also waits for arguments that change with every
  call, such as an accumulator, they become parameters of the loop.
- Types and proofs are erased. A term that needs one after all, such as a
  recursion on an accessibility proof, reaches an erased word and declines.
- `Eq.rec` and the recursors of other propositions with rule K are no-ops if the
  type of the major premise agrees with the type of the only constructor. A
  [conversion test](../bridge/convert.inc) during translation decides most casts,
  such as those between `Fin (n + 1)` and `Fin (Nat.succ n)`. A cast along an
  equation between proofs always reduces. Matches on `rfl` contain such casts, and
  so does the comparison of strings. If the test needs the
  shape of a variable, the code evaluates that variable first. What remains is
  compared at run time: numbers and constructors agree if all their fields do.
  Types and functions never agree there. Everything else declines. Lean may see
  that two terms agree without computing them, so such a comparison gets a limited
  number of steps. Code that runs after a comparison relies on its result and does
  not repeat it.
- The code of a function that is not expanded does not know the types that its
  arguments have at a call, so a cast between them would decline. Definitions that
  take types as arguments and cast along an equation between types are therefore
  expanded up to 1,000 nodes. The limit for others is 40, or 300 for abbreviations.
  It holds for all if the large definitions would use up what the rest of a unit
  needs. In terms, which run only once, a type checker expands few large definitions.
  A function from a record that is applied to a type does not become a call.
- `(x >>> k) &&& m` reads a few bits without building the shifted number.
  Products and powers under `% m` are reduced early. Bounds on the exponents and
  the number of factors keep the exact value below Lean's size limit for numerals.
  If an operand turns out to be too large for them, the code starts over with the
  exact numbers.
- Blocks of code with the same content exist only once.

Proofs that compute tend to use the same definitions, so translations outlive the
type checker. The next checker takes over an idle machine with its code and
constants, but without the values of terms. Another environment can use the same name for
something else, for instance `_example.match_1`. Every unit therefore keeps a list
of the constants that its translation looked at, and a checker uses the unit only
after it found the same objects in its own environment. A single difference
discards the machine. Terms from a single check are dropped after it, because they
can be large and rarely appear again. Small terms and closed parts that no run
needed yet stay until their total size reaches a limit. Parts of a constant are
no terms in this sense, so a large table stays translated as long as it is in use.
If only idle machines still refer to a constant, because its environment is gone,
its size counts towards a limit too. A machine looks for such constants from time to
time, for large ones more often. Lean checks declarations on many short-lived
threads, so idle machines are shared by all threads.

## Evaluation

The [machine](../kernel/machine.blood) is call-by-need like Lean's kernel. An
argument is a suspension that is evaluated at most once. Values are tagged
words. Naturals below 2⁶³ need no allocation. The heap holds suspensions,
closures and constructors, and a copying collector in Blood reclaims it.
Recursion depth is limited by an explicit stack instead of the native one.

Sums, differences, shifts and bitwise operations run in Blood at any length, in
one pass and with vector instructions. A long result of a shift is not written
out. The next operation reads the original digits at their new position, so
`(x >>> k) ||| y` costs one pass instead of two. Multiplication, division and
remainder by a power of two become shifts and masks. Remainders by a divisor
below 2⁶⁰ fold the digits in Blood, four lanes at a time for long numbers if the
divisor is below 2⁵⁶. Short products and quotients by one word also stay in Blood.
Others and powers go to GMP through the [bridge](../bridge/machine.inc). Results of
256 digits of 64 bits or more live in an area that the collector never moves. A small table keeps
recent operands and results of these slow operations, because a proof often
computes the same power or greatest common divisor in every step.

Lean caches the normal form of every closed term, and proofs depend on it.
Without sharing, a naive Fibonacci function takes exponential time. The machine
keeps a table of earlier calls. A call that is suspended stays recognizable: the
object holds the function and its arguments, so nested calls look like the
expression in Lean's cache. Equal suspended calls in one body share an object.

Every call has a hash by the addresses of its arguments, which finds large shared
arguments such as the tail of a list. Where it pays, a second hash describes
their structure up to a small depth and finds equal ones that were built again. A
finished call is also recorded in the more evaluated form that its arguments
have by then, and a lookup first replaces suspended arguments whose values the
table knows. This search visits at most 16 objects. A hit always requires equal
function and arguments. Call sites that rarely hit pause, cheap calls are not
recorded, and entries without hits are dropped first when memory grows.

## Terms outside of the machine

Lean's own type checking spends much of its time on substitutions: it instantiates
bound variables, universe parameters and abstracts free variables. Lean's functions
allocate a hash table node for every shared subterm they meet. In `blood` mode
[replacements in C++](../bridge/replace.hpp) skip closed subterms before any
lookup, remember results in a flat table and build the same terms with the same
sharing. The elaborator calls the same functions, so it profits too. The flat
table also serves Lean's structural comparison of terms, in all modes.

## Limits

A run returns to C++ after at most 65,536 instructions to check for
cancellation, stack space and heartbeats. The heap is limited to 512 MiB per type
checker plus the numbers in the separate area. Exceeding a limit declines, and
the kernel then starts from the original term with the heartbeats it had before.
A successful run costs one heartbeat per sixteen instructions. Lean charges
nothing for long arithmetic and may see that the two sides of a cast agree without
computing them. Time spent on these, on translation and on collections counts
against the machine, but costs no heartbeats. A run that would exceed the heartbeats
left declines. In shadow mode only Lean's own reduction costs heartbeats. The
elaborator has a second limit, for the allocations of its thread. Those of a run do
not count there. A checker whose runs spend too much time on comparisons for casts
stops using the machine.

Lean and the machine recognize repeated calls in different ways, and a program can
take exponential time in one of them only. If a run takes longer than a tenth of
a second, Lean's own reduction gets a small number of heartbeats to finish the same
term, and again each time the run has taken twice as long, up to 80 seconds. This
costs a few percent of the time. If Lean finishes, its value and its heartbeats
count, and the checker stops using the machine, because the next terms tend to be of
the same kind.

After a decline the machine turns everything under evaluation back into
suspensions, so finished work stays available to the next term. If a collection
has already dropped the contents of such a suspension, all values except numbers
below 2⁶³ and constructors without fields are forgotten. A checker that wasted
too much work on declined terms stops using the machine. Its buffers are returned
then, and also after a run that filled the heap or the stack.
