# What this prototype trusts

In `blood` mode a wrong answer from the machine can make Lean accept a false
theorem. The compiler in `bridge/`, the machine in `kernel/`, the Blood
compiler and runtime, and the patch all become part of the trusted code.
So this mode is for work in progress. The [final verdict](#final-verdict) belongs to
checkers that were proved sound, or to **unmodified official Lean** starting from the
original source and trusted imports.

In `shadow` mode the machine only observes. Each of its results is compared with
Lean's normal form, a disagreement is reported and counted, and the kernel goes on
with its own result. The default mode `original` never starts it.

The [substitutions in C++](../bridge/replace.hpp) follow the same modes. In `blood`
mode the kernel and the elaborator rely on them. In `shadow` mode every result is
compared with Lean's, including names and binder kinds, and a difference aborts
the process. The table for comparing terms is in use in all modes.

## Final verdict

[verify.py](../scripts/verify.py) asks two programs from the official Lean 4.37
release: [con-leche](https://github.com/leanprover/con-leche), written in Lean, and
[con-ron](https://github.com/leanprover/con-ron), the same algorithm in Rust. The
theorem `main_compare_json_model` of con-leche says of a run that ends with exit
code 0 on the arguments `--compare -- STATEMENT PROOF`: the constants declared in the
file STATEMENT have a model in every set theory with enough universes. A theorem with
`sorry` in STATEMENT is one of them, so what it states holds in the model. con-ron
has a theorem with the same conclusion, about the Lean model of the Rust program that
[Aeneas](https://github.com/AeneasVerif/aeneas) makes.

The fast build, its `.olean` file of the proof and the export of the proof need no
trust. If one of them is wrong, a right proof may be refused, or the checkers see
another proof than the one in the text. They accept it only if it proves the statement.
This remains to trust:

- **The statement.** Official Lean compiles `STATEMENT.lean`. Read it and the
  definitions it uses. No checker can do that for you. Options in a lakefile are not
  in force. With `set_option autoImplicit false` a misspelled name is an error.
- **The imports of the statement.** Their definitions, instances, notation, macros and
  options decide what the text of the statement means. They are taken as `.olean` files
  from `LEAN_PATH`. The checkers check the proofs in them again, but nobody compares
  them with a source text. Build them with official Lean from sources that you trust, and
  again after every change. To see what Lean understood, add
  `set_option pp.all true in #check @THEOREM` and run official `lean` on the file.
- **The way to the checkers.** [lean4export](https://github.com/leanprover/lean4export)
  writes the statement to a file. `checkers.sh` and `verify.py` choose the programs,
  the files and the arguments and read the answer. Bubblewrap and the operating system
  keep the proof away from all of this. The checkers read a copy of the exports that
  the proof never had access to.
- **The checkers as programs.** For con-leche the Lean compiler, its runtime, GMP and
  a hash function in C. For con-ron the Rust compiler and its library, a memory
  allocator in C, the translation by Aeneas with models of a few library functions
  written by hand, and the use of threads. An error of this kind has to occur in both
  to go unnoticed.
- **The proof about con-leche**, checked by Lean's kernel, with its definition of a
  model and of the file format, the assumption that files do not change during the run,
  and the existence of the set theory. The proof about con-ron shows that it accepts
  only what con-leche accepts, and builds on the first one. The second checker does not
  help against an error there.

We built the released revision of con-leche (`b3998526`) with Lean 4.36.0. The program
is identical to the one in the release, byte for byte, and `#print axioms` lists
`propext`, `Classical.choice` and `Quot.sound` for `main_compare_json_model`. We did not
build con-ron. Its source (`45af676e`) names a fourth axiom for its theorem, for a fact
about an embedded text that compiled Lean code found by evaluation.

**What the statement leaves open.** The theorem allows the proof to choose the value of
every constant that STATEMENT does not fix for the checkers: axioms, `opaque` and
`partial` definitions, and definitions with `sorry`. A proof could define
`Float.sin x := x`. The script refuses such proofs. The checkers name the axioms and all
constants with `sorry`. They do not name an opaque constant that has a value, so the
script compares the two exports up to the last of these, byte for byte. Only theorems
with `sorry` may be supplied by the proof, THEOREM among them. A statement with
`def answer : Nat := sorry` can therefore not be verified.

**Right proofs that are refused.** Lean stores proofs and `match` expressions inside of a
statement under the name of the first declaration that needs them. If a lemma before
THEOREM uses the same `a[i]` or `match`, the statement refers to `lemma._proof_1` instead
of `THEOREM._proof_1`, and the checkers report another type. The safe way is a statement
`theorem t : Goal`, with `def Goal : Prop := ...` in a module that both files import.
Lemmas inside of the proof (`have`) do no harm either.

A definition in the statement may use a lemma with `sorry`. The two exports then differ
from the proof of this lemma on, so the script cannot compare an opaque constant that
comes later, and refuses. Prove the lemma in `STATEMENT.lean` or in an import.

**Sandbox.** A Lean file can run any program while it is compiled. A proof could replace
the exported statement or the checkers, or ask a service of the desktop to do it. With a
forged `.olean` file it can also run a program during the export. The script compiles and
exports both files in a sandbox of
[bubblewrap](https://github.com/containers/bubblewrap). They see `/usr`, the compiler,
the exporter, the imports and a folder of their own. What they write elsewhere vanishes.
There is no network, and no socket of another program. `--no-sandbox` turns this off.
Use it only for files that you trust.

The sandbox protects the verdict. It is stricter than the one of `lake comparator` in
Lean 4.37, but it is no protection against malware. All system calls are allowed. A
program made for this can add keys to your session keyring, ask the kernel to look up
names in the network, or go on running after you interrupt the script. Use a virtual
machine for files from an attacker.

**Differences to official Lean.** The checkers follow the rules of Lean 4.37, with
extensions that their theorem covers (con-leche, `OVERVIEW.md`, section 14), and count no
heartbeats. They accept some proofs that official Lean rejects, such as `rfl` for
`f = g` with `f g : Nat → Unit`, and can refuse one that official Lean accepts. The
statement is right if they accept, but `VERIFIED` does not say that official Lean takes
this proof. Besides Lean's three axioms they accept `Lean.trustCompiler`,
`Lean.ofReduceBool` and `Lean.ofReduceNat`. They read them as statements that hold in the
model and run no compiled code. `native_decide` is refused.

**Threads and memory.** The script passes `--jobs=8`, which is not among the arguments in the
theorem. Both checkers document that the verdict does not depend on it. `--jobs 0` leaves
the option out. con-leche then uses all processors and more memory, con-ron at most 16.
Proofs with large computations can need much memory, see
[measurements](measurements.md#final-verdict). The script stops a checker that uses more
than half of the memory of the computer, or the limit in `--memory`. Fewer threads need
less. The checkers run one after the other unless you pass `--together`.

A checker that was stopped has not refused the proof. If only con-ron gives no answer, the
verdict of con-leche is worth the same as far as the proofs go: `--checkers con-leche`.

[verify-test.sh](../scripts/verify-test.sh) covers proofs that must be refused: another
statement, a redefined name, `sorry`, additional axioms, `native_decide`, a false theorem
that never passed a kernel, and a value for each kind of open constant. It also checks
that a proof in the sandbox sees no socket, no foreign file that it can write to and
nothing of the statement.

[Doppio](https://github.com/leanprover/doppio) goes further in one respect. Its theorem
is about the bytes of the x86-64 program, with a model of the processor and of Linux
instead of a compiler to trust. It is much faster on most proofs. The script does not use
it, because it cannot compare a proof with a statement. It also gives no verdict on some
long numbers, such as those in A038098, and its authors call it an experimental,
unsupported research preview.

## Why results should agree

The machine computes the value of a closed term by the reduction rules of the
kernel: beta, delta, zeta, projections, recursors, quotients and the primitive
Nat operations. It adds no axioms and never looks inside a theorem or an opaque
constant. The points that need care are listed here.

- **Typing.** The machine relies on the kernel having checked the term, as Lean's
  own reduction does. Programs in `MetaM` can ask the kernel to compare terms that
  have no type. The answers can then differ from Lean's.
- **Standard types.** Literals, `Nat.rec` and the primitive operations agree only
  for the usual `Nat` and `Bool`. The machine checks both declarations first,
  and lets Lean confirm the equations of `Nat.add`, `Nat.sub` and `Nat.mod` that
  it applies to variables. It looks at both declarations again for every type checker,
  because the same name can mean something else in another environment. The
  equations hold for all environments with the same table of imported constants, if
  that table has the three operations, since imported constants refer only to
  imported ones. Otherwise Lean confirms them for every type checker too. A primitive
  operation must have no universe parameters, as in Lean's kernel. A string literal
  declines unless `String` is an inductive type.
- **Compiled code.** Lean's kernel runs compiled code for `Lean.reduceBool` and
  `Lean.reduceNat`. The machine declines at these two names, whatever they stand for.
- **Erasure.** Arguments whose type is a sort, a type former or a proposition
  are replaced by a word that declines when evaluated. Proofs never decide a
  result. Terms that differ only in erased types can share one object, so
  identity of objects says nothing about types.
- **Casts.** A recursor with rule K reduces only if the indices of its major
  premise are convertible to those of the constructor. The test during
  translation follows a subset of Lean's conversion rules and treats a forgotten
  type as different from everything, itself included. Indices that are proofs are
  not compared, only their types are. The comparison at run time
  requires equal numbers and constructors in all fields. A comparison that
  succeeded is reused only by code that runs after it with the same variables.
- **Types of proofs.** The machine takes the indices of a cast from the recursor,
  while Lean infers them from the type of the proof. It also skips proofs and
  type parameters inside of two constructors that it compares. All of these are
  convertible by typing, so the result is right in Lean's type theory. Lean's
  conversion test is not transitive, however. If a type mentions a function that
  computes with an opaque proof, such as `And.rec` on a constant, Lean can fail to
  see the conversion and reject a proof that the machine accepts. Shadow mode
  reports such cases. So far they come only from tests written for this purpose.
- **Let variables.** A free variable is replaced by its value only if the local
  context has one. The values are kept by name for as long as the type checker
  state lives, which never uses a name twice. Lean computes a primitive operation by
  its name only in terms without free variables and otherwise unfolds its definition,
  while the machine computes it in both cases. The results differ only in an
  environment without the standard library that defines, say, `Nat.mul` as something
  else. Lean accepts the machine's result there too once the variables are replaced.
- **Projected loops.** A loop computes a single component of a pair only if the
  motive is that pair type at every index.
- **Unequal results.** Two different literals or constructors are never
  convertible, so `is_def_eq` may answer no without further steps.
- **Limits.** Primitive operations keep Lean's bounds on exponents, shift
  counts and numeral size. Where Lean refuses to evaluate an operation, the
  machine declines, unless it does not need the value at all.
- **Reuse.** A recorded call is reused only for the same function and arguments,
  compared structurally after the hash. Its value does not depend on erased
  arguments, because a run that needs one declines. Values die with the type
  checker state that owns Lean's own caches.
- **Reuse of translations.** Code outlives the type checker. It depends on the
  environment only through constants that the translation looked up by name. All
  lookups go through one function that records them, and another checker uses the
  code only if each name still refers to the same object, or is still missing. The
  machine keeps these objects alive, so an address cannot refer to something new.
  Values do not outlive the checker, not even those of closed parts of the code. The
  one exception is the table of recent operations on long numbers. Its entries depend
  on nothing but the operation and its operands.
  A machine moves to another thread only after all Lean objects it holds were
  marked for atomic reference counts.
- **Unmapped files.** Objects of an imported file have no reference count, and
  Lean unmaps the file on request of the program that imported it. The patch gives
  Lean's function another name, and the bridge defines the one that programs and
  loaded libraries call. It destroys all idle machines, and the last thread that
  still destroys or uses a machine with code from earlier checkers unmaps the file.
  A constant in a result has its name from the environment of the caller.

The machine can succeed on a term where official Lean runs out of heartbeats,
memory or stack, and heartbeats are counted differently. Such a proof still
fails a final check with official Lean. `BLOODED_KERNEL=shadow` finds disagreements, not
differences in resource use.

## The language boundary

Blood receives slices of integers and bounds-checks every access. It sees no
Lean object. The bridge owns all buffers. A malformed program traps, and a trap,
a failed registration of the thread or an unexpected result declines. All values
are forgotten after a trap or an interruption, because the state may be
incomplete.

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
  [tests/fuzz_long.py](../tests/fuzz_long.py) does the same for arithmetic on
  numbers of up to 80,000 bits. [tests/fuzz_names.py](../tests/fuzz_names.py)
  walks through environments that define the same names in different ways.
- `tests/conformance/Substitution.lean` compares substitutions on random terms
  with definitions in Lean, and their heartbeats with official Lean.
- [scripts/fault-test.sh](../scripts/fault-test.sh) links a substitute that
  calls every proposition true. Shadow mode must report it and reject the proof.
  With an injected trap, blood mode must fall back and reject.
- [scripts/plugin-test.sh](../scripts/plugin-test.sh) loads compiled Lean code
  that unmaps files the machine has used.
- Several files in `tests/conformance` come from an adversarial review. They
  contain statements that earlier versions accepted by mistake, `False` among
  them, and programs that took exponential time.
- Unit tests in Blood cover arithmetic beyond one word, a hand-written program,
  comparisons, abandoned runs and the collector.

Tests are not a proof of soundness.
