#!/usr/bin/env python3
"""Write a Lean file that evaluates terms in a tree of environments.

Environments in different branches define the same names in different ways,
those in one branch share constants. The file walks at random between them and
prints the values, first one by one and then on many threads. Translations from one
environment must not be used in another one where they are wrong."""
import argparse
from pathlib import Path
import random

HEADER = '''import Lean
open Lean Elab Command Meta
set_option Elab.async false

def definitions : Array (Nat × String) := #[
%s]
def terms : Array (Nat × String) := #[
%s]

def parse (category : Name) (s : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) category s with
  | .ok r => return r
  | .error e => throwError "{e}\\n{s}"

def value (env : Environment) (e : Expr) : String :=
  match Kernel.whnf env {} e with
  | .ok r => s!"{r}"
  | .error _ => "error"

run_cmd do
  let base ← getEnv
  let mut envs := #[base]
  for (parent, s) in definitions do
    setEnv (envs.getD parent base)
    elabCommand (← parse `command s)
    if (← get).messages.hasErrors then throwError "invalid {s}"
    envs := envs.push (← getEnv)
  let mut jobs := #[]
  for (node, s) in terms do
    setEnv (envs.getD node base)
    let stx ← parse `term s
    let e ← liftTermElabM do
      let e ← Term.elabTerm stx (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    jobs := jobs.push (← getEnv, e)
    IO.println s!"{node} {s} = {value (← getEnv) e}"
  setEnv base
  -- The same again on many threads at once.
  let tasks := jobs.map fun (env, e) => Task.spawn fun _ => value env e
  let again := tasks.map Task.get
  IO.println s!"{again}"
  unless again == jobs.map fun (env, e) => value env e do throwError "threads disagree"
'''


class Generator:
    def __init__(self, seed, branches):
        self.random = random.Random(seed)
        self.definitions = []  # parent node and command, node 0 has none of them
        for _ in range(branches):
            names = ["a", "b", "c"]
            self.random.shuffle(names)
            type = {name: self.random.randint(0, 2) for name in names}  # fields
            constructors = " ".join(f"| {name} {' '.join(f'(x{i} : Nat)' for i in range(n))}" for name, n in type.items())
            t = self.define(0, "inductive T where " + constructors)
            for _ in range(branches):
                h = self.define(t, "noncomputable def h (n : Nat) : T := " + self.make(type))
                for _ in range(branches):
                    g = self.define(h, "noncomputable def g (t : T) : Nat := " + self.consume(type))
                    for _ in range(branches):
                        self.define(g, "noncomputable def f " + self.loop())

    def define(self, parent, command):
        self.definitions.append((parent, command))
        return len(self.definitions)

    def shuffled(self, type):
        names = list(type)
        self.random.shuffle(names)
        return names

    def make(self, type):
        n = self.random.randint
        field = lambda: self.random.choice(["n", f"(n + {n(0, 5)})", f"(n % {n(1, 5)})", str(n(0, 9))])
        values = [f"T.{name} {' '.join(field() for _ in range(type[name]))}" for name in self.shuffled(type)]
        return "match n % 3 with | 0 => {} | 1 => {} | _ => {}".format(*values)

    def consume(self, type):
        n = self.random.randint
        fields = {name: [f"x{i}" for i in range(count)] for name, count in type.items()}
        if self.random.random() < 0.3:
            minors = [f"(fun {' '.join(xs)} => {' * '.join(xs)} * {n(1, 9)})" if xs else str(n(0, 9)) for xs in fields.values()]
            return f"T.rec (motive := fun _ => Nat) {' '.join(minors)} t"
        return "match t with " + " ".join(
            f"| .{name} {' '.join(fields[name])} => {' + '.join(fields[name] + [str(n(0, 20))])}" for name in self.shuffled(type))

    def loop(self):
        n = self.random.randint
        first, other, modulus = n(0, 9), n(0, 9), n(2, 99)
        return self.random.choice([
            f": Nat → Nat | 0 => {first} | n+1 => (f n + g (h n)) % {modulus}",
            f": Nat → Nat | 0 => g (h {first}) | 1 => {other} | n+2 => (f n + f (n+1) + g (h n)) % {modulus}",
            f"(n : Nat) : Nat := n.rec {first} fun k r => (r * {n(1, 5)} + g (h k)) % {modulus}",
            f"(n : Nat) : Nat := n.fold (fun i _ r => (r + g (h i) * {n(1, 5)}) % {modulus}) {first}"])

    def terms(self, count):
        parent = lambda node: self.definitions[node - 1][0]
        leaves = [i + 1 for i, (_, s) in enumerate(self.definitions) if " def f " in s]
        leaf = self.random.choice(leaves)
        for _ in range(count):
            r, n = self.random.random(), self.random.randint(0, 60)
            if r < 0.15:
                leaf = self.random.choice(leaves)
            elif r < 0.3:
                leaf = self.random.choice([i for i in leaves if parent(i) == parent(leaf)])
            if self.random.random() < 0.2:
                yield parent(leaf), f"0 + g (h {n})"
            else:
                yield leaf, self.random.choice([f"0 + f {n}", f"0 + f (f {n})", f"0 + g (h (f {n}))"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--count", type=int, default=300)
    parser.add_argument("--branches", type=int, default=2)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    generator = Generator(args.seed, args.branches)
    rows = lambda pairs: ",\n".join(f'({node}, "{s}")' for node, s in pairs)
    args.out.write_text(HEADER % (rows(generator.definitions), rows(generator.terms(args.count))))


if __name__ == "__main__":
    main()
