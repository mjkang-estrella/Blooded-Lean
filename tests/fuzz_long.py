#!/usr/bin/env python3
"""Deterministic generator of arithmetic on long numbers for the Lean kernel.

  fuzz_long.py --seed N [--count K] --out FILE

Every program is a chain of `let` bindings with numbers of up to 80,000 bits,
followed by a digest of all of them. Python computes the expected values. The
operations favour shifts, powers of two and long runs of equal bits, because the
machine represents and combines these in special ways.
"""
import argparse, math, random

MAX_BITS, PRIME = 80000, 1000003


def distance(r):
    k = r.choice([0, 1, 7, 63, 64, 65, 128, 4096, 16383, 16384, 16448, 20000, 33000, r.randrange(40000)])
    return k + r.choice([0, 0, 0, 1])


def source(r):
    kind = r.randrange(5)
    if kind == 0:
        base, exp = r.choice([3, 5, 7, 10, 12]), r.choice([1, 30, 300, 6000, 9000, 15000])
        return f"{base} ^ {exp}", base ** exp
    k = distance(r)
    if kind == 1: return f"2 ^ {k}", 1 << k
    if kind == 2: return f"2 ^ {k} - 1", (1 << k) - 1
    if kind == 3: return f"2 ^ {k + 700} - 2 ^ {k}", (1 << k + 700) - (1 << k)
    v = r.choice([0, 1, 2, 5, 2 ** 63 - 1, 2 ** 63, 2 ** 64 - 1, 2 ** 64, r.getrandbits(200)])
    return str(v), v


def step(r, names, values):
    def pick():
        n = len(names)
        return r.choice([n - 1, n - 1, r.randrange(n)])
    i, j = pick(), pick()
    (a, x), (b, y) = (names[i], values[i]), (names[j], values[j])
    k = distance(r)
    e = 1 << k
    unary = [
        (f"{a} <<< {k}", lambda: x << k), (f"{a} >>> {k}", lambda: x >> k),
        (f"{a} <<< {k}", lambda: x << k), (f"{a} >>> {k}", lambda: x >> k),
        (f"{a} * 2 ^ {k}", lambda: x * e), (f"2 ^ {k} * {a}", lambda: x * e),
        (f"{a} / 2 ^ {k}", lambda: x // e), (f"{a} % 2 ^ {k}", lambda: x % e),
        (f"(1 <<< {k}) ||| {a}", lambda: e | x), (f"{a} ^^^ (1 <<< {k})", lambda: x ^ e),
        (f"{a} - 1", lambda: max(x - 1, 0)), (f"Nat.pred {a}", lambda: max(x - 1, 0)),
        (f"(match {a} with | 0 => 7 | n + 1 => n ||| 1)", lambda: 7 if x == 0 else (x - 1) | 1),
        (f"{a} / 1000003", lambda: x // PRIME), (f"{a} * 12345", lambda: x * 12345),
        (f"Nat.gcd {a} 720720", lambda: math.gcd(x, 720720)),
        (f"(if {a}.testBit {k} then {a} else {a} + 1)", lambda: x if x >> k & 1 else x + 1),
    ]
    binary = [
        (f"{a} ||| {b}", lambda: x | y), (f"{a} ^^^ {b}", lambda: x ^ y), (f"{a} &&& {b}", lambda: x & y),
        (f"{a} + {b}", lambda: x + y), (f"{a} - {b}", lambda: max(x - y, 0)),
        (f"({a} <<< {k}) + {b}", lambda: (x << k) + y), (f"({a} >>> {k}) - {b}", lambda: max((x >> k) - y, 0)),
        (f"{a} - ({b} >>> {k})", lambda: max(x - (y >> k), 0)), (f"({a} >>> {k}) ||| {b}", lambda: x >> k | y),
        (f"({a} <<< {k}) ^^^ ({b} >>> {k})", lambda: (x << k) ^ (y >> k)), (f"({a} <<< {k}) &&& {b}", lambda: (x << k) & y),
        (f"(if {a} ≤ {b} then {b} - {a} else {a} - {b})", lambda: abs(x - y)),
        (f"(if {a} >>> {k} = {b} >>> {k} then {a} else {b})", lambda: x if x >> k == y >> k else y),
        (f"(if ({a} <<< {k}) >>> {k} = {a} then {b} else 0)", lambda: y),
        (f"{a} * {b}", lambda: x * y), (f"{a} / {b}", lambda: x // y if y else 0), (f"{a} % {b}", lambda: x % y if y else x),
        (f"Nat.gcd {a} {b}", lambda: math.gcd(x, y)),
    ]
    text, value = r.choice(unary if r.random() < 0.5 else binary)
    return text, value()


def program(r):
    names, values, lines = [], [], []
    for n in range(r.randrange(8, 20)):
        while True:
            text, value = source(r) if n < 2 or r.random() < 0.1 else step(r, names, values)
            if value.bit_length() <= MAX_BITS: break
        names.append(f"v{n}")
        values.append(value)
        lines.append(f"  let v{n} := {text}")
    digest, total = "0", 0
    for name, value in zip(names, values):
        # The second term depends on the top of the number.
        top = max(value.bit_length() - 40, 0)
        digest = f"mix ({digest}) {name} {top}"
        total = (total * 31 + value % PRIME + (value >> top)) % PRIME
    return "example : (\n" + "\n".join(lines) + f"\n  {digest}) = {total} := by decide +kernel\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--count", type=int, default=60)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    r = random.Random(args.seed)
    with open(args.out, "w") as f:
        f.write("set_option maxRecDepth 100000\nset_option exponentiation.threshold 1000000\n")
        f.write(f"def mix (h x top : Nat) : Nat := (h * 31 + x % {PRIME} + (x >>> top)) % {PRIME}\n\n")
        f.write("\n".join(program(r) for _ in range(args.count)))


if __name__ == "__main__":
    main()
