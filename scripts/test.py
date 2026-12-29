#!/usr/bin/env python3
"""Compare stock Lean and each runtime mode on the same source inputs."""
import operator
import os
from pathlib import Path
import random
import re
import subprocess

root = Path(__file__).resolve().parents[1]
home = Path(os.getenv("LEAN_HOME", Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1"))
stock = home / "bin/lean"
experimental = root / "blooded-lean"
modes = ("stock", "original", "shadow", "blood")
rng = random.Random(412)
ops = {
    "add": operator.add, "sub": lambda x, y: max(0, x-y), "mul": operator.mul,
    "div": lambda x, y: x // y if y else 0, "mod": lambda x, y: x % y if y else x,
    "land": operator.and_, "lor": operator.or_, "xor": operator.xor,
    "shiftRight": operator.rshift,
}


def run(mode, source, valid, cache=None):
    env = dict(os.environ, BLOODED_KERNEL=mode, BLOODED_PROFILE="1")
    env.pop("BLOODED_CACHE", None)
    if cache:
        env["BLOODED_CACHE"] = cache
    exe = stock if mode == "stock" else experimental
    result = subprocess.run([exe, "-j4", source], env=env, cwd=root, text=True,
                            capture_output=True, timeout=90)
    log = result.stdout + result.stderr
    if result.returncode != (0 if valid else 1) or (not valid and "is false" not in log):
        raise RuntimeError(f"{source} {mode}: unexpected verdict\n{log}")
    if mode == "stock":
        return
    stats = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", result.stderr)}
    activity = [stats[key] for key in ("tables", "recent_hits", "replacements")]
    if cache == "compact":
        if not all(activity):
            raise RuntimeError(f"{source} {mode}: compact cache was not exercised\n{log}")
    elif any(activity):
        raise RuntimeError(f"{source} {mode}: compact cache unexpectedly active\n{log}")
    expected = stats["eligible"]
    folds, evaluations = {
        "Recursion.lean": (12, 0), "Folds.lean": (2, 0), "Lists.lean": (0, 103),
        "GeneratedFolds.lean": (24, 0),
        "WeightedList.lean": (0, 512),
        "InvalidFold.lean": (1, 0), "InvalidList.lean": (0, 1),
    }.get(source.name, (0, 0))
    extracts = {"Packed.lean": 7001, "Extract.lean": 7, "InvalidPacked.lean": 1,
                "GeneratedExtract.lean": 60}.get(source.name, 0)
    for path, count in [("fold", folds), ("eval", evaluations), ("extract", extracts)]:
        if (stats[path + "_compared"] != (count if mode == "shadow" else 0)
                or stats[path + "_delegated"] != (count if mode == "blood" else 0)):
            raise RuntimeError(f"{source} {mode}: incorrect {path} routing\n{log}")
    if source.name == "WeightedList.lean" and mode != "original" and stats["plans"] != 1:
        raise RuntimeError(f"compiled table not reused\n{log}")
    if source.name == "Lists.lean" and mode != "original":
        if stats["eval_declined"] != 1 or not stats["plan_declined"]:
            raise RuntimeError(f"list fallback missing\n{log}")
    if source.name == "Folds.lean" and mode != "original" and stats["fold_fallback"] < 2:
        raise RuntimeError(f"fold fallback missing\n{log}")
    if (expected + stats["eval_delegated"] + stats["fold_delegated"] + stats["extract_delegated"] == 0
            or stats["traps"] or stats["mismatches"]
            or stats["delegated"] != (expected if mode == "blood" else 0)
            or stats["compared"] != (expected if mode == "shadow" else 0)):
        raise RuntimeError(f"{source} {mode}: incorrect routing\n{log}")
    if source.name == "Valid.lean" and stats["fallback"] < 2:
        raise RuntimeError(f"missing large-number fallback\n{log}")
    if source.name == "Generated.lean" and expected < 9 * 24:
        raise RuntimeError(f"missing arithmetic operations\n{log}")
    if mode == "shadow":
        print(f"{source.name}: {expected} scalar comparisons, {folds} folds, {evaluations} list evaluations, {extracts} masked shifts")


generated = root / ".build/Generated.lean"
with generated.open("w") as out:
    for op, evaluate in ops.items():
        for i in range(24):
            x = rng.randrange(1 << 31)
            y = rng.randrange(66 if op == "shiftRight" else 1 << 31)
            print(f"example : Nat.{op} {x} {y} = {evaluate(x, y)} := by decide +kernel", file=out)
folds_file = root / ".build/GeneratedFolds.lean"
with folds_file.open("w") as out:
    for k in range(24):
        # Both sides of a chunk boundary and noncommutative operations.
        n = rng.choice([19, 127, 256, 257, 258, 511, 512, 513])
        seed, factor = rng.randrange(1000), rng.randrange(2, 40)
        modulus = rng.randrange(17, 5000)
        value = seed
        for i in range(n):
            value = (max(0, value * factor - i) ^ i) % modulus
        print(f"def run{k} (n : Nat) := Nat.rec (motive := fun _ => Nat) {seed} "
              f"(fun i s => Nat.mod (Nat.xor (Nat.sub (Nat.mul s {factor}) i) i) {modulus}) n", file=out)
        print(f"example : run{k} {n} = {value} := by decide +kernel", file=out)
extract_file = root / ".build/GeneratedExtract.lean"
with extract_file.open("w") as out:
    for shift in [0, 1, 31, 63, 64, 65, 127, 128, 129, 1024, 1025, (1 << 32) - 1]:
        x = rng.getrandbits(1025) | (1 << 1024)
        for mask in [0, 1, (1 << 63) - 1, 0xAAAA0000FFFF, rng.getrandbits(63)]:
            print(f"example : Nat.land (Nat.shiftRight {x} {shift}) {mask} = "
                  f"{(x >> shift) & mask} := by decide +kernel", file=out)
for source in [*sorted((root / "tests").glob("*.lean")), generated, folds_file, extract_file,
               *sorted((root / "benchmarks").glob("*.lean"))]:
    for mode in modes:
        run(mode, source, not source.name.startswith("Invalid"))

arithmetic = root / "benchmarks/Arithmetic.lean"
invalid = root / ".build/InvalidCache.lean"
invalid.write_text(arithmetic.read_text().replace("= true := by", "= false := by"))
run("stock", invalid, False)
for mode in modes[1:]:
    run(mode, arithmetic, True, cache="compact")
    run(mode, invalid, False, cache="compact")
print("Stock and patched verdicts agree, including after compact cache eviction.")
