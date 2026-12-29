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


def run(mode, source, valid):
    env = dict(os.environ, BLOODED_KERNEL=mode, BLOODED_PROFILE="1")
    exe = stock if mode == "stock" else experimental
    result = subprocess.run([exe, "-j4", source], env=env, cwd=root, text=True,
                            capture_output=True, timeout=90)
    log = result.stdout + result.stderr
    if result.returncode != (0 if valid else 1) or (not valid and "is false" not in log):
        raise RuntimeError(f"{source} {mode}: unexpected verdict\n{log}")
    if mode == "stock":
        return
    stats = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", result.stderr)}
    expected = stats["eligible"]
    if (expected == 0 or stats["traps"] or stats["mismatches"]
            or stats["delegated"] != (expected if mode == "blood" else 0)
            or stats["compared"] != (expected if mode == "shadow" else 0)):
        raise RuntimeError(f"{source} {mode}: incorrect routing\n{log}")
    if source.name == "Valid.lean" and stats["fallback"] < 2:
        raise RuntimeError(f"missing large-number fallback\n{log}")
    if source.name == "Generated.lean" and expected < 9 * 24:
        raise RuntimeError(f"missing arithmetic operations\n{log}")
    if mode == "shadow":
        print(f"{source.name}: {expected} comparisons, {stats['fallback']} fallbacks")


generated = root / ".build/Generated.lean"
with generated.open("w") as out:
    for op, evaluate in ops.items():
        for i in range(24):
            x = rng.randrange(1 << 31)
            y = rng.randrange(66 if op == "shiftRight" else 1 << 31)
            print(f"example : Nat.{op} {x} {y} = {evaluate(x, y)} := by decide +kernel", file=out)
for source in [root / "tests/Valid.lean", root / "tests/Invalid.lean", generated,
               root / "benchmarks/Arithmetic.lean"]:
    for mode in modes:
        run(mode, source, source.name != "Invalid.lean")
print("All stock, original, shadow and blood verdicts agree.")
