#!/usr/bin/env python3
"""Paired, counterbalanced wall-clock measurements. No profiling in timed runs."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import time

root = Path(__file__).resolve().parents[1]
home = Path(os.getenv("LEAN_HOME", Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1"))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, nargs="?", default=root / "benchmarks/Arithmetic.lean")
parser.add_argument("--pairs", type=int, default=6)
parser.add_argument("--threads", type=int, default=2)
group = parser.add_mutually_exclusive_group()
group.add_argument("--compare-cache", action="store_true", help="compare standard and compact caches in blood mode")
group.add_argument("--stock", action="store_true", help="include official dynamic Lean separately")
args = parser.parse_args()
if args.pairs < 1 or args.threads < 1:
    parser.error("positive --pairs and --threads required")
modes = ["standard", "compact"] if args.compare_cache else ["original", "blood"]
if args.stock:
    modes.append("stock")


def measure(mode):
    env = os.environ.copy()
    env.pop("BLOODED_PROFILE", None)
    env.pop("BLOODED_TRACE", None)
    env.pop("BLOODED_CACHE", None)
    if mode in ("standard", "compact"):
        env.update(BLOODED_KERNEL="blood", BLOODED_CACHE=mode)
    else:
        env["BLOODED_KERNEL"] = mode
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [env.get("LEAN_PATH"), str(home / "lib/lean")]))
    exe = home / "bin/lean" if mode == "stock" else root / ".build/blooded-lean"
    cmd = [exe, f"-j{args.threads}", args.source]
    start = time.perf_counter()
    subprocess.run(cmd, env=env, check=True, stdout=subprocess.DEVNULL)
    return round(time.perf_counter() - start, 6)


for m in modes:
    measure(m)
runs = []
for i in range(args.pairs):
    times = {m: measure(m) for m in (modes if i % 2 == 0 else reversed(modes))}
    print(json.dumps(times), flush=True)
    runs.append(times)
medians = {m: statistics.median(r[m] for r in runs) for m in modes}
print(json.dumps({"median_seconds": medians,
                  "median_paired_speedup": statistics.median(r[modes[0]] / r[modes[1]] for r in runs)}))
