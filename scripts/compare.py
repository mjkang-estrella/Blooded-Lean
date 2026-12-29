#!/usr/bin/env python3
"""Counterbalanced Linux benchmark of two builds on the same proof and imports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
HOME = Path(os.getenv("LEAN_HOME", Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1"))


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for buf in iter(lambda: f.read(1 << 20), b""):
            h.update(buf)
    return h.hexdigest()


def measure(exe, source, threads, env):
    # wait4 collects both wall-time endpoint and RSS without polling /proc.
    start = time.monotonic()
    with subprocess.Popen([exe, f"-j{threads}", source], env=env, stdout=subprocess.DEVNULL) as child:
        _, status, usage = os.wait4(child.pid, 0)
        elapsed = time.monotonic() - start
        child.returncode = os.waitstatus_to_exitcode(status)
    if child.returncode:
        raise subprocess.CalledProcessError(child.returncode, child.args)
    return {"wall_s": round(elapsed, 6), "max_rss_kib": usage.ru_maxrss,
            "cpu_s": round(usage.ru_utime + usage.ru_stime, 6)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("--candidate", type=Path, default=ROOT / ".build/blooded-lean")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--baseline", type=Path, default=ROOT / ".build/baseline-1459aa2")
    group.add_argument("--trace-overhead", action="store_true", help="compare candidate without and with tracing")
    p.add_argument("--cache", choices=("standard", "compact"), default="standard")
    p.add_argument("--threads", type=int, default=2)
    p.add_argument("--warmups", type=int, default=1, help="unmeasured pairs")
    p.add_argument("--pairs", type=int, default=6)
    p.add_argument("--candidate-first", action="store_true")
    args = p.parse_args()
    if min(args.threads, args.pairs) < 1 or args.warmups < 0:
        p.error("positive --pairs and --threads and nonnegative --warmups required")
    env = {k: v for k, v in os.environ.items() if not k.startswith("BLOODED_")}
    env.update(BLOODED_KERNEL="blood", BLOODED_CACHE=args.cache)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [env.get("LEAN_PATH"), str(HOME / "lib/lean")]))
    if args.trace_overhead:
        builds = {"plain": (args.candidate, env), "trace": (args.candidate, dict(env, BLOODED_TRACE="1"))}
    else:
        builds = {"baseline": (args.baseline, env), "candidate": (args.candidate, env)}
    ids = {name: digest(exe) for name, (exe, _) in builds.items()}
    proof_id = digest(args.source)
    print(json.dumps({"source": args.source.name, "sha256": proof_id, "builds": ids,
                      "threads": args.threads, "cache": args.cache, "warmups": args.warmups,
                      "pairs": args.pairs, "affinity": sorted(os.sched_getaffinity(0))}), flush=True)
    runs = []
    for i in range(-args.warmups, args.pairs):
        order = list(builds)
        if (i % 2 == 1) != args.candidate_first:
            order.reverse()
        pair = {}
        for name in order:
            exe, settings = builds[name]
            pair[name] = measure(exe.resolve(), args.source, args.threads, settings)
        if i < 0:
            continue
        runs.append(pair)
        print(json.dumps(pair), flush=True)
    if digest(args.source) != proof_id or any(digest(builds[k][0]) != v for k, v in ids.items()):
        raise RuntimeError("source or executable changed during measurement")
    a, b = builds
    medians = {name: {key: statistics.median(run[name][key] for run in runs)
                      for key in runs[0][name]} for name in builds}
    speedup = statistics.median(run[a]["wall_s"] / run[b]["wall_s"] for run in runs)
    print(json.dumps({"median": medians, "median_paired_speedup": round(speedup, 5)}))


if __name__ == "__main__":
    main()
