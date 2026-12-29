#!/usr/bin/env python3
"""Linux process high-water RSS and sampled PSS for paired Lean runs."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
HOME = Path(os.getenv("LEAN_HOME", Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1"))
FIELDS = {"Pss", "Pss_Anon", "Pss_File", "Swap"}


def measure(source, mode, threads, interval):
    env = os.environ.copy()
    for name in ("BLOODED_PROFILE", "BLOODED_TRACE"):
        env.pop(name, None)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [env.get("LEAN_PATH"), str(HOME / "lib/lean")]))
    exe = HOME / "bin/lean" if mode == "stock" else ROOT / ".build/blooded-lean"
    env.pop("BLOODED_CACHE", None)
    if mode in ("standard", "compact"):
        env.update(BLOODED_KERNEL="blood", BLOODED_CACHE=mode)
    else:
        env["BLOODED_KERNEL"] = mode
    peaks = {}
    samples = 0
    start = time.monotonic()
    with subprocess.Popen([exe, f"-j{threads}", source], env=env, stdout=subprocess.DEVNULL) as child:
        rollup = Path(f"/proc/{child.pid}/smaps_rollup")
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG)
            if pid:
                child.returncode = os.waitstatus_to_exitcode(status)
                break
            try:
                lines = rollup.read_text().splitlines()
            except (ProcessLookupError, FileNotFoundError):
                continue
            if not lines:
                continue
            for line in lines:
                key, _, value = line.partition(":")
                if key in FIELDS:
                    peaks[key] = max(peaks.get(key, 0), int(value.split()[0]))
            samples += 1
            time.sleep(interval)
    if child.returncode:
        raise subprocess.CalledProcessError(child.returncode, child.args)
    if not FIELDS <= peaks.keys():
        raise RuntimeError("Missing Linux smaps_rollup fields. Try a shorter sampling interval.")
    return {"max_rss_kib": usage.ru_maxrss, "samples": samples,
            "elapsed_s": round(time.monotonic() - start, 4),
            **{f"sampled_{k.lower()}_kib": peaks[k] for k in sorted(peaks)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path, default=ROOT / "benchmarks/Arithmetic.lean")
    parser.add_argument("--pairs", type=int, default=2)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--interval-ms", type=int, default=50)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--compare-cache", action="store_true", help="compare standard and compact caches in blood mode")
    group.add_argument("--modes", nargs=2, default=["original", "blood"],
                        choices=["stock", "original", "shadow", "blood"])
    args = parser.parse_args()
    if args.compare_cache:
        args.modes = ["standard", "compact"]
    if min(args.pairs, args.threads, args.interval_ms) < 1 or len(set(args.modes)) != 2:
        parser.error("Use positive settings and two different modes")
    runs = []
    for i in range(args.pairs):
        modes = args.modes if i % 2 == 0 else reversed(args.modes)
        pair = {m: measure(args.source, m, args.threads, args.interval_ms / 1000) for m in modes}
        runs.append(pair)
        print(json.dumps(pair), flush=True)
    summary = {mode: {k: statistics.median(run[mode][k] for run in runs)
                      for k in runs[0][mode] if k.endswith("_kib")} for mode in args.modes}
    print(json.dumps({"median": summary, "threads": args.threads,
                      "interval_ms": args.interval_ms, "source": args.source.name}))


if __name__ == "__main__":
    main()
