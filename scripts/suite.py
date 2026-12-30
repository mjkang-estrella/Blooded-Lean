#!/usr/bin/env python3
"""Check many proofs with several builds or modes, next to each other.

A variant is [NAME=]PATH:MODE, for example new=.build/blooded-lean:blood. Every proof runs
once per variant and repetition, and the order reverses each time. Exit codes and
messages must agree. The kernel time is the profile counter check_ns, which adds
the time of all threads. Proofs that need other imports are skipped."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time


def run(program, source, args):
    exe, mode = program.rsplit(":", 1)
    env = {k: v for k, v in os.environ.items() if not k.startswith("BLOODED_")}
    env.update(BLOODED_KERNEL=mode, BLOODED_PROFILE="1")
    with tempfile.TemporaryFile("w+") as out, tempfile.TemporaryFile("w+", errors="replace") as err:
        start = time.monotonic()
        command = ["timeout", str(args.timeout), str(Path(exe).resolve()), f"-j{args.threads}",
                   *(f"-D{o}" for o in args.option), str(source)]
        with subprocess.Popen(command, env=env, stdout=out, stderr=err) as child:
            _, status, usage = os.wait4(child.pid, 0)
            wall = time.monotonic() - start
            child.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0), err.seek(0)
        text, log = out.read(), err.read()
    if child.returncode == 124:
        return {"exit": 124}
    stats = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", log)}
    return {"exit": child.returncode, "wall_s": round(wall, 3), "cpu_s": round(usage.ru_utime + usage.ru_stime, 3),
            "check_s": round(stats.get("check_ns", 0) / 1e9, 3), "max_rss_kib": usage.ru_maxrss,
            "messages": hashlib.sha256(text.encode()).hexdigest()[:16],
            **{k: stats.get(k, 0) for k in ("delegated", "declined", "traps", "mismatches", "steps")}}


def compare(source, args):
    runs = {v: [] for v in args.variant}
    for i in range(args.repeat):
        for v in list(args.variant)[::1 if i % 2 == 0 else -1]:
            runs[v].append(run(args.variant[v], source, args))
        if all(r["exit"] == 1 and not r["check_s"] for rs in runs.values() for r in rs):
            return None  # imports are missing
    row = {"proof": source.stem}
    for v, rs in runs.items():
        done = [r for r in rs if r["exit"] != 124]
        row[v] = rs[0] if not done else {k: statistics.median(r[k] for r in done) if k.endswith(("_s", "_kib")) else done[0][k]
                                       for k in done[0]}
    done = [r for rs in runs.values() for r in rs if r["exit"] != 124]
    row["agree"] = len({(r["exit"], r["messages"]) for r in done}) <= 1 and not any(r["traps"] or r["mismatches"] for r in done)
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sources", nargs="+", type=Path, help="proofs, or text files (.txt) that list them")
    p.add_argument("--variant", action="append", required=True)
    p.add_argument("--timeout", type=int, default=300)
    p.add_argument("--threads", type=int, default=2)
    p.add_argument("--jobs", type=int, default=1, help="proofs at the same time")
    p.add_argument("--repeat", type=int, default=1)
    p.add_argument("--option", action="append", default=[], help="Lean option as NAME=VALUE")
    args = p.parse_args()
    args.variant = {name or program: program for name, _, program in (v.rpartition("=") for v in args.variant)}
    sources = []
    for s in args.sources:
        sources += [Path(l) for l in s.read_text().split("\n") if l] if s.suffix == ".txt" else [s]
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = []
        for row in pool.map(lambda s: compare(s, args), sources):
            if row:
                rows.append(row)
                print(json.dumps(row), flush=True)
    everywhere = [r for r in rows if all(r[v]["exit"] != 124 for v in args.variant)]
    summary = {"proofs": len(rows), "skipped": len(sources) - len(rows), "finished_by_all": len(everywhere),
               "disagreements": [r["proof"] for r in rows if not r["agree"]]}
    for v in args.variant:
        summary[v] = {"timeouts": sum(r[v]["exit"] == 124 for r in rows),
                      **{k: round(sum(r[v][k] for r in everywhere), 1) for k in ("wall_s", "cpu_s", "check_s")},
                      "peak_rss_mib": round(max((r[v]["max_rss_kib"] for r in everywhere), default=0) / 1024)}
    print(json.dumps({"summary": summary}))
    if summary["disagreements"]:
        sys.exit("the variants disagree")


if __name__ == "__main__":
    main()
