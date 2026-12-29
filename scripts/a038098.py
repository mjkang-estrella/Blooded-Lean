#!/usr/bin/env python3
"""Replay the complete A038098 H3 proof once per requested mode on Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build"
LEAN = Path(os.getenv("LEAN_HOME", Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1")) / "bin/lean"
PROOF_SHA = "9a012298cd4d18a6f5e08ae3123315077b140a1ffd448105b055dd7779ffcf03"
MODES = ("stock", "original", "blood", "compact", "audit")


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk)
    return digest.hexdigest()


def check_audit(log):
    line = re.search(r"^blooded checks=.*$", log, re.MULTILINE)
    if not line:
        raise RuntimeError("Missing shadow counters")
    stats = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", line[0])}
    if (stats["traps"] or stats["mismatches"] or not stats["compared"]
            or stats["compared"] != stats["eligible"] or not stats["eval_compared"]):
        raise RuntimeError(f"Shadow comparison failed or missing coverage: {line[0]}")
    axioms = re.search(r"'OMA.solution' depends on axioms: \[([^\]]*)\]", log)
    names = [name.strip() for name in axioms[1].split(",")] if axioms else []
    if set(names) != {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError("Unexpected or missing OMA.solution axiom report")
    return {"axioms": names, "profile": stats}


def run(mode, source, threads, lean_path, binary):
    env = {k: v for k, v in os.environ.items() if not k.startswith("BLOODED_")}
    env["LEAN_PATH"] = lean_path
    if mode == "stock":
        binary = LEAN
    elif mode == "audit":
        env.update(BLOODED_KERNEL="shadow", BLOODED_PROFILE="1")
        audit = source.with_name("Audit.lean")
        audit.write_bytes(source.read_bytes() + b"\n#print axioms OMA.solution\n")
        source = audit
    elif mode == "compact":
        env.update(BLOODED_KERNEL="blood", BLOODED_CACHE="compact")
    else:
        env["BLOODED_KERNEL"] = mode
    print(f"Running {mode} on {source.name} with -j{threads}", file=sys.stderr, flush=True)
    with tempfile.TemporaryFile(mode="w+") as output:
        start = time.monotonic()
        with subprocess.Popen([binary, f"-j{threads}", source], cwd=ROOT, env=env,
                              stdout=output, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.monotonic() - start
        output.seek(0)
        log = output.read()
    if log:
        print(log, file=sys.stderr, end="")
    result = {"mode": mode, "threads": threads, "exit": proc.returncode,
              "wall_s": round(elapsed, 3), "user_s": round(usage.ru_utime, 3),
              "system_s": round(usage.ru_stime, 3), "max_rss_kib": usage.ru_maxrss}
    if mode == "audit" and not proc.returncode:
        result.update(check_audit(log))
    print(json.dumps(result), flush=True)
    if proc.returncode:
        raise SystemExit(f"{mode} failed with exit code {proc.returncode}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path, help="verified OeisA38098.conjecture1.R1.H3.lean")
    parser.add_argument("fc", type=Path, help="prebuilt formal-conjectures checkout")
    parser.add_argument("--modes", choices=MODES, nargs="+", default=MODES,
                        help="default runs all five in order, audit enables shadow comparisons and #print axioms")
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--binary", type=Path, default=BUILD / "blooded-lean")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    lake = args.fc.resolve() / ".lake"
    imports = [lake / "build/lib/lean", *sorted(lake.glob("packages/*/.lake/build/lib/lean"))]
    reduction = imports[0] / "OMAReductions/R_OeisA38098_conjecture1_R1.olean"
    if not reduction.is_file():
        parser.error(f"Missing prebuilt dependency {reduction}")
    lean_path = os.pathsep.join(map(str, [*imports, LEAN.parent.parent / "lib/lean"]))
    BUILD.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=BUILD, prefix="replay_") as folder:
        source = Path(folder) / "A038098.lean"
        source.write_bytes(args.proof.read_bytes())
        if sha(source) != PROOF_SHA:
            parser.error("Full proof SHA-256 mismatch")
        revision = subprocess.check_output([LEAN, "--githash"], text=True).strip()
        inputs = {"proof": source, "reduction": reduction}
        binary = args.binary.resolve()
        if any(mode != "stock" for mode in args.modes):
            if subprocess.check_output([binary, "--githash"], text=True).strip() != revision:
                parser.error("Patched and official Lean revisions differ")
            inputs["binary"] = binary
        hashes = {key + "_sha256": sha(path) for key, path in inputs.items()}
        print(json.dumps({**hashes, "lean_revision": revision}), flush=True)
        for mode in args.modes:
            run(mode, source, args.threads, lean_path, binary)
            for key, path in inputs.items():
                if sha(path) != hashes[key + "_sha256"]:
                    raise SystemExit(f"{key} changed during replay, discard this run")


if __name__ == "__main__":
    main()
