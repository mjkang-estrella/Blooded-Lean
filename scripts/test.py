#!/usr/bin/env python3
"""Compare stock Lean and each runtime mode on the same source inputs.

Exit code and messages must agree with stock Lean. The profile counters show
that the abstract machine really ran, and shadow mode compares every result
with the ordinary kernel."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
home = Path(os.getenv("LEAN_HOME", Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1"))
stock = home / "bin/lean"
experimental = root / "blooded-lean"
modes = ("original", "shadow", "blood")
# Programs that rely on opaque or stuck terms, which the machine leaves to the kernel.
stuck = {"OperandOrder", "InvalidCastBinders", "InvalidStuckCast", "InvalidStuckNatBool", "InvalidStuckOpaque", "InvalidStuckPropext"}
partial = stuck | {"Constants", "Data", "Inductives", "Matching", "PartialOpaque", "QuotCast", "RawRec",
                   "Structures", "Stuck", "WellFounded", "InvalidCasts", "InvalidErased", "InvalidLimits",
                   "Declines", "DeepComponents", "DeepTerms", "Abandoned", "InvalidCastTerms", "InvalidCastLevels",
                   "InvalidKnownShape", "CastCost", "InvalidCastScope",
                   "InvalidResidueLimits", "SharedAdd", "InvalidRefusedPower", "ForeignString",
                   "NativeNames"}
# Programs that the kernel's own reduction finishes sooner.
outrun = {"Trial"}
# Programs with different constants of the same name, see Machine::retire.
same_names = {"SameNames", "InvalidSameNames"}
# Programs where every part of a term meets the same limit. The machine must stop early.
refused = {"InvalidRefusedPower"}
# Programs that translate little, because their declarations share almost everything.
shared = {"Tables"}
# Counters with a limit, for programs where a poor translation repeats code or work.
limits = {"Chains": ("steps", 300_000_000), "CastChains": ("steps", 200_000_000), "LetChains": ("steps", 5_000_000),
          "LetMatch": ("steps", 200_000), "SharedOperands": ("host_ops", 500), "Unrolled": ("steps", 600_000_000),
          "GenericChains": ("steps", 3_000_000), "PairChains": ("steps", 300_000_000),
          "ManyTerms": ("steps", 200_000_000), "Records": ("steps", 30_000_000)}
# The size of thread stacks in KiB.
stacks = {"DeepComponents": 1024}


def lean(exe, source, mode="original", cache="standard", limit=170):
    env = {k: v for k, v in os.environ.items() if not k.startswith("BLOODED_")}
    env.update(BLOODED_KERNEL=mode, BLOODED_PROFILE="1", BLOODED_CACHE=cache)
    stack = [f"--tstack={stacks[source.stem]}"] if source.stem in stacks else []
    return subprocess.run([exe, "-j2", *stack, source], env=env, cwd=root, text=True, capture_output=True, timeout=limit)


class StockTimeout(RuntimeError):
    pass


def check(source, cache="standard", renamed=False):
    valid = not source.stem.startswith("Invalid")
    renamed |= source.stem in same_names
    reference = lean(stock, source)
    if reference.returncode != (0 if valid else 1):
        error = StockTimeout if "(deterministic) timeout" in reference.stdout else RuntimeError
        raise error(f"{source}: unexpected stock verdict\n{reference.stdout}{reference.stderr}")
    lines = []
    for mode in modes:
        run = lean(experimental, source, mode, cache)
        if (run.returncode, run.stdout) != (reference.returncode, reference.stdout):
            raise RuntimeError(f"{source} {mode}: differs from stock Lean\n{run.stdout}{run.stderr}\nexpected\n{reference.stdout}")
        stats = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", run.stderr)}
        used = stats["compared" if mode == "shadow" else "delegated"]
        idle = stats["delegated" if mode == "shadow" else "compared"]
        activity = [stats[key] for key in ("tables", "recent_hits", "replacements")]
        if (stats["traps"] or stats["mismatches"] or idle
                or bool(used) != (mode != "original" and source.stem not in stuck)
                or (stats["declined"] and source.stem not in partial)
                or (stats["declined"] > 8 and source.stem in refused)
                or (mode != "original" and source.stem in shared and stats["reused"] < 10 * stats["units"])
                or (mode == "blood" and source.stem in limits and stats[limits[source.stem][0]] > limits[source.stem][1])
                or (mode != "original" and source.stem in outrun and not stats["outrun"])
                or (mode != "original" and renamed and not (stats["stale"] and stats["reused"]))
                or any(activity) != (cache == "compact" and mode != "blood")):
            raise RuntimeError(f"{source} {mode}: unexpected counters\n{run.stderr}")
        lines.append(f"{mode} {used}+{stats['declined']}")
    return f"{source.stem}: " + ", ".join(lines[1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", type=int, default=6, help="files of random programs")
    parser.add_argument("--first-seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=max(1, min(8, (os.cpu_count() or 1) // 4)))
    args = parser.parse_args()
    generated = root / ".build/fuzz"
    generated.mkdir(parents=True, exist_ok=True)

    def fuzz(seed):
        path = generated / f"Fuzz{seed}.lean"
        subprocess.run([sys.executable, root / "tests/fuzz.py", "--seed", str(seed), "--count", "80",
                        "--out", path, "--lean", stock, "--prefix", ""], check=True, timeout=170, stdout=subprocess.DEVNULL)
        return check(path)

    def fuzz_long(seed):
        path = generated / f"Long{seed}.lean"
        subprocess.run([sys.executable, root / "tests/fuzz_long.py", "--seed", str(seed), "--out", path], check=True)
        try:
            return check(path)
        except StockTimeout:  # Lean's elaborator gives up on some chains of definitions
            if seed > 10**6: raise
            return fuzz_long(seed + 10**6)

    def fuzz_names(seed):
        path = generated / f"Names{seed}.lean"
        subprocess.run([sys.executable, root / "tests/fuzz_names.py", "--seed", str(seed), "--out", path], check=True)
        return check(path, renamed=True)

    arithmetic = root / "benchmarks/Arithmetic.lean"
    invalid = root / ".build/InvalidCache.lean"
    invalid.write_text(arithmetic.read_text().replace("= true := by", "= false := by"))
    sources = [p for d in ("tests", "tests/conformance", "benchmarks") for p in sorted((root / d).glob("*.lean"))]
    with ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(check, source) for source in sources]
        jobs += [pool.submit(fuzz, seed) for seed in range(args.first_seed, args.first_seed + args.seeds)]
        jobs += [pool.submit(fuzz_long, seed) for seed in range(args.first_seed, args.first_seed + args.seeds)]
        jobs += [pool.submit(fuzz_names, seed) for seed in range(args.first_seed, args.first_seed + args.seeds)]
        jobs += [pool.submit(check, source, "compact") for source in (arithmetic, invalid)]
        try:
            for job in jobs:
                print(job.result(), flush=True)
        except BaseException:
            pool.shutdown(cancel_futures=True)
            raise
    print("Stock and patched Lean agree. Counts are machine results + terms left to the kernel.")


if __name__ == "__main__":
    main()
