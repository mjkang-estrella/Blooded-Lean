#!/usr/bin/env python3
"""Final verdict on a proof from checkers that were proved sound.

    scripts/verify.py STATEMENT.lean PROOF.lean THEOREM

STATEMENT.lean declares THEOREM with `sorry` and is compiled by official Lean.
PROOF.lean is compiled by the fast build. Both are exported with all that THEOREM
needs, down to the axioms, and the checkers compare the two files from scratch:
the proof must hold, use no axioms but Lean's three, and prove that statement.
Nothing that the fast build decided is taken for granted.

A Lean file can run any program while it is compiled. PROOF.lean is therefore compiled
and exported by bubblewrap (bwrap) without network and with write access to nothing
but a folder of its own.

Set LEAN_PATH for the imports of both files. Run scripts/checkers.sh once before.
"""
import argparse, os, pathlib, re, resource, shutil, subprocess, sys, tempfile, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / ".build"
CHECKERS = BUILD / "checkers"
LEAN_HOME = pathlib.Path(os.environ.get("LEAN_HOME") or
                         pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1")
# The checkers accept a fast operation on numbers only next to the others.
OPERATIONS = ["Nat." + x for x in "add sub mul div mod gcd pow log2 beq ble land lor xor shiftLeft shiftRight".split()]


def run(what, command, log, env, out=None):
    start = time.monotonic()
    with open(log, "wb") as err, open(out or os.devnull, "wb") as sink:
        child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=sink if out else err, stderr=err, env=env)
        _, status, usage = os.wait4(child.pid, 0)
    code = os.waitstatus_to_exitcode(status)
    child.returncode = code
    # bwrap does not report what its child used.
    cost = "" if command[0] == "bwrap" else \
        f"{usage.ru_utime + usage.ru_stime:9.1f} s CPU {usage.ru_maxrss / 2**20:6.1f} GiB"
    print(f"{what:<34}{time.monotonic() - start:8.1f} s{cost:<28}{'ok' if code == 0 else f'exit {code}'}", flush=True)
    return code


def fail(log, message):
    # Messages of the proof must not look like messages of this script.
    lines = pathlib.Path(log).read_text(errors="replace").splitlines()[-12:]
    sys.exit("".join("| " + "".join(c if c.isprintable() else "?" for c in x) + "\n" for x in lines) + message)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("statement", type=pathlib.Path)
    parser.add_argument("proof", type=pathlib.Path)
    parser.add_argument("theorem")
    parser.add_argument("--checkers", default="con-leche,con-ron", help="default: %(default)s")
    parser.add_argument("--lean", type=pathlib.Path, default=BUILD / "blooded-lean", help="compiler for the proof")
    parser.add_argument("--jobs", type=int, default=8,
                        help="threads of a checker; 0 leaves out the option and takes all (default: %(default)s)")
    parser.add_argument("--no-sandbox", action="store_true", help="compile the proof with all rights of this process")
    parser.add_argument("--keep", action="store_true", help="keep the exports and logs")
    args = parser.parse_args()

    exporter = CHECKERS / "lean4export/.lake/build/bin/lean4export"
    checkers = [CHECKERS / "bin" / name for name in args.checkers.split(",")]
    for tool in [exporter, args.lean, *checkers]:
        if not tool.is_file():
            sys.exit(f"{tool} is missing. Run scripts/bootstrap.sh and scripts/checkers.sh.")
    if not args.no_sandbox and not shutil.which("bwrap"):
        sys.exit("bwrap is missing. Install bubblewrap, or trust the proof file and use --no-sandbox.")
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))

    (BUILD / "verify").mkdir(parents=True, exist_ok=True)
    work = pathlib.Path(tempfile.mkdtemp(dir=BUILD / "verify"))
    base = {k: v for k, v in os.environ.items() if not k.startswith("BLOODED_")}
    base["PATH"] = f"{LEAN_HOME / 'bin'}:{base.get('PATH', os.defpath)}"  # the exporter calls `lean`
    imports = [str(LEAN_HOME / "lib/lean")] + [p for p in os.environ.get("LEAN_PATH", "").split(":") if p]
    try:
        for source, module, lean in [(args.statement, "BloodedStatement", LEAN_HOME / "bin/lean"),
                                     (args.proof, "BloodedProof", args.lean)]:
            # The two folders are never on one path, so neither file can refer to the other.
            folder = work / module
            folder.mkdir()
            shutil.copy(source, folder / f"{module}.lean")
            cage = []
            if source == args.proof and not args.no_sandbox:
                cage = ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--bind", folder, folder,
                        "--unshare-all", "--die-with-parent", "--new-session", "--"]
            env = base | {"LEAN_PATH": ":".join(dict.fromkeys(imports)), "BLOODED_KERNEL": "blood"}
            log = work / f"{module}.log"
            if run(f"compile {source.name[:24]}", [*cage, lean, "-R", folder, "-o", folder / f"{module}.olean",
                                                   folder / f"{module}.lean"], log, env):
                fail(log, f"{source} does not compile")
            env["LEAN_PATH"] += f":{folder}"
            if run("export", [*cage, exporter, module, "--", *OPERATIONS, args.theorem], log, env, work / f"{module}.ndjson"):
                fail(log, f"Cannot export {args.theorem} from {source}")
        for checker in checkers:
            log = work / f"{checker.name}.log"
            # The main theorems of the checkers speak of the arguments `--compare -- STATEMENT PROOF`.
            # The number of threads is not among them. It has no influence on the verdict.
            jobs = [f"--jobs={args.jobs}"] if args.jobs else []
            code = run(checker.name, [checker, "--compare", *jobs, "--", work / "BloodedStatement.ndjson",
                                      work / "BloodedProof.ndjson"], log, base)
            text = log.read_text(errors="replace")
            if code:
                fail(log, f"{checker.name}: NOT VERIFIED")
            if not re.search(rf"^{re.escape(checker.name)}: theorem {re.escape(args.theorem)} justified by the solution$", text, re.M):
                fail(log, f"{checker.name}: {args.theorem} is not a theorem with `sorry` in {args.statement}")
        print(f"VERIFIED {args.theorem} by {' and '.join(c.name for c in checkers)}")
    finally:
        if args.keep:
            print(f"Files in {work}")
        else:
            shutil.rmtree(work)


if __name__ == "__main__":
    main()
