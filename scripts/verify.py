#!/usr/bin/env python3
"""Final verdict on a proof from checkers that were proved sound.

    scripts/verify.py STATEMENT.lean PROOF.lean THEOREM

STATEMENT.lean declares THEOREM with `sorry` and is compiled by official Lean.
PROOF.lean is compiled by the fast build. Both are exported with all that THEOREM
needs, down to the axioms, and the checkers compare the two files from scratch:
the proof must hold, use no axioms but Lean's own, and prove that statement.
Every other word of the statement must keep its meaning: the proof may supply proofs
that are missing in STATEMENT.lean, but no definitions.

A Lean file can run any program while it is compiled. Both files are therefore compiled
and exported inside a sandbox made by bubblewrap (bwrap). It shows them the system in
/usr, the programs, the imports and a folder of their own, and no network.

Set LEAN_PATH for the imports of both files. They decide what the text of the statement
means, and nobody compares these .olean files with a source text. Build them with
official Lean from sources that you trust. Run scripts/checkers.sh once before.
"""
import argparse, json, os, pathlib, re, resource, shutil, signal, subprocess, sys, tempfile, textwrap, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / ".build"
CHECKERS = BUILD / "checkers"
LEAN_HOME = pathlib.Path(os.environ.get("LEAN_HOME") or
                         pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1").absolute()
# The checkers decline a file with some of these operations unless it has the others too.
OPERATIONS = ["Nat." + x for x in "add sub mul div mod gcd pow log2 beq ble land lor xor shiftLeft shiftRight".split()]

# Lean puts the name of the module into some names, so both files get the same. Lean would look
# for imports below this name in the folder of the file, so no project should use it.
MODULE = "BloodedVerdict"


def run(steps, memory=None):
    """Run programs at the same time and stop all when one fails or uses more than `memory` GiB.

    A step is (name, command, log, environment, file for the output or None).
    """
    start = time.monotonic()
    children = {}
    try:
        for name, command, log, env, out in steps:
            with open(log, "ab") as err, open(out or log, "ab") as sink:
                child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=sink, stderr=err, env=env)
            children[child.pid] = child, name, command, log
        while children:
            pid, status, usage = os.wait4(-1, os.WNOHANG if memory else 0)
            if not pid:
                for child, name, _, log in children.values():
                    pages = int(pathlib.Path(f"/proc/{child.pid}/statm").read_text().split()[1])
                    if pages * resource.getpagesize() > memory << 30:
                        fail(log, f"NOT VERIFIED: {name} needs more than {memory} GiB. "
                                  "Allow more with --memory or use fewer threads with --jobs.")
                time.sleep(0.05)
            if pid not in children:  # also a child that this process had before it became Python
                continue
            child, name, command, log = children.pop(pid)
            child.returncode = os.waitstatus_to_exitcode(status)
            # bwrap does not report what its child used.
            cost = "" if command[0] == "bwrap" else \
                f"{usage.ru_utime + usage.ru_stime:9.1f} s CPU {usage.ru_maxrss / 2**20:6.1f} GiB"
            print(f"{name:<34}{time.monotonic() - start:8.1f} s{cost:<28}"
                  f"{f'exit {child.returncode}' if status else 'ok'}", flush=True)
            if status:
                hint = "" if not re.search("has another type|does not declare alike", log.read_text(errors="replace")) else \
                    "\nThe same text can still differ in constants that Lean generates, see docs/trust.md."
                fail(log, f"NOT VERIFIED: {name} failed{hint}")
    finally:
        for child, *_ in children.values():
            child.kill()
            child.wait()


def fail(log, message):
    # Messages of the proof must not look like messages of this script.
    width = max(shutil.get_terminal_size().columns - 2, 20) if sys.stderr.isatty() else 4000
    lines = log.read_text(errors="replace").splitlines()
    error = next((i for i, line in enumerate(lines) if ": error" in line), None)
    for line in lines[-12:] if error is None else lines[error:error + 30]:
        line = "".join(c if c.isprintable() else "?" for c in line)
        print("\n".join("| " + part for part in textwrap.wrap(line[:4000], width) or [""]), file=sys.stderr)
    sys.exit(message)


def changed_opaque(statement, proof):
    """Name an opaque constant of the statement that the proof may have changed, if there is one.

    The checkers compare everything but the values of opaque constants. The exporter writes
    the operations and what the type of THEOREM needs first, so both files begin with the
    same bytes. What stands there is the same in both.
    """
    text = statement.read_bytes()
    same = 0
    with open(proof, "rb") as file:
        while block := file.read(1 << 20):
            other = text[same:same + len(block)]
            if block != other:
                same += next((i for i, (a, b) in enumerate(zip(block, other)) if a != b), len(other))
                break
            same += len(block)
    line = re.compile(rb'^\{"opaque":.*', re.M).search(text, text.rfind(b"\n", 0, same) + 1)
    if not line:
        return None
    parts, index = [], json.loads(line[0])["opaque"]["name"]
    while index:
        kind, value = next((k, v) for k, v in json.loads(
            re.search(rb'^\{"in":%d,.*' % index, text, re.M)[0]).items() if k != "in")
        parts.append(str(value["str" if kind == "str" else "i"]))
        index = value["pre"]
    return ".".join(reversed(parts))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("statement", type=pathlib.Path)
    parser.add_argument("proof", type=pathlib.Path)
    parser.add_argument("theorem")
    parser.add_argument("--checkers", default="con-leche,con-ron", help="default: %(default)s")
    parser.add_argument("--lean", type=pathlib.Path, default=BUILD / "blooded-lean", help="compiler for the proof")
    parser.add_argument("--jobs", type=int, default=8,
                        help="threads of a checker; 0 leaves out the option (default: %(default)s)")
    parser.add_argument("--memory", type=int, metavar="GIB",
                        default=max(os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") >> 31, 1),
                        help="limit for each checker, 0 for none, by default half of the memory (here %(default)s)")
    parser.add_argument("--together", action="store_true",
                        help="run the checkers at the same time, which needs the memory of both")
    parser.add_argument("--no-sandbox", action="store_true", help="compile both files with all rights of this process")
    parser.add_argument("--keep", action="store_true", help="keep the exports and logs")
    args = parser.parse_args()

    exporter = CHECKERS / "lean4export/.lake/build/bin/lean4export"
    checkers = [CHECKERS / "bin" / name for name in args.checkers.split(",")]
    for tool in [exporter, args.lean, *checkers]:
        if not tool.is_file():
            sys.exit(f"{tool} is missing. Run scripts/bootstrap.sh and scripts/checkers.sh.")
    for source in args.statement, args.proof:
        if not source.is_file():
            sys.exit(f"{source} is missing.")
    if not args.no_sandbox and not shutil.which("bwrap"):
        sys.exit("bwrap is missing. Install bubblewrap, or trust both files and use --no-sandbox.")
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # The system would keep a dump outside of the sandbox.
    for number in signal.SIGTERM, signal.SIGHUP:
        signal.signal(number, lambda n, _: sys.exit(128 + n))

    (BUILD / "verify").mkdir(parents=True, exist_ok=True)
    work = pathlib.Path(tempfile.mkdtemp(dir=BUILD / "verify"))
    imports = [LEAN_HOME / "lib/lean",
               *(pathlib.Path(p).absolute() for p in os.environ.get("LEAN_PATH", "").split(":") if p)]
    path = ":".join(dict.fromkeys(map(str, imports)))
    # The exporter calls `lean`.
    base = {"PATH": f"{LEAN_HOME / 'bin'}:/usr/bin:/bin", "LANG": "C.UTF-8", "BLOODED_KERNEL": "blood"}
    try:
        compilers, exporters = [], []
        for source, side, lean in [(args.statement, "statement", LEAN_HOME / "bin/lean"),
                                   (args.proof, "proof", args.lean.absolute())]:
            folder = work / side
            folder.mkdir()
            shutil.copyfile(source, folder / f"{MODULE}.lean")
            cage = []
            if not args.no_sandbox:
                cage = ["bwrap", "--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin",
                        "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
                        "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]
                for seen in [LEAN_HOME, lean, exporter, *filter(pathlib.Path.is_dir, imports)]:
                    cage += ["--ro-bind", seen.resolve(), seen]
                cage += ["--bind", folder, folder, "--chdir", folder,
                         "--unshare-all", "--die-with-parent", "--new-session", "--as-pid-1", "--"]
            log = work / f"{side}.log"
            compilers.append((f"compile the {side}",
                              [*cage, lean, "-R", folder, "-o", folder / f"{MODULE}.olean", folder / f"{MODULE}.lean"],
                              log, base | {"LEAN_PATH": path}, None))
            exporters.append((f"export the {side}",
                              [*cage, exporter, MODULE, "--", *OPERATIONS, args.theorem],
                              log, base | {"LEAN_PATH": f"{folder}:{path}"}, work / f"{side}.export"))
        run(compilers)
        run(exporters)
        # The proof had its file open and might still write to it. Everything below reads a copy.
        files = work / "statement.ndjson", work / "proof.ndjson"
        for file in files:
            shutil.copyfile(file.with_suffix(".export"), file)
            file.with_suffix(".export").unlink()
        # The main theorems of the checkers speak of the arguments `--compare -- STATEMENT PROOF`.
        # The number of threads is not among them. It has no influence on the verdict.
        jobs = [f"--jobs={args.jobs}"] if args.jobs else []
        steps = [(c.name, [c, "--compare", *jobs, "--", *files], work / f"{c.name}.log", base, None) for c in checkers]
        for group in [steps] if args.together else [[step] for step in steps]:
            run(group, args.memory)
        for checker in checkers:
            log = work / f"{checker.name}.log"
            # The checkers name every axiom and everything with `sorry` that the proof supplies.
            supplied = re.findall(rf"^{re.escape(checker.name)}: (\S+) (.*) justified by the solution$",
                                  log.read_text(errors="replace"), re.M)
            if ("theorem", args.theorem) not in supplied:
                fail(log, f"{args.statement} has no theorem {args.theorem} with `sorry`. Is the name spelled like that?")
            if terms := [f"{kind} {name}" for kind, name in supplied if kind != "theorem"]:
                fail(log, f"{args.statement} leaves open what this means: {', '.join(terms)}")
        if (name := changed_opaque(*files)) is not None:
            sys.exit(f"The proof may give the opaque constant `{name}` another value than {args.statement}.\n"
                     "A lemma with `sorry` before it also prevents the comparison, see docs/trust.md.")
    finally:
        if args.keep:
            print(f"Files in {work}")
        else:
            # The proof may have taken away the right to delete its files.
            subprocess.run(["chmod", "-R", "u+rwX", work])
            shutil.rmtree(work)
    print(f"VERIFIED {args.theorem} by {' and '.join(c.name for c in checkers)}")


if __name__ == "__main__":
    main()
