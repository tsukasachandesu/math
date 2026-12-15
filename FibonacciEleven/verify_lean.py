"""Check the standalone comparisons and all printed axiom reports."""

import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$",
    re.M,
)


def build(root, path, out, env, expected=None):
    target = out / path.with_suffix(".olean")
    target.parent.mkdir(exist_ok=True, parents=True)
    print(f"-- {path}", flush=True)
    cmd = [
        "lean",
        "-R",
        str(root),
        "-DwarningAsError=true",
        "-o",
        str(target),
        str(root / path),
    ]
    result = subprocess.run(
        cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if expected is None:
        return 0
    names = re.findall(r"^#print axioms (\S+)$", (root / path).read_text(), re.M)
    reports = REPORT.findall(result.stdout)
    if not names or [expected + n for n in names] != [n for n, _ in reports]:
        raise RuntimeError(f"Unexpected axiom reports for {path}")
    for n, axioms in reports:
        unexpected = set(axioms.split(", ")) - ALLOWED - {""}
        if unexpected:
            raise RuntimeError(f"Unexpected axioms for {n} {unexpected}")
    return len(reports)


def main():
    subprocess.run(["lean", "--version"], check=True)
    with TemporaryDirectory(prefix="fib-eleven-") as d:
        out = Path(d)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([d, env.get("LEAN_PATH", "")])
        reports = sum(
            build(HERE, p.relative_to(HERE), out, env, "FibonacciEleven.")
            for p in sorted(HERE.glob("*.lean"))
        )
        if not reports:
            raise RuntimeError("No axiom reports")
        print(f"Checked {reports} axiom reports for FibonacciEleven.")


if __name__ == "__main__":
    main()
