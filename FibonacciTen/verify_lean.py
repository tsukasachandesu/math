"""Check the note and the upstream OAI transfer and FibonacciEight lemmas."""

import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
GEOMETRY = Path("OAI/NumberTheory/Transcendence/Arith/Geometry")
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
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--repo",
        type=Path,
        default=HERE.parent,
        help="root of tsukasachandesu/math at df3d7774",
    )
    args = parser.parse_args()
    repo = args.repo.resolve()
    subprocess.run(["lean", "--version"], check=True)
    with TemporaryDirectory(prefix="fib-ten-") as d:
        out = Path(d)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([d, env.get("LEAN_PATH", "")])
        for name in ["Transfer", "Transference"]:
            build(repo / "lean", GEOMETRY / (name + ".lean"), out, env)
        build(repo / "FibonacciEight", Path("DualChain.lean"), out, env, "")
        reports = sum(
            build(HERE, p.relative_to(HERE), out, env, "FibonacciTen.")
            for p in [
                HERE / (name + ".lean")
                for name in (
                    "CubicConstants",
                    "DualConsequence",
                    "OneAuxiliary",
                    "OrderTransfer",
                )
            ]
        )
        print(f"Checked {reports} axiom reports for FibonacciTen.")


if __name__ == "__main__":
    main()
