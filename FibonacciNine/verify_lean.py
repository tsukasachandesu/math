"""Build the note from source in a clean directory under the matching Mathlib lake env."""

import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = [
    "LogDerivative", "Reciprocal", "QuadraticLattice", "Exclusion",
    "WeightedSeries", "EulerBounds", "OrbitValues", "Auxiliary",
    "IntegerBound", "ForcedZero", "GoodPrime", "ResidueGrid",
    "NumberModel", "Reduction", "Criterion", "LocalValues", "Differences",
    "RegularOrbit", "LocalFactorial", "DifferenceDegree", "DifferenceLine",
    "Progression", "GeneralCriterion", "PoleCount", "NearConstants", "ObstructionConstants",
    "FullLatticeConstants",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    flags=re.MULTILINE,
)


def verify(build):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build), env.get("LEAN_PATH", "")])
    total = 0
    for module in MODULES:
        source = HERE / (module + ".lean")
        expected = re.findall(r"^#print axioms (\S+)$", source.read_text(), re.MULTILINE)
        print(f"\n-- {source.name}", flush=True)
        result = subprocess.run(
            ["lean", "-R", str(HERE), "-DwarningAsError=true",
             "-o", str(build / (module + ".olean")), str(source)],
            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        reports = REPORT.findall(result.stdout)
        names = [name for name, _ in reports]
        if not expected or names != ["FibonacciNine." + name for name in expected]:
            raise RuntimeError(f"Missing or unexpected axiom reports for {module}")
        for name, axioms in reports:
            extra = set(axioms.split(", ")) - ALLOWED - {""}
            if extra:
                raise RuntimeError(f"Unexpected axioms for {name} {extra}")
        total += len(reports)
    return total


if __name__ == "__main__":
    subprocess.run(["lean", "--version"], check=True)
    with TemporaryDirectory(prefix="fib-nine-") as folder:
        count = verify(Path(folder))
    print(f"\nChecked {len(MODULES)} modules and {count} axiom reports.")
