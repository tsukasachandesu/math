"""Check the local Lean lemmas inside a matching mathlib 'lake env'."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "lean"
GEOMETRY = Path("OAI/NumberTheory/Transcendence/Arith/Geometry")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(root, path, build, env):
    output = (build / path).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    print(f"\n-- {path}", flush=True)
    command = ["lean", "-R", str(root), "-DwarningAsError=true",
               "-o", str(output), str(root / path)]
    result = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if root != HERE:
        return 0
    count = 0
    for line in result.stdout.splitlines():
        if "depends on axioms:" in line:
            axioms = line.split("depends on axioms:")[1].strip().strip("[]").split(", ")
            if not set(axioms) <= ALLOWED:
                raise RuntimeError(f"unexpected axioms: {line}")
            count += 1
        elif "does not depend on any axioms" in line:
            count += 1
    if not count or count != (root / path).read_text(encoding="utf-8").count("#print axioms "):
        raise RuntimeError(f"unexpected #print axioms output for {path}")
    return count


def main():
    subprocess.run(["lean", "--version"], check=True)
    with TemporaryDirectory(prefix="fibonacci-lean-") as folder:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([folder, env.get("LEAN_PATH", "")])
        build = Path(folder)
        for name in ("Transfer.lean", "Transference.lean"):
            check(SOURCE, GEOMETRY / name, build, env)
        total = sum(check(HERE, path.relative_to(HERE), build, env)
                    for path in sorted(HERE.glob("*.lean")))
        print(f"\nChecked {total} axiom reports.")


if __name__ == "__main__":
    main()
