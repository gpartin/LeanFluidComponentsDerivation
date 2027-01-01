"""Build the pinned fluid-components package and audit its named theorems."""

import argparse
import re
import subprocess
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--packages")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    command = [args.lake]
    if args.packages:
        command.append(f"--packages={args.packages}")
    subprocess.run([*command, "build"], cwd=root, check=True)
    report = subprocess.check_output(
        [*command, "env", "lean", "-DwarningAsError=true", "Audit.lean"],
        cwd=root,
        text=True,
        encoding="utf-8",
    )
    reports = re.findall(r"depends on axioms: \[([^\]]*)\]", report)
    no_axioms = report.count("does not depend on any axioms")
    expected = (root / "Audit.lean").read_text(encoding="utf-8").count("#print axioms ")
    if len(reports) + no_axioms != expected:
        raise SystemExit(f"Expected {expected} axiom reports, found {len(reports) + no_axioms}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for group in reports:
        unknown = {name.strip() for name in group.split(",")} - allowed
        if unknown:
            raise SystemExit(f"Unexpected axioms: {sorted(unknown)}")
    print(report, end="")


if __name__ == "__main__":
    main()
