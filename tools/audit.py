"""Check all saved audits. With --lean, recompile the exact classification from Mathlib."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from check import ROOT, check_sources, require

AUDIT = ROOT / "verification" / "audits"
RUNS = {"FullChain": (81, 140), "Words": (87, 149),
        "Units": (89, 152), "Exact234": (97, 163)}
FLAGS = ["-j1", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DmaxHeartbeats=4000000"]


def verify(items, entry):
    hashes = json.loads((AUDIT / f"{entry}.hashes.json").read_text(encoding="utf8"))
    order, expected = {}, []

    def visit(name):
        if name == "Mathlib" or name in order:
            return
        path = f"lean/core/{name}.lean"
        record = items[path]
        for dep in record["imports"]:
            visit(dep)
        data = (ROOT / path).read_bytes()
        # The original writer appended CRLF to the final one to three lines.
        require(any(data.endswith(b"\n" * n) and
                    sha256(data[:-n] + b"\r\n" * n).hexdigest() == hashes[name]
                    for n in range(1, 4)), f"Original digest mismatch for {name}")
        text = data.decode("utf8")
        require(not re.search(r"\b(sorry|sorryAx|axiom|admit|unsafe|native_decide)\b", text), path)
        order[name] = re.sub(r"^import (\w+)$", "", text, flags=re.M)
        for decl, axioms in record["queries"].items():
            suffix = ("depends on axioms: [" + ", ".join(axioms) + "]"
                      if axioms else "does not depend on any axioms")
            expected.append(f"'{decl}' {suffix}")

    visit(entry)
    require(list(order) == list(hashes), f"Dependency order changed for {entry}")
    require((len(order), len(expected)) == RUNS[entry], f"Count mismatch for {entry}")
    log = (AUDIT / f"{entry}.txt").read_text(encoding="utf8").splitlines()
    require(log == expected, f"Saved report mismatch for {entry}")
    print(f"{entry}: {len(order)} modules, {len(log)} axiom queries matched")
    if entry == "Exact234":
        merged = "import Mathlib\n" + "".join(
            f"\nsection Audit{k}\n{v}\nend Audit{k}\n" for k, v in order.items())
        require(merged.encode() == (AUDIT / "All.lean").read_bytes(), "Combined source changed")
        return log


def run_lean(log):
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.36.0," in version, version)
    result = subprocess.run(["lean", *FLAGS, "verification/audits/All.lean"],
                            cwd=ROOT, capture_output=True, encoding="utf8")
    output = result.stdout + result.stderr
    require(result.returncode == 0, output)
    require(output.splitlines() == log, "Fresh axiom report differs from Exact234.txt")
    print("Fresh Exact234 combined rebuild matched all 163 queries.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="Recompile All.lean inside lake env")
    args = cli.parse_args()
    records = check_sources()
    reports = {entry: verify(records, entry) for entry in RUNS}
    if args.lean:
        run_lean(reports["Exact234"])
