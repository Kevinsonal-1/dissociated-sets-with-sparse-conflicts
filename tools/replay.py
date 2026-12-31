"""Run inside lake env. Replay modules in isolated, temporary build trees."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check import ROOT, check_sources, require


def parse_queries(log):
    actual = {}
    for name, names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        actual[name] = sorted(s.strip() for s in names.split(",") if s.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        actual[name] = []
    return actual


def replay(group, items, target, dry_run):
    src = ROOT / "lean" / group
    files = {Path(p).stem: v for p, v in items.items() if Path(p).parent == Path("lean") / group}
    closure = set()

    def collect(name):
        if name == "Mathlib" or name in closure:
            return
        require(name in files, f"No module {name} in {group}")
        closure.add(name)
        for dep in files[name]["imports"]:
            collect(dep)

    for name in [target] if target else files:
        collect(name)
    with TemporaryDirectory(dir=ROOT) as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (tmp, env.get("LEAN_PATH"))))
        for name, info in files.items():
            if name not in closure:
                continue
            print(f"{group}/{name}", flush=True)
            if dry_run:
                continue
            args = ["lean", "-j1", "-DwarningAsError=true", "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false", "-DmaxHeartbeats=4000000",
                    f"--root={src}", "-o", str(Path(tmp) / (name + ".olean")),
                    str(src / (name + ".lean"))]
            proc = subprocess.run(args, env=env, capture_output=True, encoding="utf8")
            output = proc.stdout + proc.stderr
            require(proc.returncode == 0, output)
            expected = {k: sorted(v) for k, v in info["queries"].items()}
            require(parse_queries(output) == expected, f"{name} axiom report changed\n{output}")
    print(("Planned" if dry_run else "Replayed"), len(closure), "modules in", group)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("group", choices=["baseline", "core", "all"])
    cli.add_argument("--target", help="Module stem, for example PeelD")
    cli.add_argument("--plan", action="store_true", help="List dependencies without invoking Lean")
    args = cli.parse_args()
    if args.target and args.group == "all":
        cli.error("Choose one group with --target")
    modules = check_sources()
    if not args.plan:
        version = subprocess.check_output(["lean", "--version"], text=True)
        require("version 4.36.0," in version, version)
    for family in ["baseline", "core"] if args.group == "all" else [args.group]:
        replay(family, modules, args.target, args.plan)
