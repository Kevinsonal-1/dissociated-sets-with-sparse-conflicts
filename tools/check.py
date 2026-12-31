"""Check source fingerprints, dependency closure, claim index and the six-point witness."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf8"))


def check_sources():
    items = read("verification/modules.json")
    actual = {p.relative_to(ROOT).as_posix() for p in (ROOT / "lean").rglob("*.lean")}
    require(actual == set(items), "Module inventory changed")
    seen = set()
    for name, item in items.items():
        data = (ROOT / name).read_bytes()
        require(sha256(data).hexdigest() == item["sha256"], name + " digest mismatch")
        text = data.decode("utf8")
        imports = re.findall(r"^import (\w+)$", text, re.M)
        require(imports == item["imports"], name + " imports changed")
        for dep in imports:
            target = (Path(name).parent / (dep + ".lean")).as_posix()
            require(dep == "Mathlib" or target in seen, name + " dependency " + dep)
        require(text.count("#print axioms ") == len(item["queries"]), name + " query count")
        for axioms in item["queries"].values():
            require(set(axioms) <= ALLOWED, name + " unexpected recorded axiom")
        seen.add(name)
    for claim in read("data/results.json"):
        name = claim["entry"]
        require((ROOT / name).is_file(), name)
        if claim["status"] in {"lean", "conditional"}:
            require(claim["declaration"] in items[name]["queries"], claim["id"])
        if claim["status"] == "conditional":
            require(claim.get("requires"), "Missing extra hypothesis")
    print(f"{len(items)} matching Lean sources, {sum(len(i['queries']) for i in items.values())} recorded axiom queries (no compilation).")
    return items


def witness():
    case = read("data/six-points.json")
    d, b = case["dimension"], case["coefficient_bound"]
    edges = [set(e) for e in case["edges"]]
    coeff = sorted((c for c in product(range(-b, b + 1), repeat=d) if any(c)),
                   key=lambda c: sum(v != 0 for v in c))
    counts = Counter({key: 0 for key in case["expected"]})
    for xs in combinations(case["points"], d):
        if any(edge.issubset(xs) for edge in edges):
            continue
        counts["independent"] += 1
        bad = next((c for c in coeff if abs(sum(i*j for i, j in zip(xs, c))) < case["minimum_gap"]), None)
        if bad is None or sum(v != 0 for v in bad) > 2:
            counts["pairwise"] += 1
        if bad is None:
            counts["all_orders"] += 1
        print(xs, "obstruction", bad)
    require(dict(counts) == case["expected"], str(counts))
    print(dict(counts))


if __name__ == "__main__":
    check_sources()
    witness()
