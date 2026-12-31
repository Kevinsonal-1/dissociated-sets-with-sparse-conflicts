# Verification guide

[Back to the index](../README.md) · [Machine-readable audit](modules.json)

## Evidence in this snapshot

| Family | Files | Recorded axiom queries | Origin |
| --- | ---: | ---: | --- |
| baseline | 17 | 26 | Pinned public archive, dependency closure of `BridgeWords` |
| core | 69 | 113 | Project builds, dependency closures of `Arc`, `FreqCost`, `PeelD` and `Combine` |

The manifest records the LF-normalized source SHA-256, ordered imports and axiom lists from prior successful checks. Files are listed in build order. Query counts count inspections and may include helpers. The reports allow only `propext`, `Classical.choice` and `Quot.sound`. An explicit hypothesis such as `ScalarSieve B` is part of a theorem’s type. It will **not** appear in its axiom list.

The snapshot checks were performed against existing project records. A fresh full rebuild of this export is a separate test. No compiled objects are distributed.

## Fast checks

Run from the repository root with Python 3.10 or newer. No network access or external Python packages are required.

```sh
python tools/check.py
python tools/replay.py core --target PeelD --plan
```

The first command checks the manifest and claim links, then tests every independent triple in the six-point example. The second prints a topological dependency plan.

## Replay in Lean

Use [elan](https://github.com/leanprover/elan) and Git. The toolchain is Lean 4.36.0. [lakefile.toml](../lakefile.toml) pins Mathlib to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
lake update
lake exe cache get
lake env python tools/replay.py baseline
lake env python tools/replay.py core --target PeelD
lake env python tools/replay.py core --target Combine
```

Use `lake env python tools/replay.py all` for all 86 files. Each family has its own temporary build directory. The two libraries both contain a module called `Targets`. Avoid mixing their search paths. The replay driver runs one Lean process at a time and compares axiom names with the recorded lists. `lake build` alone does not replay this collection.

To report a discrepancy, include the commit, module, output of `lean --version`, and first failing line. Remove machine-specific paths and credentials.
