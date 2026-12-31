# Verification guide

[Back to the index](../README.md) · [Machine-readable audit](modules.json)

## Evidence in this snapshot

| Family | Files | Recorded axiom queries | Origin |
| --- | ---: | ---: | --- |
| baseline | 17 | 26 | Pinned public archive, dependency closure of `BridgeWords` |
| core | 98 | 179 | Project builds including the 81-module dependency closure of FullChain |

The manifest records the LF-normalized source SHA-256, ordered imports and axiom lists from prior successful checks. Files are listed in build order. Query counts count inspections and may include helpers. The reports allow only `propext`, `Classical.choice` and `Quot.sound`. An explicit hypothesis such as `ScalarSieve B` is part of a theorem’s type. It will **not** appear in its axiom list.

The project also checked the [FullChain](../lean/core/FullChain.lean) closure together. All 81 source hashes matched the project snapshot before line-ending normalization. All 140 recorded axiom queries for that closure matched the combined check. These are included in the counts above.

During export we rechecked SieveFinal, FullChain and Linear under Lean 4.36.0 with existing compiled imports. These examples illustrate the assumptions discharged by the new proofs. A clean rebuild of all files remains a separate test. No compiled objects are distributed.

```lean
import FullChain
open GN53.Full
example {B : ℕ} (hb : 1 ≤ B) : Ledger.ScalarSieve B := Sieve.scalar_closed hb
example {B : ℕ} (hb : 1 ≤ B) : Supply B := Sieve.supply_closed hb
example {B : ℕ} (hb : 1 ≤ B) : Expansion B := expand_of_supply hb (Sieve.supply_closed hb)
example {B : ℕ} (hb : 1 ≤ B) (C : ℕ) : Reduction B C := fullReduction hb C
#check GN53.Full.realWindow
```

## Fast checks

Run from the repository root with Python 3.10 or newer. No network access or external Python packages are required.

```sh
python tools/check.py
python tools/replay.py core --target FullChain --plan
```

The first command checks the manifest and claim links, then tests every independent triple in the six-point example. The second prints a topological dependency plan.

## Replay in Lean

Use [elan](https://github.com/leanprover/elan) and Git. The toolchain is Lean 4.36.0. [lakefile.toml](../lakefile.toml) pins Mathlib to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
lake update
lake exe cache get
lake env python tools/replay.py baseline
lake env python tools/replay.py core --target PeelD
lake env python tools/replay.py core --target FullChain
lake env python tools/replay.py core --target Linear
lake env python tools/replay.py core --target FreqSharp
```

Use `lake env python tools/replay.py all` for all 115 files. Each family has its own temporary build directory. The two libraries both contain a module called `Targets`. Avoid mixing their search paths. The replay driver runs one Lean process at a time and compares axiom names with the recorded lists. `lake build` alone does not replay this collection.

To report a discrepancy, include the commit, module, output of `lean --version`, and first failing line. Remove machine-specific paths and credentials.
