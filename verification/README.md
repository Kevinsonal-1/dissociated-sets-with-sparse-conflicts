# Verification guide

[Back to the index](../README.md) · [Machine-readable audit](modules.json)

## Evidence in this snapshot

| Family | Files | Recorded axiom queries | Origin |
| --- | ---: | ---: | --- |
| baseline | 17 | 26 | Pinned public archive, dependency closure of `BridgeWords` |
| core | 113 | 200 | Project builds including Exact234 |

The [manifest](modules.json) gives SHA-256 hashes of LF-normalized sources, import order and axiom reports for 130 modules. The generated `All.lean` duplicates 97 of them and is excluded from the module count. A recorded query can concern a helper. Explicit theorem hypotheses must be checked in the type.

## Four combined audits

| Endpoint | Modules | Queries | Original source SHA-256 | Complete axiom output |
| --- | ---: | ---: | --- | --- |
| [FullChain](../lean/core/FullChain.lean) | 81 | 140 | [hashes](audits/FullChain.hashes.json) | [log](audits/FullChain.txt) |
| [Words](../lean/core/Words.lean) | 87 | 149 | [hashes](audits/Words.hashes.json) | [log](audits/Words.txt) |
| [Units](../lean/core/Units.lean) | 89 | 152 | [hashes](audits/Units.hashes.json) | [log](audits/Units.txt) |
| [Exact234](../lean/core/Exact234.lean) | 97 | 163 | [hashes](audits/Exact234.hashes.json) | [log](audits/Exact234.txt) |

The runs overlap. The final [combined source](audits/All.lean) imports only Mathlib. It was recompiled at export under Lean 4.36.0 with the flags in [audit.py](../tools/audit.py). All 163 queries matched the saved output. The allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`.

The original project used LF with CRLF on the last one to three line breaks. The repository stores LF throughout. The offline audit reconstructs the original trailing bytes for each source hash, follows imports in order, compares every recorded declaration and axiom list and checks the merged file byte for byte. The merged file replaces local imports with named sections. Use the modular replay below to check module boundaries separately.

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
python tools/audit.py
python tools/replay.py core --target Exact234 --plan
```

The first command checks the manifest and claim links, then tests every independent triple in the six-point example. The second verifies all four audit records. The third prints a topological dependency plan.

## Replay in Lean

Use [elan](https://github.com/leanprover/elan) and Git. The toolchain is Lean 4.36.0. [lakefile.toml](../lakefile.toml) pins Mathlib to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
lake update
lake exe cache get
lake env python tools/audit.py --lean
```

The command above compiles the entire classification in one Lean invocation. For separate module checks choose a target below.

```sh
lake env python tools/replay.py core --target Exact234
lake env python tools/replay.py baseline
lake env python tools/replay.py core --target PeelD
lake env python tools/replay.py core --target FullChain
lake env python tools/replay.py core --target Linear
lake env python tools/replay.py core --target FreqSharp
```

Use `lake env python tools/replay.py all` for all 130 modules. Each family has its own temporary build directory. The two libraries both contain a module called `Targets`. Avoid mixing their search paths. The replay driver runs one Lean process at a time and compares axiom names with the recorded lists. `lake build` alone does not replay this collection.

To report a discrepancy, include the commit, module, output of `lean --version`, and first failing line. Remove machine-specific paths and credentials.
