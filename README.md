# Dissociated sets with sparse conflicts

[中文导读](README.zh-CN.md) · [Theorems and hypotheses](docs/results.md) · [Replay](verification/README.md) · [JSON index](data/results.json) · [Sources](SOURCES.md)

How many numbers can we select if some pairs are forbidden and **every** short-coefficient integer combination must stay away from zero? This repository collects Lean 4 proofs and a small, runnable obstruction from a project on additive combinatorics.

For a coefficient bound $B=b-1$, a selection $x_1,\ldots,x_d$ is separated at scale $k$ if

$$
\left|\sum_{i=1}^d c_i x_i\right|\ge k
\quad\text{for every nonzero }c\in\{-B,\ldots,B\}^d.
$$

A graph imposes an additional restriction. Its edges join pairs that cannot both be selected.

## Exact thresholds for bases 2, 3 and 4

**How many candidates force a solution in every instance?** Take a finite set of real points in $[X,2X]$, with $X\ge2$ and mutual distances at least one. Use scale $k=1$ and a conflict graph of maximum degree at most $\Delta$. The alphabet has size $b$, so $B=b-1$.

[`GN53.Full.exact234`](lean/core/Exact234.lean) gives common constants $K\ge1,d_0$. **Assume $d\ge d_0$ and $Kb^d\le T$** using the appropriate row below. Then every instance of size at least $m$ has a valid selection of $d$ points if and only if $m\ge T$.

| Base | Degree bound | Exact threshold $T$ | Lean proof |
| --- | --- | --- | --- |
| 2 | any | $(d-1)(\Delta+1)+1$ | [binary_exact](lean/core/BinarySharp.lean) |
| 3 | any | $(d-1)(\Delta+1)+1$ | [ternary_exact](lean/core/Sharp.lean) |
| 4 | even | $(d-1)(\Delta+2)+1$ | [four_even_exact](lean/core/Four.lean) |
| 4 | odd | $(d-1)(\Delta+1)+2$ | [four_odd_exact](lean/core/OddBound.lean) |

At $T-1$ at least one instance fails. Some smaller instances may still have solutions. The theorem leaves the case $T<Kb^d$ open. The constants are existential.

- **Read the proof** · [Why parity enters](docs/results.md#exact-thresholds) · [Definitions](lean/core/Reduction.lean) · [Threshold predicate](lean/core/Sharp.lean)
- **Check the proof** · [Merged Lean source](verification/audits/All.lean) · [163 axiom reports](verification/audits/Exact234.txt) · [Replay instructions](verification/README.md)
- **Find a declaration** · [Theorem index](data/results.json) · [Search guide for tools and AI](llms.txt) · [Open questions](docs/questions.md)

## A small example

With $B=2$, forbid $(5,8),(6,9),(7,10)$ on the six integers from 5 to 10. Six independent triples pass every two-point test. All six are arithmetic progressions, so none pass the three-point test. [See all eight independent triples](docs/six-points.md).

```sh
python tools/check.py
python tools/audit.py
```

These offline checks use the Python standard library. To recompile the exact theorem with Lean, follow the [verification guide](verification/README.md#replay-in-lean).

## Which results can I use?

| Question | Proof status in this snapshot | Source |
| --- | --- | --- |
| When is existence guaranteed directly? | For large $d$ under the exponential size condition and $m\ge(d-1+1/d^2)\Delta$, one selection works for every $r\ge2BdX+1$ | [Linear](lean/core/Linear.lean) · [Scope](docs/results.md#linear-threshold) |
| How large a common-residue pool suffices? | Lean proof with a cubic degree-cost term $32 B\Delta d^3$ and an exponential size condition | [AverageDegree](lean/baseline/AverageDegree.lean) · [BridgeWords](lean/baseline/BridgeWords.lean) |
| How large is the GCD kernel sum with denominator $\max(a,b)$? | Lean proof of $\log D(b^t)=o(\sqrt{t})$ for each fixed integer $b>1$ | [PeelD](lean/core/PeelD.lean) |
| Can short-arc covariances be controlled? | Lean proof for the target arcs and nonzero integer frequencies | [Arc](lean/core/Arc.lean) |
| Can we also handle the GCD kernel with denominator $\sqrt{ab}$? | Lean proof with factor $\exp(\eta\sqrt{\log M})$ for each $\eta>0$ and sufficiently large $M$ | [FreqSharp](lean/core/FreqSharp.lean) |
| Does the scalar sieve supply the pools for extension? | Lean proof for every integer $B\ge1$ | [SieveFinal](lean/core/SieveFinal.lean) |
| When do pairwise tests decide existence of a fully separated independent set? | Lean proof in the [large-pool window](docs/results.md#reduction) for any fixed real $C$ | [FullChain](lean/core/FullChain.lean) |

For fixed $B\ge1$ and real $C$, take sufficiently large $d$ and a normalized real instance with $m\ge K(B+1)^d$ and $d^2(d-1)\Delta\le d^2m+C\Delta$. A graph-independent $d$-set passing all pair tests exists exactly when a fully separated independent $d$-set exists. The witnesses may differ. See [the exact hypotheses](docs/results.md#reduction).

The proof supplies its own scalar sieve. Goldbach and the original GN53 problem remain outside this conclusion. No external peer review or priority certification is implied.

## Reuse and verification

- [Verification guide](verification/README.md) gives the pinned environment and replay commands for two separate module trees. Start with `python tools/replay.py core --target Exact234 --plan`.
- [Theorem records](data/results.json) pair a mathematical scope with a source path and declaration. [Module records](verification/modules.json) give SHA-256 digests, dependencies and recorded axiom queries.
- [Research questions](docs/questions.md) identify questions beyond this snapshot.
- [Source notes](SOURCES.md) document the parent archive, related work, AI assistance and rights. Cite a specific commit and declaration using [CITATION.cff](CITATION.cff).
