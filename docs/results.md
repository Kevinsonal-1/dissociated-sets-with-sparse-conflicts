# Theorem guide

[Index](../README.md) · [JSON](../data/results.json) · [Reproduce](../verification/README.md)

In the selection problem $b\ge2$ is the alphabet size, $B=b-1$ the coefficient bound, $d$ the dimension, and $\Delta$ an upper bound on the maximum graph degree. Some Lean declarations use the letter `B` for the exponential base instead. Check their types when importing.

## Common-residue baseline

Let $k\ge1$, $X\ge2k$. Let $Q$ consist of $m$ natural numbers in $[X,2X]$ in a common residue class modulo $k$. Symmetrize the forbidden relation on distinct points. Suppose

$$
m>26624 B^2 (B+1)^d,\qquad m\ge32B\Delta d^3.
$$

[GN53.General.Sparse.Avg.average_degree](../lean/baseline/AverageDegree.lean) yields a single choice of $d$ distinct independent points satisfying [Wide](../lean/baseline/Universal.lean). For every integer $r\ge2BdX+k$, different words with digits $0,\ldots,B$ have weighted sums at circular distance at least $k$ modulo $r$. See [full_circle](../lean/baseline/BridgeWords.lean).

## GCD sums

For any set $S$ of at most $M$ distinct positive integers, [bound_D](../lean/core/PeelD.lean) gives

$$
\sum_{u,v\in S}\frac{\gcd(u,v)}{\max(u,v)}\le |S|D(M).
$$

The same file proves $D(M)\ge1$ and $\log D(b^t)=o(\sqrt t)$ as $t\to\infty$ for fixed integer $b>1$. The proof uses [prime layers](../lean/core/FreqIter.lean) and [an eventual estimate](../lean/core/PeelFinal.lean). The [square-root kernel estimate](../lean/core/FreqSharp.lean) is proved separately. For every $\eta>0$, all sufficiently large $M$ and all such $S$, `GN53.Full.Freq.gcd_sum_subexp` gives

$$
\sum_{u,v\in S}\frac{\gcd(u,v)}{\sqrt{uv}}\le |S|\exp(\eta\sqrt{\log M}).
$$

[Sharp.bound](../lean/core/Freq.lean) compares the two kernels.

## Short arcs

[GN53.Full.Torus.arcs](../lean/core/Arc.lean) proves [ArcEstimate](../lean/core/Criterion.lean) for $B\ge1$. The [Pair](../lean/core/FreqMoment.lean) condition bounds the integral of two centered shifted indicators of an arc of length $\delta$ by $\delta\gcd(|n|,|m|)/\max(|n|,|m|)$ for nonzero signed frequencies $n,m$.

## From the scalar sieve to extension

1. [SieveFinal](../lean/core/SieveFinal.lean) proves concentration for each fixed subset and uses [the numerical sieve](../lean/core/SieveScalar.lean) to prove `scalar_closed`. This discharges the hypothesis of [Ledger.main](../lean/core/Combine.lean).
2. For every integer $B\ge1$, [fullSupply](../lean/core/FullChain.lean) gives [Supply](../lean/core/Finish.lean). For each fixed $F$ it provides uniform constants for all eligible subpools $R$ and offset sets $P$ of size at most $(2B+1)^F$. The size and room conditions on $R$ remain part of the statement.
3. [fullExpansion](../lean/core/FullChain.lean) extends a separated independent set of bounded size by $t$ points, subject to size and room conditions after removing the closed neighborhoods of the prescribed points.

## Reduction

For fixed integer $B\ge1$ and real $C$, [GN53.Full.realWindow](../lean/core/FullChain.lean) supplies constants $K\ge1,d_0$. The natural-parameter version is [fullReduction](../lean/core/FullChain.lean). For $d\ge d_0$, take an instance of $m$ real points in $[X,2X]$ with $X\ge2$ and spacing at least one. Assume

$$
m\ge K(B+1)^d, \qquad d^2(d-1)\Delta\le d^2m+C\Delta.
$$

Then a graph-independent set of $d$ points satisfying separation for **all** allowed nonzero coefficient vectors exists if and only if a graph-independent set of size $d$ passing **all pair tests** exists. The two sets can differ.

Follow the [supply proof](../lean/core/Combine.lean), [prescribed-set extension](../lean/core/Finish.lean) and [combinatorial reduction](../lean/core/Reduction.lean) in that order. The [six-point witness](six-points.md) shows why unrestricted pair tests are insufficient.

## Linear threshold

[GN53.Full.linear](../lean/core/Linear.lean) gives existence directly. Fix $B\ge1$. For sufficiently large $d$ take a normalized instance as above, with $m\ge K(B+1)^d$ and the [Room](../lean/core/Margin.lean) condition

$$
d^2(d-1)\Delta+\Delta\le d^2m.
$$

Equivalently, for $d>0$ the degree condition reads $m\ge(d-1+1/d^2)\Delta$. It needs no input witness for the pair tests. The constants can depend on $B$.

[GN53.Full.linear_ring](../lean/core/Linear.lean) gives a single independent selection $S$ of size $d$. For every band $Q\subseteq [X,2X]$ with $X\ge0$, all real $r\ge2BdX+1$, all integers $z$, and every allowed coefficient vector nonzero on $S$,

$$
\left|\sum_{x\in S}c_x x+zr\right|\ge1.
$$
