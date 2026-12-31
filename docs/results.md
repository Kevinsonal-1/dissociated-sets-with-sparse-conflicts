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

The same file proves $D(M)\ge1$ and $\log D(b^t)=o(\sqrt t)$ as $t\to\infty$ for fixed integer $b>1$. The proof uses [prime layers](../lean/core/FreqIter.lean) and [an eventual estimate](../lean/core/PeelFinal.lean). The square-root denominator in [Freq.Sharp](../lean/core/Freq.lean) defines a stronger input. The implication in `Sharp.bound` goes from that input to the max-denominator estimate.

## Short arcs

[GN53.Full.Torus.arcs](../lean/core/Arc.lean) proves [ArcEstimate](../lean/core/Criterion.lean) for $B\ge1$. The [Pair](../lean/core/FreqMoment.lean) condition bounds the integral of two centered shifted indicators of an arc of length $\delta$ by $\delta\gcd(|n|,|m|)/\max(|n|,|m|)$ for nonzero signed frequencies $n,m$.

## Conditional reduction

[GN53.Full.Ledger.main](../lean/core/Combine.lean) assumes **ScalarSieve B**. This assumption requires compatible parameters for the initial rounding step, including concentration on each fixed subset, bounds on the sizes and a joint probability budget. It is explicit in the Lean statement.

For fixed $B\ge1$ and natural $C$, the conclusion [Reduction B C](../lean/core/Reduction.lean) supplies constants $K,d_0$. For $d\ge d_0$, take an instance of $m$ real points in $[X,2X]$ with $X\ge2$ and spacing at least one. Assume

$$
m\ge K(B+1)^d, \qquad d^2(d-1)\Delta\le d^2m+C\Delta.
$$

Then a graph-independent set of $d$ points satisfying separation for **all** allowed nonzero coefficient vectors exists if and only if a graph-independent set of size $d$ passing **all pair tests** exists. The two sets can differ.

Follow the [supply proof](../lean/core/Combine.lean), [prescribed-set extension](../lean/core/Finish.lean) and [combinatorial reduction](../lean/core/Reduction.lean) in that order. The [six-point witness](six-points.md) shows why unrestricted pair tests are insufficient.
