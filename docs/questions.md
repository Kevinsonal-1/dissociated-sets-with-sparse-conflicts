# Questions for further work

[Research index](../README.md) · [Definitions and scope](results.md)

1. **Exact thresholds outside the large-degree range.** What is the minimum guaranteed size when $T<Kb^d$? The [exact classification](results.md#exact-thresholds) does not settle that range.
2. **Quantitative bounds.** Can the constants $K,d_0$ in [realWindow](../lean/core/FullChain.lean) be given practical explicit upper bounds as functions of $B,C$? The current statement establishes existence.
3. **Thresholds.** How far below the documented large-pool window can an instance-level equivalence hold? A [finite counterexample](six-points.md) rules out the unrestricted statement. It does not settle the asymptotic question.
4. **Models.** For coefficient bound four, how do extremal thresholds differ between separated real sets, normalized integers, and sets with a common fractional part? Specify the model and whether the conflict graph is given or chosen.

For a proposed counterexample, provide the dimension, coefficient bound, scale, points, forbidden pairs, and exact arithmetic witnesses. For a Lean contribution, include the target declaration and a replay command.
