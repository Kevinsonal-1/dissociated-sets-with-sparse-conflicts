# Questions for further work

[Research index](../README.md) · [Definitions and scope](results.md)

1. **Proof engineering.** Can one discharge [ScalarSieve](../lean/core/Combine.lean) for every fixed positive coefficient bound? The formal target includes a bound for each fixed subset and a numerical budget. A proof for a single specially chosen subset is insufficient. Check subsequent versions before treating a missing formalization as an open mathematical problem.
2. **Thresholds.** How far below the documented large-pool window can an instance-level equivalence hold? A [finite counterexample](six-points.md) rules out the unrestricted statement. It does not settle the asymptotic question.
3. **Models.** For coefficient bound four, how do extremal thresholds differ between separated real sets, normalized integers, and sets with a common fractional part? Specify the model and whether the conflict graph is given or chosen.

For a proposed counterexample, provide the dimension, coefficient bound, scale, points, forbidden pairs, and exact arithmetic witnesses. For a Lean contribution, include the target declaration and a replay command.
