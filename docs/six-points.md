# Six points where testing pairs is insufficient

[Data](../data/six-points.json) · [Exhaustive check](../tools/check.py) · [Research index](../README.md)

Take the integers $5,6,7,8,9,10$ and forbid the pairs $(5,8)$, $(6,9)$ and $(7,10)$. We want three distinct vertices with no forbidden pair. Each choice takes exactly one endpoint of every edge. This leaves eight independent triples.

Allow integer coefficients of absolute value at most two. Require every nonzero coefficient vector to give a sum of absolute value at least one.

| Independent triples | Obstruction |
| --- | --- |
| $(5,6,10)$, $(5,9,10)$ | $2·5-10=0$ |
| $(5,6,7)$, $(5,7,9)$, $(6,7,8)$, $(6,8,10)$, $(7,8,9)$, $(8,9,10)$ | Each has $x-2y+z=0$ |

The only possible two-point obstruction in this interval is $2·5=10$. Thus **six** independent triples survive all pair tests, and **none** survive the full test.

Run `python tools/check.py` to see one witness per triple. Several triples have more than one obstruction, so the printed coefficients can differ from the table.

This finite example rules out an unrestricted instance-by-instance equivalence. It does not address the large-dimension, large-pool hypotheses of the [conditional reduction](results.md#conditional-reduction).
