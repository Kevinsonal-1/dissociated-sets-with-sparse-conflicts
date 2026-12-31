# Sources, credit and reuse

## Provenance

Kevinsonal-1 maintains this snapshot. OpenAI Codex assisted with mathematical exploration, Lean implementation, checks and documentation. No external peer review or global priority claim is made.

- The problem originated in [Goldbach Proofs discussion 17079](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/17079). This repository isolates the combinatorial questions.
- The 17 baseline files come from [the public GN53 archive at e7afb46](https://github.com/Kevinsonal-1/goldbach-gn54-gn55-partial-results/tree/e7afb46548467c54c4d76ceb9de621893c97b468/research/2027-01-01-forward). The [original module inventory](https://github.com/Kevinsonal-1/goldbach-gn54-gn55-partial-results/blob/e7afb46548467c54c4d76ceb9de621893c97b468/research/2027-01-01-forward/modules.json) maps basenames and hashes to their original paths. See its [attribution notes](https://github.com/Kevinsonal-1/goldbach-gn54-gn55-partial-results/blob/e7afb46548467c54c4d76ceb9de621893c97b468/research/2027-01-01-forward/SOURCES.md).
- The core files are a frozen selection from the project's later Lean work. They retain the original namespaces. The local [manifest](verification/modules.json) identifies each file and records prior checks. Line endings are normalized to LF. The merged audit file is generated from the same core modules with imports replaced by section boundaries. Development outside this snapshot may continue.
- The [six-point example](docs/six-points.md) comes from the project's ternary reduction review. The independent enumeration here uses exact integers.

## Related work

- [Erdős problem 963](https://www.erdosproblems.com/963) provides context for dissociated subsets. A [public proof project](https://github.com/1337isnot1337/solved-conjectures/blob/bc0b7980d26fc82e14d8769ededc439f14eea40c/results/erdos-963-dissociated-subsets/PROOF.md) uses random rounding and layered markers. See also [Tian Xia's manuscript](https://doi.org/10.5281/zenodo.25387349).
- [Bondarenko and Seip](https://arxiv.org/abs/1402.0249v4) give a strong GCD sum estimate with a square-root denominator. The Lean files include both a max-denominator bound and a [square-root-denominator estimate](lean/core/FreqSharp.lean) at a coarser asymptotic scale.
- [Wakeham and Wood](https://arxiv.org/abs/1107.1073) discuss forbidden ratios. [Brooks](https://doi.org/10.1017/S030500410002168X) and [Andrásfai, Erdős and Sós](https://doi.org/10.1016/0012-365X(74)90133-2) are background for coloring and stability questions. These references do not certify our results.

## Rights

This research snapshot does not assign a new blanket license. Existing terms and credit for upstream material remain in force. The [upstream license text](licenses/UPSTREAM-APACHE-2.0.txt) accompanies the baseline for reference. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE) is an external dependency. Confirm the applicable permissions before redistribution.
