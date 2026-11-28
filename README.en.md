# A277220: Kowitz–Zhao Conjecture 26

[简体中文](README.md) · English

A Lean 4 formalization of [Kowitz–Zhao, *Journal of Integer Sequences* 29 (2026), Article 26.5.8, Conjecture 26](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf#page=20). The theorem uses the Catalan–Fibonacci binomial convolution from the original paper. It proves that the sequence is positive for $n\ge1$ and that both log-balance inequalities hold strictly for every $n\ge2$.

## Reproduce the verification

Use Lean 4.26.0 (for example, via elan) and the project's pinned Mathlib v4.26.0 dependencies. From the repository root, enter `lean-proof/` and run:

```sh
cd lean-proof
lake exe cache get Mathlib.Tactic Mathlib.NumberTheory.Real.GoldenRatio Mathlib.Combinatorics.Enumerative.Catalan Mathlib.Algebra.Polynomial.Derivative Mathlib.LinearAlgebra.Finsupp.LinearCombination
lake build
lake env lean Main.lean
```

The main theorem is `A277220.kowitz_zhao_conjecture_26`. The [original Lean verification log](verification-lean.txt) corresponds to the [pinned commit before this reorganization](https://github.com/AdrianWang-code/a277220-lean-proof/tree/26919fa97cd43af9b048c10e2b32adeaf4320472). The proof and dependencies are unchanged; for that older commit, run the commands from its root instead. The recorded versions are Lean 4.26.0 and Mathlib commit `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`.

[Local Windows reproduction log](verification-windows.txt): Repository maintainer `AdrianWang-code` ran Antigravity (AGY) on their own Windows computer to reproduce the checks at the pinned commit above. The project build, the `Main.lean` check, and the theorem's axiom audit all passed. This is a separate run from the cloud Linux verification above.

## Files

The Lean project and accompanying written proof are in [`lean-proof/`](lean-proof/).

- [`PROOF.zh.md`](lean-proof/PROOF.zh.md): Written proof in Chinese. Ratio bounds and an error estimate for the negative root cover the infinite range.
- [`Main.lean`](lean-proof/Main.lean): The full theorem and assembly of the proof modules.
- [`Bridge.lean`](lean-proof/Bridge.lean): Exact sequence definition, Binet decomposition, and three-term recurrence.
- [`Ratio.lean`](lean-proof/Ratio.lean), [`Base.lean`](lean-proof/Base.lean), and [`Tail.lean`](lean-proof/Tail.lean): Ratio bounds, base cases, and tail estimates.
- [`Finite.lean`](lean-proof/Finite.lean): Exact verification for $2\le n\le63$.
- [`Conclusion.lean`](lean-proof/Conclusion.lean): Converts the ratio inequalities to the original integer inequalities and combines the finite and infinite ranges.
- [`check.py`](lean-proof/check.py) (Python 3 + SymPy): Independent exact checks of the integer cases and polynomial calculations. Lean does not depend on this script.

Gemini 4 Neon suggested the problem and the ratio-bounding approach. ChatGPT and Astra subagents contributed to the derivation, audit, and formalization. Our search did not find an earlier public proof of the same statement. We do not claim priority.
