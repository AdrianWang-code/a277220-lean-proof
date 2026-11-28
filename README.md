# A277220 — Kowitz–Zhao Conjecture 26

简体中文 · [English](README.en.md)

对 [Kowitz–Zhao, Journal of Integer Sequences 29 (2026), Article 26.5.8, Conjecture 26](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf#page=20) 的 Lean 4 形式化。用原文的 Catalan–Fibonacci 二项卷积定义数列；证明它从 n=1 起为正，且两条对数平衡不等式对每个 n≥2 都严格成立。本证明不主张已确认学术优先权。

## 复现

需要 Lean 4.26.0（可用 elan）及锁定于 Mathlib v4.26.0 的项目依赖。在本目录执行：

```sh
lake exe cache get Mathlib.Tactic Mathlib.NumberTheory.Real.GoldenRatio Mathlib.Combinatorics.Enumerative.Catalan Mathlib.Algebra.Polynomial.Derivative Mathlib.LinearAlgebra.Finsupp.LinearCombination
lake build
lake env lean Main.lean
```

最终定理：`A277220.kowitz_zhao_conjecture_26`。Lean 核验记录见 `verification-lean.txt`。一并记录以便重现的版本：Lean 4.26.0，Mathlib commit `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`。

## 文件

- `PROOF.zh.md`：中文纸笔证明。用比值夹逼与负根误差处理无限段。
- `Main.lean`：原题的完整定理及模块组合。
- `Bridge.lean`：精确数列定义、Binet 分解、三项递推。
- `Ratio.lean`、`Base.lean`、`Tail.lean`：比值区间、基例和尾项界。
- `Finite.lean`：n=2,…,63 的精确核验证书。
- `Conclusion.lean`：由比值不等式回到整数题面，拼接有限与无限段。
- `check.py`（Python 3 + SymPy）：独立的整数与多项式复算，不是 Lean 证明依赖。

Gemini 4 Neon 提供候选及比值夹逼思路，ChatGPT 和 Astra 子代理参与推导、审计和形式化。公开查重未发现同一命题的既有证明；这不是首证声明。
