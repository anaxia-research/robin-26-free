# Robin's inequality for 26-free integers: Lean formalization

This repository contains the Lean 4 / Mathlib formalization that accompanies the paper
*The Divisor-Sum Criterion for the Riemann Hypothesis on 26-Free Integers*
by Deep Bhattacharjee.

## Statement

Robin's inequality is `σ(n) < e^γ n log log n`. The paper proves it for every integer `n > 5040`
that is not divisible by the 26th power of a prime.

## What is formalized

| Result in the paper | Lean theorem | Content |
|---|---|---|
| Lemma 2.1 (Solé–Planat) | `RobinTFree.sigma_le_psi` | for `t`-free `n`, `σ(n) ≤ n ∏_{p∣n} (1 + 1/p + ⋯ + 1/p^(t-1))` |
| Lemma 2.2 | `RobinTFree.prod_le_first`, `RobinTFree.first_le_prod` | over `k` distinct primes, antitone weights are maximised and the product is minimised by the first `k` primes |
| Lemma 4.1 (block estimate) | `RobinTFree.loglog_increment` | for `1 < A ≤ B ≤ W`, `log log B − log log A ≥ (B − A)/(W log W)` |
| Theorem 2.3 | `RobinTFree.robin_tfree` | the reduction: Robin's inequality up to `N_{k₀}` plus the primorial bound for all `k ≥ k₀` gives Robin's inequality for every `t`-free `n > 5040` |

The two numerical inputs of Theorem 2.3 (the verified range of Morrill and Platt, and the
primorial bound established by the computation and the explicit estimates of Sections 3–5 of the
paper) appear as explicit hypotheses of `robin_tfree`.

## Axioms

`RobinTFree/Axioms.lean` prints the axioms of every main theorem; all depend only on
`propext`, `Classical.choice` and `Quot.sound`.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.24.0`, Mathlib `v4.24.0`.

## Authors

Deep Bhattacharjee.
