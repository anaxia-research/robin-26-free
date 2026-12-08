import Mathlib

open Finset

namespace RobinTFree

/-- The local factor `1 + 1/p + ⋯ + 1/p^(t-1)` of the generalised Dedekind function. -/
noncomputable def loc (t p : ℕ) : ℝ := ∑ i ∈ range t, (1 / (p : ℝ)) ^ i

/-- `n` is `t`-free: no prime `p` has `p ^ t ∣ n`. -/
def TFree (t n : ℕ) : Prop := ∀ p, p.Prime → ¬ p ^ t ∣ n

/-- The product of the first `k` primes. -/
noncomputable def primorial' (k : ℕ) : ℕ := ∏ i ∈ range k, Nat.nth Nat.Prime i

theorem loc_nonneg (t p : ℕ) : 0 ≤ loc t p :=
  sum_nonneg fun i _ => pow_nonneg (by positivity) i

theorem one_le_loc {t p : ℕ} (ht : 1 ≤ t) : 1 ≤ loc t p := by
  unfold loc
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [sum_range_succ']
  simp only [pow_zero]
  have : 0 ≤ ∑ i ∈ range s, (1 / (p : ℝ)) ^ (i + 1) :=
    sum_nonneg fun i _ => pow_nonneg (by positivity) _
  linarith

/-- The local factor decreases as the prime grows. -/
theorem loc_antitone {t p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : loc t q ≤ loc t p := by
  unfold loc
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (by positivity)
  apply one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hpq)

/-- Prime-power step: `σ(p^a) ≤ p^a · loc t p` when `a < t`. -/
theorem sigma_prime_pow_le {p a t : ℕ} (hp : p.Prime) (hat : a < t) :
    ((ArithmeticFunction.sigma 1 (p ^ a) : ℕ) : ℝ) ≤ (p : ℝ) ^ a * loc t p := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold loc
  have hsub : range (a + 1) ⊆ range t := by
    intro i; simp only [mem_range]; omega
  calc ((∑ k ∈ range (a + 1), p ^ k : ℕ) : ℝ)
      = ∑ k ∈ range (a + 1), (p : ℝ) ^ k := by push_cast; rfl
    _ = ∑ k ∈ range (a + 1), (p : ℝ) ^ (a - k) := by
        rw [← sum_range_reflect]
        apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        congr 1
    _ = ∑ k ∈ range (a + 1), (p : ℝ) ^ a * (1 / (p : ℝ)) ^ k := by
        apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        rw [one_div_pow, pow_sub₀ _ hp0.ne' (by omega)]; ring
    _ = (p : ℝ) ^ a * ∑ k ∈ range (a + 1), (1 / (p : ℝ)) ^ k := by rw [mul_sum]
    _ ≤ (p : ℝ) ^ a * ∑ k ∈ range t, (1 / (p : ℝ)) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _; positivity

/-- Solé–Planat bound: for `t`-free `n ≥ 1`, `σ(n) ≤ n ∏_{p ∣ n} loc t p`. -/
theorem sigma_le_psi {t n : ℕ} (hn : n ≠ 0) (htf : TFree t n) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ≤ (n : ℝ) * ∏ p ∈ n.primeFactors, loc t p := by
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
    simp only [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  calc ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ)
      = ∏ p ∈ n.primeFactors, ((ArithmeticFunction.sigma 1 (p ^ n.factorization p) : ℕ) : ℝ) := by
        rw [hmul.multiplicative_factorization (ArithmeticFunction.sigma 1) hn]
        simp only [Finsupp.prod, Nat.support_factorization]
        push_cast; rfl
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p) * loc t p) := by
        apply prod_le_prod
        · intro p _; positivity
        · intro p hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          apply sigma_prime_pow_le hpp
          by_contra h
          push_neg at h
          apply htf p hpp
          exact (pow_dvd_pow p h).trans (Nat.ordProj_dvd n p)
    _ = (n : ℝ) * ∏ p ∈ n.primeFactors, loc t p := by
        rw [prod_mul_distrib, hn']

end RobinTFree
