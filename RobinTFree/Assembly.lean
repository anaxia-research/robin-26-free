import Mathlib
import RobinTFree.Basic
import RobinTFree.FirstPrimes

open Finset Real

namespace RobinTFree

theorem prod_loc_le_first (t : ℕ) (n : ℕ) :
    ∏ p ∈ n.primeFactors, loc t p ≤
      ∏ i ∈ range n.primeFactors.card, loc t (Nat.nth Nat.Prime i) :=
  prod_le_first (loc_nonneg t) (fun _ _ hp hpq => loc_antitone hp hpq) _
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)

theorem prod_first_mono {t j k : ℕ} (ht : 1 ≤ t) (h : j ≤ k) :
    ∏ i ∈ range j, loc t (Nat.nth Nat.Prime i) ≤ ∏ i ∈ range k, loc t (Nat.nth Nat.Prime i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, prod_range_succ]
    have h0 : 0 ≤ ∏ i ∈ range (j + d), loc t (Nat.nth Nat.Prime i) :=
      prod_nonneg fun i _ => loc_nonneg t _
    have := ih (by omega)
    nlinarith [one_le_loc (p := Nat.nth Nat.Prime (j + d)) ht]

theorem primorial_le_of_card (n : ℕ) (hn : n ≠ 0) : primorial' n.primeFactors.card ≤ n := by
  calc primorial' n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        first_le_prod _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-- Reduction of Robin's inequality for `t`-free integers to primorials: if Robin's inequality
is known for `5040 < n ≤ N_{k₀}` and the primorial bound holds for every `k ≥ k₀`, then
Robin's inequality holds for every `t`-free `n > 5040`. -/
theorem robin_tfree (t k0 : ℕ) (ht : 1 ≤ t) (hk0 : 1 ≤ k0)
    (hver : ∀ n : ℕ, 5040 < n → n ≤ primorial' k0 →
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) < exp eulerMascheroniConstant * n * log (log n))
    (hbound : ∀ k, k0 ≤ k → ∏ i ∈ range k, loc t (Nat.nth Nat.Prime i) <
      exp eulerMascheroniConstant * log (log (primorial' k))) :
    ∀ n : ℕ, TFree t n → 5040 < n →
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  intro n htf hn
  by_cases hsmall : n ≤ primorial' k0
  · exact hver n hn hsmall
  push_neg at hsmall
  have hn0 : n ≠ 0 := by omega
  set k := max n.primeFactors.card k0 with hk
  have hPk : primorial' k ≤ n := by
    rcases le_total n.primeFactors.card k0 with h | h
    · rw [hk, max_eq_right h]; exact hsmall.le
    · rw [hk, max_eq_left h]; exact primorial_le_of_card n hn0
  have h2 : 2 ≤ primorial' k := by
    have := primorial'_mono (show 1 ≤ k by omega)
    simp [primorial', Nat.nth_prime_zero_eq_two] at this
    exact this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlogP : 0 < log (primorial' k : ℝ) := by
    apply log_pos; exact_mod_cast (show 1 < primorial' k by omega)
  have hloglog : log (log (primorial' k : ℝ)) ≤ log (log (n : ℝ)) := by
    apply log_le_log hlogP
    apply log_le_log (by exact_mod_cast (show 0 < primorial' k by omega))
    exact_mod_cast hPk
  calc ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ)
      ≤ (n : ℝ) * ∏ p ∈ n.primeFactors, loc t p := sigma_le_psi hn0 htf
    _ ≤ (n : ℝ) * ∏ i ∈ range k, loc t (Nat.nth Nat.Prime i) := by
        apply mul_le_mul_of_nonneg_left _ hnpos.le
        exact (prod_loc_le_first t n).trans (prod_first_mono ht (le_max_left _ _))
    _ < (n : ℝ) * (exp eulerMascheroniConstant * log (log (primorial' k))) :=
        mul_lt_mul_of_pos_left (hbound k (le_max_right _ _)) hnpos
    _ ≤ (n : ℝ) * (exp eulerMascheroniConstant * log (log n)) := by
        apply mul_le_mul_of_nonneg_left _ hnpos.le
        exact mul_le_mul_of_nonneg_left hloglog (exp_pos _).le
    _ = exp eulerMascheroniConstant * n * log (log n) := by ring

end RobinTFree
