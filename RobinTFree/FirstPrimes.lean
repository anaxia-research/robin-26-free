import Mathlib
import RobinTFree.Basic

open Finset

namespace RobinTFree

/-- If `s` is a set of primes whose largest element is `m` and `s` has `k+1` elements,
then the `k`-th prime (counting from `0`) is at most `m`. -/
theorem nth_prime_le_max {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (hne : s.Nonempty) :
    Nat.nth Nat.Prime (s.card - 1) ≤ s.max' hne := by
  have hsub : s ⊆ (range (s.max' hne + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (s.le_max' p hp), hs p hp⟩
  have hc : s.card ≤ Nat.count Nat.Prime (s.max' hne + 1) := by
    rw [Nat.count_eq_card_filter_range]; exact card_le_card hsub
  have hpos : 0 < s.card := card_pos.mpr hne
  have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (k := s.card - 1)
    (n := s.max' hne + 1) (by omega)
  omega

/-- Products of an antitone nonnegative weight over `k` distinct primes are maximised by the
first `k` primes. -/
theorem prod_le_first {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ p q, 0 < p → p ≤ q → g q ≤ g p) :
    ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
      ∏ p ∈ s, g p ≤ ∏ i ∈ range s.card, g (Nat.nth Nat.Prime i) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with h | hne
    · subst h; simp
    · set m := s.max' hne with hm
      have hmem : m ∈ s := s.max'_mem hne
      have hcard : (s.erase m).card + 1 = s.card := card_erase_add_one hmem
      rw [← mul_prod_erase s g hmem, ← hcard, prod_range_succ, mul_comm]
      apply mul_le_mul
      · exact ih _ (erase_ssubset hmem) (fun p hp => hs p (mem_of_mem_erase hp))
      · have := nth_prime_le_max hs hne
        have hk : (s.erase m).card = s.card - 1 := by omega
        rw [hk]
        exact hg _ _ (Nat.prime_nth_prime _).pos this
      · exact hg0 _
      · exact prod_nonneg fun i _ => hg0 _

/-- The product of `k` distinct primes is at least the `k`-th primorial. -/
theorem first_le_prod :
    ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
      primorial' s.card ≤ ∏ p ∈ s, p := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with h | hne
    · subst h; simp [primorial']
    · set m := s.max' hne with hm
      have hmem : m ∈ s := s.max'_mem hne
      have hcard : (s.erase m).card + 1 = s.card := card_erase_add_one hmem
      rw [← mul_prod_erase s (fun p => p) hmem, ← hcard, primorial', prod_range_succ]
      have h1 := ih _ (erase_ssubset hmem) (fun p hp => hs p (mem_of_mem_erase hp))
      have h2 := nth_prime_le_max hs hne
      have hk : (s.erase m).card = s.card - 1 := by omega
      rw [← hk] at h2
      unfold primorial' at h1
      calc (∏ i ∈ range (s.erase m).card, Nat.nth Nat.Prime i) * Nat.nth Nat.Prime (s.erase m).card
          ≤ (∏ p ∈ s.erase m, p) * m := Nat.mul_le_mul h1 h2
        _ = m * ∏ p ∈ s.erase m, p := mul_comm _ _

theorem primorial'_pos (k : ℕ) : 0 < primorial' k :=
  prod_pos fun i _ => (Nat.prime_nth_prime i).pos

theorem primorial'_mono {j k : ℕ} (h : j ≤ k) : primorial' j ≤ primorial' k := by
  unfold primorial'
  apply prod_le_prod_of_subset_of_one_le'
  · exact range_subset_range.mpr h
  · intro i _ _; exact (Nat.prime_nth_prime i).one_lt.le

end RobinTFree
