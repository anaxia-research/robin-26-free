import Mathlib

open Real

namespace RobinTFree

/-- The block estimate: for `1 < A ≤ B ≤ W`,
`log log B - log log A ≥ (B - A) / (W log W)`. -/
theorem loglog_increment {A B W : ℝ} (hA : 1 < A) (hAB : A ≤ B) (hBW : B ≤ W) :
    (B - A) / (W * log W) ≤ log (log B) - log (log A) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlA : 0 < log A := log_pos hA
  have hlB : 0 < log B := log_pos (by linarith)
  have hlAB : log A ≤ log B := log_le_log hA0 hAB
  have hlW : log B ≤ log W := log_le_log hB0 hBW
  -- step 1: log log B - log log A ≥ 1 - log A / log B
  have h1 : 1 - log A / log B ≤ log (log B) - log (log A) := by
    rw [← log_div hlB.ne' hlA.ne']
    have := one_sub_inv_le_log_of_pos (x := log B / log A) (div_pos hlB hlA)
    rw [inv_div] at this
    exact this
  -- step 2: log B - log A ≥ 1 - A / B = (B - A) / B
  have h2 : 1 - A / B ≤ log B - log A := by
    rw [← log_div hB0.ne' hA0.ne']
    have := one_sub_inv_le_log_of_pos (x := B / A) (div_pos hB0 hA0)
    rw [inv_div] at this
    exact this
  have h3 : (B - A) / (B * log B) ≤ 1 - log A / log B := by
    have e1 : 1 - log A / log B = (log B - log A) / log B := by field_simp
    have e2 : (B - A) / (B * log B) = (1 - A / B) / log B := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h2 hlB.le
  have h4 : (B - A) / (W * log W) ≤ (B - A) / (B * log B) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul hBW hlW hlB.le (by linarith)
  linarith

end RobinTFree
