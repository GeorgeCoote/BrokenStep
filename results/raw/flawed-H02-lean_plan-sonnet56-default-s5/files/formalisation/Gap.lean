/-
The inequality |∂ₓN_ε| ≤ |b - x bₓ| / (x² + b²), used in the proof of Proposition 7.1,
is false. Counterexample: b(x, y) = x (Example 8.1 of the paper), x = ε = 1.
The right-hand side vanishes; the first component of ∂ₓN_ε does not.
-/
import Mathlib

/-- First component of `N_ε` for `b = x`. -/
noncomputable def Neps1 (ε x : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + x ^ 2 + ε ^ 2)

theorem paper_bound_false :
    ∃ d : ℝ, HasDerivAt (Neps1 1) d 1 ∧
      |(1 : ℝ) - 1 * 1| / (1 ^ 2 + 1 ^ 2) < |d| := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 + x ^ 2 + 1 ^ 2) 4 1 := by
    have h := ((hasDerivAt_pow 2 (1 : ℝ)).add (hasDerivAt_pow 2 (1 : ℝ))).add_const ((1 : ℝ) ^ 2)
    exact h.congr_deriv (by norm_num)
  have hs := hq.sqrt (by norm_num)
  have h := (hasDerivAt_id (1 : ℝ)).div hs (by positivity)
  refine ⟨_, h, ?_⟩
  have h3 : (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 = 3 := by norm_num
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : (1 * Real.sqrt 3 - 1 * (4 / (2 * Real.sqrt 3))) / Real.sqrt 3 ^ 2 ≠ 0 := by
    have : 1 * Real.sqrt 3 - 1 * (4 / (2 * Real.sqrt 3)) = 1 / Real.sqrt 3 := by
      field_simp
      rw [hsq]; norm_num
    rw [this]; positivity
  have h1 : Real.sqrt (1 + 1 + 1) = Real.sqrt 3 := by norm_num
  simp only [abs_pos, mul_one, sub_self, abs_zero, zero_div, id_eq, one_pow]
  rw [h1]
  simpa using key

#print axioms paper_bound_false
