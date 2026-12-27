/-
The displayed inequality `|∂ₓ N_ε| ≤ |∂ₓ N|` in the proof of Proposition 7.1 is false.
Take `b(x,y) = x` (Example 8.1), so `V = (x, x)`.  Then `∂ₓ N₁ = 0` for `x ≠ 0`
while `∂ₓ (N_ε)₁ = ε² / (2x² + ε²)^{3/2} > 0`.
-/
import Mathlib

open Real

noncomputable def N1 (x : ℝ) : ℝ := x / sqrt (x ^ 2 + x ^ 2)
noncomputable def Neps1 (ε x : ℝ) : ℝ := x / sqrt (x ^ 2 + x ^ 2 + ε ^ 2)

lemma deriv_N1 {x : ℝ} (hx : 0 < x) : deriv N1 x = 0 := by
  have h : N1 =ᶠ[nhds x] fun _ => 1 / sqrt 2 := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    have hs' : 0 < s := hs
    have : sqrt (s ^ 2 + s ^ 2) = sqrt 2 * s := by
      rw [← two_mul, sqrt_mul (by norm_num), sqrt_sq hs'.le]
    unfold N1
    rw [this]
    field_simp
  rw [h.deriv_eq, deriv_const]

lemma deriv_Neps1_pos {x ε : ℝ} (hε : 0 < ε) : 0 < deriv (Neps1 ε) x := by
  have hpos : 0 < x ^ 2 + x ^ 2 + ε ^ 2 := by positivity
  have hs : 0 < sqrt (x ^ 2 + x ^ 2 + ε ^ 2) := sqrt_pos.2 hpos
  have hd : HasDerivAt (Neps1 ε)
      (ε ^ 2 / sqrt (x ^ 2 + x ^ 2 + ε ^ 2) ^ 3) x := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + s ^ 2 + ε ^ 2) (2 * x + 2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add (hasDerivAt_pow 2 x)).add_const (ε ^ 2)
    have h2 := (hasDerivAt_id x).div (h1.sqrt hpos.ne') hs.ne'
    refine h2.congr_deriv ?_
    simp only [id_eq]
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  rw [hd.deriv]
  positivity

/-- The inequality claimed in the paper fails at every `x > 0`, for every `ε > 0`. -/
theorem prop71_inequality_false {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ¬ |deriv (Neps1 ε) x| ≤ |deriv N1 x| := by
  rw [deriv_N1 hx, abs_zero, not_le]
  exact abs_pos.2 (deriv_Neps1_pos hε).ne'

#print axioms prop71_inequality_false
