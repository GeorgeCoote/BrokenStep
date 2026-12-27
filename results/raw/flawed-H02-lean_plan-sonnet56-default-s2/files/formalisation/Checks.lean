/- Fully proved (no `sorry`) checks on the paper and on the definitions in `Statements.lean`. -/
import Statements

open MeasureTheory Set Filter Topology HHMC
open scoped ENNReal NNReal

noncomputable section

/-! ## 1. The inequality `|∂ₓN_ε| ≤ |∂ₓN|` in the proof of Proposition 7.1 is false

Take `b(x,y) = x` (Example 8.1).  First component of `N_ε`: -/

def Neps (ε x : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + x ^ 2 + ε ^ 2)

/-- The regularised derivative at `x = 0` is `1/ε`. -/
theorem deriv_Neps_zero {ε : ℝ} (hε : 0 < ε) : deriv (Neps ε) 0 = 1 / ε := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + x ^ 2 + ε ^ 2) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0:ℝ)).add (hasDerivAt_pow 2 0)).add_const (ε ^ 2))
  have h2 := h1.sqrt (by positivity)
  have h3 := (hasDerivAt_id (0:ℝ)).div h2 (by positivity)
  have h4 : deriv (Neps ε) 0 = _ := h3.deriv
  rw [h4]
  simp [Real.sqrt_sq hε.le]
  field_simp

/-- ... while the classical derivative of the unregularised field vanishes off `x = 0`. -/
theorem deriv_N_zero {x : ℝ} (hx : x ≠ 0) : deriv (Neps 0) x = 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · have : Neps 0 =ᶠ[𝓝 x] fun _ => -(1 / Real.sqrt 2) := by
      filter_upwards [Iio_mem_nhds h] with y (hy : y < 0)
      have : Real.sqrt (y ^ 2 + y ^ 2 + 0 ^ 2) = Real.sqrt 2 * (-y) := by
        rw [show y ^ 2 + y ^ 2 + 0 ^ 2 = 2 * (-y) ^ 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by linarith)]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have hy0 : y ≠ 0 := hy.ne
      rw [Neps, this]; field_simp
    rw [this.deriv_eq]; simp
  · have : Neps 0 =ᶠ[𝓝 x] fun _ => 1 / Real.sqrt 2 := by
      filter_upwards [Ioi_mem_nhds h] with y (hy : 0 < y)
      have : Real.sqrt (y ^ 2 + y ^ 2 + 0 ^ 2) = Real.sqrt 2 * y := by
        rw [show y ^ 2 + y ^ 2 + 0 ^ 2 = 2 * y ^ 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hy.le]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have hy0 : y ≠ 0 := hy.ne'
      rw [Neps, this]; field_simp
    rw [this.deriv_eq]; simp

/-! ## 2. The repair: the extra term `ε²/(x²+ε²)^{3/2}` has `x`-integral at most `2` -/

theorem extra_term_bound {ε a : ℝ} (hε : 0 < ε) (_ha : 0 ≤ a) :
    ∫ x in (-a)..a, ε ^ 2 / (Real.sqrt (x ^ 2 + ε ^ 2)) ^ 3 ≤ 2 := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + ε ^ 2 := fun x => by positivity
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x / Real.sqrt (x ^ 2 + ε ^ 2))
      (ε ^ 2 / (Real.sqrt (x ^ 2 + ε ^ 2)) ^ 3) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + ε ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (ε ^ 2)
    have h3 := (hasDerivAt_id x).div (h1.sqrt (hpos x).ne') (Real.sqrt_ne_zero'.2 (hpos x))
    refine h3.congr_deriv ?_
    have hs : Real.sqrt (x ^ 2 + ε ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (hpos x)
    have hsq := Real.sq_sqrt (hpos x).le
    simp only [id]
    field_simp
    rw [hsq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · have hle : a / Real.sqrt (a ^ 2 + ε ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 (hpos a))]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    rw [neg_sq, neg_div]; linarith
  · exact (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero _ (Real.sqrt_ne_zero'.2 (hpos x)))).intervalIntegrable _ _

/-! ## 3. Sign conventions: the horizontal gradient of `t - g(x,y)` is `planarV g` -/

theorem hgrad_graph {g : R2 → ℝ} {q : R3} (hg : DifferentiableAt ℝ g (q 0, q 1)) :
    hgrad (fun q : R3 => q 2 - g (q 0, q 1)) q = planarV g (q 0, q 1) := by
  let P : R3 →L[ℝ] R2 := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have h : HasFDerivAt (fun q : R3 => q 2 - g (q 0, q 1))
      (EuclideanSpace.proj 2 - (fderiv ℝ g (q 0, q 1)).comp P) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.sub
      (hg.hasFDerivAt.comp q P.hasFDerivAt)
  have e1 : P (X1 q) = ex := by simp [P, X1, ex]
  have e2 : P (X2 q) = ey := by simp [P, X2, ey]
  unfold hgrad planarV
  rw [h.fderiv]
  refine Prod.ext ?_ ?_
  · change (X1 q) 2 - fderiv ℝ g (q 0, q 1) (P (X1 q))
      = -(fderiv ℝ g (q 0, q 1) ex) - q 1 / 2
    have : (X1 q) 2 = -(q 1) / 2 := by simp [X1]
    rw [e1, this]; ring
  · change (X2 q) 2 - fderiv ℝ g (q 0, q 1) (P (X2 q))
      = -(fderiv ℝ g (q 0, q 1) ey) + q 0 / 2
    have : (X2 q) 2 = q 0 / 2 := by simp [X2]
    rw [e2, this]; ring

#print axioms deriv_Neps_zero
#print axioms deriv_N_zero
#print axioms extra_term_bound
#print axioms hgrad_graph
