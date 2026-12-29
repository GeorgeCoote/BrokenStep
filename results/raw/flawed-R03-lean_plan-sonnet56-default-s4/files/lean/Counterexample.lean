import Mathlib

/-! Claim (5.2) in the paper's proof of Proposition 5.1 is false.
`d = 1`, `Ω = (-1,1)`, one cluster of three neurons with kinks at `-m⁻², 0, m⁻²` and weights
`m³·(1,-2,1)`, where `m = n+1`. -/

open MeasureTheory Filter Topology Set

def relu (t : ℝ) : ℝ := max t 0

noncomputable def spike (m t : ℝ) : ℝ :=
  m ^ 3 * relu (t + (m ^ 2)⁻¹) + (-2 * m ^ 3) * relu t + m ^ 3 * relu (t - (m ^ 2)⁻¹)

lemma spike_zero {m : ℝ} (hm : 0 < m) : spike m 0 = m := by
  have h : (0:ℝ) < (m ^ 2)⁻¹ := by positivity
  simp [spike, relu, h.le]
  field_simp

lemma spike_outside {m t : ℝ} (hm : 0 < m) (ht : (m ^ 2)⁻¹ ≤ |t|) : spike m t = 0 := by
  have h : (0:ℝ) < (m ^ 2)⁻¹ := by positivity
  rcases le_abs.1 ht with ht | ht
  · rw [spike, relu, relu, relu, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [spike, relu, relu, relu, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

lemma abs_spike_le {m t : ℝ} (hm : 0 < m) : |spike m t| ≤ m := by
  have h : (0:ℝ) < (m ^ 2)⁻¹ := by positivity
  have e : m ^ 3 * (m ^ 2)⁻¹ = m := by field_simp
  have hm3 : 0 < m ^ 3 := by positivity
  rcases le_or_gt (m ^ 2)⁻¹ |t| with ht | ht
  · simp [spike_outside hm ht, hm.le]
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have key : spike m t = m ^ 3 * ((m ^ 2)⁻¹ - |t|) := by
    unfold spike relu
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0, max_eq_left (by linarith), max_eq_left h0,
        max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h0, max_eq_left (by linarith), max_eq_right h0,
        max_eq_right (by linarith)]
      ring
  rw [key, abs_of_nonneg (mul_nonneg hm3.le (by linarith))]
  nlinarith [abs_nonneg t]

/-- The hypotheses of Theorem 1.1 hold: the networks tend to `0` in `L¹(ℝ)`. -/
lemma integral_abs_spike_le {m : ℝ} (hm : 0 < m) : ∫ t, |spike m t| ≤ 2 / m := by
  have h : (0:ℝ) < (m ^ 2)⁻¹ := by positivity
  set S := Icc (-(m ^ 2)⁻¹) (m ^ 2)⁻¹
  have h0 : ∫ t, |spike m t| = ∫ t in S, |spike m t| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have : (m ^ 2)⁻¹ ≤ |t| := by
      by_contra hc
      exact ht (abs_le.1 (not_le.1 hc).le)
    simp [spike_outside hm this]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S) (C := m)
    (f := fun t => |spike m t|) measure_Icc_lt_top
    (fun t _ => by simpa using abs_spike_le hm)
  rw [h0]
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  rw [Real.volume_real_Icc_of_le (by linarith)]
  field_simp
  ring

theorem tendsto_L1 : Tendsto (fun n : ℕ => ∫ t, |spike (n + 1) t|) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg fun t => abs_nonneg _)
    (fun n => integral_abs_spike_le (by positivity)) ?_
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  simpa [div_eq_mul_inv] using this

/-- `P_{1,n} = 0`, so Proposition 4.1 gives `A_1 = 0`. -/
lemma P_eq_zero (m t : ℝ) :
    m ^ 3 * (t + (m ^ 2)⁻¹) + (-2 * m ^ 3) * t + m ^ 3 * (t - (m ^ 2)⁻¹) = 0 := by ring

/-- (5.2) would say that `v_{1,n} → A_1 σ(z_1) = 0` uniformly on `D = [-1/2, 1/2]`. -/
theorem not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) t => spike (n + 1) t) (fun _ => 0) atTop
      (Icc (-(1/2)) (1/2)) := by
  intro h
  have h0 := h.tendsto_at (x := 0) (by norm_num)
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  simp only [spike_zero (show (0:ℝ) < (_ : ℕ) + 1 by positivity)] at h0
  exact not_tendsto_nhds_of_tendsto_atTop h1 _ h0

/-- The intermediate "monotonicity" step: `v(x)` is not between `v(x₋)` and `v(x₊)`. -/
theorem not_between {m δ : ℝ} (hm : 0 < m) (hδ : (m ^ 2)⁻¹ ≤ δ) :
    spike m 0 ∉ uIcc (spike m (-δ)) (spike m δ) := by
  have h : (0:ℝ) < (m ^ 2)⁻¹ := by positivity
  have hδ0 : 0 < δ := h.trans_le hδ
  rw [spike_zero hm, spike_outside hm (by rwa [abs_neg, abs_of_pos hδ0]),
    spike_outside hm (by rwa [abs_of_pos hδ0]), uIcc_self]
  simpa using hm.ne'
