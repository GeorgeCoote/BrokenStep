/-
Claim (5.2) of the paper, `v_{k,n} → A_k σ(z_k)` uniformly on compact `D ⊆ Ω`, is false.

Take `d = 1`, `Ω = (-1, 1)`, `ε_n = (n+1)⁻²` and three neurons
  u_n(x) = (n+1)³ (σ(x+ε_n) − 2σ(x) + σ(x−ε_n)).
All kinks tend to `x = 0` (one cluster), `P_{1,n} = 0` (so `A_1 = 0`), and `u_n → 0` in `L¹`,
so the hypotheses of Theorem 1.1 hold. But `u_n(0) = n+1 → ∞`.
-/
import Mathlib

open MeasureTheory Filter Topology Set

noncomputable section

namespace Claim52

def relu (t : ℝ) : ℝ := max t 0

def ε (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹

/-- The single cluster `v_{1,n} = u_n`. -/
def v (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 3 * relu (x + ε n) + (-2 * ((n : ℝ) + 1) ^ 3) * relu x
    + ((n : ℝ) + 1) ^ 3 * relu (x - ε n)

lemma ε_pos (n : ℕ) : 0 < ε n := by unfold ε; positivity

lemma P_eq_zero (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) ^ 3 * (x + ε n) + (-2 * ((n : ℝ) + 1) ^ 3) * x
      + ((n : ℝ) + 1) ^ 3 * (x - ε n) = 0 := by ring

lemma v_zero (n : ℕ) : v n 0 = n + 1 := by
  have h := (ε_pos n).le
  have : -ε n ≤ 0 := by linarith
  simp only [v, relu, zero_add, zero_sub, max_eq_left h, max_eq_right this, max_self]
  unfold ε; field_simp; ring

lemma abs_v_le (n : ℕ) (x : ℝ) :
    |v n x| ≤ (Icc (-ε n) (ε n)).indicator (fun _ => (n : ℝ) + 1) x := by
  have hε := ε_pos n
  have hc : (0:ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
  have hmul : ((n : ℝ) + 1) ^ 3 * ε n = n + 1 := by unfold ε; field_simp
  by_cases hx : x ∈ Icc (-ε n) (ε n)
  · rw [indicator_of_mem hx]
    obtain ⟨h1, h2⟩ := hx
    rcases le_total x 0 with h | h
    · have hv : v n x = ((n : ℝ) + 1) ^ 3 * (x + ε n) := by
        simp only [v, relu]
        rw [max_eq_left (by linarith), max_eq_right h, max_eq_right (by linarith)]
        ring
      rw [hv, abs_of_nonneg (mul_nonneg hc.le (by linarith))]
      exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans_eq hmul
    · have hv : v n x = ((n : ℝ) + 1) ^ 3 * (ε n - x) := by
        simp only [v, relu]
        rw [max_eq_left (by linarith), max_eq_left h, max_eq_right (by linarith)]
        ring
      rw [hv, abs_of_nonneg (mul_nonneg hc.le (by linarith))]
      exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans_eq hmul
  · rw [indicator_of_notMem hx]
    have hv : v n x = 0 := by
      rcases not_and_or.1 hx with h | h
      · push Not at h
        simp only [v, relu]
        rw [max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · push Not at h
        simp only [v, relu]
        rw [max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith)]
        ring
    simp [hv]

/-- `u_n → 0` in `L¹(ℝ)`, hence in `L¹_loc(Ω)`, and `0 ∈ W^{1,1}_loc(Ω)`. -/
theorem tendsto_L1 : Tendsto (fun n => ∫ x, |v n x|) atTop (𝓝 0) := by
  have hb : ∀ n, ∫ x, |v n x| ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hint : Integrable ((Icc (-ε n) (ε n)).indicator (fun _ => (n : ℝ) + 1)) :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by simp))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint
      (ae_of_all _ (abs_v_le n))).trans_eq ?_
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith [ε_pos n])]
    unfold ε; rw [smul_eq_mul]; field_simp; ring
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) hb ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

/-- The refutation: `v_{1,n}` does not tend to `0 = A_1 σ(z_1)` uniformly on `[-1/2, 1/2]`. -/
theorem not_uniform : ¬ TendstoUniformlyOn v 0 atTop (Icc (-1/2 : ℝ) (1/2)) := by
  intro h
  have h0 := h.tendsto_at (show (0:ℝ) ∈ Icc (-1/2 : ℝ) (1/2) by constructor <;> norm_num)
  simp only [v_zero, Pi.zero_apply] at h0
  obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds one_pos)).exists
  have : (0:ℝ) ≤ n := n.cast_nonneg
  linarith

end Claim52
