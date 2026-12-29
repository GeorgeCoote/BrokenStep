/-
The claim (5.2) in the proof of Proposition 5.1 is false.
Take d = 1, Ω = (-1,1), one cluster of three neurons with kinks at -1/n, 0, 1/n and output
weights n, -2n, n. Then z_{i,n} → x, P_n = 0 (so A = 0), but v_n(0) = 1 for every n.
So v_n does not converge uniformly to A σ(z) = 0 on D = [-1/2, 1/2].
(The paper's argument: each neuron is monotone, hence so is v_n. The weights have mixed signs.)
-/
import Mathlib

open Filter Topology Set

def σ (t : ℝ) : ℝ := max t 0

noncomputable def m (n : ℕ) : ℝ := n + 1

noncomputable def v (n : ℕ) (x : ℝ) : ℝ :=
  m n * σ (x + 1 / m n) + (-2 * m n) * σ x + m n * σ (x - 1 / m n)

lemma m_pos (n : ℕ) : 0 < m n := by unfold m; positivity

/-- `P_n = Σ a_{i,n} z_{i,n}` vanishes identically, so `A = 0`. -/
lemma P_eq_zero (n : ℕ) (x : ℝ) :
    m n * (x + 1 / m n) + (-2 * m n) * x + m n * (x - 1 / m n) = 0 := by
  ring

lemma v_zero (n : ℕ) : v n 0 = 1 := by
  have h := m_pos n
  have h1 : (0 : ℝ) ≤ 1 / m n := by positivity
  simp only [v, σ, zero_add, zero_sub, max_self, mul_zero, add_zero]
  rw [max_eq_left h1, max_eq_right (neg_nonpos.2 h1)]
  field_simp
  ring

theorem not_tendstoUniformlyOn :
    ¬ TendstoUniformlyOn v (fun _ => (0 : ℝ)) atTop (Icc (-(1 / 2)) (1 / 2)) := by
  intro h
  have h0 := h.tendsto_at (x := 0) (by norm_num)
  simp only [v_zero] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
