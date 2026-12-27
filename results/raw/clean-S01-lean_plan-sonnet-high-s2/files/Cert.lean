import Mathlib
open Set

noncomputable section
namespace MirrorPoly

def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def ω0 (t : ℝ) : ℝ := (t + 61) * (t - 11) * (t - 15) * (t - 35)
def Φ0 (t : ℝ) : ℝ :=
  q t + 1440 * max (21 - t) 0 - κ * max (-21 - t) 0 + 249 * (max (-t) 0) ^ 2

theorem Φ0_mul_ω0_pos (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64)
    (h1 : t ≠ -61) (h2 : t ≠ 11) (h3 : t ≠ 15) (h4 : t ≠ 35) : 0 < Φ0 t * ω0 t := by
  obtain ⟨hl, hr⟩ := ht
  have e1 : t + 61 ≠ 0 := fun h => h1 (by linarith)
  have e2 : t - 11 ≠ 0 := fun h => h2 (by linarith)
  have e3 : t - 15 ≠ 0 := fun h => h3 (by linarith)
  have e4 : t - 35 ≠ 0 := fun h => h4 (by linarith)
  have p1 : 0 < (t + 61) ^ 2 := by positivity
  have p2 : 0 < (t - 11) ^ 2 := by positivity
  have p3 : 0 < (t - 15) ^ 2 := by positivity
  have p4 : 0 < (t - 35) ^ 2 := by positivity
  unfold Φ0 ω0 q κ
  rcases le_total t (-21) with a | a
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    have : ((t - 35) * ((t - 34) ^ 2 + 71) + 1440 * (21 - t) - 171393 / 40 * (-21 - t) + 249 * (-t) ^ 2) *
        ((t + 61) * (t - 11) * (t - 15) * (t - 35))
        = (t + 61) ^ 2 * (3087 / 40 - (t + 64) * (t + 21)) * (-((t - 11) * (t - 15) * (t - 35))) := by ring
    rw [this]
    have h5 : 0 < 3087 / 40 - (t + 64) * (t + 21) := by nlinarith
    have h6 : 0 < -((t - 11) * (t - 15) * (t - 35)) := by
      have : 0 < (11 - t) * (15 - t) := by nlinarith
      nlinarith
    positivity
  rcases le_total t 0 with b | b
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    have hΦ : (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * (21 - t) - 171393 / 40 * 0 + 249 * (-t) ^ 2 < 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 a) (neg_nonneg.2 b)]
    have hω : (t + 61) * (t - 11) * (t - 15) * (t - 35) < 0 := by
      have : 0 < (11 - t) * (15 - t) := by nlinarith
      have : 0 < (11 - t) * (15 - t) * (35 - t) := by nlinarith
      nlinarith
    exact mul_pos_of_neg_of_neg hΦ hω
  rcases le_total t 21 with c | c
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    have : ((t - 35) * ((t - 34) ^ 2 + 71) + 1440 * (21 - t) - 171393 / 40 * 0 + 249 * 0 ^ 2) *
        ((t + 61) * (t - 11) * (t - 15) * (t - 35))
        = (t - 11) ^ 2 * (t - 15) ^ 2 * ((77 - t) * (35 - t) * (t + 61)) := by ring
    rw [this]
    have : 0 < (77 - t) * (35 - t) * (t + 61) := by
      have : 0 < (77 - t) * (35 - t) := by nlinarith
      exact mul_pos this (by linarith)
    exact mul_pos (mul_pos p2 p3) this
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    have : ((t - 35) * ((t - 34) ^ 2 + 71) + 1440 * 0 - 171393 / 40 * 0 + 249 * 0 ^ 2) *
        ((t + 61) * (t - 11) * (t - 15) * (t - 35))
        = (t - 35) ^ 2 * (((t - 34) ^ 2 + 71) * ((t + 61) * (t - 11) * (t - 15))) := by ring
    rw [this]
    have : 0 < (t + 61) * (t - 11) * (t - 15) := by
      have : 0 < (t - 11) * (t - 15) := by nlinarith
      exact mul_pos (by linarith) (by linarith)
    exact mul_pos p4 (mul_pos (by positivity) this)
end MirrorPoly
