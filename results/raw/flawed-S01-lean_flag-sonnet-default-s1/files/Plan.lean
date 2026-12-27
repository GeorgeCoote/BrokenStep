import Mathlib
open Polynomial Set MeasureTheory intervalIntegral

namespace Mirror

/-- monic polynomial with prescribed roots -/
noncomputable def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors on `[-T,T]` -/
def Roots (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ (∀ i, -T < x i ∧ x i < T)

/-- `W^{n,1}(-T,T)` -/
def InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- `Ω^{(j)}` on `[-T,T]` -/
noncomputable abbrev D (T : ℝ) (j : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin j Ω (Icc (-T) T)

/-- `ω^{(s)}(x)` -/
noncomputable def dω {n : ℕ} (x : Fin n → ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  ((derivative^[s]) (omega x)).eval t

/-- Definition (mirror), eqs (1.1), (1.2). -/
structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : InW T n Ω
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
      0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω t * dω x s t
  sign_zero : ∀ᵐ t ∂(volume.restrict (Icc (-T) T)),
      0 ≤ (-1 : ℝ) ^ n * D T n Ω t * dω x 0 t

/-- Scaling remark: mirrors on `[-T,T]` ↔ mirrors on `[-1,1]`. -/
theorem isMirror_scale {n : ℕ} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) ↔ IsMirror 1 x Ω := by
  sorry  -- chain rule for iteratedDerivWithin; omega (T x) (t) = T^n omega x (t/T)

/-- Proposition 2.1. -/
theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Roots 1 x) {Ω : ℝ → ℝ}
    (hW : InW 1 n Ω) (hb : ∀ j < n, D 1 j Ω (-1) = 0 ∧ D 1 j Ω 1 = 0) :
    IsMirror 1 x Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-1:ℝ) 1)), 0 ≤ (-1 : ℝ) ^ n * D 1 n Ω t * dω x 0 t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1:ℝ) 1, dω x s c = 0 → D 1 (n - s) Ω c = 0) := by
  sorry

/-- Rolle facts: `ω^{(s)}` has `n-s` simple zeros in `(-1,1)`, interlacing (used in 2.1). -/
theorem rolle_zeros {n : ℕ} {x : Fin n → ℝ} (hx : Roots 1 x) (s : ℕ) (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, -1 < z i ∧ z i < 1) ∧
      (∀ t, dω x s t = 0 ↔ ∃ i, z i = t) ∧ (∀ i, dω x (s+1) (z i) ≠ 0) := by
  sorry

/-- truncated powers `u_+^k` with the convention `u_+^0 = 1_{u>0}` -/
noncomputable def tp (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- the space `S_ω` of (2.1) -/
def S {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  (Submodule.span ℝ {f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t}) ⊔
  Submodule.span ℝ {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dω x s c = 0 ∧
      f = fun t => tp (s - 1) (c - t)}

/-- Taylor/(2.2) -/
theorem taylor_22 {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hW : InW T n Ω)
    (hb : ∀ j < n, D T j Ω (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (c : ℝ) (hc : c ∈ Icc (-T) T) :
    ∫ t in (-T)..T, tp (s - 1) (c - t) * D T n Ω t = (s - 1).factorial * D T (n - s) Ω c := by
  sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Roots 1 x) {Ω}
    (h : IsMirror 1 x Ω) : ∀ Φ ∈ S x, ∫ t in (-1:ℝ)..1, Φ t * D 1 n Ω t = 0 := by
  sorry

/-- certificate -/
def IsCertificate {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S x ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ Icc (-T) T \ F, 0 < Φ t * dω x 0 t

/-- Corollary 2.3 -/
theorem cor_2_3 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Roots 1 x) {Φ}
    (hΦ : IsCertificate 1 x Φ) {Ω} (hΩ : IsMirror 1 x Ω) : ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := by
  sorry
-- NB: Φ must be integrable (piecewise polynomial); S consists of such functions.

/-! ### Part (a) -/
theorem part_a_one (x : Fin 1 → ℝ) (hx : Roots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := sorry
theorem part_a_two (x : Fin 2 → ℝ) (hx : Roots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := sorry
/-- reflection symmetry (for n=3, WLOG x₂ ≥ μ) -/
theorem mirror_reflect {n : ℕ} (x : Fin n → ℝ) (Ω) (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := sorry
/-- core of degree 3: existence of Lipschitz `v = Ω''` with (3.3),(3.4), monotonicity -/
theorem deg3_v (x : Fin 3 → ℝ) (hx : Roots 1 x) (hμ : (x 0 + x 1 + x 2)/3 ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ v ≠ 0 ∧ True := sorry
theorem part_a_three (x : Fin 3 → ℝ) (hx : Roots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := sorry

/-! ### Part (b) -/
noncomputable def Φ0 (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * max (21 - t) 0 - (171393/40) * max (-21 - t) 0
    + 249 * (max (-t) 0) ^ 2

noncomputable def ψ (μ σ : ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * max (μ + σ - t) 0 - (171393/40) * max (μ - σ - t) 0
    + 249 * (max (μ - t) 0) ^ 2

/-- (4.1) mean and σ for quartics -/
noncomputable def mu4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sigma4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu4 y)^2) / 12)

theorem omega4_deriv (y : Fin 4 → ℝ) (t : ℝ) :
    dω y 3 t = 24 * (t - mu4 y) ∧ dω y 2 t = 12 * ((t - mu4 y)^2 - sigma4 y ^ 2) := sorry

/-- the fixed root vector `τ` and `ω₀` -/
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- Prop 4.1: (all polynomial-inequality checks: `nlinarith`/`positivity` per piece). -/
theorem prop_4_1 : ψ 0 21 = Φ0 ∧ (∀ t ∈ Icc (-64:ℝ) 64, t ≠ -61 → t ≠ 11 → t ≠ 15 → t ≠ 35 →
    0 < Φ0 t * dω τ 0 t) := sorry

/-- Prop 5.1 (CORRECTED: Ψ_y must be adjusted by a cubic p_y with p_y(y_i) = -Ψ_y(y_i)) -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∀ Ω, IsMirror 64 y Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (fun i => τ i / 64) ∈ U ∧
    (∀ x ∈ U, Roots 1 x) ∧ ∀ x ∈ U, ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry

theorem theorem_1_1_a (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Roots 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := by
  interval_cases n
  · exact part_a_one x hx
  · exact part_a_two x hx
  · exact part_a_three x hx
end Mirror
