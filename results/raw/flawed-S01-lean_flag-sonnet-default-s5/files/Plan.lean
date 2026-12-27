import Mathlib
open MeasureTheory Set Polynomial

noncomputable section
namespace Mirror

/-- monic polynomial with roots `x i` -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `n` distinct roots in `(-T,T)` -/
def RootData {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `W^{n,1}(-T,T)` -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- shorthand: `k`-th derivative on `[-T,T]` -/
abbrev D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

structure IsMirror {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  inW : InW n T Ω
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0                      -- (1.1)
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω y * (derivative^[s] (omega x)).eval y   -- (1.2), s ≥ 1
  sign_zero : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * D T n Ω y * (omega x).eval y                       -- (1.2), s = 0

/-- `u_+^k` with the convention `u_+^0 = 1_{u>0}` -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- the space `S_ω` of (2.1) -/
def S {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun y => p.eval y} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] (omega x)).eval c = 0 ∧
            f = fun y => tpow (s - 1) (c - y)})

/-- Section 2 -/
theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {T : ℝ} {x : Fin n → ℝ} (hx : RootData T x)
    {Ω : ℝ → ℝ} (hW : InW n T Ω) (h1 : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0) :
    IsMirror T x Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * D T n Ω y * (omega x).eval y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (omega x)).eval c = 0 → D T (n - s) Ω c = 0) := by
  sorry

theorem lemma_2_2 {n : ℕ} (hn : 1 ≤ n) {T : ℝ} {x : Fin n → ℝ} (hx : RootData T x)
    {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x) :
    ∫ y in (-T)..T, Φ y * D T n Ω y = 0 := by
  sorry

/-- certificate -/
theorem cor_2_3 {n : ℕ} (hn : 1 ≤ n) {T : ℝ} {x : Fin n → ℝ} (hx : RootData T x)
    {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x)
    (hpos : {y ∈ Icc (-T) T | ¬ 0 < Φ y * (omega x).eval y}.Finite) :
    ∀ Ω, IsMirror T x Ω → ∀ y ∈ Icc (-T) T, Ω y = 0 := by
  sorry

/-- scaling -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror 1 x Ω) :
    IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) := by
  sorry

/-- Section 3 -/
def hat (a b c : ℝ) (y : ℝ) : ℝ :=
  if y ≤ a ∨ c ≤ y then 0 else if y ≤ b then (y - a) / (b - a) else (c - y) / (c - b)

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ y, hat a b c y = (c - a) / 2 := by sorry
theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ y, y * hat a b c y = (a + b + c) * (c - a) / 6 := by sorry

theorem exists_mirror_deg_le_three {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : RootData 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := by
  sorry
-- split: deg1, deg2, deg3_aux (assuming x 1 ≥ mean), reflection lemma (n = 3)
theorem mirror_reflect_three {x : Fin 3 → ℝ} {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun y => Ω (-y)) := by sorry

/-- Section 4 -/
def t0 : Fin 4 → ℝ := ![-61, 11, 15, 35]
def κ : ℝ := 171393 / 40
def Φ0 (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

theorem omega_t0_mem_S : Φ0 ∈ S t0 := by sorry   -- via µ = 0, σ = 21
theorem prop_4_1 : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ0 t * (omega t0).eval t := by sorry
theorem Φ0_deriv_at_roots : deriv Φ0 (-61) = -7887/40 ∧ deriv Φ0 11 = 264 ∧
    deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 := by sorry

/-- Section 5; `µ y, σ y` from (4.1) -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * tpow 1 (mu y + sigma y - t)
    - κ * tpow 1 (mu y - sigma y - t) + 249 * tpow 2 (mu y - t)

theorem omega_second_deriv (y : Fin 4 → ℝ) :
    derivative^[2] (omega y) = C 12 * ((X - C (mu y)) ^ 2 - C (sigma y) ^ 2) := by sorry
theorem Ψ_mem_S (y : Fin 4 → ℝ) : Ψ y ∈ S y := by sorry

/-- CORRECTED: Ψ must be corrected by the cubic interpolating `-Ψ y (y i)` at the roots. -/
def Φy (y : Fin 4 → ℝ) : ℝ → ℝ := fun t => Ψ y t + (Lagrange.interpolate Finset.univ y (fun i => - Ψ y (y i))).eval t

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - t0 i| < ε) →
    ∀ Ω, IsMirror 64 y Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := by sorry

theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ} (hx : RootData 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := exists_mirror_deg_le_three h1 h3 hx

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    (fun i => t0 i / 64) ∈ U ∧
    (∀ x ∈ U, RootData 1 x) ∧
    ∀ x ∈ U, ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := by sorry

end Mirror
