import Mathlib
open Polynomial MeasureTheory Set
noncomputable section
namespace Mirror

/-- monic polynomial `∏ (X - xᵢ)` -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors on `(-T,T)` -/
def Roots (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- `Ω ∈ W^{n,1}(-T,T)` -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- `Ω^{(k)}` on `[-T,T]` -/
abbrev D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- `ω^{(s)}` as a function -/
abbrev dω {n : ℕ} (x : Fin n → ℝ) (s : ℕ) : ℝ → ℝ := fun t => ((derivative^[s]) (omega x)).eval t

/-- Mirror on `[-T,T]` (Definition of the paper). -/
structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : InW n T Ω
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω t * dω x s t
  sign_zero : ∀ᵐ t ∂volume.restrict (Icc (-T) T),
    0 ≤ (-1 : ℝ) ^ n * D T n Ω t * dω x 0 t

/-! ### Section 1: scaling -/
theorem IsMirror.scale {T : ℝ} (hT : 0 < T) {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror 1 x Ω) : IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) := sorry
-- converse follows by applying this with `1/T`.

/-! ### Section 2 -/
theorem prop_2_1 {n : ℕ} {x : Fin n → ℝ} (hx : Roots 1 x) {Ω : ℝ → ℝ}
    (hW : InW n 1 Ω) (hb : ∀ j < n, D 1 j Ω (-1) = 0 ∧ D 1 j Ω 1 = 0) :
    IsMirror 1 x Ω ↔
      ((∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 0 ≤ (-1 : ℝ) ^ n * D 1 n Ω t * dω x 0 t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1:ℝ) 1, dω x s c = 0 → D 1 (n - s) Ω c = 0) := sorry

/-- truncated powers `u₊^k` with `u₊^0 = 1_{u>0}` -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- the space `S_ω` of (2.1) -/
def S {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ k < n, f = fun t => t ^ k} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dω x s c = 0 ∧ f = fun t => tpow (s - 1) (c - t)})

theorem lemma_2_2 {n : ℕ} {x : Fin n → ℝ} (hx : Roots 1 x) {Ω : ℝ → ℝ}
    (h : IsMirror 1 x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x) :
    ∫ t in (-1:ℝ)..1, Φ t * D 1 n Ω t = 0 := sorry

/-- certificate -/
def IsCertificate (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S x ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * (omega x).eval t

theorem cor_2_3 {n : ℕ} {x : Fin n → ℝ} (hx : Roots 1 x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate 1 x Φ) {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) : ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry

/-! ### Section 3: n ≤ 3 -/
theorem thm_a {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ} (hx : Roots 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := sorry
-- sub-lemmas: deg1, deg2 (explicit hats), deg3 (reflection symmetry + IVT on the convex set 𝓑)
theorem reflect {n : ℕ} (hodd : Odd n) {x : Fin n → ℝ} {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := sorry

/-- hat function -/
def hat (a b c : ℝ) (t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))
theorem integral_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) : ∫ t, hat a b c t = (c - a) / 2 := sorry
theorem integral_x_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := sorry

/-! ### Section 4: explicit certificate -/
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40
def Ψ (μ σ t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (μ + σ - t) - κ * tpow 1 (μ - σ - t) + 249 * tpow 2 (μ - t)
def Φ0 : ℝ → ℝ := Ψ 0 21
def t0 : Fin 4 → ℝ := ![-61, 11, 15, 35]

theorem Φ0_piece1 (t : ℝ) (h : t ≤ -21) : Φ0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := sorry
theorem Φ0_piece2 (t : ℝ) (h : -21 ≤ t ∧ t ≤ 0) : Φ0 t = t^3 + 146*t^2 + 2167*t - 12705 := sorry
theorem Φ0_piece3 (t : ℝ) (h : 0 ≤ t ∧ t ≤ 21) : Φ0 t = (t - 11) * (t - 15) * (t - 77) := sorry
theorem Φ0_piece4 (t : ℝ) (h : 21 ≤ t) : Φ0 t = q t := sorry

/-- mean and spread (4.1) -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem omega_deriv3 (y : Fin 4 → ℝ) (t : ℝ) : (derivative^[3] (omega y)).eval t = 24 * (t - mu y) := sorry
theorem omega_deriv2 (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[2] (omega y)).eval t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := sorry
theorem mu_sigma_t0 : mu t0 = 0 ∧ sigma t0 = 21 := sorry

theorem Ψ_mem_S {y : Fin 4 → ℝ} (hy : StrictMono y) : (fun t => Ψ (mu y) (sigma y) t) ∈ S y := sorry

theorem prop_4_1 (t : ℝ) (ht : t ∈ Icc (-64:ℝ) 64) (hne : ∀ i, t ≠ t0 i) :
    0 < Φ0 t * (omega t0).eval t := sorry          -- piecewise; nlinarith / convexity on [-21,0]
theorem Φ0_deriv_values :
    deriv Φ0 (-61) = -7887/40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 := sorry
theorem ω0_deriv_values :
    (derivative (omega t0)).eval (-61) = -525312 ∧ (derivative (omega t0)).eval 11 = 6912 ∧
    (derivative (omega t0)).eval 15 = -6080 ∧ (derivative (omega t0)).eval 35 = 46080 := sorry

/-! ### Section 5: stability -/
/-- `Φ_y = Ψ_y - p_y`, `p_y` the cubic interpolating `Ψ_y` at the `y_i` (Lagrange.interpolate) -/
def Φy (y : Fin 4 → ℝ) : ℝ → ℝ := fun t =>
  Ψ (mu y) (sigma y) t -
    (Lagrange.interpolate Finset.univ y (fun i => Ψ (mu y) (sigma y) (y i))).eval t
-- (needs y injective; Φy ∈ S y since `P₃ ⊆ S y` and `degree (interpolate) < 4`)

theorem Φy_mem_S {y : Fin 4 → ℝ} (hy : StrictMono y) : Φy y ∈ S y := sorry
theorem Φy_vanish {y : Fin 4 → ℝ} (hy : StrictMono y) (i) : Φy y (y i) = 0 := sorry
theorem Φy_tendsto : Filter.Tendsto (fun y => Φy y) (nhds t0)
    (nhds Φ0) := sorry   -- better: uniform convergence on Icc (-64) 64, `TendstoUniformlyOn`
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - t0 i| < ε) →
    IsCertificate 64 y (Φy y) := sorry

theorem thm_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    (fun i => t0 i / 64) ∈ U ∧
    (∀ x ∈ U, Roots 1 x ∧ ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0) := sorry

/-! ### Section 6 (optional) -/
theorem remark_6_3 {n : ℕ} {x : Fin (n+1) → ℝ} {x' : Fin n → ℝ}
    (hd : derivative (omega x) = (n + 1 : ℝ) • omega x') {Ω} (h : IsMirror 1 x Ω) : IsMirror 1 x' Ω := sorry
end Mirror
