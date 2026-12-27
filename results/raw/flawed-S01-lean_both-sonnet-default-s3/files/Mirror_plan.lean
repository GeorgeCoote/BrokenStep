import Mathlib
open MeasureTheory Set Polynomial

noncomputable section
namespace Mirror

/-- Ω ∈ W^{n,1}(a,b): C^{n-1} on [a,b] and Ω^{(n-1)} is an indefinite integral of an L¹ function. -/
def IsW1 (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b) ∧
  ∃ g : ℝ → ℝ, IntegrableOn g (Icc a b) ∧ ∀ x ∈ Icc a b,
    iteratedDerivWithin (n - 1) Ω (Icc a b) x =
      iteratedDerivWithin (n - 1) Ω (Icc a b) a + ∫ y in a..x, g y

/-- `ω` is monic of degree `n` with `n` distinct roots in `(-T,T)`. -/
def IsAdmissible (n : ℕ) (T : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-T) T) ∧
    ω = ∏ i, (X - C (x i))

/-- k-th derivative of Ω on [-T,T] (a.e. meaningful for k = n). -/
abbrev D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- Definition (mirror) on [-T,T]. -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  w1 : IsW1 n (-T) T Ω
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign0 : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1) ^ n * D T n Ω x * ω.eval x
  signs : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1) ^ (n - s) * D T (n - s) Ω x * ((derivative^[s] ω).eval x)

/-- Scaling remark (§1). -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {ω : ℝ[X]} {Ω : ℝ → ℝ}
    (h : IsMirror n 1 ω Ω) :
    IsMirror n T (T ^ n • (ω.comp (C T⁻¹ * X))) (fun t => Ω (t / T)) := sorry

/-! ## §2 -/

theorem prop_2_1 {n : ℕ} {ω : ℝ[X]} (hω : IsAdmissible n 1 ω) {Ω : ℝ → ℝ}
    (hW : IsW1 n (-1) 1 Ω) (hb : ∀ j < n, D 1 j Ω (-1) = 0 ∧ D 1 j Ω 1 = 0) :
    IsMirror n 1 ω Ω ↔
      ((∀ᵐ x ∂(volume.restrict (Icc (-1:ℝ) 1)), 0 ≤ (-1) ^ n * D 1 n Ω x * ω.eval x) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1:ℝ) 1,
         (derivative^[s] ω).eval c = 0 → D 1 (n - s) Ω c = 0) := sorry

/-- truncated power: `u₊^k`, with `u₊^0 = 1_{u>0}`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- The space S_ω (2.1), as a subspace of functions ℝ → ℝ. -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.natDegree < n ∧ f = fun x => p.eval x} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
            f = fun x => tpow (s - 1) (c - x)})

theorem lemma_2_2 {n : ℕ} {ω : ℝ[X]} (hω : IsAdmissible n 1 ω) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n 1 ω Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S n ω) :
    ∫ x in (-1:ℝ)..1, Φ x * D 1 n Ω x = 0 := sorry

/-- Taylor formula (2.2) -/
theorem taylor_2_2 {n : ℕ} {Ω : ℝ → ℝ} (hW : IsW1 n (-1) 1 Ω)
    (hb : ∀ j < n, D 1 j Ω (-1) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) :
    ∫ x in (-1:ℝ)..1, tpow (s - 1) (c - x) * D 1 n Ω x = (s - 1).factorial * D 1 (n - s) Ω c := sorry

def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ x ∈ Icc (-T) T \ F, 0 < Φ x * ω.eval x

theorem cor_2_3 {n : ℕ} {T : ℝ} {ω : ℝ[X]} (hω : IsAdmissible n T ω) {Φ}
    (hΦ : IsCertificate n T ω Φ) {Ω} (hΩ : IsMirror n T ω Ω) : ∀ x ∈ Icc (-T) T, Ω x = 0 := sorry

/-! ## §3 -/

/-- hat function H_{a,b,c} -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

theorem hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := sorry
theorem hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry

theorem mirror_reflect {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (hn : Odd n)
    (h : IsMirror n 1 ω Ω) :
    IsMirror n 1 (-(ω.comp (-X))) (fun x => Ω (-x)) := sorry

/-- degree 3 key step: existence of the Lipschitz function `v = Ω''` (normalised: x₂ ≥ µ). -/
theorem exists_v {x₁ x₂ x₃ : ℝ} (h : -1 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1)
    (hμ : (x₁ + x₂ + x₃) / 3 ≤ x₂) :
    ∃ (m₁ m₂ : ℝ) (v : ℝ → ℝ), -- m₁ m₂ zeros of ω'
      (let μ := (x₁ + x₂ + x₃) / 3
       (∃ K, LipschitzWith K v) ∧ v ≠ 0 ∧
       v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
       ∫ x in (-1:ℝ)..μ, v x = 0 ∧ ∫ x in μ..1, v x = 0 ∧ ∫ x in (-1:ℝ)..1, (x - μ) * v x = 0 ∧
       MonotoneOn v (Icc (-1) x₁) ∧ AntitoneOn v (Icc x₁ x₂) ∧
       MonotoneOn v (Icc x₂ x₃) ∧ AntitoneOn v (Icc x₃ 1)) := sorry

theorem part_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {ω : ℝ[X]} (hω : IsAdmissible n 1 ω) :
    ∃ Ω, IsMirror n 1 ω Ω ∧ Ω ≠ 0 := sorry

/-! ## §4 -/

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40
def Φ₀ (t : ℝ) : ℝ := q t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)
def ω₀ : ℝ[X] := (X + 61) * (X - 11) * (X - 15) * (X - 35)

theorem ω₀_derivs :
    (derivative^[3] ω₀ = C 24 * X) ∧ (derivative^[2] ω₀ = C 12 * (X ^ 2 - C 441)) := sorry

theorem Φ₀_mem : Φ₀ ∈ S 4 ω₀ := sorry

theorem Φ₀_pieces :
    (∀ t ≤ -21, Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (∀ t, -21 ≤ t → t ≤ 0 → Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (∀ t, 0 ≤ t → t ≤ 21 → Φ₀ t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t, 21 ≤ t → Φ₀ t = q t) := sorry

theorem prop_4_1 : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) → 0 < Φ₀ t * ω₀.eval t := sorry

theorem Φ₀_ω₀_deriv :
    deriv Φ₀ (-61) = -7887 / 40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 ∧
    (derivative ω₀).eval (-61) = -525312 ∧ (derivative ω₀).eval 11 = 6912 ∧
    (derivative ω₀).eval 15 = -6080 ∧ (derivative ω₀).eval 35 = 46080 := sorry

theorem ω₀_only_zero_mirror {Ω} (h : IsMirror 4 64 ω₀ Ω) : ∀ x ∈ Icc (-64:ℝ) 64, Ω x = 0 := sorry

/-! ## §5 -/

/-- monic quartic with roots y -/
def ωy (y : Fin 4 → ℝ) : ℝ[X] := ∏ i, (X - C (y i))
def μy (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σy (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μy y) ^ 2) / 12)

def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (μy y + σy y - t) - κ * tpow 1 (μy y - σy y - t) + 249 * tpow 2 (μy y - t)

theorem Ψ_mem (y : Fin 4 → ℝ) (hy : StrictMono y) : Ψ y ∈ S 4 (ωy y) := sorry

/-- CORRECTION to the paper: Ψ_y must be corrected by the cubic interpolating -Ψ_y(y_i). -/
def corr (y : Fin 4 → ℝ) : ℝ[X] := sorry -- Lagrange.interpolate univ y (fun i => -Ψ y (y i))
def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t + (corr y).eval t

theorem corr_small : Filter.Tendsto (fun y => ⨆ t : Icc (-64:ℝ) 64, |(corr y).eval (t:ℝ)|) (nhds (fun i => (![-61,11,15,35] : Fin 4 → ℝ) i)) (nhds 0) := sorry -- sup norm on [-64,64]
theorem Φy_vanishes (y) (hy : StrictMono y) (i) : Φy y (y i) = 0 := sorry

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - ![-61,11,15,35] i| < ε) →
    IsCertificate 4 64 (ωy y) (Φy y) := sorry

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    (fun i => (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) i) ∈ U ∧
    (∀ x ∈ U, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1:ℝ) 1) ∧
      ∀ Ω, IsMirror 4 1 (ωy x) Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0) := sorry

end Mirror
