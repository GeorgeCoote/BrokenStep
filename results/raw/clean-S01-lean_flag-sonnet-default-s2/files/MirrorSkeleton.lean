import Mathlib
open Polynomial MeasureTheory Set

noncomputable section
namespace MirrorPoly

/-- `W^{n,1}(-T,T)`. -/
def IsW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- Mirror of `ω` on `[-T,T]` (Definition in §1). -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem_W : IsW T n Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  ae_sign : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1:ℝ)^n * iteratedDerivWithin n Ω (Icc (-T) T) x * ω.eval x
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1:ℝ)^(n-s) * iteratedDerivWithin (n-s) Ω (Icc (-T) T) x * (derivative^[s] ω).eval x

/-- monic polynomial with prescribed roots -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors in `(-T,T)` -/
def Admissible (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `u_+^k` with the convention `u_+^0 = 1_{u>0}`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- the space `S_ω` of (2.1) -/
def Somega (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun x => x ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧ f = fun x => tpow (s-1) (c - x)})

def IsCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Somega n ω ∧ ∃ F : Finset ℝ, ∀ x ∈ Icc (-T) T, x ∉ F → 0 < Φ x * ω.eval x

theorem scaling {T : ℝ} (hT : 0 < T) {n : ℕ} (ω : ℝ[X]) (Ω : ℝ → ℝ) :
    IsMirror 1 n ω Ω ↔
    IsMirror T n (ω.comp (C T⁻¹ * X) * C (T ^ n)) (fun t => Ω (t / T)) := sorry

theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible 1 x) {Ω : ℝ → ℝ}
    (hW : IsW 1 n Ω)
    (h1 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror 1 n (rootPoly x) Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-1:ℝ) 1)),
          0 ≤ (-1:ℝ)^n * iteratedDerivWithin n Ω (Icc (-1) 1) y * (rootPoly x).eval y) ∧
       ∀ s c, 1 ≤ s → s ≤ n - 1 → (derivative^[s] (rootPoly x)).eval c = 0 →
          iteratedDerivWithin (n-s) Ω (Icc (-1) 1) c = 0) := sorry

theorem taylor_identity {n : ℕ} {Ω : ℝ → ℝ} (hW : IsW 1 n Ω) 
    (h1 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) :
    ∫ x in Icc (-1:ℝ) 1, tpow (s-1) (c - x) * iteratedDerivWithin n Ω (Icc (-1) 1) x
      = (s-1).factorial * iteratedDerivWithin (n-s) Ω (Icc (-1) 1) c := sorry

theorem lemma_2_2 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible 1 x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror 1 n (rootPoly x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Somega n (rootPoly x)) :
    ∫ y in Icc (-1:ℝ) 1, Φ y * iteratedDerivWithin n Ω (Icc (-1) 1) y = 0 := sorry

theorem cor_2_3 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible 1 x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate 1 n (rootPoly x) Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror 1 n (rootPoly x) Ω) :
    ∀ y ∈ Icc (-1:ℝ) 1, Ω y = 0 := sorry

/-- Theorem 1.1(a) -/
theorem part_a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ} (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 n (rootPoly x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- hat function -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := sorry
theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry

/-- degree 3: the key linear-functional step -/
theorem deg3_intermediate_value (M : (ℝ → ℝ) → ℝ) (B : Set (ℝ → ℝ)) (hB : Convex ℝ B)
    (hM : ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ t : ℝ, M (t • B₁ + (1 - t) • B₂) = t * M B₁ + (1 - t) * M B₂)
    {B' B'' : ℝ → ℝ} (h' : B' ∈ B) (h'' : B'' ∈ B) (p : 0 < M B') (q : M B'' < 0) :
    ∃ B₀ ∈ B, M B₀ = 0 := sorry

/-! ### Degree four -/
def ω₀ : ℝ[X] := (X + 61) * (X - 11) * (X - 15) * (X - 35)
def q₀ (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40
def Φ₀ (t : ℝ) : ℝ := q₀ t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

theorem ω₀_derivs : (derivative^[3] ω₀ = C 24 * X) ∧ (derivative^[2] ω₀ = C 12 * X ^ 2 - C 5292) := sorry
theorem Φ₀_mem : Φ₀ ∈ Somega 4 ω₀ := sorry
theorem Φ₀_pos : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) → 0 < Φ₀ t * ω₀.eval t := sorry
theorem Φ₀_deriv : deriv Φ₀ (-61) = -7887/40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 := sorry

/-- Prop 5.1 -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ,
    (∀ i, |y i - ![(-61:ℝ), 11, 15, 35] i| < ε) →
    ∀ Ω, IsMirror 64 4 (rootPoly y) Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

/-- Theorem 1.1(b) -/
theorem part_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (∀ y ∈ U, Admissible 1 y) ∧
    (fun i => ![(-61/64:ℝ), 11/64, 15/64, 35/64] i) ∈ U ∧
    ∀ y ∈ U, ∀ Ω, IsMirror 1 4 (rootPoly y) Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry
end MirrorPoly
