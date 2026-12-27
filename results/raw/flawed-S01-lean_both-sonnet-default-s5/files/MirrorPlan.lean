import Mathlib
open Set MeasureTheory Polynomial

noncomputable section
namespace Mirror

/-- `Ω ∈ W^{n,1}(-T,T)` (n ≥ 1): C^{n-1} on [-T,T], with (n-1)-th derivative absolutely continuous. -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- the a.e.-defined n-th derivative of `Ω ∈ W^{n,1}` -/
def dn (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : ℝ → ℝ :=
  deriv (iteratedDerivWithin (n - 1) Ω (Icc (-T) T))

/-- Mirror of a monic polynomial `ω` on `[-T,T]` (Definition, §1). -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : InW n T Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  /-- s = 0, almost everywhere -/
  ae0 : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
          0 ≤ (-1 : ℝ) ^ n * dn n T Ω x * ω.eval x
  /-- 1 ≤ s ≤ n, everywhere -/
  pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
          0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) x
              * (derivative^[s] ω).eval x

/-- "ω is monic of degree n with n distinct roots in (-T,T)". -/
structure GoodPoly (n : ℕ) (T : ℝ) (ω : ℝ[X]) : Prop where
  monic : ω.Monic
  deg : ω.natDegree = n
  roots : ω.roots.Nodup ∧ ω.roots.card = n ∧ ∀ r ∈ ω.roots, r ∈ Ioo (-T) T

/-- monic polynomial with prescribed roots -/
def polyOf (y : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (y i))

/-- Zero-th: truncated powers, with the convention u_+^0 = 1_{u>0}. -/
def tp (k : ℕ) (u : ℝ) : ℝ := if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- The space S_ω of (2.1). -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  (Submodule.span ℝ {f | ∃ p : ℝ[X], p.natDegree < n ∧ f = fun x => p.eval x}) ⊔
  Submodule.span ℝ {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
                      f = fun x => tp (s - 1) (c - x)}

/-- Certificate (after Cor 2.3). -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ x ∈ Icc (-T) T \ F, 0 < Φ x * ω.eval x

/-! ### Section 1: scaling -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {ω : ℝ[X]} {Ω : ℝ → ℝ}
    (h : IsMirror n 1 ω Ω) :
    IsMirror n T (T ^ n • ω.comp (C T⁻¹ * X)) (fun t => Ω (t / T)) := sorry

/-! ### Section 2 -/
/-- Rolle: derivatives of ω have simple, interlacing zeros. -/
theorem rolle_interlace {n : ℕ} {ω : ℝ[X]} (h : GoodPoly n 1 ω) {s : ℕ} (hs : s < n) :
    (derivative^[s] ω).roots.Nodup ∧ (derivative^[s] ω).roots.card = n - s ∧
    ∀ r ∈ (derivative^[s] ω).roots, r ∈ Ioo (-1 : ℝ) 1 := sorry

theorem prop_2_1 {n : ℕ} {ω : ℝ[X]} (hω : GoodPoly n 1 ω) {Ω : ℝ → ℝ}
    (hW : InW n 1 Ω) (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                                    iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror n 1 ω Ω ↔
      ((∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1 : ℝ) ^ n * dn n 1 Ω x * ω.eval x) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] ω).eval c = 0 →
          iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := sorry

/-- (2.2) -/
theorem taylor_identity {n : ℕ} {Ω : ℝ → ℝ} (hW : InW n 1 Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ x in (-1 : ℝ)..1, tp (s - 1) (c - x) * dn n 1 Ω x
      = (s - 1).factorial * iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c := sorry

theorem lemma_2_2 {n : ℕ} {ω : ℝ[X]} (hω : GoodPoly n 1 ω) {Ω : ℝ → ℝ}
    (h : IsMirror n 1 ω Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S n ω) :
    ∫ x in (-1 : ℝ)..1, Φ x * dn n 1 Ω x = 0 := sorry

theorem cor_2_3 {n : ℕ} {ω : ℝ[X]} (hω : GoodPoly n 1 ω) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n 1 ω Φ) {Ω : ℝ → ℝ} (h : IsMirror n 1 ω Ω) : Ω = 0 := sorry
-- (Ω = 0 on [-1,1]; state as `∀ x ∈ Icc (-1) 1, Ω x = 0` in the real file.)

/-! ### Section 3: n ≤ 3 -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ b then max 0 ((x - a) / (b - a)) else max 0 ((c - x) / (c - b))

theorem hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := sorry
theorem hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry

theorem reflect_mirror {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (h : IsMirror n 1 ω Ω) :
    IsMirror n 1 (C ((-1 : ℝ) ^ n) * ω.comp (-X)) (fun x => Ω (-x)) := sorry

theorem deg1 {ω : ℝ[X]} (h : GoodPoly 1 1 ω) : ∃ Ω, IsMirror 1 1 ω Ω ∧ ∃ x ∈ Icc (-1:ℝ) 1, Ω x ≠ 0 := sorry
theorem deg2 {ω : ℝ[X]} (h : GoodPoly 2 1 ω) : ∃ Ω, IsMirror 2 1 ω Ω ∧ ∃ x ∈ Icc (-1:ℝ) 1, Ω x ≠ 0 := sorry

/-- Degree 3, key lemma: existence of the Lipschitz function `v = Ω''` (3.3)–(3.4). -/
theorem deg3_v {x₁ x₂ x₃ : ℝ} (h : -1 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1)
    (hμ : (x₁ + x₂ + x₃) / 3 ≤ x₂) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ x, v x ≠ 0) ∧
      let μ := (x₁ + x₂ + x₃) / 3
      let σ := Real.sqrt (((x₁-μ)^2 + (x₂-μ)^2 + (x₃-μ)^2) / 6)  -- ω' = 3((x-μ)^2-σ^2)
      v (-1) = 0 ∧ v (μ - σ) = 0 ∧ v (μ + σ) = 0 ∧ v 1 = 0 ∧
      ∫ x in (-1:ℝ)..μ, v x = 0 ∧ ∫ x in μ..1, v x = 0 ∧ ∫ x in (-1:ℝ)..1, (x - μ) * v x = 0 ∧
      MonotoneOn v (Icc (-1) x₁) ∧ AntitoneOn v (Icc x₁ x₂) ∧
      MonotoneOn v (Icc x₂ x₃) ∧ AntitoneOn v (Icc x₃ 1) := sorry

theorem theorem_1_1_a {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) {ω : ℝ[X]} (h : GoodPoly n 1 ω) :
    ∃ Ω, IsMirror n 1 ω Ω ∧ ∃ x ∈ Icc (-1:ℝ) 1, Ω x ≠ 0 := sorry

/-! ### Section 4: certificate -/
def q4 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40
def Φ₀ (t : ℝ) : ℝ := q4 t + 1440 * tp 1 (21 - t) - κ * tp 1 (-21 - t) + 249 * tp 2 (-t)
def ω₀ : ℝ[X] := (X + C 61) * (X - C 11) * (X - C 15) * (X - C 35)

theorem Φ₀_mem : Φ₀ ∈ S 4 ω₀ := sorry   -- via (4.1): ω₀'' = 12 (X²-21²), ω₀''' = 24 X
theorem Φ₀_pos : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ₀ t * ω₀.eval t := sorry         -- piecewise (4.4); convexity on [-21,0]
theorem Φ₀_no_mirror {Ω : ℝ → ℝ} (h : IsMirror 4 64 ω₀ Ω) : ∀ x ∈ Icc (-64:ℝ) 64, Ω x = 0 := sorry

/-! ### Section 5: stability -/
def μ4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σ4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ4 y) ^ 2) / 12)
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q4 t + 1440 * tp 1 (μ4 y + σ4 y - t) - κ * tp 1 (μ4 y - σ4 y - t) + 249 * tp 2 (μ4 y - t)

theorem quartic_derivs (y : Fin 4 → ℝ) :
    derivative^[2] (polyOf y) = C 12 * ((X - C (μ4 y)) ^ 2 - C (σ4 y ^ 2)) ∧
    derivative^[3] (polyOf y) = C 24 * (X - C (μ4 y)) := sorry

/-- CORRECTED Prop 5.1: Ψ_y must be corrected by the cubic r_y interpolating Ψ_y at the y_i. -/
def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (Lagrange.interpolate Finset.univ y (Ψ y ∘ y)).eval t

theorem Φy_vanish (y : Fin 4 → ℝ) (hy : Function.Injective y) (i) : Φy y (y i) = 0 := sorry
theorem Φy_mem (y : Fin 4 → ℝ) (hy : Function.Injective y) : Φy y ∈ S 4 (polyOf y) := sorry
theorem Φy_tendsto : Filter.Tendsto (fun y => ⨆ t : Icc (-64:ℝ) 64, |Φy y t - Φ₀ t|)
    (nhds ![-61, 11, 15, 35]) (nhds 0) := sorry   -- also for derivatives on J_i

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - ![-61, 11, 15, 35] i| < ε) →
    ∀ Ω, IsMirror 4 64 (polyOf y) Ω → ∀ x ∈ Icc (-64:ℝ) 64, Ω x = 0 := sorry

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    ![(-61/64 : ℝ), 11/64, 15/64, 35/64] ∈ U ∧
    (∀ x ∈ U, StrictMono x ∧ ∀ i, x i ∈ Ioo (-1 : ℝ) 1) ∧
    ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (polyOf x) Ω → ∀ z ∈ Icc (-1:ℝ) 1, Ω z = 0 := sorry

end Mirror
