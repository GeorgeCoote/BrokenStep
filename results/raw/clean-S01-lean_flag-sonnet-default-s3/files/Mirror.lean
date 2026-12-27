import Mathlib
open MeasureTheory Set Polynomial

namespace Mirror

/-- monic polynomial with prescribed roots -/
noncomputable def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- root vectors: strictly increasing, in (-T,T) -/
def Roots (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T}

/-- W^{n,1}(-T,T) -/
def IsW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- mirror on [-T,T] (n ≥ 1) -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : IsW n T Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                   iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  pos : ∀ s ∈ Finset.Icc 1 n, ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) x * (derivative^[s] ω).eval x
  pos0 : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) x * ω.eval x

/-- u_+^k with convention u_+^0 = 1_{u>0} -/
noncomputable def tpow (u : ℝ) (k : ℕ) : ℝ := if 0 < u then u ^ k else 0

/-- the space S_ω of (2.1) as a set of functions -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun x => p.eval x} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
         f = fun x => tpow (c - x) (s - 1)})

def IsCertificate (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  ∃ F : Set ℝ, F.Finite ∧ ∀ x ∈ Icc (-T) T \ F, 0 < Φ x * ω.eval x

/-! ## Section 2 -/
theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ Roots n 1) {Ω : ℝ → ℝ}
    (hW : IsW n 1 Ω) (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                   iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror n 1 (omega x) Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-1:ℝ) 1)),
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) y * (omega x).eval y) ∧
       ∀ s ∈ Finset.Icc 1 (n-1), ∀ c, (derivative^[s] (omega x)).eval c = 0 →
          iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := sorry

theorem lemma_2_2 {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Roots n 1) {Ω} 
    (h : IsMirror n 1 (omega x) Ω) (Φ) (hΦ : Φ ∈ S n (omega x)) :
    ∫ y in (-1:ℝ)..1, Φ y * iteratedDerivWithin n Ω (Icc (-1) 1) y = 0 := sorry

theorem cor_2_3 {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Roots n 1) {Φ} (hΦ : Φ ∈ S n (omega x))
    (hc : IsCertificate 1 (omega x) Φ) {Ω} (h : IsMirror n 1 (omega x) Ω) :
    ∀ y ∈ Icc (-1:ℝ) 1, Ω y = 0 := sorry

/-- scaling -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {ω : ℝ[X]} {Ω} :
    IsMirror n 1 ω Ω ↔ IsMirror n T (C (T ^ n) * ω.comp (C T⁻¹ * X)) (fun t => Ω (t / T)) := sorry

/-! ## Section 3 -/
theorem exists_mirror_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : x ∈ Roots n 1) : ∃ Ω, IsMirror n 1 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-! ## Section 4/5 -/
noncomputable def Φ0 (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * tpow (21 - t) 1 - (171393 / 40) * tpow (-21 - t) 1
    + 249 * tpow (-t) 2

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

theorem Φ0_mem : Φ0 ∈ S 4 (omega τ) := sorry
theorem Φ0_cert : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ0 t * (omega τ).eval t := sorry

theorem stability : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∃ Φ ∈ S 4 (omega y), IsCertificate 64 (omega y) Φ := sorry

theorem main_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ Roots 4 1 ∧
    (fun i => τ i / 64) ∈ U ∧
    ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (omega x) Ω → ∀ y ∈ Icc (-1:ℝ) 1, Ω y = 0 := sorry

end Mirror
