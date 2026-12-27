import Mathlib
open MeasureTheory Set Polynomial

namespace Mirror
noncomputable section

/-- monic polynomial with prescribed roots -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors on `(-T,T)` -/
def Roots (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]`, `(n-1)`-th derivative absolutely continuous. -/
def InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- k-th derivative on [-T,T] (a.e. meaning for k = n). -/
abbrev D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- Definition of a mirror (conditions (1.1), (1.2)). -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : InW T n Ω
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω x * (derivative^[s] ω).eval x
  sign_zero : ∀ᵐ x ∂volume, x ∈ Icc (-T) T →
    0 ≤ (-1 : ℝ) ^ n * D T n Ω x * ω.eval x

/-- Prop 2.1 -/
theorem prop_2_1 {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : Roots T x) {Ω : ℝ → ℝ}
    (hΩ : InW T n Ω) (hb : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0) :
    IsMirror T n (omega x) Ω ↔
      ((∀ᵐ y ∂volume, y ∈ Icc (-T) T → 0 ≤ (-1 : ℝ) ^ n * D T n Ω y * (omega x).eval y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-T) T,
         (derivative^[s] (omega x)).eval c = 0 → D T (n - s) Ω c = 0) := sorry

/-- truncated powers, with `u^0_+ = 1_{u>0}` -/
def tpow (u : ℝ) : ℕ → ℝ
  | 0 => if 0 < u then 1 else 0
  | k + 1 => (max u 0) ^ (k + 1)

/-- space S_ω (2.1) -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ k < n, f = fun t => t ^ k} ⊔
  Submodule.span ℝ {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
      f = fun t => tpow (c - t) (s - 1)}

theorem lemma_2_2 {T : ℝ} {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (h : IsMirror T n ω Ω)
    (Φ : ℝ → ℝ) (hΦ : Φ ∈ S n ω) : ∫ y in (-T)..T, Φ y * D T n Ω y = 0 := sorry

def IsCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ {y ∈ Icc (-T) T | ¬ 0 < Φ y * ω.eval y}.Finite

theorem cor_2_3 {T : ℝ} {n : ℕ} {ω : ℝ[X]} {Φ} (hΦ : IsCertificate T n ω Φ) {Ω}
    (h : IsMirror T n ω Ω) : ∀ x ∈ Icc (-T) T, Ω x = 0 := sorry

theorem part_a (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Roots 1 x) :
    ∃ Ω, IsMirror 1 n (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- scaling -/
theorem scaling {T : ℝ} (hT : 0 < T) {n} {x : Fin n → ℝ} {Ω} :
    IsMirror 1 n (omega x) Ω ↔
      IsMirror T n (omega (fun i => T * x i)) (fun t => Ω (t / T)) := sorry

/-- Section 4: the certificate. -/
def ω0 : ℝ[X] := omega ![(-61 : ℝ), 11, 15, 35]
def Φ0 (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * max (21 - t) 0
    - (171393 / 40) * max (-21 - t) 0 + 249 * (max (-t) 0) ^ 2

theorem Φ0_mem : Φ0 ∈ S 4 ω0 := sorry
theorem Φ0_sign (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (h : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Φ0 t * ω0.eval t := sorry

/-- Prop 5.1 -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - ![(-61:ℝ),11,15,35] i| < ε) →
    ∀ Ω, IsMirror 64 4 (omega y) Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

theorem part_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    (fun i => ![(-61:ℝ),11,15,35] i / 64) ∈ U ∧
    (∀ x ∈ U, Roots 1 x) ∧
    ∀ x ∈ U, ∀ Ω, IsMirror 1 4 (omega x) Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry
end
end Mirror
