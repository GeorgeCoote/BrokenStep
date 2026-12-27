import Mathlib
open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace Heis
abbrev P := ℝ × ℝ × ℝ

/-- C^{1,α} on a set: C¹ with α-Hölder derivative. -/
def IsC1Alpha (α : ℝ≥0) (f : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 1 f s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) s

def IsC2Alpha (α : ℝ≥0) (f : P → ℝ) (s : Set P) : Prop :=
  ContDiffOn ℝ 2 f s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fun p => fderiv ℝ (fderiv ℝ f) p) s

/-- X₁, X₂ -/
noncomputable def X1v (p : P) : P := (1, 0, -p.2.1 / 2)
noncomputable def X2v (p : P) : P := (0, 1, p.1 / 2)
noncomputable def X1 (f : P → ℝ) (p : P) : ℝ := fderiv ℝ f p (X1v p)
noncomputable def X2 (f : P → ℝ) (p : P) : ℝ := fderiv ℝ f p (X2v p)
noncomputable def W (f : P → ℝ) (p : P) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- horizontal unit normal coefficients (ν = N₁X₁+N₂X₂) -/
noncomputable def Nf (f : P → ℝ) (p : P) : ℝ × ℝ := ((W f p)⁻¹ * X1 f p, (W f p)⁻¹ * X2 f p)
noncomputable def nu (f : P → ℝ) (p : P) : P :=
  (Nf f p).1 • X1v p + (Nf f p).2 • X2v p
noncomputable def Hcurv (f : P → ℝ) (p : P) : ℝ :=
  X1 (fun q => (Nf f q).1) p + X2 (fun q => (Nf f q).2) p

/-- embedded C^{2,α} surface with local defining functions -/
structure IsSurface (α : ℝ≥0) (S : Set P) : Prop where
  closed_local : ∀ p ∈ S, ∃ (U : Set P) (f : P → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2Alpha α f U ∧
    (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

def IsChar (S : Set P) (f : P → ℝ) : Set P := {p ∈ S | X1 f p = 0 ∧ X2 f p = 0}

/-- σ: a measure on S locally dominated by C·ℋ² (true for any smooth Riemannian surface measure). -/
def LocallyDominated (S : Set P) (σ : Measure P) : Prop :=
  ∀ p ∈ S, ∃ (C : ℝ≥0∞) (r : ℝ), 0 < r ∧ C ≠ ∞ ∧ σ.restrict (ball p r) ≤ C • (μH[2]).restrict (S ∩ ball p r)

/-- Theorem 1.1(a) -/
theorem thm_a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set P) (hS : IsSurface α S)
    (σ : Measure P) (hσ : LocallyDominated S σ) (hσS : σ Sᶜ = 0)
    (Hc : P → ℝ) (hH : ∀ p ∈ S, ∃ (U : Set P) (f : P → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2Alpha α f U ∧
        (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0} ∧
        ∀ q ∈ S ∩ U, ¬ (X1 f q = 0 ∧ X2 f q = 0) → Hc q = Hcurv f q ∨ Hc q = - Hcurv f q) :
    (∀ f U, IsOpen U → IsC2Alpha α f U → S ∩ U = {q ∈ U | f q = 0} → (∀ q ∈ U, fderiv ℝ f q ≠ 0) →
        σ (IsChar S f ∩ U) = 0) ∧
    ∀ p ∈ S, ∃ (C r₀ : ℝ), 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in S ∩ ball p r, ENNReal.ofReal |Hc q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- BV / W^{1,1} on an open set of ℝ² (distributional definitions; Mathlib has none). -/
def IsBV (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ (φ : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (∀ z, ‖φ z‖ ≤ 1) →
    |∫ z in Ω, u z * (fderiv ℝ (fun w => (φ w).1) z (1,0) + fderiv ℝ (fun w => (φ w).2) z (0,1))| ≤ M

def IsW11 (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : ℝ × ℝ → ℝ × ℝ, IntegrableOn g Ω ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, u z * fderiv ℝ φ z (1,0) = - ∫ z in Ω, (g z).1 * φ z ∧
      ∫ z in Ω, u z * fderiv ℝ φ z (0,1) = - ∫ z in Ω, (g z).2 * φ z

/-! planar normal form -/
noncomputable def Npl (b : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1^2 + b z^2).sqrt⁻¹ * z.1, (z.1^2 + b z^2).sqrt⁻¹ * b z)

noncomputable def Q (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r

/-- Lemma 4.1 -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr : 0 < r₀) (b : ℝ × ℝ → ℝ)
    (hb : IsC1Alpha α b (Q r₀)) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, z ≠ 0 → z.1 ≠ 0 ∨ b z ≠ 0 →
      ‖fderiv ℝ (fun w => (Npl b w).1) z‖ + ‖fderiv ℝ (fun w => (Npl b w).2) z‖ ≤
        C * (|b (0, z.2)| + |z.1|^(1+(α:ℝ)) + |z.1| * |deriv (fun y => b (0,y)) z.2|) /
          (z.1^2 + b (0,z.2)^2) := sorry

/-- Lemma 5.1 -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C, ∀ r ∈ Ioc 0 r₀, ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r^2 / h y ^2) ≤ C * r := sorry
end Heis
