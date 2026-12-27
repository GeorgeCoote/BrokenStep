import Mathlib
open MeasureTheory Set

namespace HeisenbergCurvature

/-- points of H ≅ ℝ³ as `ℝ × ℝ × ℝ`; planar points as `ℝ × ℝ`. -/
abbrev H3 := ℝ × ℝ × ℝ
abbrev P := ℝ × ℝ

/-- X₁ = ∂x − (y/2)∂t , X₂ = ∂y + (x/2)∂t as vectors at a point -/
noncomputable def X1 (p : H3) : H3 := (1, 0, -p.2.1 / 2)
noncomputable def X2 (p : H3) : H3 := (0, 1, p.1 / 2)

/-- `f` is C^{2,α} on `U`: C² with Hölder-α second derivatives (locally). -/
def IsC2Alpha (α : NNReal) (f : H3 → ℝ) (U : Set H3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ p ∈ U, ∃ V ∈ nhds p, ∃ K : NNReal,
    HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) V

/-- horizontal derivatives and horizontal gradient length -/
noncomputable def Xf (i : Fin 2) (f : H3 → ℝ) (p : H3) : ℝ :=
  fderiv ℝ f p (if i = 0 then X1 p else X2 p)
noncomputable def W (f : H3 → ℝ) (p : H3) : ℝ :=
  Real.sqrt (Xf 0 f p ^ 2 + Xf 1 f p ^ 2)

/-- horizontal unit normal as a vector of ℝ³ -/
noncomputable def nu (f : H3 → ℝ) (p : H3) : H3 :=
  (Xf 0 f p / W f p) • X1 p + (Xf 1 f p / W f p) • X2 p

/-- horizontal mean curvature (1.2) -/
noncomputable def hmc (f : H3 → ℝ) (p : H3) : ℝ :=
  fderiv ℝ (fun q => Xf 0 f q / W f q) p (X1 p) +
  fderiv ℝ (fun q => Xf 1 f q / W f q) p (X2 p)

/-- `S` is an embedded C^{2,α} surface without boundary, with local defining functions. -/
structure IsSurface (α : NNReal) (S : Set H3) : Prop where
  loc : ∀ p ∈ S, ∃ U : Set H3, IsOpen U ∧ p ∈ U ∧ ∃ f : H3 → ℝ,
    IsC2Alpha α f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- characteristic points: horizontal gradient of a local defining function vanishes -/
def charSet (S : Set H3) : Set H3 :=
  {p ∈ S | ∃ U ∈ nhds p, ∃ f : H3 → ℝ, (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧
     S ∩ U = {q ∈ U | f q = 0} ∧ Xf 0 f p = 0 ∧ Xf 1 f p = 0}

/-- Surface measures of smooth Riemannian metrics are locally two-sided comparable to H². -/
def IsSmoothSurfaceMeasure (S : Set H3) (σ : Measure H3) : Prop :=
  ∀ p ∈ S, ∃ U ∈ nhds p, ∃ c C : NNReal, 0 < c ∧
    (c : ENNReal) • (μH[2] : Measure H3).restrict (S ∩ U) ≤ σ.restrict (S ∩ U) ∧
    σ.restrict (S ∩ U) ≤ (C : ENNReal) • (μH[2] : Measure H3).restrict (S ∩ U)

/-! ### BV / Sobolev on open sets of ℝ² (not in Mathlib for several variables) -/

/-- distributional derivative in direction `i` of `u : P → ℝ` is the L¹ function `g` -/
def HasWeakDerivL1 (Ω : Set P) (u g : P → ℝ) (i : Fin 2) : Prop :=
  IntegrableOn u Ω ∧ IntegrableOn g Ω ∧ ∀ φ : P → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ z in Ω, u z * fderiv ℝ φ z (if i = 0 then (1,0) else (0,1)) = - ∫ z in Ω, g z * φ z

def IsW11 (Ω : Set P) (u : P → ℝ) : Prop := ∀ i, ∃ g, HasWeakDerivL1 Ω u g i

/-- total variation bound: sup over test fields |ψ| ≤ 1 of ∫ u div ψ -/
def IsBV (Ω : Set P) (u : P → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ ψ : P → P, ContDiff ℝ ⊤ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω → (∀ z, (ψ z).1 ^ 2 + (ψ z).2 ^ 2 ≤ 1) →
    ∫ z in Ω, u z * (fderiv ℝ (fun w => (ψ w).1) z (1,0) + fderiv ℝ (fun w => (ψ w).2) z (0,1)) ≤ M


/-! ### Planar reduction and the main steps -/
noncomputable def pdx (F : P → ℝ) (z : P) : ℝ := fderiv ℝ F z (1, 0)
noncomputable def pdy (F : P → ℝ) (z : P) : ℝ := fderiv ℝ F z (0, 1)

/-- V = (-g_x - y/2, -g_y + x/2) -/
noncomputable def Vfield (g : P → ℝ) (z : P) : P := (-pdx g z - z.2/2, -pdy g z + z.1/2)
/-- N = V/|V| -/
noncomputable def Nfield (V : P → P) (z : P) : P := (Real.sqrt ((V z).1^2 + (V z).2^2))⁻¹ • V z
/-- Frobenius norm of DN -/
noncomputable def frob (N : P → P) (z : P) : ℝ :=
  Real.sqrt (pdx (fun w => (N w).1) z ^ 2 + pdx (fun w => (N w).2) z ^ 2 +
             pdy (fun w => (N w).1) z ^ 2 + pdy (fun w => (N w).2) z ^ 2)

/-- (2.3) -/
theorem V_curl (g : P → ℝ) (hg : ContDiff ℝ 2 g) (z : P) :
    pdx (fun w => (Vfield g w).2) z - pdy (fun w => (Vfield g w).1) z = 1 := by sorry

/-- Lemma 3.1 (normal form) -/
theorem normal_form (V : P → P) (r : ℝ → ℝ) (α : NNReal) (hα : 0 < α)
    (hV : ContDiffAt ℝ 1 V 0) (hH : ∃ K, HolderOnWith K α (fderiv ℝ V) (Metric.ball 0 1))
    (h0 : V 0 = 0) (hcurl : ∀ z, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1) :
    ∃ (Φ : P ≃ₜ P) (R : P →L[ℝ] P) (b : P → ℝ) (Ω : Set P), IsOpen Ω ∧ (0:P) ∈ Ω ∧
      (∀ z ∈ Ω, R (V z) = ((Φ z).1, b (Φ z))) ∧ b 0 = 0 ∧ True := by sorry

/-- Lemma 4.1 : pointwise bound -/
theorem pointwise_bound (b : P → ℝ) (α : NNReal) (hα : 0 < α) (r0 L K : ℝ)
    (hb : ContDiffOn ℝ 1 b (Metric.ball (0:P) r0))
    (hL : ∀ z ∈ Metric.ball (0:P) r0, |pdx b z| ≤ L ∧ |pdy b z| ≤ L)
    (hK : HolderOnWith (Real.toNNReal K) α (pdx b) (Metric.ball 0 r0) ∧
          HolderOnWith (Real.toNNReal K) α (pdy b) (Metric.ball 0 r0)) :
    ∃ C : ℝ, ∀ z ∈ Metric.ball (0:P) r0, z ≠ 0 → (z.1, b z) ≠ 0 →
      frob (Nfield fun w => (w.1, b w)) z ≤
        C * (|b (0, z.2)| + |z.1| ^ (1 + (α:ℝ)) + |z.1| * |pdy b (0, z.2)|) / (z.1^2 + b (0, z.2)^2) := by sorry

/-- Lemma 5.1 : the logarithmic integral -/
theorem log_integral (h : ℝ → ℝ) (α : NNReal) (hα : 0 < α) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc (-r0) r0)) (hK : ∃ K, HolderOnWith K α (deriv h) (Icc (-r0) r0))
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r^2 / h y ^ 2) ≤ C * r := by sorry

/-- (5.4) -/
theorem frob_integral_bound (b : P → ℝ) (α : NNReal) (hα : 0 < α) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    (hb : ContDiffOn ℝ 1 b (Metric.ball (0:P) (2*r0))) (hb0 : b 0 = 0)
    (hK : ∃ K, HolderOnWith K α (pdx b) (Metric.ball 0 (2*r0)) ∧ HolderOnWith K α (pdy b) (Metric.ball 0 (2*r0))) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫ z in Ioo (-r) r ×ˢ Ioo (-r) r, frob (Nfield fun w => (w.1, b w)) z ≤ C * r := by sorry

/-- Proposition 7.1, in the form actually needed (no appeal to AFP §3.8 required) -/
theorem prop71 (b : P → ℝ) (α : NNReal) (hα : 0 < α) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    (hb : ContDiffOn ℝ 1 b (Metric.ball (0:P) (2*r0))) (hb0 : b 0 = 0)
    (hK : ∃ K, HolderOnWith K α (pdx b) (Metric.ball 0 (2*r0)) ∧ HolderOnWith K α (pdy b) (Metric.ball 0 (2*r0))) :
    let N := Nfield fun w => (w.1, b w)
    let E : Set ℝ := {y | b (0, y) = 0}
    let Q := Ioo (-r0) r0 ×ˢ Ioo (-r0) r0
    IsBV Q (fun z => (N z).1) ∧ IsBV Q (fun z => (N z).2) ∧
    (IsW11 Q (fun z => (N z).1) ∧ IsW11 Q (fun z => (N z).2) ↔
      volume (E ∩ Ioo (-r0) r0) = 0) := by sorry

/-- Theorem 1.1(a) -/
theorem thm_a (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set H3) (hS : IsSurface α S)
    (σ : Measure H3) (hσ : IsSmoothSurfaceMeasure S σ) :
    σ (charSet S) = 0 ∧ ∀ p ∈ S, ∃ (U : Set H3) (f : H3 → ℝ), IsOpen U ∧ p ∈ U ∧
      IsC2Alpha α f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0} ∧
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ q in S ∩ Metric.ball p r, ‖hmc f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by sorry

/-- Theorem 1.1(b), in a graph chart `(x,y) ↦ (x,y,g(x,y))` around a point -/
theorem thm_b_chart (g : P → ℝ) (Ω : Set P) (hΩ : IsOpen Ω) (α : NNReal) (hα : 0 < α)
    (hg : ContDiffOn ℝ 2 g Ω) (hgH : ∀ z ∈ Ω, ∃ V ∈ nhds z, ∃ K : NNReal,
       HolderOnWith K α (fderiv ℝ (fderiv ℝ g)) V) :
    let N := Nfield (Vfield g)
    let Char : Set P := {z | Vfield g z = 0}
    (∀ z ∈ Ω, ∃ V ∈ nhds z, IsBV V (fun w => (N w).1) ∧ IsBV V (fun w => (N w).2)) ∧
    ((∀ z ∈ Ω, ∃ V ∈ nhds z, IsW11 V (fun w => (N w).1) ∧ IsW11 V (fun w => (N w).2)) ↔
      μH[1] (Char ∩ Ω) = 0) := by sorry

end HeisenbergCurvature
