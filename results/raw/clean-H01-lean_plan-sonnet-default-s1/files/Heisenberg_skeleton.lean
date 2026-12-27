import Mathlib
open MeasureTheory Metric Set NNReal
noncomputable section
namespace Heis

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- C^{1,α}: C¹ with α-Hölder derivative, locally. -/
def IsC1Hold {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : NNReal) (f : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, ∃ U ∈ nhdsWithin x s, ∃ K : NNReal,
    HolderOnWith K α (fderiv ℝ f) U
-- (α is better taken as `NNReal`; `HolderOnWith` wants `C r : ℝ≥0`.)

/-- C^{2,α}: C² with C^{1,α} derivative. -/
def IsC2Hold (α : NNReal) (f : E3 → ℝ) (s : Set E3) : Prop :=
  ContDiffOn ℝ 2 f s ∧ ∀ x ∈ s, ∃ U ∈ nhdsWithin x s, ∃ K : NNReal,
    HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) U

/-- Heisenberg vector fields X₁ = ∂x - y/2 ∂t, X₂ = ∂y + x/2 ∂t on ℝ³ (coords x,y,t). -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (EuclideanSpace.single 0 1)
  - p 1 / 2 * fderiv ℝ f p (EuclideanSpace.single 2 1)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (EuclideanSpace.single 1 1)
  + p 0 / 2 * fderiv ℝ f p (EuclideanSpace.single 2 1)

def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal unit normal, as a map to ℝ³ (components along X₁, X₂ in ℝ³ coordinates). -/
def nu (f : E3 → ℝ) (p : E3) : ℝ × ℝ := (X1 f p / W f p, X2 f p / W f p)
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (fun q => X1 f q / W f q) p (EuclideanSpace.single 0 1) - p 1 / 2 *
    fderiv ℝ (fun q => X1 f q / W f q) p (EuclideanSpace.single 2 1) +
  fderiv ℝ (fun q => X2 f q / W f q) p (EuclideanSpace.single 1 1) + p 0 / 2 *
    fderiv ℝ (fun q => X2 f q / W f q) p (EuclideanSpace.single 2 1)

/-- Embedded C^{2,α} surface (no boundary), given by local defining functions. -/
structure Surf (α : NNReal) (S : Set E3) : Prop where
  loc : ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2Hold α f U ∧
    (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- Characteristic set relative to a defining function f. -/
def charSet (f : E3 → ℝ) (U : Set E3) : Set E3 := {p ∈ U | f p = 0 ∧ W f p = 0}

/-- Surface measure: Euclidean 2-dim Hausdorff measure restricted to S.
 (A smooth Riemannian metric changes it by a locally bounded, locally bounded-below density;
  we take σ to be any measure with such comparison.) -/
def IsSurfMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  ∀ p ∈ S, ∃ r > 0, ∃ c : ℝ≥0, 0 < c ∧
    (σ.restrict (ball p r) ≤ c • (μH[2]).restrict (S ∩ ball p r)) ∧ σ (Sᶜ ∩ ball p r) = 0 ∧
    ((μH[2]).restrict (S ∩ ball p r) ≤ c • σ.restrict (ball p r))

/-! ### Reduction (§2): planar field -/
def V (g : E2 → ℝ) (z : E2) : ℝ × ℝ :=
  (-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2,
   -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2)

theorem V_curl (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (z : E2) :
    -- ∂x V₂ - ∂y V₁ = 1
    True := by trivial   -- state with `deriv` of components, uses symmetry of 2nd derivative
    -- Mathlib: `ContDiffAt.isSymmSndFDerivAt`

/-! ### Normal form (§3) -/
theorem normal_form (α : NNReal) (hα : 0 < α) (V : E2 → ℝ × ℝ) (hV : IsC1Hold α V univ) -- local
    (h0 : V 0 = 0) (hcurl : True /- ∂x V₂ - ∂y V₁ = 1 -/) :
    ∃ (Ω : Set E2) (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : E2 ≃ₜ E2) (b : E2 → ℝ),
      IsOpen Ω ∧ (0:E2) ∈ Ω ∧ Φ 0 = 0 ∧ True /- Φ is C^{1,α}, DΦ, DΦ⁻¹ bounded -/ ∧
      b 0 = 0 ∧ ∀ z ∈ Ω, ∃ w, w = Φ z ∧ R.toLinearEquiv (0) = 0 ∧ True /- R V z = (w 0, b w) -/ := by
  sorry

/-! ### Pointwise bound (§4) -/
def Nfield (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ × ℝ :=
  (x / Real.sqrt (x^2 + b x y ^2), b x y / Real.sqrt (x^2 + b x y ^2))

/-- Lemma 4.1 : |DN| ≤ C (|h| + |x|^{1+α} + |x||h'|)/(x²+h²) off {V=0}. -/
theorem pointwise_bound (α : NNReal) (hα : 0 < α) (b : ℝ → ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb : True /- b ∈ C^{1,α}(Q_{r₀}) -/) :
    ∃ C : ℝ, ∀ x y, |x| < r₀ → |y| < r₀ → (x ≠ 0 ∨ b 0 y ≠ 0) →
      True /- ‖D(Nfield b)(x,y)‖ ≤ C * (|b 0 y| + |x|^(1+α) + |x| * |deriv (b 0) y|) / (x^2 + b 0 y ^2) -/ := by
  sorry

/-! ### Log integral (§5) -/
theorem log_integral (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hhol : HolderOnWith 1 α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r^2 / (h y)^2) ≤ C * r := by
  sorry
-- Sub-lemmas: Hölder (`MeasureTheory.integral_mul_le_Lp_mul_Lq`), change of variables
-- (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`) on each monotone interval Ij,
-- decomposition of open sets in ℝ into countably many intervals (`IsOpen.exists_...`/`TopologicalSpace`
-- : `Set.Countable`, `IsOpen.iUnion_Ioo`/ `exists_countable_ordConnectedComponent`), `L^p` scaling by `integral_comp_mul_left_Ioi`.

theorem DN_integral_bound (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (b : ℝ → ℝ → ℝ) (r₀ : ℝ) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      True /- ∫ over Q_r of ‖D (Nfield b)‖ ≤ C r -/ := by sorry

/-! ### BV structure (§7) -/
/-- BV on an open set of ℝ²: the distributional derivative is bounded against C¹_c test fields. -/
def IsBVOn (u : E2 → ℝ) (Ω : Set E2) : Prop :=
  ∃ M : ℝ, ∀ (φ : E2 → E2), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ z, ‖φ z‖ ≤ 1) →
    |∫ z in Ω, u z * (LinearMap.trace ℝ E2 (fderiv ℝ φ z).toLinearMap)| ≤ M

/-- W^{1,1} on Ω: exists weak gradient in L¹. -/
def IsW11On (u : E2 → ℝ) (Ω : Set E2) : Prop :=
  ∃ G : E2 → E2, IntegrableOn G Ω ∧ ∀ (φ : E2 → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin 2, ∫ z in Ω, u z * fderiv ℝ φ z (EuclideanSpace.single i 1) = -∫ z in Ω, G z i * φ z

/-- Prop 7.1 (jump formula) – the key structural statement, for N = (x,b)/|(x,b)|. -/
theorem prop71 (α : NNReal) (hα : 0 < α) (b : ℝ → ℝ → ℝ) (r₀ : ℝ) (hr : 0 < r₀)
    (hb : True /- C^{1,α}(Q_{r₀}) -/) :
    (∀ i : Fin 2, IsBVOn (fun z : E2 => (if i = 0 then (Nfield b (z 0) (z 1)).1 else (Nfield b (z 0) (z 1)).2))
        (Metric.ball 0 r₀)) ∧
    -- distributional derivative = classical part + jump on {0}×E:  (statement via integration by parts:)
    True := by sorry

/-- Characteristic zero set: `E = {y | b 0 y = 0}`; W^{1,1} iff `volume E = 0`. -/
theorem W11_iff (b : ℝ → ℝ → ℝ) (r₀ : ℝ) :
    True /- N ∈ W^{1,1}(Q_r) ↔ volume {y ∈ Ioo (-r) r | b 0 y = 0} = 0 -/ := by sorry

/-! ### Main theorem -/
theorem main_a (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : Surf α S) (σ : Measure E3)
    (hσ : IsSurfMeasure S σ) (f : E3 → ℝ) (U : Set E3) (hU : IsOpen U) (hf : IsC2Hold α f U)
    (hfS : S ∩ U = {q ∈ U | f q = 0}) (hf' : ∀ q ∈ U, fderiv ℝ f q ≠ 0) :
    σ (charSet f U) = 0 ∧ LocallyIntegrableOn (Hcurv f) (S ∩ U) (σ.restrict S) ∧
    ∀ p ∈ S ∩ U, ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r, 0 < r → r < r_p →
      ∫ q in S ∩ ball p r, |Hcurv f q| ∂σ ≤ C * r := by
  sorry

/-- (b): `nu` has locally BV components, and W^{1,1} iff 𝓗¹(C(S) ∩ U)=0. -/
theorem main_b (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (f : E3 → ℝ) (U : Set E3) (hU : IsOpen U)
    (hf : IsC2Hold α f U) (hf' : ∀ q ∈ U, fderiv ℝ f q ≠ 0) :
    True /- ν ∈ BV_loc(S∩U;ℝ³)  -/ ∧
    (True /- ν ∈ W^{1,1}_loc(S∩U) -/ ↔ μH[1] (charSet f U) = 0) := by
  sorry

end Heis
