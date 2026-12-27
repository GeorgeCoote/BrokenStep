import Mathlib
open MeasureTheory Set Filter Topology
open scoped NNReal

namespace HeisCurv

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Heisenberg vector fields and horizontal quantities -/
noncomputable def X1v (p : E3) : E3 :=
  EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1
noncomputable def X2v (p : E3) : E3 :=
  EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1
noncomputable def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1v p)
noncomputable def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2v p)
noncomputable def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal mean curvature (junk value where `W = 0`) -/
noncomputable def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p
/-- horizontal unit normal as a vector of `ℝ³` -/
noncomputable def nu (f : E3 → ℝ) (p : E3) : E3 :=
  (1 / W f p) • (X1 f p • X1v p + X2 f p • X2v p)

/-! ### Hölder classes, surfaces -/
def IsC1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) (u : E → F) : Prop :=
  ContDiffOn ℝ 1 u U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ u) U
def IsC2Alpha (α : ℝ≥0) (U : Set E3) (f : E3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) U

/-- `S` is an embedded `C^{2,α}` surface (without boundary) given locally by defining functions. -/
structure IsSurface (α : ℝ≥0) (S : Set E3) : Prop where
  loc : ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2Alpha α U f ∧
    (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- characteristic points: `T_pS = D_p`, i.e. the horizontal gradient of a defining function vanishes -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | ∀ (U : Set E3) (f : E3 → ℝ), IsOpen U → p ∈ U → (∀ q ∈ U, fderiv ℝ f q ≠ 0) →
      S ∩ U = {q ∈ U | f q = 0} → W f p = 0}

/-- Riemannian surface measure for the Euclidean metric (other smooth metrics: see `sigma_comparable`) -/
noncomputable def sigma (S : Set E3) : Measure E3 := (μH[2]).restrict S

/-! ### BV and Sobolev spaces on planar domains, via test functions (not in Mathlib) -/
def IsTest (Ω : Set E2) (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
noncomputable def pd (i : Fin 2) (φ : E2 → ℝ) (x : E2) : ℝ := fderiv ℝ φ x (EuclideanSpace.single i 1)

def IsBVScalar (Ω : Set E2) (u : E2 → ℝ) : Prop :=
  IsOpen Ω ∧ IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ φ, IsTest Ω φ → ∀ i : Fin 2,
    |∫ x, u x * pd i φ x| ≤ M * ⨆ x, |φ x|
def IsW11Scalar (Ω : Set E2) (u : E2 → ℝ) : Prop :=
  IsOpen Ω ∧ IntegrableOn u Ω ∧ ∀ i : Fin 2, ∃ g : E2 → ℝ, IntegrableOn g Ω ∧
    ∀ φ, IsTest Ω φ → ∫ x, u x * pd i φ x = - ∫ x, g x * φ x

/-- local `BV`/`W^{1,1}` for a map `u : S → ℝ³` using `C²` parametrisations of `S`. -/
def LocBV (S : Set E3) (u : E3 → E3) : Prop :=
  ∀ p ∈ S, ∃ (Ω : Set E2) (ψ : E2 → E3), IsOpen Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧
    (∃ x ∈ Ω, ψ x = p) ∧ (∀ x ∈ Ω, ψ x ∈ S) ∧ (∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)) ∧
    (∃ V, IsOpen V ∧ p ∈ V ∧ V ∩ S ⊆ ψ '' Ω) ∧
    ∀ j : Fin 3, IsBVScalar Ω (fun x => u (ψ x) j)
def LocW11 (S : Set E3) (u : E3 → E3) : Prop :=
  ∀ p ∈ S, ∃ (Ω : Set E2) (ψ : E2 → E3), IsOpen Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧
    (∃ x ∈ Ω, ψ x = p) ∧ (∀ x ∈ Ω, ψ x ∈ S) ∧ (∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)) ∧
    (∃ V, IsOpen V ∧ p ∈ V ∧ V ∩ S ⊆ ψ '' Ω) ∧
    ∀ j : Fin 3, IsW11Scalar Ω (fun x => u (ψ x) j)


/-! ### Planar normal form -/
/-- `N = V/|V|` for `V = (x, b(x,y))` -/
noncomputable def Vnf (b : E2 → ℝ) (z : E2) : E2 := !₂[z 0, b z]
noncomputable def Nnf (b : E2 → ℝ) (z : E2) : E2 := (‖Vnf b z‖⁻¹) • Vnf b z
noncomputable def hTrace (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]
def zeroSet (h : ℝ → ℝ) : Set ℝ := {y | h y = 0}

/-- Lemma 3.1 (normal form). `V : E2 → E2` is `C^{1,α}`, `V 0 = 0`, `∂ₓV₂ - ∂ᵧV₁ = 1`. -/
theorem normal_form (α : ℝ≥0) (V : E2 → E2) (hV : IsC1Alpha α univ V) (h0 : V 0 = 0)
    (hcurl : ∀ z, fderiv ℝ V z (EuclideanSpace.single 0 1) 1 - fderiv ℝ V z (EuclideanSpace.single 1 1) 0 = 1) :
    ∃ (Ω : Set E2) (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : E2 ≃ₜ E2) (b : E2 → ℝ),
      IsOpen Ω ∧ (0:E2) ∈ Ω ∧ Φ 0 = 0 ∧ IsC1Alpha α Ω Φ ∧ IsC1Alpha α (Φ '' Ω) Φ.symm ∧
      (∃ Lφ, ∀ z, ‖fderiv ℝ Φ z‖ ≤ Lφ ∧ ‖fderiv ℝ Φ.symm z‖ ≤ Lφ) ∧
      IsC1Alpha α (Φ '' Ω) b ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω, R (V (Φ.symm w)) = !₂[w 0, b w] := by
  sorry

/-- Lemma 4.1 (pointwise bound) -/
theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (b : E2 → ℝ)
    (hb : IsC1Alpha α (Metric.ball 0 r₀) b) :
    ∃ C : ℝ, ∀ z ∈ Metric.ball (0:E2) r₀, Vnf b z ≠ 0 →
      ‖fderiv ℝ (Nnf b) z‖ ≤ C * (|hTrace b (z 1)| + |z 0| ^ (1 + (α:ℝ)) + |z 0| * |deriv (hTrace b) (z 1)|)
        / (z 0 ^ 2 + hTrace b (z 1) ^ 2) := by
  sorry

/-- Lemma 5.1 (logarithmic integral) -/
theorem log_integral (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) {K : ℝ≥0} (hHolder : HolderOnWith K α (deriv h) (Icc (-r₀) r₀))
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by
  sorry

/-- (5.4) -/
theorem DN_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (b : E2 → ℝ) (hb : IsC1Alpha α (Metric.ball 0 r₀) b)
    (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ x in {z : E2 | |z 0| < r ∧ |z 1| < r}, ‖fderiv ℝ (Nnf b) x‖ ≤ C * r := by
  sorry

/-- Prop 7.1 -/
theorem prop71 (α : ℝ≥0) (hα : 0 < α) (r₀ : ℝ) (b : E2 → ℝ)
    (hb : IsC1Alpha α (Metric.ball 0 r₀) b) :
    let Q : Set E2 := {z | |z 0| < r₀ ∧ |z 1| < r₀}
    (∀ i : Fin 2, IsBVScalar Q (fun z => Nnf b z i)) ∧
    -- jump part: for test fields φ, the distributional derivative equals
    -- `∫ DN·φ + ∫_{E} (N⁺ - N⁻) φ(0,y) dy`
    ∀ i : Fin 2, ∀ φ, IsTest Q φ → ∫ z, Nnf b z i * pd 0 φ z =
      - ∫ z in Q, fderiv ℝ (fun w => Nnf b w i) z (EuclideanSpace.single 0 1) * φ z
      - ∫ y in {y | |y| < r₀ ∧ hTrace b y = 0},
          (2 / Real.sqrt (1 + (fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1))^2)
            * (if i = 0 then 1 else fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1))) * φ !₂[0, y] := by
  sorry

/-! ### Main theorem -/
theorem main_a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsSurface α S)
    (Hfun : E3 → ℝ)
    (hH : ∀ p ∈ S \ charSet S, ∀ U f, IsOpen U → p ∈ U → (∀ q ∈ U, fderiv ℝ f q ≠ 0) →
        S ∩ U = {q ∈ U | f q = 0} → Hfun p = Hcurv f p ∨ Hfun p = - Hcurv f p) :
    sigma S (charSet S) = 0 ∧
    ∀ p ∈ S, ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hfun q| ∂(μH[2]) ≤ ENNReal.ofReal (C * r) := by
  sorry

theorem main_b (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsSurface α S)
    (U : Set E3) (hU : IsOpen U) (f : E3 → ℝ) (hf : IsC2Alpha α U f)
    (hf' : ∀ q ∈ U, fderiv ℝ f q ≠ 0) (hSU : S ∩ U = {q ∈ U | f q = 0}) :
    LocBV (S ∩ U) (nu f) ∧ (LocW11 (S ∩ U) (nu f) ↔ μH[1] (charSet S ∩ U) = 0) := by
  sorry

end HeisCurv
