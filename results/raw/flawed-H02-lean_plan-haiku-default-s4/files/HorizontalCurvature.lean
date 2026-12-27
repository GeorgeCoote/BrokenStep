import Mathlib

/-!
# Lean formalisation skeleton: Theorem 1.1 of "Horizontal mean curvature and the horizontal normal
# near characteristic points in the Heisenberg group"

Status: **statements only**. Every intermediate result is a `theorem ... := by sorry`
to be proved; the literature results that Mathlib lacks are `axiom`s in §A.
The strategy and dependency graph are in `PLAN.md` (same directory).

Conventions
* `E3 = ℝ³` with the Euclidean metric; `p 0 = x`, `p 1 = y`, `p 2 = t`.
* `E2 = ℝ²` (Euclidean), the planar parameter domain for `(x, y)`.
* `C^{k,α}` on an open set `U` is encoded by `IsC1Holder` (α-Hölder derivative on `U`).
  This is the global-on-`U` version; for compact subsets it is equivalent to the local one.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace HeisFormal

/-! ## §0. Spaces, horizontal frame, derivatives -/

/-- Points of `ℍ ≅ ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The planar parameter space `(x, y)`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

def mk3 (a b c : ℝ) : E3 := !₂[a, b, c]
def mk2 (a b : ℝ) : E2 := !₂[a, b]

/-- `X₁ = ∂ₓ − (y/2)∂ₜ` as a vector field (1.1). -/
def v1 (p : E3) : E3 := mk3 1 0 (-(p 1) / 2)
/-- `X₂ = ∂_y + (x/2)∂ₜ` as a vector field (1.1). -/
def v2 (p : E3) : E3 := mk3 0 1 (p 0 / 2)

/-- Derivative of `f` along the vector field `v`: `X f (p) = df_p (v p)`. -/
def Xd (v : E3 → E3) (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (v p)

/-- `i`-th partial derivative of a planar map. -/
def pdE2 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : E2 → Y) (i : Fin 2) (z : E2) : Y :=
  fderiv ℝ F z (EuclideanSpace.single i 1)

/-- Planar divergence `div ψ = ∂₀ψ₀ + ∂₁ψ₁`. -/
def planarDiv (ψ : E2 → E2) (z : E2) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun w => ψ w i) z (EuclideanSpace.single i 1)

/-- `C^{1,α}` on `U`: differentiable with α-Hölder derivative. -/
def IsC1Holder {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) (U : Set X) (F : X → Y) : Prop :=
  DifferentiableOn ℝ F U ∧
    ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K * dist x y ^ α

/-- `C^{2,α}` on `U` for a real function: differentiable with `C^{1,α}` derivative. -/
def IsC2Holder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (α : ℝ) (U : Set X) (f : X → ℝ) : Prop :=
  DifferentiableOn ℝ f U ∧ IsC1Holder α U (fderiv ℝ f)

/-! ## §0'. Surfaces, characteristic set, horizontal normal and mean curvature -/

/-- `f` is a local defining function for `S` on the open set `U`. -/
structure IsDefiningFn (α : ℝ) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  holder : IsC2Holder α U f
  regular : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zeroSet : S ∩ U = {p | p ∈ U ∧ f p = 0}

/-- `S` is an embedded `C^{2,α}` surface without boundary (locally a regular level set). -/
def IsC2alphaSurface (α : ℝ) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), p ∈ U ∧ IsDefiningFn α S U f

/-- Characteristic points: `T_pS = D_p`, i.e. `ker df_p = span{X₁(p), X₂(p)}`. -/
def charSet (α : ℝ) (S : Set E3) : Set E3 :=
  {p | ∃ (U : Set E3) (f : E3 → ℝ), p ∈ U ∧ IsDefiningFn α S U f ∧
      LinearMap.ker (fderiv ℝ f p : E3 →ₗ[ℝ] ℝ) = Submodule.span ℝ {v1 p, v2 p}}

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}`. -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (Xd v1 f p ^ 2 + Xd v2 f p ^ 2)

/-- Horizontal unit normal `ν = ((X₁f)X₁ + (X₂f)X₂)/W` (1.2), as a vector in ℝ³. -/
def nuH (f : E3 → ℝ) (p : E3) : E3 :=
  (Xd v1 f p / Wf f p) • v1 p + (Xd v2 f p / Wf f p) • v2 p

/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` (1.2). -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  Xd v1 (fun q => Xd v1 f q / Wf f q) p + Xd v2 (fun q => Xd v2 f q / Wf f q) p

/-- Riemannian surface measure of a smooth metric, written as `ρ · 𝓗²⌞S` with `ρ` continuous, positive. -/
def riemannSurfMeasure (S : Set E3) (ρ : E3 → ℝ) : Measure E3 :=
  ((Measure.hausdorffMeasure 2).restrict S).withDensity (fun p => ENNReal.ofReal (ρ p))

def IsRiemannDensity (ρ : E3 → ℝ) : Prop := Continuous ρ ∧ ∀ p, 0 < ρ p

/-- A local `C^2` parametrisation of `S` ("local coordinates of class `C²`" in the paper). -/
structure C2Chart (S : Set E3) where
  dom : Set E2
  φ : E2 → E3
  isOpen_dom : IsOpen dom
  contDiffOn : ContDiffOn ℝ 2 φ dom
  injOn : Set.InjOn φ dom
  rank : ∀ z ∈ dom, Function.Injective (fderiv ℝ φ z)
  mapsTo : Set.MapsTo φ dom S
  /-- `φ` is a homeomorphism onto the relatively open set `S ∩ W`. -/
  homeo : ∃ W : Set E3, IsOpen W ∧ φ '' dom = S ∩ W ∧
            ContinuousOn (Function.invFunOn φ dom) (φ '' dom)

/-! ## §0''. Function spaces: BV and W^{1,1} on planar domains, and on surfaces -/

/-- Total variation `|Du|(Ω)` of `u : E2 → Y`, as a supremum over `C¹_c` test fields `ψ` and
functionals `ℓ` with `‖ℓ‖ ≤ 1`. (Only the finiteness of this quantity is used below; for
finite-dimensional `Y` it is equivalent to the usual definition.) -/
def totalVar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u : E2 → Y) (Ω : Set E2) : ℝ≥0∞ :=
  ⨆ (ℓ : Y →L[ℝ] ℝ) (_ : ‖ℓ‖ ≤ 1) (ψ : E2 → E2)
    (_ : ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω) (_ : ∀ z, ‖ψ z‖ ≤ 1),
    ENNReal.ofReal (∫ z, ℓ (u z) * planarDiv ψ z)

/-- `u ∈ BV_loc(Ω; ℝ³)`. -/
def IsBVLoc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u : E2 → Y) (Ω : Set E2) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ z ∈ Ω, ∃ ε > 0, ball z ε ⊆ Ω ∧ totalVar u (ball z ε) < ⊤

/-- `u ∈ W^{1,1}_loc(Ω; ℝ³)`. -/
def IsW11Loc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u : E2 → Y) (Ω : Set E2) : Prop :=
  LocallyIntegrableOn u Ω ∧
  ∃ G : Fin 2 → E2 → Y, (∀ i, LocallyIntegrableOn (G i) Ω) ∧
    ∀ i : Fin 2, ∀ φ : E2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, pdE2 φ i z • u z = -∫ z, φ z • G i z

/-- `ν ∈ BV_loc(S ∩ U)`: pull-back under every `C²` chart with image in `U` is `BV_loc`. -/
def SurfBVLoc (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ c : C2Chart S, c.φ '' c.dom ⊆ U → IsBVLoc (ν ∘ c.φ) c.dom

/-- `ν ∈ W^{1,1}_loc(S ∩ U)`. -/
def SurfW11Loc (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ c : C2Chart S, c.φ '' c.dom ⊆ U → IsW11Loc (ν ∘ c.φ) c.dom

/-! ## §1. Planar reduction (paper §2) -/

/-- Planar field `V = (∂ₓ-type, …)` of (2.1) for a graph `t = g(x,y)`. -/
def Vfield (g : E2 → ℝ) : E2 → E2 := fun z =>
  mk2 (-(pdE2 g 0 z) - z 1 / 2) (-(pdE2 g 1 z) + z 0 / 2)

/-- Normalisation `N = V/|V|` (defined where `V ≠ 0`; Lean gives `0` elsewhere). -/
def normalise2 (V : E2 → E2) : E2 → E2 := fun z => (‖V z‖)⁻¹ • V z

/-- (2.1): horizontal derivatives of `f = t − g(x,y)` are the components of `V`. -/
theorem horizontal_derivs_of_graph (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (p : E3) :
    Xd v1 (fun q => q 2 - g (mk2 (q 0) (q 1))) p = Vfield g (mk2 (p 0) (p 1)) 0 ∧
    Xd v2 (fun q => q 2 - g (mk2 (q 0) (q 1))) p = Vfield g (mk2 (p 0) (p 1)) 1 := by
  sorry

/-- (2.3): `∂ₓV₂ − ∂_yV₁ = 1`, i.e. `[X₁, X₂]f = 1`. -/
theorem curl_Vfield (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (z : E2) :
    pdE2 (fun w => Vfield g w 1) 0 z - pdE2 (fun w => Vfield g w 0) 1 z = 1 := by
  sorry

/-- (2.2): on `{V ≠ 0}`, `H = ∂ₓN₁ + ∂_yN₂` (horizontal divergence of `N`). -/
theorem Hcurv_eq_planarDiv (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (p : E3)
    (hV : Vfield g (mk2 (p 0) (p 1)) ≠ 0) :
    Hcurv (fun q => q 2 - g (mk2 (q 0) (q 1))) p =
      planarDiv (normalise2 (Vfield g)) (mk2 (p 0) (p 1)) := by
  sorry

/-- (2.2) bound: `|tr A| ≤ 2‖A‖` (operator norm; the paper uses Frobenius, `|tr A| ≤ √2|A|_F`). -/
theorem abs_planarDiv_le (N : E2 → E2) (z : E2) (hN : DifferentiableAt ℝ N z) :
    |planarDiv N z| ≤ 2 * ‖fderiv ℝ N z‖ := by
  sorry

/-! ## §2. Normal form (paper §3) -/

/-- Lemma 3.1. Hölder inverse function theorem is *not* needed as an axiom: it follows from
`HasStrictFDerivAt.to_localInverse` plus Hölder continuity of `DΦ⁻¹ = (DΦ ∘ Φ⁻¹)⁻¹`. -/
theorem normal_form (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (g : E2 → ℝ)
    (hg : ∃ U : Set E2, IsOpen U ∧ 0 ∈ U ∧ IsC2Holder α U g)
    (hg0 : g 0 = 0) (hgrad : fderiv ℝ g 0 = 0) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (_hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
      (Ω Ω' : Set E2) (Φ : E2 → E2) (b : E2 → ℝ),
      IsOpen Ω ∧ IsOpen Ω' ∧ 0 ∈ Ω ∧ Φ 0 = 0 ∧ Φ '' Ω = Ω' ∧ Set.InjOn Φ Ω ∧
      IsC1Holder α Ω Φ ∧ IsC1Holder α Ω' (Function.invFunOn Φ Ω) ∧
      (∃ M : ℝ, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧
      (∃ M : ℝ, ∀ z ∈ Ω', ‖fderiv ℝ (Function.invFunOn Φ Ω) z‖ ≤ M) ∧
      IsC1Holder α Ω' b ∧ b 0 = 0 ∧
      ∀ z ∈ Ω,
        (R.mulVec (fun i => Vfield g z i)) 0 = Φ z 0 ∧
        (R.mulVec (fun i => Vfield g z i)) 1 = b (Φ z) := by
  sorry

/-- The normal-form field `V(u,v) = (u, b(u,v))`. -/
def normalFormV (b : E2 → ℝ) : E2 → E2 := fun z => mk2 (z 0) (b z)

/-- Trace `h(y) = b(0,y)`. -/
def hTrace (b : E2 → ℝ) (y : ℝ) : ℝ := b (mk2 0 y)

/-- The square `Q_r = (−r, r)²`. -/
def Qsq (r : ℝ) : Set E2 := {z | |z 0| < r ∧ |z 1| < r}

/-! ## §3. Pointwise bound (paper §4) -/

/-- Lemma 4.1: pointwise bound for `DN` in normal form, where `V ≠ 0`. -/
theorem pointwise_DN_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : E2 → ℝ) (hb : IsC1Holder α (Qsq r0) b) (hb0 : b (mk2 0 0) = 0) :
    ∃ C : ℝ, ∀ z ∈ Qsq r0, (z 0 ≠ 0 ∨ b z ≠ 0) →
      ‖fderiv ℝ (normalise2 (normalFormV b)) z‖ ≤
        C * (|hTrace b (z 1)| + |z 0| ^ (1 + α) + |z 0| * |deriv (hTrace b) (z 1)|) /
          (z 0 ^ 2 + hTrace b (z 1) ^ 2) := by
  sorry

/-- 1D integral identities used in §4 (for `h ≠ 0`). -/
theorem int_abs_div_sq_le (r h : ℝ) (hr : 0 < r) :
    ∫ x in -r..r, |h| / (x ^ 2 + h ^ 2) ≤ π := by
  sorry

theorem int_abs_div_sq_eq (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in -r..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by
  sorry

theorem int_pow_div_sq_le (α r h : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hr : 0 < r) :
    ∫ x in -r..r, |x| ^ (1 + α) / (x ^ 2 + h ^ 2) ≤ 4 * r ^ α / α := by
  sorry

/-- (4.3): integrate the pointwise bound over `Q_r` (first in `x`, then in `y`). -/
theorem integrated_DN_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : E2 → ℝ) (hb : IsC1Holder α (Qsq r0) b) (hb0 : b (mk2 0 0) = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫ z in Qsq r, ‖fderiv ℝ (normalise2 (normalFormV b)) z‖ ≤
        C * (r + r ^ (1 + α) +
          ∫ y in -r..r, |deriv (hTrace b) y| * Real.log (1 + r ^ 2 / hTrace b y ^ 2)) := by
  sorry

/-! ## §4. The logarithmic integral (paper §5) -/

/-- Lemma 5.1 (key one-dimensional estimate). -/
theorem log_integral_linear (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (h : ℝ → ℝ) (hh : IsC1Holder α (Icc (-r0) r0) h) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫ y in -r..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by
  sorry

/-- Sub-lemma of 5.1: `c_p = ∫ log(1+s⁻²)^p ds < ∞` and the scaling `τ = r s`. -/
theorem log_scaling (p L r : ℝ) (hp : 1 ≤ p) (hL : 0 < L) (hr : 0 < r) :
    ∫ τ in -(L * r)..(L * r), Real.log (1 + r ^ 2 / τ ^ 2) ^ p =
      r * ∫ s in -L..L, Real.log (1 + s⁻¹ ^ 2) ^ p := by
  sorry

/-- Sub-lemma of 5.1: monotone change of variables on an interval where `h' ≠ 0`. -/
theorem monotone_piece_subst (h h' : ℝ → ℝ) (a b : ℝ) (F : ℝ → ℝ) (hab : a ≤ b)
    (hd : ∀ y ∈ Icc a b, HasDerivAt h (h' y) y)
    (hmono : StrictMonoOn h (Icc a b) ∨ StrictAntiOn h (Icc a b)) :
    ∫ y in a..b, |h' y| * F (h y) = ∫ τ in Set.uIoc (h a) (h b), F τ := by
  sorry

/-- Sub-lemma of 5.1: if `h'` vanishes at an endpoint of `I = (a,b)`, then
`∫_I |h'| ≤ K |I|^{1+α}` (this is `|h(I)| ≤ K|I|^{1+α}` in the paper). -/
theorem image_length_holder (h : ℝ → ℝ) (α K a b : ℝ) (hα : 0 < α) (hab : a < b)
    (hh : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |deriv h x - deriv h y| ≤ K * |x - y| ^ α)
    (hend : deriv h a = 0 ∨ deriv h b = 0) :
    ∫ y in a..b, |deriv h y| ≤ K * (b - a) ^ (1 + α) := by
  sorry

/-- Sub-lemma of 5.1: an open subset of `(−r, r)` minus a closed set `Z` is a countable disjoint
union of open intervals, each having an endpoint in `Z` or equal to `±r`. The index type is
allowed to be any countable type, so that finite decompositions need no padding. -/
theorem open_minus_closed_intervals (Z : Set ℝ) (hZ : IsClosed Z) (r : ℝ) :
    ∃ (ι : Type) (_ : Countable ι) (I : ι → Set ℝ),
      (∀ j, ∃ a b, a < b ∧ I j = Ioo a b) ∧
      (∀ j k, j ≠ k → Disjoint (I j) (I k)) ∧
      ⋃ j, I j = Ioo (-r) r \ Z ∧
      (∀ j, ∃ a b, I j = Ioo a b ∧ (a ∈ Z ∨ b ∈ Z ∨ a = -r ∨ b = r)) := by
  sorry

/-! ## §5. Integrability of the curvature: Theorem 1.1(a) (paper §6) -/

/-- Proposition 5.2 / (5.4): `∫_{Q_r}|DÑ| ≤ C r`. -/
theorem DN_integral_linear (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : E2 → ℝ) (hb : IsC1Holder α (Qsq r0) b) (hb0 : b (mk2 0 0) = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫ z in Qsq r, ‖fderiv ℝ (normalise2 (normalFormV b)) z‖ ≤ C * r := by
  sorry

/-- Lemma 7.? of the paper: the projection of `C(S)` to the `(x,y)`-plane is null
(here stated as: the zero set `E` of `h` is Lebesgue-null iff `H¹` of its image is zero). -/
theorem H1_image_null_iff (Λ₀ : NNReal) (Ψ : ℝ → E3) (D : Set ℝ) (hΨ : LipschitzOnWith Λ₀ Ψ D)
    (hΨinv : ∃ Λ : NNReal, ∀ v ∈ D, ∀ w ∈ D, dist v w ≤ Λ * dist (Ψ v) (Ψ w)) (A : Set ℝ)
    (hA : A ⊆ D) :
    volume A = 0 ↔ Measure.hausdorffMeasure 1 (Ψ '' A) = 0 := by
  sorry

/-- **Theorem 1.1(a).** -/
theorem thm_1_1_a (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2alphaSurface α S)
    (ρ : E3 → ℝ) (hρ : IsRiemannDensity ρ) :
    riemannSurfMeasure S ρ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∀ (U : Set E3) (f : E3 → ℝ), p ∈ U → IsDefiningFn α S U f →
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r : ℝ, 0 < r → r < rp →
        ∫⁻ q in S ∩ ball p r, ENNReal.ofReal |Hcurv f q| ∂(riemannSurfMeasure S ρ)
          ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## §6. The horizontal normal: Theorem 1.1(b) (paper §7) -/

/-- The zero set `E = {h = 0}` and the one-sided normals of (7.2). -/
def Eset (b : E2 → ℝ) (r0 : ℝ) : Set ℝ := {y | y ∈ Ioo (-r0) r0 ∧ hTrace b y = 0}

/-- (7.2): `N^±(y) = ±(1, b_x(0,y))/√(1+b_x(0,y)²)`. We record the jump `N⁺ − N⁻`. -/
def jumpVec (b : E2 → ℝ) (y : ℝ) : E2 :=
  (Real.sqrt (1 + pdE2 b 0 (mk2 0 y) ^ 2))⁻¹ • mk2 1 (pdE2 b 0 (mk2 0 y))

/-- Proposition 7.1: `N ∈ BV(Q_{r0})` and the jump formula for its distributional derivative
(in the `x`-direction only), i.e. `[DN] = DN·L² + (N⁺−N⁻)⊗e₁ 𝓗¹⌞({0}×E)`. -/
theorem normal_form_BV_and_jump (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : E2 → ℝ) (hb : IsC1Holder α (Qsq r0) b) (hb0 : b (mk2 0 0) = 0) :
    let N := normalise2 (normalFormV b)
    IsBVLoc N (Qsq r0) ∧
    IntegrableOn (fun z => ‖fderiv ℝ N z‖) (Qsq r0) ∧
    (∀ φ : E2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Qsq r0 →
      ∫ z, pdE2 φ 0 z • N z =
          -(∫ z, φ z • pdE2 N 0 z) - ∫ y in Eset b r0, φ (mk2 0 y) • (2 : ℝ) • jumpVec b y) ∧
    (∀ φ : E2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Qsq r0 →
      ∫ z, pdE2 φ 1 z • N z = -(∫ z, φ z • pdE2 N 1 z)) := by
  sorry

/-- **Theorem 1.1(b).** -/
theorem thm_1_1_b (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2alphaSurface α S)
    (U : Set E3) (f : E3 → ℝ) (hf : IsDefiningFn α S U f) :
    SurfBVLoc S U (nuH f) ∧
    (SurfW11Loc S U (nuH f) ↔ Measure.hausdorffMeasure 1 (charSet α S ∩ U) = 0) := by
  sorry

/-! ## §7. Examples (paper §8) -/

/-- `g_h(x,y) = −x²/2 − xy/2 − ∫₀ʸ h` (8.1). -/
def gExample (h : ℝ → ℝ) (x y : ℝ) : ℝ := -x ^ 2 / 2 - x * y / 2 - ∫ s in (0 : ℝ)..y, h s

/-- Example 8.1 (h = 0): `H = 0` off `{x = 0}`, but `ν` is BV and not W^{1,1}. -/
theorem example_8_1 :
    (∀ p : E3, p 0 ≠ 0 → Hcurv (fun q => q 2 - gExample (fun _ => 0) (q 0) (q 1)) p = 0) := by
  sorry

/-- Example 8.2: smooth `h ≥ 0` with prescribed closed zero set `E`. Existence of such `h`
is Whitney's theorem (a standard result, to be taken as an axiom if not in Mathlib). -/
theorem example_8_2 (E : Set ℝ) (hE : IsCompact E) (hE0 : E ⊆ Icc (0:ℝ) 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ (∀ s, 0 ≤ h s) ∧ {s | h s = 0} = E := by
  sorry

/-! ## §A. Literature results assumed as axioms (not in Mathlib; not proved in the paper) -/

/-- **Federer–Vol'pert on a segment** (Ambrosio–Fusco–Pallara, *Functions of Bounded Variation
and Free Discontinuity Problems*, Thm 3.78 and §3.8 traces). For `u ∈ BV_loc(Ω)` that is
`C¹` off a vertical segment `{0}×(a,b)` and has one-sided pointwise limits `u^±(y)` on it,
the `x`-derivative charges the segment exactly through the jump `u⁺ − u⁻` (no Cantor part on
a segment, no a.c. part on a null set). -/
axiom fedVol_segment {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : E2 → Y} {Ω : Set E2} (hu : IsBVLoc u Ω) {a b : ℝ}
    (hseg : ∀ y ∈ Ioo a b, mk2 0 y ∈ Ω)
    (hC1 : ∀ z ∈ Ω, z 0 ≠ 0 → DifferentiableAt ℝ u z)
    (up um : ℝ → Y)
    (hup : ∀ y ∈ Ioo a b, Tendsto (fun x => u (mk2 x y)) (𝓝[>] 0) (𝓝 (up y)))
    (hum : ∀ y ∈ Ioo a b, Tendsto (fun x => u (mk2 x y)) (𝓝[<] 0) (𝓝 (um y)))
    (ψ : E2 → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ Ω)
    (hint : IntegrableOn (fun z => pdE2 u 0 z) Ω) :
    ∫ z, pdE2 ψ 0 z • u z =
      -(∫ z, ψ z • pdE2 u 0 z) - ∫ y in Ioo a b, ψ (mk2 0 y) • (up y - um y)

/-- **Invariance under bi-Lipschitz `C¹` changes of variable** (AFP, Thm 3.16 and the
corresponding Sobolev statement): composition with such maps preserves `BV_loc` and `W^{1,1}_loc`. -/
axiom bv_comp_biLipschitz {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : E2 → Y} {Ω Ω' : Set E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΦΩ : Φ '' Ω = Ω') (hinj : Set.InjOn Φ Ω)
    (hbi : ∃ L : NNReal, LipschitzOnWith L Φ Ω ∧ LipschitzOnWith L (Function.invFunOn Φ Ω) Ω')
    (hu : IsBVLoc u Ω') : IsBVLoc (u ∘ Φ) Ω

axiom w11_comp_biLipschitz {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : E2 → Y} {Ω Ω' : Set E2} {Φ : E2 → E2}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΦΩ : Φ '' Ω = Ω') (hinj : Set.InjOn Φ Ω)
    (hbi : ∃ L : NNReal, LipschitzOnWith L Φ Ω ∧ LipschitzOnWith L (Function.invFunOn Φ Ω) Ω')
    (hu : IsW11Loc u Ω') : IsW11Loc (u ∘ Φ) Ω

end HeisFormal
