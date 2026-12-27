import Mathlib

/-!
# Formal plan for Theorem 1.1 (horizontal mean curvature near characteristic points)

This file is a *statement skeleton*. Every `sorry` is a proof obligation that
corresponds to a result proved in the paper (or a routine Lean task). Every
`axiom` is a standard result from the literature that is not in Mathlib
(Ambrosio–Fusco–Pallara, area formula, BV calculus); see §0 and PLAN.md.

Conventions
* `Pt = ℝ³` (Euclidean), coordinates `p 0 = x`, `p 1 = y`, `p 2 = t`.
* `Plane = ℝ × ℝ` for the (x,y)-plane. Discs are written explicitly.
* Constants `C` may depend on the surface, the point and α, never on `r`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace HeisenbergCurvature

/-! ## §0. Ambient objects -/

/-- The Heisenberg group `H ≅ ℝ³`, with `p 0 = x`, `p 1 = y`, `p 2 = t`. -/
abbrev Pt := EuclideanSpace ℝ (Fin 3)

/-- The (x,y)-plane, also used for the normal-form variables `(u,v)`. -/
abbrev Plane := ℝ × ℝ

/-- Standard basis vector of `Pt`. -/
def e3 (i : Fin 3) : Pt := EuclideanSpace.single i 1

/-- Basis vectors of `Plane`: `e2 0 = (1,0)`, `e2 1 = (0,1)`. -/
def e2 (j : Fin 2) : Plane := if j = 0 then (1, 0) else (0, 1)

/-- Lift of a function on the plane to the graph point `(x,y,g(x,y))`. -/
def liftG (g : Plane → ℝ) (z : Plane) : Pt := !₂[z.1, z.2, g z]

/-! ## §1. Function classes and the horizontal calculus -/

/-- `φ ∈ C^{1,α}(U)` for `U` open: `C¹` with `α`-Hölder derivative. -/
def IsC1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) (φ : E → F) : Prop :=
  ContDiffOn ℝ 1 φ U ∧ ∃ C : ℝ≥0, HolderOnWith C α (fun z => fderiv ℝ φ z) U

/-- `f ∈ C^{2,α}(U)` for `U` open: `C²` with `α`-Hölder second derivative. -/
def IsC2Alpha (α : ℝ≥0) (U : Set Pt) (f : Pt → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ C : ℝ≥0, HolderOnWith C α (fun q => fderiv ℝ (fderiv ℝ f) q) U

/-- Horizontal fields (1.1): `X1 = ∂x − (y/2)∂t`, `X2 = ∂y + (x/2)∂t`. -/
def X1 (f : Pt → ℝ) (p : Pt) : ℝ :=
  fderiv ℝ f p (e3 0) - (p 1 / 2) * fderiv ℝ f p (e3 2)

def X2 (f : Pt → ℝ) (p : Pt) : ℝ :=
  fderiv ℝ f p (e3 1) + (p 0 / 2) * fderiv ℝ f p (e3 2)

/-- `W = (X1 f ^2 + X2 f ^2)^{1/2}` (1.2). -/
def Wfun (f : Pt → ℝ) (p : Pt) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal mean curvature `H = X1(X1 f / W) + X2(X2 f / W)` (1.2). -/
def Hcurv (f : Pt → ℝ) (p : Pt) : ℝ :=
  X1 (fun q => X1 f q / Wfun f q) p + X2 (fun q => X2 f q / Wfun f q) p

/-- The horizontal unit normal as an `ℝ³`-valued field: `ν = ν1 X1 + ν2 X2`,
i.e. `(ν1, ν2, (x ν2 − y ν1)/2)` in the standard coordinates. -/
def nuR3 (f : Pt → ℝ) (p : Pt) : Fin 3 → ℝ :=
  ![X1 f p / Wfun f p, X2 f p / Wfun f p,
    (p 0 * (X2 f p / Wfun f p) - p 1 * (X1 f p / Wfun f p)) / 2]

/-! ## §1b. Surfaces, characteristic set, surface measure -/

/-- `f` is a local defining function for `S` on the open set `U`. -/
def IsDefining (α : ℝ≥0) (S : Set Pt) (U : Set Pt) (f : Pt → ℝ) : Prop :=
  IsOpen U ∧ IsC2Alpha α U f ∧ S ∩ U = {q | q ∈ U ∧ f q = 0} ∧
    ∀ q ∈ U, fderiv ℝ f q ≠ 0

/-- Embedded `C^{2,α}` surface without boundary. -/
def IsEmbeddedC2AlphaSurface (α : ℝ≥0) (S : Set Pt) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

/-- `p` is characteristic if `T_pS = D_p`, i.e. `X1 f p = X2 f p = 0` for every
local defining function. -/
def IsCharacteristic (α : ℝ≥0) (S : Set Pt) (p : Pt) : Prop :=
  p ∈ S ∧ ∀ U f, p ∈ U → IsDefining α S U f → X1 f p = 0 ∧ X2 f p = 0

/-- The characteristic set `C(S)`. -/
def charSet (α : ℝ≥0) (S : Set Pt) : Set Pt := {p | IsCharacteristic α S p}

/-- `σ` is the surface measure of a smooth Riemannian metric: `σ = ρ · H²⌞S` with
`ρ` continuous and positive on `S` (modelling assumption; standard). -/
def IsRiemannianSurfaceMeasure (S : Set Pt) (σ : Measure Pt) : Prop :=
  ∃ ρ : Pt → ℝ≥0∞, ContinuousOn ρ S ∧ (∀ p ∈ S, 0 < ρ p ∧ ρ p < ∞) ∧
    σ = ((Measure.hausdorffMeasure 2 : Measure Pt).restrict S).withDensity ρ

/-! ## §1c. BV and W^{1,1} (not in Mathlib) -/

/-- Divergence of a planar field: `div N = ∂x N1 + ∂y N2`. Used both for test
fields and for `H = div N` (2.2). -/
def divPl (N : Plane → Plane) (z : Plane) : ℝ :=
  fderiv ℝ (fun w => (N w).1) z (1, 0) + fderiv ℝ (fun w => (N w).2) z (0, 1)

/-- Admissible test fields: smooth, compactly supported in `Ω`, `|φ| ≤ 1`. -/
def IsTestField (Ω : Set Plane) (φ : Plane → Plane) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    ∀ z, (φ z).1 ^ 2 + (φ z).2 ^ 2 ≤ 1

/-- Total variation of a scalar function on `Ω`. -/
def tvScalar (Ω : Set Plane) (v : Plane → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : Plane → Plane) (_ : IsTestField Ω φ), ENNReal.ofReal (∫ z, v z * divPl φ z)

/-- `v ∈ L¹_loc(Ω)`. -/
def LocL1 (Ω : Set Plane) (v : Plane → ℝ) : Prop :=
  ∀ K, K ⊆ Ω → IsCompact K → IntegrableOn v K

/-- Scalar `BV_loc(Ω)`: locally integrable with finite variation on every
relatively compact open subset. -/
def IsBVlocS (Ω : Set Plane) (v : Plane → ℝ) : Prop :=
  LocL1 Ω v ∧ ∀ W, IsOpen W → closure W ⊆ Ω → IsCompact (closure W) →
    tvScalar W v < ⊤

/-- Scalar `W^{1,1}_loc(Ω)`: `v ∈ L¹_loc` with `L¹_loc` distributional gradient. -/
def IsW11locS (Ω : Set Plane) (v : Plane → ℝ) : Prop :=
  LocL1 Ω v ∧ ∀ j : Fin 2, ∃ g : Plane → ℝ, LocL1 Ω g ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, v z * fderiv ℝ φ z (e2 j) = -∫ z, g z * φ z

/-- Vector-valued versions: componentwise. -/
def IsBVlocVec {m : ℕ} (Ω : Set Plane) (u : Plane → Fin m → ℝ) : Prop :=
  ∀ i : Fin m, IsBVlocS Ω (fun z => u z i)

def IsW11locVec {m : ℕ} (Ω : Set Plane) (u : Plane → Fin m → ℝ) : Prop :=
  ∀ i : Fin m, IsW11locS Ω (fun z => u z i)

/-- A local `C²` parametrisation `Ψ : Ω → S` (homeomorphism onto a relatively open
piece of `S`, immersion). -/
def IsLocalParam (S : Set Pt) (p : Pt) (Ψ : Plane → Pt) (Ω : Set Plane) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 Ψ Ω ∧ p ∈ Ψ '' Ω ∧ (∃ V, IsOpen V ∧ Ψ '' Ω = S ∩ V) ∧
    InjOn Ψ Ω ∧ ∀ z ∈ Ω, Function.Injective (fderiv ℝ Ψ z)

/-- `u ∈ BV_loc(S ∩ U; ℝ^m)`, defined through local `C²` coordinates. -/
def IsBVOnSurface {m : ℕ} (S : Set Pt) (U : Set Pt) (u : Pt → Fin m → ℝ) : Prop :=
  ∀ p ∈ S ∩ U, ∃ Ψ Ω, IsLocalParam S p Ψ Ω ∧ Ψ '' Ω ⊆ U ∧
    IsBVlocVec Ω (fun z => u (Ψ z))

/-- `u ∈ W^{1,1}_loc(S ∩ U; ℝ^m)`, defined through local `C²` coordinates. -/
def IsW11OnSurface {m : ℕ} (S : Set Pt) (U : Set Pt) (u : Pt → Fin m → ℝ) : Prop :=
  ∀ p ∈ S ∩ U, ∃ Ψ Ω, IsLocalParam S p Ψ Ω ∧ Ψ '' Ω ⊆ U ∧
    IsW11locVec Ω (fun z => u (Ψ z))

/-! ## §0b. Standard results from the literature (assumed, not proved here) -/

/-- [AFP, Thm 3.84/3.77–3.78] Jump structure of a scalar BV function across a line
`Γ = {0} × E`: if `u` is `C¹` off `Γ` and has one-sided limits `up y`, `um y` on `E`,
then `Du = ∇u·𝓛² + (up − um) ⊗ e1 · 𝓗¹⌞Γ`. Stated in the weak form used below. -/
axiom bv_line_jump (Ω : Set Plane) (hΩ : IsOpen Ω) (u : Plane → ℝ) (E : Set ℝ)
    (up um : ℝ → ℝ) (hu : IsBVlocS Ω u)
    (hC1 : ∀ z ∈ Ω, (z.1 ≠ 0 ∨ z.2 ∉ E) → DifferentiableAt ℝ u z)
    (hlim : ∀ y ∈ E,
      Tendsto (fun x => u (x, y)) (𝓝[>] 0) (𝓝 (up y)) ∧
      Tendsto (fun x => u (x, y)) (𝓝[<] 0) (𝓝 (um y))) :
    (∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, u z * fderiv ℝ φ z (1, 0) =
        -(∫ z, fderiv ℝ u z (1, 0) * φ z) - ∫ y in E, (up y - um y) * φ (0, y)) ∧
    (∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, u z * fderiv ℝ φ z (0, 1) = -(∫ z, fderiv ℝ u z (0, 1) * φ z))

/-- [AFP, Thm 3.16; Ziemer] Composition with a `C¹` diffeomorphism with bounded
derivatives (both directions) preserves `BV_loc` and `W^{1,1}_loc`. -/
axiom bv_compose_diffeo (α : ℝ≥0) (Ω Ω' : Set Plane) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : Plane → Plane) (Ψ : Plane → Plane) (hΦ : IsC1Alpha α Ω Φ)
    (hΨ : IsC1Alpha α Ω' Ψ) (hmaps : Φ '' Ω = Ω') (u : Plane → ℝ) :
    IsBVlocS Ω' u → IsBVlocS Ω (fun z => u (Φ z)) ∧
    (IsW11locS Ω' u → IsW11locS Ω (fun z => u (Φ z)))

/-- [Area formula] Surface measure of a `C²` surface in a Euclidean ball of radius `r`
is `O(r²)`. -/
axiom surface_ball_bound {α : ℝ≥0} {S : Set Pt} (hS : IsEmbeddedC2AlphaSurface α S)
    (σ : Measure Pt) (hσ : IsRiemannianSurfaceMeasure S σ) (p : Pt) (hp : p ∈ S) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r : ℝ, 0 < r → r < rp → σ (S ∩ ball p r) ≤ ENNReal.ofReal (C * r ^ 2)

/-- [Area formula, upper bound] For a `C¹` graph `S ⊇ {(z, g z) : z ∈ D}` the
σ-integral of a nonnegative `F` is bounded by a constant times the Lebesgue
integral of `F ∘ liftG g` over `D`, for a constant depending on the density
`ρ` on the compact set `K ⊆ D`. -/
axiom graph_upper_bound {α : ℝ≥0} {S : Set Pt} (σ : Measure Pt)
    (hσ : IsRiemannianSurfaceMeasure S σ) (g : Plane → ℝ) (D K : Set Plane)
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) (hg : ContDiffOn ℝ 1 g D)
    (hSg : liftG g '' K ⊆ S) (F : Pt → ℝ≥0∞) :
    ∃ M : ℝ, ∫⁻ q in liftG g '' K, F q ∂σ ≤
      ENNReal.ofReal M * ∫⁻ z in K, F (liftG g z)

/-! ## §2. Reduction to a planar field -/

/-- Planar field (2.1): `V = (X1 f, X2 f)` for `f(x,y,t) = t − g(x,y)`. -/
def planarV (g : Plane → ℝ) (z : Plane) : Plane :=
  (-(fderiv ℝ g z (1, 0)) - z.2 / 2, -(fderiv ℝ g z (0, 1)) + z.1 / 2)

/-- Euclidean norm on the plane. -/
def eucl (v : Plane) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- Unit field `N = V / |V|` (2.2). -/
def unitField (V : Plane → Plane) (z : Plane) : Plane :=
  ((V z).1 / eucl (V z), (V z).2 / eucl (V z))

/-- `∂x V2 − ∂y V1` (2.3). -/
def curlV (V : Plane → Plane) (z : Plane) : ℝ :=
  fderiv ℝ (fun w => (V w).2) z (1, 0) - fderiv ℝ (fun w => (V w).1) z (0, 1)

/-- (2.3) The Heisenberg relation `[X1,X2] f = 1` in planar form. -/
lemma curl_planarV (g : Plane → ℝ) (hg : ContDiff ℝ 2 g) (z : Plane) :
    curlV (planarV g) z = 1 := by
  sorry

/-- (2.2) For `f = t − g(x,y)`, the horizontal mean curvature is the planar divergence
of the unit field `N = V/|V|`, wherever `V ≠ 0`. -/
lemma Hcurv_eq_divN (g : Plane → ℝ) (hg : ContDiff ℝ 2 g) (p : Pt)
    (hV : planarV g (p 0, p 1) ≠ 0) :
    Hcurv (fun q => q 2 - g (q 0, q 1)) p = divPl (unitField (planarV g)) (p 0, p 1) := by
  sorry

/-- (2.2) `|div N|² ≤ 2 |DN|²`. -/
lemma divPl_sq_le (N : Plane → Plane) (z : Plane) (hN : DifferentiableAt ℝ N z) :
    divPl N z ^ 2 ≤ 2 * ‖fderiv ℝ N z‖ ^ 2 := by
  sorry

/-! ## §3. Normal form -/

/-- Rotation of the plane by angle `θ`. -/
def rot (θ : ℝ) (v : Plane) : Plane :=
  (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

/-- **Lemma 3.1 (normal form).** A `C^{1,α}` planar field with `V(0)=0` and
`curl V(0) = 1` can be brought by a rotation and a `C^{1,α}` diffeomorphism `Φ`
to `(u,v) ↦ (u, b(u,v))` with `b ∈ C^{1,α}`, `b(0)=0`.
Proof: inverse function theorem (Mathlib: `HasStrictFDerivAt.localInverse`). -/
theorem normal_form (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (V : Plane → Plane)
    (U : Set Plane) (hU : IsOpen U) (h0 : (0 : Plane) ∈ U)
    (hV : IsC1Alpha α U V) (hV0 : V 0 = 0) (hcurl : curlV V 0 = 1) :
    ∃ (Ω : Set Plane) (θ : ℝ) (Φ Ψ : Plane → Plane) (b : Plane → ℝ),
      IsOpen Ω ∧ (0 : Plane) ∈ Ω ∧ IsC1Alpha α Ω Φ ∧ IsC1Alpha α (Φ '' Ω) Ψ ∧
      Φ 0 = 0 ∧ (∀ z ∈ Ω, Ψ (Φ z) = z) ∧ (∀ w ∈ Φ '' Ω, Φ (Ψ w) = w) ∧
      IsC1Alpha α (Φ '' Ω) b ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω, rot θ (V (Ψ w)) = (w.1, b w) := by
  sorry

/-- The zero set of `V` in normal-form variables: `Ṽ(u,v) = 0 ⇔ u = 0 ∧ b(0,v) = 0`. -/
lemma zero_set_normal_form (θ : ℝ) (V Ψ : Plane → Plane) (b : Plane → ℝ) (W : Set Plane)
    (hrel : ∀ w ∈ W, rot θ (V (Ψ w)) = (w.1, b w)) :
    ∀ w ∈ W, V (Ψ w) = 0 ↔ w.1 = 0 ∧ b w = 0 := by
  sorry

/-- (3.4) The projection of `C(S)` is a Lebesgue null set near the origin. -/
lemma null_zero_set_of_normal_form (α : ℝ≥0) (Ω : Set Plane) (V Φ Ψ : Plane → Plane)
    (b : Plane → ℝ) (hΩ : IsOpen Ω) (hΦ : IsC1Alpha α Ω Φ) (hΨ : IsC1Alpha α (Φ '' Ω) Ψ)
    (hΨΦ : ∀ z ∈ Ω, Ψ (Φ z) = z) (hEq : ∀ z ∈ Ω, V z = 0 ↔ (Φ z).1 = 0 ∧ b (Φ z) = 0) :
    volume {z | z ∈ Ω ∧ V z = 0} = 0 := by
  sorry

/-! ## §4. Pointwise bound -/

/-- Box `Q_r = (−r,r)²`. -/
def Qbox (r : ℝ) : Set Plane := {z | |z.1| < r ∧ |z.2| < r}

/-- Disc `{|z| < r}`. -/
def discBox (r : ℝ) : Set Plane := {z | z.1 ^ 2 + z.2 ^ 2 < r ^ 2}

/-- The trace `h(y) = b(0,y)`. Its zeros describe the characteristic set (3.4). -/
def hTrace (b : Plane → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- **Lemma 4.1 (pointwise bound).** Where `V = (x,b) ≠ 0`,
`|DN| ≤ C (|h| + |x|^{1+α} + |x||h'|) / (x² + h²)`. -/
theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : Plane → ℝ) (hb : IsC1Alpha α (Qbox r0) b) :
    ∃ C : ℝ, ∀ z ∈ Qbox r0, (z.1, b z) ≠ 0 →
      ‖fderiv ℝ (unitField (fun w => (w.1, b w))) z‖ ≤
        C * (|hTrace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (hTrace b) z.2|)
          / (z.1 ^ 2 + hTrace b z.2 ^ 2) := by
  sorry

/-- **Lemma 4.2 (one-variable integrals).** -/
lemma x_integral_bounds (α : ℝ≥0) (hα : 0 < (α : ℝ)) (h r : ℝ) (hr : 0 < r) :
    ∫ x in -r..r, |h| / (x ^ 2 + h ^ 2) ≤ π ∧
    (h ≠ 0 → ∫ x in -r..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2)) ∧
    ∫ x in -r..r, |x| ^ (1 + (α : ℝ)) / (x ^ 2 + h ^ 2) ≤ 2 * r ^ (α : ℝ) / α := by
  sorry

/-- **(4.3)** Integrating the pointwise bound over `Q_r` in `x` first. -/
theorem integrated_gradient_bound (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : Plane → ℝ) (hb : IsC1Alpha α (Qbox r0) b) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ r0 →
      ∫ z in Qbox r, ‖fderiv ℝ (unitField (fun w => (w.1, b w))) z‖ ≤
        C * (r + r ^ (1 + (α : ℝ)) +
          ∫ y in -r..r, |deriv (hTrace b) y| * Real.log (1 + r ^ 2 / hTrace b y ^ 2)) := by
  sorry

/-! ## §5. The logarithmic integral -/

/-- **Lemma 5.1.** `∫_{−r}^{r} |h'| log(1 + r²/h²) dy ≤ C r` for `h ∈ C^{1,α}`, `h(0)=0`.
(Proof gap in the paper: see PLAN.md, item G1.) -/
theorem log_integral_bound (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc (-r0) r0))
    (hhold : ∃ K : ℝ, ∀ s ∈ Icc (-r0) r0, ∀ t ∈ Icc (-r0) r0,
      |derivWithin h (Icc (-r0) r0) s - derivWithin h (Icc (-r0) r0) t| ≤
        K * |s - t| ^ (α : ℝ))
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ r0 →
      ∫ y in -r..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by
  sorry

/-- **(5.4)** `∫_{Q_r} |DN| ≤ C r` in normal-form coordinates. -/
theorem gradient_L1_bound (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : Plane → ℝ) (hb : IsC1Alpha α (Qbox r0) b) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ r0 →
      ∫ z in Qbox r, ‖fderiv ℝ (unitField (fun w => (w.1, b w))) z‖ ≤ C * r := by
  sorry

/-! ## §6. Part (a): integrability of H -/

/-- **Lemma 6.1 (disc to box).** Change of variables `(x,y) ↦ (u,v) = Φ(x,y)` with
bounded Jacobian, where `Φ` maps the disc of radius `r` into `Q_{Λ r}`. -/
lemma disc_to_box_comparison (α : ℝ≥0) (Φ Ψ : Plane → Plane) (Ω : Set Plane)
    (hΦ : IsC1Alpha α Ω Φ) (hΨ : IsC1Alpha α (Φ '' Ω) Ψ) (F : Plane → ℝ) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → discBox r ⊆ Ω → Φ '' discBox r ⊆ Qbox (Λ * r) →
      ∫ z in discBox r, |F (Φ z)| ≤ C * ∫ w in Qbox (Λ * r), |F w| := by
  sorry

/-! ## §7. Part (b): the horizontal normal -/

/-- Limits of the normal on the line, `N^±(y) = ±(1, b_x)/√(1+b_x²)` (7.2). -/
def Nsign (b : Plane → ℝ) (s : ℝ) (y : ℝ) : Plane :=
  let bx := fderiv ℝ b (0, y) (1, 0)
  (s / Real.sqrt (1 + bx ^ 2), s * bx / Real.sqrt (1 + bx ^ 2))

/-- Component `k` of a planar field, as a scalar function. -/
def compPl (N : Plane → Plane) (k : Fin 2) (z : Plane) : ℝ :=
  if k = 0 then (N z).1 else (N z).2

/-- The jump `N⁺ − N⁻` in component `k`. -/
def jumpComp (b : Plane → ℝ) (k : Fin 2) (y : ℝ) : ℝ :=
  if k = 0 then (Nsign b 1 y - Nsign b (-1) y).1 else (Nsign b 1 y - Nsign b (-1) y).2

/-- **Proposition 7.1 (distributional derivative).** `N ∈ BV(Q_{r0})` and
`DN = (classical derivative) 𝓛² + (N⁺ − N⁻) ⊗ e1 𝓗¹⌞({0}×E)`, with
`E = {y : |y| < r0, h(y) = 0}`. -/
theorem distributional_derivative_jump (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (r0 : ℝ)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (b : Plane → ℝ) (hb : IsC1Alpha α (Qbox r0) b)
    (hb0 : b 0 = 0) :
    let N := unitField (fun w => (w.1, b w))
    let E : Set ℝ := {y | |y| < r0 ∧ hTrace b y = 0}
    (∀ k : Fin 2, IsBVlocS (Qbox r0) (compPl N k)) ∧
    (∀ k : Fin 2, ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Qbox r0 →
      ∫ z, compPl N k z * fderiv ℝ φ z (1, 0) =
        -(∫ z, fderiv ℝ (compPl N k) z (1, 0) * φ z) - ∫ y in E, jumpComp b k y * φ (0, y)) := by
  sorry

/-- **Lemma 7.2 (regularised fields are uniformly bounded in W^{1,1}-seminorm).**
`N_ε = V / (|V|² + ε²)^{1/2}` satisfies `∫_{Q_{r0}} |DN_ε| ≤ C` uniformly in ε.
(Proof gap in the paper: see PLAN.md, item G2.) -/
theorem regularised_gradient_bound (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : Plane → ℝ) (hb : IsC1Alpha α (Qbox r0) b) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ z in Qbox r0, ‖fderiv ℝ
        (fun w => ((w.1 / Real.sqrt (w.1 ^ 2 + b w ^ 2 + ε ^ 2)),
                   (b w / Real.sqrt (w.1 ^ 2 + b w ^ 2 + ε ^ 2)))) z‖ ≤ C := by
  sorry

/-- Lower semicontinuity of total variation under `L¹_loc` convergence (AFP Rem. 3.5);
immediate from the definition as a supremum. -/
lemma tvScalar_lsc (Ω : Set Plane) (v : ℕ → Plane → ℝ) (vInf : Plane → ℝ)
    (hconv : ∀ φ : Plane → Plane, IsTestField Ω φ →
      Tendsto (fun n => ∫ z, v n z * divPl φ z) atTop (𝓝 (∫ z, vInf z * divPl φ z))) :
    tvScalar Ω vInf ≤ liminf (fun n => tvScalar Ω (v n)) atTop := by
  sorry

/-- **Proposition 7.3 (W^{1,1} criterion for the normal).** `N ∈ W^{1,1}(Q_{r0})`
iff `𝓛¹(E) = 0`. The jump `|N⁺ − N⁻| = 2` is what makes this an iff. -/
theorem W11_iff_null_set (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (hr01 : r0 ≤ 1) (b : Plane → ℝ) (hb : IsC1Alpha α (Qbox r0) b) (hb0 : b 0 = 0) :
    let N := unitField (fun w => (w.1, b w))
    let E : Set ℝ := {y | |y| < r0 ∧ hTrace b y = 0}
    (∀ k : Fin 2, IsW11locS (Qbox r0) (compPl N k)) ↔ volume E = 0 := by
  sorry

/-! ## §8. The main theorem -/

/-- **Theorem 1.1.** Let `0 < α ≤ 1`, `S ⊂ H` an embedded `C^{2,α}` surface without
boundary, `σ` the surface measure of a smooth Riemannian metric.

(a) `σ(C(S)) = 0`, and for every `p ∈ S` there are `C, r_p > 0` with
    `∫_{S∩B(p,r)} |H| dσ ≤ C r` for `0 < r < r_p`.
(b) For every local defining function `f ∈ C^{2,α}(U)`, `ν ∈ BV_loc(S∩U)`, and
    `ν ∈ W^{1,1}_loc(S∩U)` iff `𝓗¹(C(S)∩U) = 0`. -/
theorem theorem_1_1 (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (S : Set Pt) (hS : IsEmbeddedC2AlphaSurface α S)
    (σ : Measure Pt) (hσ : IsRiemannianSurfaceMeasure S σ) :
    σ (charSet α S) = 0 ∧
    (∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f ∧
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r : ℝ, 0 < r → r < rp →
        ∫⁻ q in S ∩ ball p r, ENNReal.ofReal |Hcurv f q| ∂σ ≤ ENNReal.ofReal (C * r)) ∧
    (∀ U f, IsDefining α S U f →
      IsBVOnSurface S U (nuR3 f) ∧
      (IsW11OnSurface S U (nuR3 f) ↔
        (Measure.hausdorffMeasure 1 : Measure Pt) (charSet α S ∩ U) = 0)) := by
  sorry

end HeisenbergCurvature
