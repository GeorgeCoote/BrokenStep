import Mathlib

/-!
# Formalisation plan: horizontal mean curvature near characteristic points (Theorem 1.1)

Source: `paper.pdf` (Pinamonti–Rossi style note, "Horizontal mean curvature and the horizontal
normal near characteristic points in the Heisenberg group").

Conventions of this file
* `sorry` marks a result that the paper proves and that is still to be formalised.
* `axiom` is used only for results that are standard in the literature and absent from
  Mathlib (listed in the section "Standard results assumed").
* Every definition is complete; every statement is intended to be the exact target.

Known modelling choices (see PLAN.md for discussion):
* `ℝ × ℝ` and `ℝ × ℝ × ℝ` carry the sup norm in Mathlib, so Euclidean norms and balls are
  written out explicitly (`nrm2`, `nrm3`, `eball`).
* The Riemannian surface measure σ of a smooth metric is modelled as a continuous positive
  density with respect to the 2-dimensional Hausdorff measure of the ambient (sup) metric.
  Any smooth Riemannian metric gives such a density, so this covers the theorem's hypothesis.
* Lebesgue integrals over Hölder-type quantities are taken as `lintegral` (ℝ≥0∞) or as
  `IntervalIntegrable` + interval integral, to avoid silent junk values from Bochner integrals.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace HeisenbergCurvature

/-! ## 0. Ambient spaces and norms -/

/-- The Heisenberg group `H = ℝ³` with points written `(x, y, t)`. -/
abbrev R3 := ℝ × ℝ × ℝ

/-- The plane `ℝ²` with points written `(x, y)`. -/
abbrev R2 := ℝ × ℝ

/-- Euclidean norm on `ℝ²`. -/
def nrm2 (v : R2) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- Euclidean norm on `ℝ³`. -/
def nrm3 (v : R3) : ℝ := Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)

/-- Euclidean open ball `B(p, r)` in `ℝ³`. -/
def eball (p : R3) (r : ℝ) : Set R3 := {q | nrm3 (q - p) < r}

/-- The square `Q_r = (-r, r)²`. -/
def Qbox (r : ℝ) : Set R2 := Ioo (-r) r ×ˢ Ioo (-r) r

/-- The Euclidean disc of radius `r` in `ℝ²`. -/
def disc (r : ℝ) : Set R2 := {z | nrm2 z < r}

/-- A linear map `R : ℝ² → ℝ²` is orthogonal. -/
def IsOrthogonal (R : R2 →L[ℝ] R2) : Prop := ∀ z, nrm2 (R z) = nrm2 z

/-! ## 1. Hölder classes -/

/-- `C^{1,α}` on `U`: `f` is `C¹` and its derivative is `α`-Hölder on `U`. -/
def IsC1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ f) U

/-- `C^{2,α}` on `U`: `f` is `C²` and its second derivative is `α`-Hölder on `U`. -/
def IsC2Alpha (α : ℝ≥0) (U : Set R3) (f : R3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (fderiv ℝ f)) U

/-! ## 2. Heisenberg structure and the surface -/

/-- Left-invariant horizontal fields `X₁ = ∂x − (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` (1.1). -/
def X1v (p : R3) : R3 := (1, 0, -(p.2.1) / 2)
def X2v (p : R3) : R3 := (0, 1, p.1 / 2)

/-- Horizontal derivative `X₁ f`. -/
def X1 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X1v p)
/-- Horizontal derivative `X₂ f`. -/
def X2 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X2v p)

/-- `f` is a local defining function of `S` on the open set `U` (C^{2,α}, nonvanishing
differential on the zero set). -/
structure IsLocalDefining (α : ℝ≥0) (S U : Set R3) (f : R3 → ℝ) : Prop where
  isOpen : IsOpen U
  regular : IsC2Alpha α U f
  zeros : S ∩ U = {p | p ∈ U ∧ f p = 0}
  grad_ne : ∀ p ∈ U, f p = 0 → fderiv ℝ f p ≠ 0

/-- `S` is an embedded `C^{2,α}` surface without boundary. -/
def IsEmbeddedC2AlphaSurface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ (U : Set R3) (f : R3 → ℝ), p ∈ U ∧ IsLocalDefining α S U f

/-- The characteristic set `C(S) = {p ∈ S : T_pS = D_p}`, expressed through a local defining
function: `T_pS = D_p` iff `X₁f(p) = X₂f(p) = 0` (see `charSet_iff_tangent`). -/
def CharSet (α : ℝ≥0) (S : Set R3) : Set R3 :=
  {p | p ∈ S ∧ ∃ (U : Set R3) (f : R3 → ℝ),
      p ∈ U ∧ IsLocalDefining α S U f ∧ X1 f p = 0 ∧ X2 f p = 0}

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}` (1.2). -/
def Wf (f : R3 → ℝ) (p : R3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal unit normal `ν = ((X₁f) X₁ + (X₂f) X₂) / W`, as a vector in `ℝ³` (1.2). -/
def nuV (f : R3 → ℝ) (p : R3) : R3 :=
  (Wf f p)⁻¹ • (X1 f p • X1v p + X2 f p • X2v p)

/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` (1.2). -/
def Hc (f : R3 → ℝ) (p : R3) : ℝ :=
  X1 (fun q => X1 f q / Wf f q) p + X2 (fun q => X2 f q / Wf f q) p

/-- `σ` is a surface measure on `S` induced by a smooth Riemannian metric: it has a continuous
positive density with respect to `ℋ²` (Hausdorff measure of the ambient metric) on `S`. -/
def IsRiemannianSurfaceMeasure (S : Set R3) (σ : Measure R3) : Prop :=
  ∃ w : R3 → ℝ, ContinuousOn w S ∧ (∀ p ∈ S, 0 < w p) ∧
    ∀ A : Set R3, MeasurableSet A →
      σ A = ∫⁻ p in A ∩ S, ENNReal.ofReal (w p) ∂(Measure.hausdorffMeasure (2 : ℝ))

/-! ## 3. Planar BV and W^{1,1} (in the parameter domain of local C² charts) -/

/-- Divergence of a planar field `φ = (φ₁, φ₂)`. -/
def divg (φ : R2 → R2) (z : R2) : ℝ :=
  fderiv ℝ (fun w => (φ w).1) z (1, 0) + fderiv ℝ (fun w => (φ w).2) z (0, 1)

/-- Admissible test fields for total variation: `C¹_c(U; ℝ²)` with `|φ| ≤ 1`. -/
def IsTestField (U : Set R2) (φ : R2 → R2) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    ∀ z, (φ z).1 ^ 2 + (φ z).2 ^ 2 ≤ 1

/-- Scalar `u ∈ BV(U)`: `u ∈ L¹_loc(U)` and `sup_φ ∫ u div φ < ∞`. -/
def IsBVScalar (U : Set R2) (u : R2 → ℝ) : Prop :=
  LocallyIntegrableOn u U volume ∧
    ∃ C : ℝ, ∀ φ : R2 → R2, IsTestField U φ → |∫ z, u z * divg φ z| ≤ C

/-- `ℝ³`-valued `BV(U)`, componentwise. -/
def IsBVVec (U : Set R2) (u : R2 → R3) : Prop :=
  IsBVScalar U (fun z => (u z).1) ∧ IsBVScalar U (fun z => (u z).2.1) ∧
    IsBVScalar U (fun z => (u z).2.2)

/-- Scalar `u ∈ W^{1,1}(U)`: `u` and its weak partial derivatives are locally integrable. -/
def IsW11Scalar (U : Set R2) (u : R2 → ℝ) : Prop :=
  LocallyIntegrableOn u U volume ∧
    ∃ g : R2 → R2, LocallyIntegrableOn (fun z => (g z).1) U volume ∧
      LocallyIntegrableOn (fun z => (g z).2) U volume ∧
      ∀ φ : R2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ z, u z * fderiv ℝ φ z (1, 0) = -∫ z, (g z).1 * φ z) ∧
        (∫ z, u z * fderiv ℝ φ z (0, 1) = -∫ z, (g z).2 * φ z)

/-- `ℝ³`-valued `W^{1,1}(U)`, componentwise. -/
def IsW11Vec (U : Set R2) (u : R2 → R3) : Prop :=
  IsW11Scalar U (fun z => (u z).1) ∧ IsW11Scalar U (fun z => (u z).2.1) ∧
    IsW11Scalar U (fun z => (u z).2.2)

/-- A `C²` local parametrisation `Γ : V → S ∩ N` of the surface, `V ⊂ ℝ²` open,
`N ⊂ ℝ³` open, `Γ` an injective immersion and a homeomorphism onto `S ∩ N`. -/
structure IsC2Chart (S : Set R3) (V : Set R2) (Γ : R2 → R3) (N : Set R3) : Prop where
  isOpen_V : IsOpen V
  isOpen_N : IsOpen N
  c2 : ContDiffOn ℝ 2 Γ V
  image : Γ '' V = S ∩ N
  injOn : Set.InjOn Γ V
  immersion : ∀ z ∈ V, Function.Injective (fderiv ℝ Γ z)
  homeo : ContinuousOn (Function.invFunOn Γ V) (S ∩ N)

/-- `ν ∈ BV_loc(S ∩ U)`, defined through local `C²` charts. -/
def IsBVSurfaceField (S U : Set R3) (ν : R3 → R3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ (V : Set R2) (Γ : R2 → R3) (N : Set R3),
    p ∈ N ∧ N ⊆ U ∧ IsC2Chart S V Γ N ∧ IsBVVec V (fun z => ν (Γ z))

/-- `ν ∈ W^{1,1}_loc(S ∩ U)`, defined through local `C²` charts. -/
def IsW11SurfaceField (S U : Set R3) (ν : R3 → R3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ (V : Set R2) (Γ : R2 → R3) (N : Set R3),
    p ∈ N ∧ N ⊆ U ∧ IsC2Chart S V Γ N ∧ IsW11Vec V (fun z => ν (Γ z))

/-! ## 4. Standard results assumed (not in Mathlib, not proved in the paper) -/

/-- **Local C^{1,α} inverse function theorem** (Hölder version of the inverse function theorem;
e.g. Hölder/`C^{k,α}` refinements of Dieudonné's theorem, or Gilbarg–Trudinger §B / Krantz–Parks).
If `F` is `C^{1,α}` near `0` with invertible derivative at `0`, then `F` restricts to a
`C^{1,α}` diffeomorphism from a neighbourhood of `0` onto an open neighbourhood of `F 0`,
with bounded derivatives of the map and its inverse. -/
axiom c1alpha_inverse_function_theorem
    {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {U : Set R2} (hU : IsOpen U) {F : R2 → R2}
    (hF : IsC1Alpha α U F) {z₀ : R2} (hz₀ : z₀ ∈ U)
    (hinv : ∃ L : R2 →L[ℝ] R2, fderiv ℝ F z₀ = L ∧ Function.Bijective L) :
    ∃ Ω : Set R2, IsOpen Ω ∧ z₀ ∈ Ω ∧ Ω ⊆ U ∧ Set.InjOn F Ω ∧ IsOpen (F '' Ω) ∧
      IsC1Alpha α Ω F ∧ IsC1Alpha α (F '' Ω) (Function.invFunOn F Ω) ∧
      (∃ M : ℝ, ∀ z ∈ Ω, ‖fderiv ℝ F z‖ ≤ M) ∧
      (∃ M : ℝ, ∀ w ∈ F '' Ω, ‖fderiv ℝ (Function.invFunOn F Ω) w‖ ≤ M)

/-- **BV line-jump formula** (Federer–Vol'pert decomposition of `Du` and the vanishing of the
Cantor part on sets of finite `ℋ¹`-measure; Ambrosio–Fusco–Pallara, *Functions of Bounded
Variation and Free Discontinuity Problems*, Ch. 3 — the exact theorem numbers should be checked
against the book, which is not available offline).
If `u ∈ BV(Q_{r₀})` is `C¹` off the segment `{0} × E`, and at each `y ∈ E` the one-sided limits
`u(0^±, y)` exist, then the distributional derivative is
`∂_x u = (classical ∂_x u) + (u⁺ − u⁻) ℋ¹⌞({0}×E)` and `∂_y u` has no singular part. -/
axiom bv_line_jump_formula
    {r0 : ℝ} {E : Set ℝ} (hE : E ⊆ Ioo (-r0) r0) {u : R2 → ℝ} (hu : IsBVScalar (Qbox r0) u)
    (hC1 : ∀ z ∈ Qbox r0, ¬(z.1 = 0 ∧ z.2 ∈ E) →
      DifferentiableAt ℝ u z ∧ ContinuousAt (fderiv ℝ u) z)
    {up um : ℝ → ℝ}
    (hup : ∀ y ∈ E, Tendsto (fun x => u (x, y)) (𝓝[>] 0) (𝓝 (up y)))
    (hum : ∀ y ∈ E, Tendsto (fun x => u (x, y)) (𝓝[<] 0) (𝓝 (um y)))
    (φ : R2 → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Qbox r0) :
    (∫ z, u z * fderiv ℝ φ z (1, 0) =
        -(∫ z, fderiv ℝ u z (1, 0) * φ z) - ∫ y in E, (up y - um y) * φ (0, y)) ∧
    (∫ z, u z * fderiv ℝ φ z (0, 1) = -(∫ z, fderiv ℝ u z (0, 1) * φ z))

/-! ## 5. Section 2: reduction to a planar field -/

/-- The planar field `V = (X₁f, X₂f)` for `f = t − g(x,y)` (2.1). -/
def Vfield (g : R2 → ℝ) (z : R2) : R2 :=
  (-(fderiv ℝ g z (1, 0)) - z.2 / 2, -(fderiv ℝ g z (0, 1)) + z.1 / 2)

/-- Unit field `N = V / |V|` (2.2); junk value `0` where `V = 0`. -/
def Nfield (V : R2 → R2) (z : R2) : R2 := (nrm2 (V z))⁻¹ • V z

/-- Lemma 2.1 (2.3): `∂ₓV₂ − ∂_yV₁ = 1`, i.e. `[X₁,X₂]f = 1`. Needs symmetry of `D²g`. -/
theorem curl_identity {g : R2 → ℝ} (hg : ContDiff ℝ 2 g) (z : R2) :
    fderiv ℝ (fun w => (Vfield g w).2) z (1, 0) -
      fderiv ℝ (fun w => (Vfield g w).1) z (0, 1) = 1 := by
  sorry

/-- Lemma 2.2 (2.2): `H = ∂ₓN₁ + ∂_yN₂` satisfies `|H| ≤ 2 ‖DN‖` (operator norm on the sup-norm
space; the paper's `√2` is for the Frobenius norm — the constant is immaterial). -/
theorem H_le_DN (N : R2 → R2) (z : R2) (hN : DifferentiableAt ℝ N z) :
    |fderiv ℝ (fun w => (N w).1) z (1, 0) + fderiv ℝ (fun w => (N w).2) z (0, 1)| ≤
      2 * ‖fderiv ℝ N z‖ := by
  sorry

/-- Sanity check of the definitions: `[X₁, X₂] = ∂_t`. -/
theorem bracket_X1_X2 {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (p : R3) :
    X1 (fun q => X2 f q) p - X2 (fun q => X1 f q) p = fderiv ℝ f p (0, 0, 1) := by
  sorry

/-- The characteristic condition `T_pS = D_p` is equivalent to `X₁f(p) = X₂f(p) = 0`, when
`df_p ≠ 0`. -/
theorem charSet_iff_tangent (f : R3 → ℝ) (p : R3) (hdf : fderiv ℝ f p ≠ 0) :
    LinearMap.ker (fderiv ℝ f p : R3 →L[ℝ] ℝ).toLinearMap =
        Submodule.span ℝ {X1v p, X2v p} ↔
      X1 f p = 0 ∧ X2 f p = 0 := by
  sorry

/-! ## 6. Section 3: normal form -/

/-- Lemma 3.1 (normal form). Near a point where `DV(0)` is invertible, there are an orthogonal
`R`, a `C^{1,α}` diffeomorphism `Φ` with `Φ(0) = 0`, and `b` with `R V(Φ⁻¹(u,v)) = (u, b(u,v))`,
`b(0) = 0`. Here `V` is a `C^{1,α}` planar field with `V(0) = 0` and `∂ₓV₂ − ∂_yV₁ = 1` at 0. -/
theorem normal_form {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {U : Set R2} (hU : IsOpen U)
    {V : R2 → R2} (hV : IsC1Alpha α U V) (hz : (0 : R2) ∈ U) (hV0 : V 0 = 0)
    (hcurl : fderiv ℝ (fun w => (V w).2) 0 (1, 0) - fderiv ℝ (fun w => (V w).1) 0 (0, 1) = 1) :
    ∃ (R : R2 →L[ℝ] R2) (Ω : Set R2) (Φ : R2 → R2) (b : R2 → ℝ),
      IsOrthogonal R ∧ IsOpen Ω ∧ (0 : R2) ∈ Ω ∧ Ω ⊆ U ∧ Set.InjOn Φ Ω ∧ Φ 0 = 0 ∧
      IsOpen (Φ '' Ω) ∧ IsC1Alpha α Ω Φ ∧
      IsC1Alpha α (Φ '' Ω) (Function.invFunOn Φ Ω) ∧
      (∃ M : ℝ, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧
      (∃ M : ℝ, ∀ w ∈ Φ '' Ω, ‖fderiv ℝ (Function.invFunOn Φ Ω) w‖ ≤ M) ∧
      IsC1Alpha α (Φ '' Ω) b ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω, R (V (Function.invFunOn Φ Ω w)) = (w.1, b w) := by
  sorry

/-- The normal-form field `Ṽ(z) = (z.1, b z)` and its unit field `Ñ`. -/
def Vb (b : R2 → ℝ) (z : R2) : R2 := (z.1, b z)

/-- `h(y) = b(0, y)`, the trace whose zeros describe the characteristic set (3.4). -/
def hfun (b : R2 → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Change of variables (3.3): if `N = R ∘ Ñ ∘ Φ` with `R` orthogonal, the `L¹` norm of `DN`
on a disc is bounded by the `L¹` norm of `DÑ` on the image square. -/
theorem change_of_variables {Ω : Set R2} {Φ : R2 → R2} {Rt : R2 →L[ℝ] R2} (hRt : IsOrthogonal Rt)
    {N Nt : R2 → R2} (hN : ∀ z ∈ Ω, N z = Rt (Nt (Φ z)))
    (hΦ : IsC1Alpha 1 Ω Φ) (hΦinv : ∃ M : ℝ, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) (Λ : ℝ) :
    ∃ C : ℝ, ∀ r > 0, disc r ⊆ Ω → Φ '' disc r ⊆ Qbox (Λ * r) →
      ∫⁻ z in disc r, ENNReal.ofReal ‖fderiv ℝ N z‖ ≤
        ENNReal.ofReal C * ∫⁻ w in Qbox (Λ * r), ENNReal.ofReal ‖fderiv ℝ Nt w‖ := by
  sorry

/-! ## 7. Section 4: pointwise bound and integrated bound -/

/-- Lemma 4.1 (pointwise bound (4.1)). Writing `h(y) = b(0,y)`, at every point of `Q_{r₀}` where
`V ≠ 0`,
`|DN| ≤ C (|h| + |x|^{1+α} + |x| |h'|) / (x² + h²)`. -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : R2 → ℝ} {r0 : ℝ}
    (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha α (Qbox r0) b) :
    ∃ C : ℝ, ∀ z ∈ Qbox r0, Vb b z ≠ 0 →
      ‖fderiv ℝ (Nfield (Vb b)) z‖ ≤
        C * (|hfun b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (hfun b) z.2|) /
          (z.1 ^ 2 + hfun b z.2 ^ 2) := by
  sorry

/-- Proposition 4.2 (integration in `x`, Tonelli, and the elementary integrals
`∫ |x|/(x²+h²) dx = log(1 + r²/h²)`, `∫ |h|/(x²+h²) dx ≤ π`, `∫ |x|^{α-1} dx = 2r^α/α`). -/
theorem integrated_bound {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : R2 → ℝ} {r0 : ℝ}
    (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha α (Qbox r0) b) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫⁻ z in Qbox r, ENNReal.ofReal ‖fderiv ℝ (Nfield (Vb b)) z‖ ≤
        ENNReal.ofReal C * (ENNReal.ofReal r + ∫⁻ y in Ioo (-r) r,
          ENNReal.ofReal (|deriv (hfun b) y| * Real.log (1 + r ^ 2 / hfun b y ^ 2))) := by
  sorry

/-! ## 8. Section 5: the logarithmic integral -/

/-- Lemma 5.1. For `h ∈ C^{1,α}` with `h(0) = 0`,
`∫_{-r}^{r} |h'(y)| log(1 + r²/h(y)²) dy ≤ C r` for `0 < r ≤ r₀`.
(Lean convention `r²/0 = 0` differs from the paper's `+∞` only on the countable set
`{h = 0, h' ≠ 0}`, which is Lebesgue-null.) -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {h : ℝ → ℝ} {r0 : ℝ}
    (hr0 : 0 < r0 ∧ r0 ≤ 1) (hh : IsC1Alpha α (Icc (-r0) r0) h) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2)) ≤
        ENNReal.ofReal (C * r) := by
  sorry

/-- Estimate (5.4) in normal form: `∫_{Q_r} |DN| ≤ C r`. Follows from `integrated_bound`
and `log_integral`. -/
theorem normal_estimate {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : R2 → ℝ} {r0 : ℝ}
    (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha α (Qbox r0) b) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫⁻ z in Qbox r, ENNReal.ofReal ‖fderiv ℝ (Nfield (Vb b)) z‖ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 9. Section 6: integrability of the curvature (Theorem 1.1(a)) -/

/-- Proposition 6.1 (pull-back to the surface). For `p ∈ C(S)` in normal coordinates, the
surface integral of `|H|` over `S ∩ B(p,r)` is bounded by `∫_{disc} |DN|` (uses the bounded
density of `σ` in the graph chart and `|H| ≤ 2|DN|`). -/
theorem part_a_local {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {S : Set R3} {σ : Measure R3}
    (hσ : IsRiemannianSurfaceMeasure S σ) {U : Set R3} {f : R3 → ℝ}
    (hf : IsLocalDefining α S U f) (p : R3) (hp : p ∈ S ∩ U) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ eball p r₀ ⊆ U ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in S ∩ eball p r, ENNReal.ofReal |Hc f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- **Theorem 1.1(a).** `σ(C(S)) = 0` and `H ∈ L¹_loc(S, σ)` with the linear bound
`∫_{S∩B(p,r)} |H| dσ ≤ C r` for small `r`. -/
theorem part_a {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {S : Set R3} (hS : IsEmbeddedC2AlphaSurface α S)
    {σ : Measure R3} (hσ : IsRiemannianSurfaceMeasure S σ) :
    σ (CharSet α S) = 0 ∧
      ∀ p ∈ S, ∀ (U : Set R3) (f : R3 → ℝ), p ∈ U → IsLocalDefining α S U f →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ eball p r₀ ⊆ U ∧ ∀ r, 0 < r → r < r₀ →
          ∫⁻ q in S ∩ eball p r, ENNReal.ofReal |Hc f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 10. Section 7: the horizontal normal (Theorem 1.1(b)) -/

/-- `h(y) = 0` on `(-r₀, r₀)`: the parameter set `E` of the characteristic segment (3.4). -/
def Ebar (b : R2 → ℝ) (r0 : ℝ) : Set ℝ := {y | y ∈ Ioo (-r0) r0 ∧ hfun b y = 0}

/-- Partial derivative `∂ₓb`. -/
def bx (b : R2 → ℝ) (z : R2) : ℝ := fderiv ℝ b z (1, 0)

/-- One-sided normals `N^± (y) = ±(1, bₓ(0,y)) / (1 + bₓ(0,y)²)^{1/2}` (7.2). -/
def Npm (b : R2 → ℝ) (s : ℝ) (y : ℝ) : R2 :=
  (s / Real.sqrt (1 + bx b (0, y) ^ 2), s * bx b (0, y) / Real.sqrt (1 + bx b (0, y) ^ 2))

/-- Proposition 7.1. With `N = Nfield (Vb b)` on `Q_{r₀}`: `N ∈ BV(Q_{r₀})`, and its
distributional derivative is the classical one plus the jump `(N⁺ − N⁻) ⊗ e₁ ℋ¹⌞({0}×E)`
(7.1). Only the `x`-derivative carries a jump. -/
theorem jump_formula {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : R2 → ℝ} {r0 : ℝ}
    (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha α (Qbox r0) b) (hb0 : b 0 = 0) :
    IsBVScalar (Qbox r0) (fun z => (Nfield (Vb b) z).1) ∧
    IsBVScalar (Qbox r0) (fun z => (Nfield (Vb b) z).2) ∧
    ∀ φ : R2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Qbox r0 →
      (∫ z, (Nfield (Vb b) z).1 * fderiv ℝ φ z (1, 0) =
          -(∫ z, fderiv ℝ (fun w => (Nfield (Vb b) w).1) z (1, 0) * φ z) -
            ∫ y in Ebar b r0, (Npm b 1 y - Npm b (-1) y).1 * φ (0, y)) ∧
      (∫ z, (Nfield (Vb b) z).2 * fderiv ℝ φ z (1, 0) =
          -(∫ z, fderiv ℝ (fun w => (Nfield (Vb b) w).2) z (1, 0) * φ z) -
            ∫ y in Ebar b r0, (Npm b 1 y - Npm b (-1) y).2 * φ (0, y)) ∧
      (∫ z, (Nfield (Vb b) z).1 * fderiv ℝ φ z (0, 1) =
          -(∫ z, fderiv ℝ (fun w => (Nfield (Vb b) w).1) z (0, 1) * φ z)) ∧
      (∫ z, (Nfield (Vb b) z).2 * fderiv ℝ φ z (0, 1) =
          -(∫ z, fderiv ℝ (fun w => (Nfield (Vb b) w).2) z (0, 1) * φ z)) := by
  sorry

/-- **Theorem 1.1(b).** For a local defining function `f` on `U`, `ν` is `BV_loc` on `S ∩ U`,
and `ν ∈ W^{1,1}_loc(S ∩ U)` iff `ℋ¹(C(S) ∩ U) = 0`. -/
theorem part_b {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {S : Set R3} (hS : IsEmbeddedC2AlphaSurface α S)
    {U : Set R3} {f : R3 → ℝ} (hf : IsLocalDefining α S U f) :
    IsBVSurfaceField S U (nuV f) ∧
      (IsW11SurfaceField S U (nuV f) ↔
        Measure.hausdorffMeasure (1 : ℝ) (CharSet α S ∩ U) = 0) := by
  sorry

/-! ## 11. Main theorem -/

/-- **Theorem 1.1** (combined statement). -/
theorem theorem_1_1 {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {S : Set R3}
    (hS : IsEmbeddedC2AlphaSurface α S) {σ : Measure R3}
    (hσ : IsRiemannianSurfaceMeasure S σ) :
    (σ (CharSet α S) = 0 ∧
      ∀ p ∈ S, ∀ (U : Set R3) (f : R3 → ℝ), p ∈ U → IsLocalDefining α S U f →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ eball p r₀ ⊆ U ∧ ∀ r, 0 < r → r < r₀ →
          ∫⁻ q in S ∩ eball p r, ENNReal.ofReal |Hc f q| ∂σ ≤ ENNReal.ofReal (C * r)) ∧
    (∀ (U : Set R3) (f : R3 → ℝ), IsLocalDefining α S U f →
      IsBVSurfaceField S U (nuV f) ∧
        (IsW11SurfaceField S U (nuV f) ↔
          Measure.hausdorffMeasure (1 : ℝ) (CharSet α S ∩ U) = 0)) := by
  exact ⟨part_a hα hS hσ, fun U f hf => part_b hα hS hf⟩

end HeisenbergCurvature
