import Mathlib

/-!
# Plan: formalising Theorem 1.1 (horizontal mean curvature near characteristic points)

Everything below type-checks; every `sorry` is a lemma to be proved, every `axiom` is a
standard result from the literature that is not in Mathlib (and is NOT proved in the paper).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section
namespace HeisenbergCurvature

/-! ## 0. Basic spaces -/

/-- `ℝ³` with the *Euclidean* norm (so `Metric.ball` and `μH[1]` are the Euclidean ones). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Planar parameter domain (only used for Lebesgue measure and (partial) derivatives;
all norms used in statements are written out explicitly, as `ℝ × ℝ` carries the sup norm). -/
abbrev P2 := ℝ × ℝ

/-- The open square `Q_r = (-r,r)²`. -/
def Q (r : ℝ) : Set P2 := Ioo (-r) r ×ˢ Ioo (-r) r
/-- The open Euclidean disc `{|z| < r}`. -/
def disc (r : ℝ) : Set P2 := {z | z.1 ^ 2 + z.2 ^ 2 < r ^ 2}

/-- Partial derivatives. -/
def pdx (F : P2 → ℝ) (z : P2) : ℝ := fderiv ℝ F z (1, 0)
def pdy (F : P2 → ℝ) (z : P2) : ℝ := fderiv ℝ F z (0, 1)

/-! ## 1. Hölder classes (not in Mathlib in the needed local form) -/

/-- `f ∈ C^{k,α}_loc(U)`: `C^k` on `U` and `D^k f` is `α`-Hölder on a neighbourhood of each
point of `U`. -/
def IsCkAlphaOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α : ℝ≥0) (f : E → ℝ) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) (V ∩ U)

/-! ## 2. The Heisenberg group `H = ℝ³`, horizontal frame, `ν`, `W`, `H` -/

def e (i : Fin 3) : E3 := EuclideanSpace.single i 1
/-- `X₁ = ∂ₓ − (y/2) ∂ₜ`, `X₂ = ∂ᵧ + (x/2) ∂ₜ` as vectors at `p = (x,y,t)`. -/
def X1v (p : E3) : E3 := e 0 - (p 1 / 2) • e 2
def X2v (p : E3) : E3 := e 1 + (p 0 / 2) • e 2

def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1v p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2v p)

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}`. -/
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- Horizontal unit normal `ν`, regarded as a vector of `ℝ³` (junk value `0` where `W = 0`). -/
def nu (f : E3 → ℝ) (p : E3) : E3 := (W f p)⁻¹ • (X1 f p • X1v p + X2 f p • X2v p)
/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- Left translation `q · p` of the Heisenberg group (an affine diffeo of `ℝ³`). -/
def lt (q : E3) (p : E3) : E3 :=
  !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-! ## 3. Surfaces, characteristic set, surface measure -/

/-- `f` is a (`C²`) local defining function of `S` on the open set `U`. -/
structure IsDefining (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop where
  isOpen : IsOpen U
  contDiff : ContDiffOn ℝ 2 f U
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero_set : S ∩ U = {q ∈ U | f q = 0}

/-- … and moreover of class `C^{2,α}`. -/
structure IsDefiningHolder (S : Set E3) (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop
    extends IsDefining S f U where
  holder : IsCkAlphaOn 2 α f U

/-- `S` is an embedded surface without boundary of class `C^{2,α}`
(= locally a regular level set of a `C^{2,α}` function). -/
def IsC2AlphaSurface (S : Set E3) (α : ℝ≥0) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefiningHolder S α f U

/-- Characteristic set `C(S) = {p ∈ S : T_pS = D_p} = {p ∈ S : W f p = 0}`
(`f` any local defining function; independence is Lemma `charSet_indep`). -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ f U, p ∈ U ∧ IsDefining S f U ∧ W f p = 0}

/-- A `C²` chart of `S`: an injective immersion of an open planar set onto a relatively open
subset of `S`, homeomorphic onto its image. -/
structure IsChart (S : Set E3) (φ : P2 → E3) (Ω : Set P2) : Prop where
  isOpen : IsOpen Ω
  contDiff : ContDiffOn ℝ 2 φ Ω
  injOn : InjOn φ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)
  image : ∀ V ⊆ Ω, IsOpen V → ∃ O : Set E3, IsOpen O ∧ φ '' V = S ∩ O

/-- A smooth Riemannian metric on `ℝ³`. -/
structure SmoothMetric (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) : Prop where
  smooth : ContDiff ℝ ⊤ G
  symm : ∀ p v w, G p v w = G p w v
  posdef : ∀ p v, v ≠ 0 → 0 < G p v v

/-- Area density `√det(Dφᵀ G Dφ)` of a parametrisation. -/
def areaDensity (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : P2 → E3) (z : P2) : ℝ :=
  let a := fderiv ℝ φ z (1, 0)
  let c := fderiv ℝ φ z (0, 1)
  Real.sqrt (G (φ z) a a * G (φ z) c c - (G (φ z) a c) ^ 2)

/-- `σ` (a measure on `ℝ³` carried by `S`) is the surface measure of `S` for the metric `G`:
in every `C²` chart it is the push-forward of `areaDensity • Lebesgue`. -/
def IsSurfaceMeasure (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (S : Set E3) (σ : Measure E3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ φ Ω, IsChart S φ Ω → ∀ A ⊆ φ '' Ω, MeasurableSet A →
    σ A = ∫⁻ z in (φ ⁻¹' A ∩ Ω), ENNReal.ofReal (areaDensity G φ z)

/-! ## 4. `BV_loc` and `W^{1,1}_loc` on planar open sets and on `S` (Mathlib has neither) -/

/-- Total variation `|Du|(Ω) = sup { ∫ u div φ : φ ∈ C¹_c(Ω;ℝ²), |φ| ≤ 1 }`. -/
def totalVar (u : P2 → ℝ) (Ω : Set P2) : ℝ≥0∞ :=
  ⨆ (φ : P2 → P2) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
    (_ : ∀ z, (φ z).1 ^ 2 + (φ z).2 ^ 2 ≤ 1),
    ENNReal.ofReal (∫ z, u z * (pdx (fun w => (φ w).1) z + pdy (fun w => (φ w).2) z))

def IsBV (u : P2 → ℝ) (Ω : Set P2) : Prop :=
  IsOpen Ω ∧ IntegrableOn u Ω ∧ totalVar u Ω < ∞
def IsBVloc (u : P2 → ℝ) (Ω : Set P2) : Prop :=
  IsOpen Ω ∧ ∀ z ∈ Ω, ∃ Ω' ⊆ Ω, z ∈ Ω' ∧ IsBV u Ω'

/-- `g = (∂ₓu, ∂ᵧu)` weakly on `Ω`. -/
def HasWeakGrad (u : P2 → ℝ) (g : P2 → P2) (Ω : Set P2) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn (fun z => (g z).1) Ω ∧
  LocallyIntegrableOn (fun z => (g z).2) Ω ∧
  ∀ φ : P2 → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z, u z * pdx φ z = -∫ z, (g z).1 * φ z) ∧ (∫ z, u z * pdy φ z = -∫ z, (g z).2 * φ z)
def IsW11loc (u : P2 → ℝ) (Ω : Set P2) : Prop := IsOpen Ω ∧ ∃ g, HasWeakGrad u g Ω

/-- Vector valued (`ℝ³`): componentwise. -/
def IsBVlocE3 (u : P2 → E3) (Ω : Set P2) : Prop := ∀ i, IsBVloc (fun z => u z i) Ω
def IsW11locE3 (u : P2 → E3) (Ω : Set P2) : Prop := ∀ i, IsW11loc (fun z => u z i) Ω

/-- `ν ∈ BV_loc(S ∩ U)` : in every `C²` chart into `S ∩ U`. -/
def SurfaceBVloc (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ φ Ω, IsChart S φ Ω → φ '' Ω ⊆ U → IsBVlocE3 (fun z => ν (φ z)) Ω
def SurfaceW11loc (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ φ Ω, IsChart S φ Ω → φ '' Ω ⊆ U → IsW11locE3 (fun z => ν (φ z)) Ω

/-! ## 5. THE THEOREM -/

theorem main_a (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface S α)
    (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (hG : SmoothMetric G) (σ : Measure E3)
    (hσ : IsSurfaceMeasure G S σ) :
    σ (charSet S) = 0 ∧
    ∀ f U, IsDefiningHolder S α f U → ∀ p ∈ S ∩ U, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hcurv f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

theorem main_b (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface S α)
    (f : E3 → ℝ) (U : Set E3) (hf : IsDefiningHolder S α f U) :
    SurfaceBVloc S U (nu f) ∧ (SurfaceW11loc S U (nu f) ↔ μH[1] (charSet S ∩ U) = 0) := by
  sorry

/-! ## 6. Standard results used as axioms (not in Mathlib, not proved in the paper) -/

/-- Implicit function theorem in Hölder classes: near a point where `∂ₜ f ≠ 0`, `{f=0}` is a graph
`t = g(x,y)` with `g ∈ C^{2,α}`.  (Provable from Mathlib's `C²` implicit function theorem plus
closure of Hölder classes under products/quotients/compositions; axiomatised to save effort.)
Stated at `p = 0`, with `∇f(0) ∥ e₃` (characteristic point of `{t = 0}`) in the form needed. -/
axiom holder_implicit_graph (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (f : E3 → ℝ)
    (U : Set E3) (hf : IsDefiningHolder S α f U) (p : E3) (hp : p ∈ S ∩ U)
    (hvert : fderiv ℝ f p (e 0) = 0 ∧ fderiv ℝ f p (e 1) = 0) :
    ∃ (g : P2 → ℝ) (Ω : Set P2) (O : Set E3), IsOpen Ω ∧ IsOpen O ∧ p ∈ O ∧
      (p 0, p 1) ∈ Ω ∧ IsCkAlphaOn 2 α g Ω ∧ g (p 0, p 1) = p 2 ∧
      (∀ q ∈ O, (q 0, q 1) ∈ Ω) ∧ S ∩ O = {q ∈ O | q 2 = g (q 0, q 1)}

/-- Change of variables for `BV_loc` under local `C¹` diffeomorphisms
(Ambrosio–Fusco–Pallara, Thm 3.16, in its `loc` form; the same for `W^{1,1}_loc`, standard). -/
axiom bvloc_comp (Φ : PartialHomeomorph P2 P2) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target) (u : P2 → ℝ) (hu : IsBVloc u Φ.target) :
    IsBVloc (u ∘ Φ) Φ.source
axiom w11loc_comp (Φ : PartialHomeomorph P2 P2) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target) (u : P2 → ℝ) (hu : IsW11loc u Φ.target) :
    IsW11loc (u ∘ Φ) Φ.source

/-- Products with smooth functions (Leibniz rule; bounded `u`). -/
axiom bvloc_mul_smooth (u η : P2 → ℝ) (Ω : Set P2) (hu : IsBVloc u Ω) (hb : ∃ M, ∀ z ∈ Ω, |u z| ≤ M)
    (hη : ContDiff ℝ ⊤ η) : IsBVloc (fun z => η z * u z) Ω
axiom w11loc_mul_smooth (u η : P2 → ℝ) (Ω : Set P2) (hu : IsW11loc u Ω)
    (hη : ContDiff ℝ ⊤ η) : IsW11loc (fun z => η z * u z) Ω

/-! ## 7. Section 2 : reduction to a planar field -/

/-- Left translations preserve `X₁,X₂`: `X_i (f ∘ lt q) = (X_i f) ∘ lt q`; hence `W`, `H` are
invariant and `ν` is transformed by the (constant) linear part of `lt q`. -/
lemma X1_lt (q : E3) (f : E3 → ℝ) (p : E3) : X1 (f ∘ lt q) p = X1 f (lt q p) := sorry
lemma X2_lt (q : E3) (f : E3 → ℝ) (p : E3) : X2 (f ∘ lt q) p = X2 f (lt q p) := sorry
lemma W_lt (q : E3) (f : E3 → ℝ) (p : E3) : W (f ∘ lt q) p = W f (lt q p) := sorry
lemma Hcurv_lt (q : E3) (f : E3 → ℝ) (p : E3) : Hcurv (f ∘ lt q) p = Hcurv f (lt q p) := sorry
lemma nu_lt (q : E3) (f : E3 → ℝ) (p : E3) :
    fderiv ℝ (lt q) p (nu (f ∘ lt q) p) = nu f (lt q p) := sorry
lemma isDefining_lt (S : Set E3) (q : E3) (f : E3 → ℝ) (U : Set E3) (h : IsDefining S f U) :
    IsDefining ((lt q) ⁻¹' S) (f ∘ lt q) ((lt q) ⁻¹' U) := sorry

/-- Change of defining function: `∇f' = λ∇f` on `S`; `ν` changes by a locally constant sign, and
`|H|` is unchanged (proof: Hadamard `f' = λ f` + `ν·∂ν = 0`, cf. the argument in the plan). -/
lemma nu_indep (S : Set E3) (f f' : E3 → ℝ) (U U' : Set E3) (hf : IsDefining S f U)
    (hf' : IsDefining S f' U') (p : E3) (hp : p ∈ S ∩ U ∩ U') (hW : W f p ≠ 0) :
    nu f' p = nu f p ∨ nu f' p = - nu f p := sorry
lemma Hcurv_abs_indep (S : Set E3) (f f' : E3 → ℝ) (U U' : Set E3) (hf : IsDefining S f U)
    (hf' : IsDefining S f' U') (p : E3) (hp : p ∈ S ∩ U ∩ U') (hW : W f p ≠ 0) :
    |Hcurv f' p| = |Hcurv f p| := sorry
lemma charSet_indep (S : Set E3) (f : E3 → ℝ) (U : Set E3) (hf : IsDefining S f U) (p : E3)
    (hp : p ∈ S ∩ U) : p ∈ charSet S ↔ W f p = 0 := sorry
/-- `W f` is a continuous function, and nonzero off `charSet S`; `Hcurv f`, `nu f` are continuous
on `S ∩ U \ charSet S`. -/
lemma Hcurv_continuousOn (S : Set E3) (f : E3 → ℝ) (U : Set E3) (hf : IsDefining S f U) :
    ContinuousOn (Hcurv f) {p | p ∈ S ∩ U ∧ W f p ≠ 0} := sorry

/-- The planar field `V = (X₁ f, X₂ f)` for `f = t - g`. -/
def Vfld (g : P2 → ℝ) (z : P2) : P2 := (-(pdx g z) - z.2 / 2, -(pdy g z) + z.1 / 2)
/-- (2.3): `∂ₓV₂ - ∂ᵧV₁ = 1`. -/
lemma Vfld_curl (g : P2 → ℝ) (Ω : Set P2) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) (z : P2)
    (hz : z ∈ Ω) : pdx (fun w => (Vfld g w).2) z - pdy (fun w => (Vfld g w).1) z = 1 := sorry

/-- Unit field `N = V/|V|` for a planar field, and Frobenius norm of its derivative. -/
def Nf (V : P2 → P2) (i : Fin 2) (z : P2) : ℝ :=
  (if i = 0 then (V z).1 else (V z).2) / Real.sqrt ((V z).1 ^ 2 + (V z).2 ^ 2)
def dN (V : P2 → P2) (z : P2) : ℝ :=
  Real.sqrt (pdx (Nf V 0) z ^ 2 + pdy (Nf V 0) z ^ 2 + pdx (Nf V 1) z ^ 2 + pdy (Nf V 1) z ^ 2)

/-- (2.2): `ν = N₁X₁ + N₂X₂` and `H = ∂ₓN₁ + ∂ᵧN₂`, hence `|H|² ≤ 2|DN|²`
(for `f(x,y,t) = t - g(x,y)`, at points with `V ≠ 0`). -/
lemma nu_graph (g : P2 → ℝ) (p : E3) :
    nu (fun q => q 2 - g (q 0, q 1)) p =
      Nf (Vfld g) 0 (p 0, p 1) • X1v p + Nf (Vfld g) 1 (p 0, p 1) • X2v p := sorry
lemma Hcurv_graph (g : P2 → ℝ) (Ω : Set P2) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) (p : E3)
    (hp : (p 0, p 1) ∈ Ω) (hV : Vfld g (p 0, p 1) ≠ 0) :
    Hcurv (fun q => q 2 - g (q 0, q 1)) p =
      pdx (Nf (Vfld g) 0) (p 0, p 1) + pdy (Nf (Vfld g) 1) (p 0, p 1) := sorry
lemma Hcurv_sq_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]

/-- Chart given by the graph, composed with left translation: `ψ(z) = p · (z, g z)`.
It is a `C²` chart of `S`, and `σ` has there a continuous positive density
(`areaDensity G ψ`), bounded above on compact sets. -/
lemma graph_chart (S : Set E3) (p : E3) (g : P2 → ℝ) (Ω : Set P2) (O : Set E3) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 2 g Ω) (hgO : S ∩ O = {q ∈ O | q 2 = g (q 0, q 1)}) (hO : IsOpen O) :
    ∃ Ω' ⊆ Ω, IsChart S (fun z => lt p !₂[z.1, z.2, g z]) Ω' := sorry

/-! ## 8. Section 3 : normal form -/

/-- Orthogonal matrices of size 2 acting on `P2`. -/
def rot (R : Matrix (Fin 2) (Fin 2) ℝ) (v : P2) : P2 :=
  (R 0 0 * v.1 + R 0 1 * v.2, R 1 0 * v.1 + R 1 1 * v.2)

/-- Lemma 3.1. -/
theorem normal_form (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (V : P2 → P2) (Ω₀ : Set P2)
    (hΩ₀ : IsOpen Ω₀) (h0 : (0 : P2) ∈ Ω₀) (hV1 : IsCkAlphaOn 1 α (fun z => (V z).1) Ω₀)
    (hV2 : IsCkAlphaOn 1 α (fun z => (V z).2) Ω₀) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (_ : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
      (Φ : PartialHomeomorph P2 P2) (b : P2 → ℝ),
      0 ∈ Φ.source ∧ Φ.source ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      ContDiffOn ℝ 1 Φ Φ.source ∧ ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      IsCkAlphaOn 1 α b Φ.target ∧ b 0 = 0 ∧
      ∀ z ∈ Φ.target, rot R (V (Φ.symm z)) = (z.1, b z) := sorry

/-- (3.3), as a consequence of the chain rule + change of variables: for `N = Rᵀ Ñ ∘ Φ`. -/
lemma dN_change_of_variables (V : P2 → P2) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (Φ : PartialHomeomorph P2 P2) (b : P2 → ℝ)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hVb : ∀ z ∈ Φ.target, rot R (V (Φ.symm z)) = (z.1, b z)) (Λ : ℝ) :
    ∃ C : ℝ, ∀ r > 0, disc r ⊆ Φ.source → Φ '' disc r ⊆ Q (Λ * r) →
      ∫⁻ z in disc r, ENNReal.ofReal (dN V z) ≤
        ENNReal.ofReal C * ∫⁻ z in Q (Λ * r), ENNReal.ofReal (dN (fun w => (w.1, b w)) z) := sorry

/-- The zero set of `V` in normal form is `{0} × E` and is null (it lies on a `C¹` curve). -/
def hTrace (b : P2 → ℝ) (y : ℝ) : ℝ := b (0, y)
def Eset (b : P2 → ℝ) (r0 : ℝ) : Set ℝ := {y ∈ Ioo (-r0) r0 | hTrace b y = 0}

/-! ## 9. Section 4 : pointwise bound -/

/-- Standing hypotheses of Sections 4-7: `b ∈ C^{1,α}(Q_{r₀})`, `b(0,0)=0`,
`|∇b| ≤ L`, Hölder constant `K` for `bₓ, b_y`. -/
structure PlanarData (b : P2 → ℝ) (α : ℝ≥0) (r0 : ℝ) (L K : ℝ≥0) : Prop where
  r0_pos : 0 < r0
  r0_le : r0 ≤ 1
  c1 : ContDiffOn ℝ 1 b (Q r0)
  b0 : b 0 = 0
  gradx : ∀ z ∈ Q r0, |pdx b z| ≤ L
  grady : ∀ z ∈ Q r0, |pdy b z| ≤ L
  holx : HolderOnWith K α (pdx b) (Q r0)
  holy : HolderOnWith K α (pdy b) (Q r0)

/-- Lemma 4.1. -/
theorem pointwise_bound {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : PlanarData b α r0 L K) :
    ∃ C : ℝ, ∀ z ∈ Q r0, (z.1, b z) ≠ 0 →
      dN (fun w => (w.1, b w)) z ≤
        C * (|hTrace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (hTrace b) z.2|) /
          (z.1 ^ 2 + hTrace b z.2 ^ 2) := sorry

/-- Elementary 1-D integrals used in (4.3). -/
lemma integral_h_over (h : ℝ) (hh : h ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := sorry
lemma integral_x_over (h : ℝ) (hh : h ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := sorry

/-- (4.3) -/
theorem integral_dN_le_log {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) (hb : PlanarData b α r0 L K) :
    ∃ C : ℝ, ∀ r, 0 < r → r < r0 →
      ∫⁻ z in Q r, ENNReal.ofReal (dN (fun w => (w.1, b w)) z) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + (α : ℝ))) ) +
        ENNReal.ofReal C * ∫⁻ y in Ioo (-r) r,
          ENNReal.ofReal (|deriv (hTrace b) y| * Real.log (1 + r ^ 2 / hTrace b y ^ 2)) := sorry

/-! ## 10. Section 5 : the logarithmic integral -/

/-- `‖F_r‖_{L^p(-Lr,Lr)} = c_p r^{1/p}` (5.2). -/
lemma Fr_Lp (p : ℝ) (hp : 1 ≤ p) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, ∀ r, 0 < r →
      ∫ τ in (-(L * r))..(L * r), (Real.log (1 + r ^ 2 / τ ^ 2)) ^ p = c ^ p * r := sorry

/-- Change of variables on a monotone `C¹` piece (instance of Mathlib's
`integral_image_eq_integral_abs_deriv_smul`). -/
lemma monotone_piece (h : ℝ → ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (hd : ∀ y ∈ I, HasDerivWithinAt h (deriv h y) I y) (hinj : InjOn h I) (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ in h '' I, F τ = ∫⁻ y in I, ENNReal.ofReal |deriv h y| * F (h y) := sorry

/-- Lemma 5.1 (with `r < r₀`; the endpoint is harmless). -/
theorem log_integral_bound (h : ℝ → ℝ) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (K : ℝ≥0) (hh : ContDiffOn ℝ 1 h (Ioo (-r0) r0))
    (hK : HolderOnWith K α (deriv h) (Ioo (-r0) r0)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r < r0 →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2))
        ≤ ENNReal.ofReal (C * r) := sorry

/-- (5.4) -/
theorem dN_integral_bound {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) (hb : PlanarData b α r0 L K) :
    ∃ C : ℝ, ∀ r, 0 < r → r < r0 →
      ∫⁻ z in Q r, ENNReal.ofReal (dN (fun w => (w.1, b w)) z) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 11. Section 6 : proof of (a) -/

lemma charSet_chart_null (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (S : Set E3) (σ : Measure E3)
    (hσ : IsSurfaceMeasure G S σ) (p : E3) (hp : p ∈ charSet S) :
    ∃ O : Set E3, IsOpen O ∧ p ∈ O ∧ σ (charSet S ∩ O) = 0 := sorry

/-- Local estimate at a characteristic point, after left translation. -/
theorem curvature_local_estimate (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsC2AlphaSurface S α) (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (hG : SmoothMetric G)
    (σ : Measure E3) (hσ : IsSurfaceMeasure G S σ) (f : E3 → ℝ) (U : Set E3)
    (hf : IsDefiningHolder S α f U) (p : E3) (hp : p ∈ charSet S ∩ U) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hcurv f q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 12. Section 7 : the distributional derivative of `N` in normal form -/

/-- One-sided limits `N^±(y) = ±(1, bₓ(0,y))/√(1+bₓ(0,y)²)` for `y ∈ E`. -/
def Npm (b : P2 → ℝ) (s : ℝ) (i : Fin 2) (y : ℝ) : ℝ :=
  s * (if i = 0 then 1 else pdx b (0, y)) / Real.sqrt (1 + pdx b (0, y) ^ 2)

/-- One-sided limits of `N` at `E` (the traces). -/
lemma Nf_tendsto_right {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hb : PlanarData b α r0 L K)
    (y : ℝ) (hy : y ∈ Eset b r0) (i : Fin 2) :
    Tendsto (fun x => Nf (fun w => (w.1, b w)) i (x, y)) (𝓝[>] 0) (𝓝 (Npm b 1 i y)) := sorry
lemma Nf_tendsto_left {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hb : PlanarData b α r0 L K)
    (y : ℝ) (hy : y ∈ Eset b r0) (i : Fin 2) :
    Tendsto (fun x => Nf (fun w => (w.1, b w)) i (x, y)) (𝓝[<] 0) (𝓝 (Npm b (-1) i y)) := sorry

/-- For every `y`, `x ↦ ∂ₓ N(x,y)` is integrable on `(-r₀,r₀)` (from (4.1)) -/
lemma pdx_Nf_integrable {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) (hb : PlanarData b α r0 L K) (y : ℝ) (hy : y ∈ Ioo (-r0) r0) (i : Fin 2) :
    IntegrableOn (fun x => pdx (Nf (fun w => (w.1, b w)) i) (x, y)) (Ioo (-r0) r0) := sorry

/-- Proposition 7.1, in the form obtained by integrating by parts directly (1-D FTC on each side
of `{x=0}` + Fubini), which avoids the `N_ε` regularisation and the BV trace theory:
for `φ ∈ C¹_c(Q_{r₀})`,
`∫ N_i ∂ₓφ = -∫ ∂ₓN_i φ - ∫_E (N⁺_i - N⁻_i)(y) φ(0,y) dy`, `∫ N_i ∂ᵧφ = -∫ ∂ᵧN_i φ`. -/
theorem distDeriv_N {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : PlanarData b α r0 L K) (i : Fin 2) (φ : P2 → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Q r0) :
    (∫ z, Nf (fun w => (w.1, b w)) i z * pdx φ z =
      -(∫ z, pdx (Nf (fun w => (w.1, b w)) i) z * φ z)
      - ∫ y in Eset b r0, (Npm b 1 i y - Npm b (-1) i y) * φ (0, y)) ∧
    (∫ z, Nf (fun w => (w.1, b w)) i z * pdy φ z =
      -(∫ z, pdy (Nf (fun w => (w.1, b w)) i) z * φ z)) := sorry

/-- Proposition 7.1: `N ∈ BV(Q_{r₀})`. -/
theorem N_isBV {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : PlanarData b α r0 L K) (i : Fin 2) : IsBV (Nf (fun w => (w.1, b w)) i) (Q r0) := sorry

/-- `N ∈ W^{1,1}(Q_r) ⇔ |E ∩ (-r,r)| = 0`.  (⇐ from `distDeriv_N`; ⇒ test with
`φ_k(x,y) = χ(kx)ψ(y)`, `k → ∞`, dominated convergence, and `N⁺₁ - N⁻₁ = 2/√(1+bₓ²) ≥ 2/√(1+L²)`.) -/
theorem N_isW11_iff {b : P2 → ℝ} {α : ℝ≥0} {r0 : ℝ} {L K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : PlanarData b α r0 L K) (r : ℝ) (hr : 0 < r) (hrr : r ≤ r0) :
    (∀ i : Fin 2, IsW11loc (Nf (fun w => (w.1, b w)) i) (Q r)) ↔
      volume (Eset b r0 ∩ Ioo (-r) r) = 0 := sorry

/-! ## 13. Section 7 : proof of (b) -/

/-- The characteristic set near `0` is the bi-Lipschitz image of `{0} × E`, and
`μH[1]` of the segment `{0} × E` is `volume E` (Mathlib: `hausdorffMeasure_real`,
`Isometry.hausdorffMeasure_image`, `LipschitzWith.hausdorffMeasure_image_le`,
`AntilipschitzWith.le_hausdorffMeasure_image`). -/
lemma H1_null_iff_of_biLipschitz (ι : ℝ → E3) (E : Set ℝ) (K K' : ℝ≥0)
    (h1 : LipschitzOnWith K ι E) (h2 : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ K' * dist (ι x) (ι y)) :
    μH[1] (ι '' E) = 0 ↔ volume E = 0 := sorry

/-- Near `p ∈ C(S)` (normal form `Φ, b, R`, `ι(v) = p · (z, g z)` with `z = Φ⁻¹(0,v)`),
`C(S) ∩ O = ι '' E`, and `ι` is bi-Lipschitz on `E ∩ (-r,r)`. -/
lemma charSet_local_eq_image (α : ℝ≥0) (S : Set E3) (hS : IsC2AlphaSurface S α) (p : E3)
    (hp : p ∈ charSet S) :
    ∃ (O : Set E3) (ι : ℝ → E3) (E : Set ℝ) (r : ℝ) (K K' : ℝ≥0), IsOpen O ∧ p ∈ O ∧ 0 < r ∧
      E ⊆ Ioo (-r) r ∧ charSet S ∩ O = ι '' E ∧ LipschitzOnWith K ι E ∧
      (∀ x ∈ E, ∀ y ∈ E, dist x y ≤ K' * dist (ι x) (ι y)) := sorry

/-- chart transitions: any `C²` chart `φ` and the graph chart `ψ` have `C¹`-diffeomorphic overlap. -/
lemma chart_transition (S : Set E3) (φ ψ : P2 → E3) (Ω Ω' : Set P2) (hφ : IsChart S φ Ω)
    (hψ : IsChart S ψ Ω') (z : P2) (hz : z ∈ Ω) (hzψ : φ z ∈ ψ '' Ω') :
    ∃ T : PartialHomeomorph P2 P2, z ∈ T.source ∧ ContDiffOn ℝ 1 T T.source ∧
      ContDiffOn ℝ 1 T.symm T.target ∧ ∀ w ∈ T.source, φ w = ψ (T w) := sorry

end HeisenbergCurvature
