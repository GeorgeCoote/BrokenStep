/-
Blueprint for Theorem 1.1 of "Horizontal mean curvature and the horizontal normal near
characteristic points in the Heisenberg group".

Every `theorem`/`lemma` below is a proof obligation (`sorry`).
The only `axiom`s are standard results (§0.6); nothing proved in the paper is assumed.
When the project is split into files, the §-headings are the file boundaries.
-/
import Mathlib

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace Heis

/-! ## §0.1 Ambient spaces.  `E3`, `E2` carry Euclidean norms; `P` is the parameter plane. -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P := ℝ × ℝ

def vec (a b : ℝ) : E2 := !₂[a, b]

section Calculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def dX (u : P → F) (z : P) : F := fderiv ℝ u z (1, 0)
def dY (u : P → F) (z : P) : F := fderiv ℝ u z (0, 1)

/-- `V / |V|`; equal to `0` where `V = 0`. -/
def unit (V : P → F) : P → F := fun z => ‖V z‖⁻¹ • V z

/-- Frobenius norm of the derivative. -/
def frobD (u : P → F) (z : P) : ℝ := Real.sqrt (‖dX u z‖ ^ 2 + ‖dY u z‖ ^ 2)

end Calculus

def divP (N : P → E2) (z : P) : ℝ := dX N z 0 + dY N z 1

section Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsC1Holder (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, ∃ K, ∃ V ∈ 𝓝 x, HolderOnWith K α (fderiv ℝ f) V

def IsC2Holder (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ x ∈ U, ∃ K, ∃ V ∈ 𝓝 x, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) V

end Holder

/-! ## §0.2 Heisenberg group -/

def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

def X1d (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1 p)
def X2d (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2 p)

def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1d f p ^ 2 + X2d f p ^ 2)

/-- Horizontal unit normal (1.2), as a map into ℝ³. Junk value `0` where `W = 0`. -/
def nu (f : E3 → ℝ) (p : E3) : E3 :=
  (X1d f p / Wf f p) • X1 p + (X2d f p / Wf f p) • X2 p

/-- Horizontal mean curvature (1.2). -/
def hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1d (fun q => X1d f q / Wf f q) p + X2d (fun q => X2d f q / Wf f q) p

def hmul (a q : E3) : E3 :=
  !₂[a 0 + q 0, a 1 + q 1, a 2 + q 2 + (a 0 * q 1 - a 1 * q 0) / 2]

/-- Linear part of the left translation by `a`. -/
def hmulLin (a v : E3) : E3 := !₂[v 0, v 1, v 2 + (a 0 * v 1 - a 1 * v 0) / 2]

def hPlane (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {X1 p, X2 p}

/-! ## §0.3 Surfaces.  Embedded, without boundary, class C^{2,α}: locally regular level sets. -/

structure IsDefiningFn (α : ℝ≥0) (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop where
  isOpen : IsOpen U
  smooth : IsC2Holder α f U
  level : S ∩ U = {p ∈ U | f p = 0}
  regular : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefiningFn α S f U

/-- Intrinsic definition: the tangent cone of `S` at `p` is the horizontal plane. -/
def charSet (S : Set E3) : Set E3 := {p ∈ S | tangentConeAt ℝ S p = (hPlane p : Set E3)}

/-- A C² parametrisation of (part of) `S`. -/
structure IsChart (S : Set E3) (ψ : P → E3) (Ω : Set P) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  mapsTo : MapsTo ψ Ω S

/-! ## §0.4 Riemannian surface measure -/

structure RMetric where
  g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  smooth : ContDiff ℝ ∞ g
  symm : ∀ p v w, g p v w = g p w v
  pos : ∀ p v, v ≠ 0 → 0 < g p v v

def areaDensity (G : RMetric) (ψ : P → E3) (z : P) : ℝ :=
  Real.sqrt (G.g (ψ z) (dX ψ z) (dX ψ z) * G.g (ψ z) (dY ψ z) (dY ψ z)
    - G.g (ψ z) (dX ψ z) (dY ψ z) ^ 2)

/-- `σ` is carried by `S` and is given by the area formula in every chart. -/
structure IsSurfaceMeasure (G : RMetric) (S : Set E3) (σ : Measure E3) : Prop where
  carried : σ Sᶜ = 0
  area : ∀ ψ Ω, IsChart S ψ Ω → ∀ A ⊆ ψ '' Ω, MeasurableSet A →
    σ A = ∫⁻ z in Ω ∩ ψ ⁻¹' A, ENNReal.ofReal (areaDensity G ψ z)

/-! ## §0.5 BV and W^{1,1} on planar open sets (absent from Mathlib) -/

section Weak
variable {F : Type*} [NormedAddCommGroup F]

structure IsTest [NormedSpace ℝ F] (Ω : Set P) (φ : P → F) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ω

def HasWeakDeriv [NormedSpace ℝ F] (u gx gy : P → F) (Ω : Set P) : Prop :=
  ∀ φ : P → ℝ, IsTest Ω φ →
    (∫ z, dX φ z • u z) = -(∫ z, φ z • gx z) ∧
    (∫ z, dY φ z • u z) = -(∫ z, φ z • gy z)

def MemW11 [NormedSpace ℝ F] (u : P → F) (Ω : Set P) : Prop :=
  IntegrableOn u Ω ∧ ∃ gx gy : P → F,
    IntegrableOn gx Ω ∧ IntegrableOn gy Ω ∧ HasWeakDeriv u gx gy Ω

/-- Finite total variation (dual formulation, AFP Proposition 3.6). -/
def HasBddVar [InnerProductSpace ℝ F] (u : P → F) (Ω : Set P) : Prop :=
  ∃ M : ℝ, ∀ φ₁ φ₂ : P → F, IsTest Ω φ₁ → IsTest Ω φ₂ →
    (∀ z, ‖φ₁ z‖ ^ 2 + ‖φ₂ z‖ ^ 2 ≤ 1) →
    ∫ z, (inner ℝ (u z) (dX φ₁ z) + inner ℝ (u z) (dY φ₂ z)) ≤ M

def MemBV [InnerProductSpace ℝ F] (u : P → F) (Ω : Set P) : Prop :=
  IntegrableOn u Ω ∧ HasBddVar u Ω

def Locally' (Q : Set P → Prop) (Ω : Set P) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ Q V

end Weak

def MemBVLocOn (S U : Set E3) (u : E3 → E3) : Prop :=
  ∀ ψ Ω, IsChart (S ∩ U) ψ Ω → Locally' (MemBV (u ∘ ψ)) Ω

def MemW11LocOn (S U : Set E3) (u : E3 → E3) : Prop :=
  ∀ ψ Ω, IsChart (S ∩ U) ψ Ω → Locally' (MemW11 (u ∘ ψ)) Ω

/-! ## §0.6 Axioms: standard results not in Mathlib -/

structure IsBoundedDiffeo (Φ : OpenPartialHomeomorph P P) : Prop where
  smooth : ContDiffOn ℝ 1 Φ Φ.source
  smooth_symm : ContDiffOn ℝ 1 Φ.symm Φ.target
  bound : ∃ M : ℝ, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M
  bound_symm : ∃ M : ℝ, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M

/-- AFP, *Functions of bounded variation*, Theorem 3.16. -/
axiom memBV_comp {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Φ : OpenPartialHomeomorph P P} (hΦ : IsBoundedDiffeo Φ)
    {u : P → F} (hu : MemBV u Φ.target) : MemBV (u ∘ Φ) Φ.source

/-- Ziemer, *Weakly differentiable functions*, Theorem 2.2.2. -/
axiom memW11_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Φ : OpenPartialHomeomorph P P} (hΦ : IsBoundedDiffeo Φ)
    {u : P → F} (hu : MemW11 u Φ.target) : MemW11 (u ∘ Φ) Φ.source

/-- Existence of the Riemannian surface measure. Used only to show that the hypothesis
`IsSurfaceMeasure` is not vacuous; the main theorem does not depend on it. -/
axiom exists_surfaceMeasure {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S) (G : RMetric) :
    ∃ σ, IsSurfaceMeasure G S σ

/-! ## §1 Foundations (implicit in the paper) -/

lemma exists_chart {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S) {p : E3} (hp : p ∈ S)
    {U : Set E3} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ ψ Ω, IsChart (S ∩ U) ψ Ω ∧ p ∈ ψ '' Ω ∧ ∃ V ∈ 𝓝 p, S ∩ V ⊆ ψ '' Ω := by sorry

lemma mem_charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S f U)
    {p : E3} (hp : p ∈ S ∩ U) : p ∈ charSet S ↔ X1d f p = 0 ∧ X2d f p = 0 := by sorry

/-- Change of defining function: a locally constant sign. -/
lemma sign_of_defining {α : ℝ≥0} {S U U' : Set E3} {f f' : E3 → ℝ}
    (hf : IsDefiningFn α S f U) (hf' : IsDefiningFn α S f' U') {p : E3} (hp : p ∈ S ∩ U ∩ U') :
    ∃ V ∈ 𝓝 p, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ q ∈ S ∩ V,
      nu f q = ε • nu f' q ∧ (q ∉ charSet S → hcurv f q = ε * hcurv f' q) := by sorry

/-- Transition maps between charts are locally bounded C¹ diffeomorphisms. -/
lemma chart_transition {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S) {ψ ψ' : P → E3}
    {Ω Ω' : Set P} (h : IsChart S ψ Ω) (h' : IsChart S ψ' Ω') {z z' : P} (hz : z ∈ Ω)
    (hz' : z' ∈ Ω') (heq : ψ z = ψ' z') :
    ∃ Φ : OpenPartialHomeomorph P P, IsBoundedDiffeo Φ ∧ z ∈ Φ.source ∧ Φ z = z' ∧
      Φ.source ⊆ Ω ∧ Φ.target ⊆ Ω' ∧ EqOn (ψ' ∘ Φ) ψ Φ.source := by sorry

/-! ## §2 Reduction to a planar field -/

lemma translate_defining {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S f U)
    (a : E3) :
    IsDefiningFn α (hmul a ⁻¹' S) (f ∘ hmul a) (hmul a ⁻¹' U) := by sorry

lemma translate_quantities (a q : E3) (f : E3 → ℝ) (hf : ContDiffAt ℝ 2 f (hmul a q)) :
    nu f (hmul a q) = hmulLin a (nu (f ∘ hmul a) q) ∧
    (Wf f (hmul a q) ≠ 0 → hcurv f (hmul a q) = hcurv (f ∘ hmul a) q) := by sorry

lemma translate_charSet (S : Set E3) (a : E3) :
    charSet (hmul a ⁻¹' S) = hmul a ⁻¹' charSet S := by sorry

def graphMap (g : P → ℝ) (z : P) : E3 := !₂[z.1, z.2, g z]
def graphFn (g : P → ℝ) (p : E3) : ℝ := p 2 - g (p 0, p 1)
/-- The planar field (2.1). -/
def hField (g : P → ℝ) (z : P) : E2 := vec (-(dX g z) - z.2 / 2) (-(dY g z) + z.1 / 2)

/-- At a characteristic point translated to `0`, `S` is a graph with horizontal tangent. -/
lemma exists_graph {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S f U)
    {p : E3} (hp : p ∈ U) (hc : p ∈ charSet S) :
    ∃ (g : P → ℝ) (Ω : Set P) (W : Set E3), IsOpen Ω ∧ (0 : P) ∈ Ω ∧ IsOpen W ∧ p ∈ W ∧
      W ⊆ U ∧ IsC2Holder α g Ω ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      S ∩ W = (fun z => hmul p (graphMap g z)) '' Ω := by sorry

/-- Formulas (2.1)–(2.3). -/
lemma graph_formulas {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {z : P} (hz : z ∈ Ω) :
    vec (X1d (graphFn g) (graphMap g z)) (X2d (graphFn g) (graphMap g z)) = hField g z ∧
    dX (hField g) z 1 - dY (hField g) z 0 = 1 ∧
    (hField g z ≠ 0 →
      nu (graphFn g) (graphMap g z) =
        !₂[unit (hField g) z 0, unit (hField g) z 1,
            (z.1 * unit (hField g) z 1 - z.2 * unit (hField g) z 0) / 2] ∧
      hcurv (graphFn g) (graphMap g z) = divP (unit (hField g)) z ∧
      |divP (unit (hField g)) z| ≤ Real.sqrt 2 * frobD (unit (hField g)) z) := by sorry

lemma charSet_graph {S W : Set E3} {p : E3} {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω)
    (hW : IsOpen W) (hg : ContDiffOn ℝ 2 g Ω)
    (hS : S ∩ W = (fun z => hmul p (graphMap g z)) '' Ω) :
    charSet S ∩ W = (fun z => hmul p (graphMap g z)) '' {z ∈ Ω | hField g z = 0} := by sorry

/-! ## §3 Normal form (Lemma 3.1) -/

structure NormalForm (α : ℝ≥0) (V : P → E2) where
  Φ : OpenPartialHomeomorph P P
  R : E2 ≃ₗᵢ[ℝ] E2
  b : P → ℝ
  zero_mem : (0 : P) ∈ Φ.source
  map_zero : Φ 0 = 0
  bdd : IsBoundedDiffeo Φ
  holder : IsC1Holder α Φ Φ.source
  holder_symm : IsC1Holder α Φ.symm Φ.target
  holder_b : IsC1Holder α b Φ.target
  b_zero : b 0 = 0
  eq : ∀ w ∈ Φ.target, R (V (Φ.symm w)) = vec w.1 (b w)

theorem lemma_3_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → E2} {Ω : Set P}
    (hΩ : IsOpen Ω) (h0 : (0 : P) ∈ Ω) (hV : IsC1Holder α V Ω) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω, dX V z 1 - dY V z 0 = 1) :
    ∃ nf : NormalForm α V, nf.Φ.source ⊆ Ω := by sorry

/-! ## §4 Pointwise bound and integration in `x` -/

def Q (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r
def model (b : P → ℝ) (z : P) : E2 := vec z.1 (b z)
def Nb (b : P → ℝ) : P → E2 := unit (model b)
def trace (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- The standing assumptions of §4. -/
structure Box (α : ℝ≥0) (b : P → ℝ) (r0 L K : ℝ) : Prop where
  pos : 0 < r0
  le_one : r0 ≤ 1
  L_nonneg : 0 ≤ L
  K_nonneg : 0 ≤ K
  smooth : ∃ U, IsOpen U ∧ Icc (-r0) r0 ×ˢ Icc (-r0) r0 ⊆ U ∧ ContDiffOn ℝ 1 b U
  zero : b 0 = 0
  lip : ∀ z ∈ Icc (-r0) r0 ×ˢ Icc (-r0) r0, |dX b z| ≤ L ∧ |dY b z| ≤ L
  holder : ∀ z ∈ Icc (-r0) r0 ×ˢ Icc (-r0) r0, ∀ w ∈ Icc (-r0) r0 ×ˢ Icc (-r0) r0,
    |dX b z - dX b w| ≤ K * dist z w ^ (α : ℝ) ∧ |dY b z - dY b w| ≤ K * dist z w ^ (α : ℝ)

lemma exists_box {α : ℝ≥0} (hα : 0 < α) {b : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω)
    (h0 : (0 : P) ∈ Ω) (hb : IsC1Holder α b Ω) (hb0 : b 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r0 L K, r0 ≤ ρ ∧ Q r0 ⊆ Ω ∧ Box α b r0 L K := by sorry

section Box
variable {α : ℝ≥0} {b : P → ℝ} {r0 L K : ℝ}

/-- (4.2) -/
lemma norm_derivs (hb : Box α b r0 L K) {z : P} (hz : z ∈ Q r0) (hV : model b z ≠ 0) :
    ‖dX (Nb b) z‖ = |b z - z.1 * dX b z| / (z.1 ^ 2 + b z ^ 2) ∧
    ‖dY (Nb b) z‖ = |z.1 * dY b z| / (z.1 ^ 2 + b z ^ 2) := by sorry

lemma denom_bound (hb : Box α b r0 L K) {z : P} (hz : z ∈ Q r0) :
    z.1 ^ 2 + trace b z.2 ^ 2 ≤ (2 + 2 * L ^ 2) * (z.1 ^ 2 + b z ^ 2) := by sorry

lemma numer_bounds (hb : Box α b r0 L K) {z : P} (hz : z ∈ Q r0) :
    |b z - z.1 * dX b z| ≤ |trace b z.2| + K * |z.1| ^ (1 + (α : ℝ)) ∧
    |dY b z| ≤ |deriv (trace b) z.2| + K * |z.1| ^ (α : ℝ) := by sorry

theorem lemma_4_1 (hb : Box α b r0 L K) {z : P} (hz : z ∈ Q r0) (hV : model b z ≠ 0) :
    frobD (Nb b) z ≤ (2 + 2 * L ^ 2) * max 1 (2 * K) *
      ((|trace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (trace b) z.2|)
        / (z.1 ^ 2 + trace b z.2 ^ 2)) := by sorry

end Box

lemma int_const_term {r a : ℝ} (hr : 0 < r) (ha : a ≠ 0) :
    ∫ x in (-r)..r, |a| / (x ^ 2 + a ^ 2) ≤ Real.pi := by sorry

lemma int_log_term {r a : ℝ} (hr : 0 < r) (ha : a ≠ 0) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + a ^ 2) = Real.log (1 + r ^ 2 / a ^ 2) := by sorry

lemma int_power_term {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∫ x in (-r)..r, |x| ^ (α - 1) = 2 * r ^ α / α := by sorry

lemma simple_zeros_countable (h : ℝ → ℝ) :
    {y | h y = 0 ∧ deriv h y ≠ 0}.Countable := by sorry

def Fr (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (4.3). Note `Fr r 0 = 0` in Lean; this only matters on a null set or where `h' = 0`. -/
theorem eq_4_3 {α : ℝ≥0} (hα : 0 < α) {b : P → ℝ} {r0 L K : ℝ} (hb : Box α b r0 L K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in Q r, ENNReal.ofReal (frobD (Nb b) z) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (2 * Real.pi * r + 4 / α * r ^ (1 + (α : ℝ))) +
            ∫⁻ y in Ioo (-r) r,
              ENNReal.ofReal (|deriv (trace b) y| * Fr r (trace b y))) := by sorry

/-! ## §5 The logarithmic integral (Lemma 5.1) -/

/-- (5.2) as an inequality, with the constant `c_p^p` independent of `r`. -/
lemma Fr_Lp {L p : ℝ} (hL : 0 < L) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r, 0 < r →
      ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Fr r τ ^ p) = ENNReal.ofReal (c * r) := by
  sorry

/-- (5.3) -/
lemma subst_on_piece {h h' : ℝ → ℝ} {a b r : ℝ}
    (hd : ∀ y ∈ Ioo a b, HasDerivAt h (h' y) y) (hne : ∀ y ∈ Ioo a b, h' y ≠ 0) :
    ∫⁻ y in Ioo a b, ENNReal.ofReal (|h' y| * Fr r (h y)) =
      ∫⁻ τ in h '' Ioo a b, ENNReal.ofReal (Fr r τ) := by sorry

/-- A component with `h' = 0` at one end has a short image. -/
lemma image_length {h h' : ℝ → ℝ} {a b : ℝ} {α K : ℝ≥0} (hab : a < b)
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt h (h' y) (Icc a b) y)
    (hH : HolderOnWith K α h' (Icc a b)) (hend : h' a = 0 ∨ h' b = 0) :
    volume (h '' Ioo a b) ≤ ENNReal.ofReal (K * (b - a) ^ (1 + (α : ℝ))) := by sorry

/-- Countable decomposition of an open subset of ℝ into its components. -/
lemma open_eq_iUnion_Ioo {s : Set ℝ} (hs : IsOpen s) (hb : Bornology.IsBounded s) :
    ∃ I : Set (ℝ × ℝ), I.Countable ∧ I.PairwiseDisjoint (fun j => Ioo j.1 j.2) ∧
      s = ⋃ j ∈ I, Ioo j.1 j.2 ∧ ∀ j ∈ I, j.1 < j.2 ∧ j.1 ∉ s ∧ j.2 ∉ s := by sorry

theorem lemma_5_1 {α K : ℝ≥0} (hα : 0 < α) {r0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    {h h' : ℝ → ℝ}
    (hd : ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt h (h' y) (Icc (-r0) r0) y)
    (hH : HolderOnWith K α h' (Icc (-r0) r0)) (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|h' y| * Fr r (h y)) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- (5.4) -/
theorem eq_5_4 {α : ℝ≥0} (hα : 0 < α) {b : P → ℝ} {r0 L K : ℝ} (hb : Box α b r0 L K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in Q r, ENNReal.ofReal (frobD (Nb b) z) ≤ ENNReal.ofReal (C * r) := by sorry

/-! ## §6 Integrability of the curvature -/

def disc (r : ℝ) : Set P := {z | z.1 ^ 2 + z.2 ^ 2 < r ^ 2}

/-- (3.3) combined with (5.4), in the original planar coordinates. -/
theorem planar_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → E2} {Ω : Set P}
    (hΩ : IsOpen Ω) (h0 : (0 : P) ∈ Ω) (hV : IsC1Holder α V Ω) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω, dX V z 1 - dY V z 0 = 1) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ disc ρ ⊆ Ω ∧ volume (disc ρ ∩ {z | V z = 0}) = 0 ∧
      ∀ r, 0 < r → r < ρ →
        ∫⁻ z in disc r, ENNReal.ofReal (frobD (unit V) z) ≤ ENNReal.ofReal (C * r) := by sorry

theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    (G : RMetric) (σ : Measure E3) (hσ : IsSurfaceMeasure G S σ) :
    σ (charSet S) = 0 ∧
    ∀ (f : E3 → ℝ) (U : Set E3), IsDefiningFn α S f U →
      LocallyIntegrableOn (hcurv f) (S ∩ U) σ ∧
      ∀ p ∈ S ∩ U, ∃ C : ℝ, ∃ rp > 0, ∀ r, 0 < r → r < rp →
        ∫⁻ q in S ∩ ball p r, ‖hcurv f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by sorry

/-- Needed in (b): `nu f ∘ ψ` takes its junk value only on a null set. -/
lemma chart_null {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    {ψ : P → E3} {Ω : Set P} (hψ : IsChart S ψ Ω) :
    volume (Ω ∩ ψ ⁻¹' charSet S) = 0 := by sorry

/-! ## §7 The horizontal normal -/

def Eset (b : P → ℝ) (r : ℝ) : Set ℝ := {y ∈ Ioo (-r) r | trace b y = 0}

/-- `N⁺` of (7.2); `N⁻ = -N⁺`. -/
def Nplus (b : P → ℝ) (y : ℝ) : E2 :=
  (Real.sqrt (1 + dX b (0, y) ^ 2))⁻¹ • vec 1 (dX b (0, y))

lemma one_sided_limits {α : ℝ≥0} {b : P → ℝ} {r0 L K : ℝ} (hb : Box α b r0 L K)
    {y : ℝ} (hy : y ∈ Eset b r0) :
    Tendsto (fun x => Nb b (x, y)) (𝓝[>] 0) (𝓝 (Nplus b y)) ∧
    Tendsto (fun x => Nb b (x, y)) (𝓝[<] 0) (𝓝 (-Nplus b y)) := by sorry

/-- Proposition 7.1, formula (7.1), in integration-by-parts form.
Proved directly by Fubini: no mollification `N_ε`, no BV trace theory. -/
theorem prop_7_1 {α : ℝ≥0} (hα : 0 < α) {b : P → ℝ} {r0 L K : ℝ} (hb : Box α b r0 L K) :
    IntegrableOn (dX (Nb b)) (Q r0) ∧ IntegrableOn (dY (Nb b)) (Q r0) ∧
    ∀ φ : P → ℝ, IsTest (Q r0) φ →
      (∫ z, dX φ z • Nb b z) =
          -(∫ z in Q r0, φ z • dX (Nb b) z)
          - (∫ y in Eset b r0, φ (0, y) • ((2 : ℝ) • Nplus b y)) ∧
      (∫ z, dY φ z • Nb b z) = -(∫ z in Q r0, φ z • dY (Nb b) z) := by sorry

theorem model_memBV {α : ℝ≥0} (hα : 0 < α) {b : P → ℝ} {r0 L K : ℝ} (hb : Box α b r0 L K) :
    MemBV (Nb b) (Q r0) := by sorry

theorem model_memW11_iff {α : ℝ≥0} (hα : 0 < α) {b : P → ℝ} {r0 L K : ℝ}
    (hb : Box α b r0 L K) {r : ℝ} (hr : 0 < r) (hr' : r ≤ r0) :
    MemW11 (Nb b) (Q r) ↔ volume (Eset b r) = 0 := by sorry

/-- Characteristic set in normal-form coordinates, and its length. -/
theorem length_iff {α : ℝ≥0} (hα : 0 < α) {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω)
    (hg : IsC2Holder α g Ω) (nf : NormalForm α (hField g)) (hsub : nf.Φ.source ⊆ Ω)
    {r : ℝ} (hr : 0 < r) (hQ : closure (Q r) ⊆ nf.Φ.target) :
    μH[1] ((fun w => graphMap g (nf.Φ.symm w)) '' (Q r ∩ {w | model nf.b w = 0})) = 0 ↔
      volume (Eset nf.b r) = 0 := by sorry

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    {f : E3 → ℝ} {U : Set E3} (hf : IsDefiningFn α S f U) :
    MemBVLocOn S U (nu f) ∧ (MemW11LocOn S U (nu f) ↔ μH[1] (charSet S ∩ U) = 0) := by sorry

end Heis
