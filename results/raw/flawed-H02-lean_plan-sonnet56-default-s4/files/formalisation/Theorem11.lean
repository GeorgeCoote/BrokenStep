/-
Blueprint for Theorem 1.1 of "Horizontal mean curvature and the horizontal normal
near characteristic points in the Heisenberg group".

`sorry`  = a result still to be proved (see PLAN.md for the route).
`axiom`  = a standard result from the literature, not proved in the paper.
§9 assembles Theorem 1.1 from the intermediate results.
-/
import Mathlib

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace HeisenbergMC

/-- `ℝ³` with the Euclidean norm, so that `Metric.ball` is the Euclidean ball `B(p,r)`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate plane. NB: the norm on `ℝ × ℝ` is the sup norm (so that balls are the
squares `Q_r`). Euclidean lengths of planar vectors must use `eucl`, never `‖·‖`. -/
abbrev P := ℝ × ℝ

/-! ## §0. Regularity -/

section Regularity
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Class `C^{1,α}` on `U`: `C¹`, with derivative locally `α`-Hölder. -/
def IsC1α (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, ∃ t ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) t

/-- Class `C^{2,α}` on `U`. -/
def IsC2α (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 f U ∧ IsC1α α (fderiv ℝ f) U

end Regularity

/-! ## §1. The Heisenberg group, surfaces, ν, H, the measure -/

def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def dX1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1 p)
def dX2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2 p)

/-- `W = |∇_H f|`. -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (dX1 f p ^ 2 + dX2 f p ^ 2)

/-- Components of the horizontal normal in the frame `X1, X2`; junk value `0` on `W = 0`. -/
def nu1 (f : E3 → ℝ) (p : E3) : ℝ := dX1 f p / Wf f p
def nu2 (f : E3 → ℝ) (p : E3) : ℝ := dX2 f p / Wf f p

/-- The horizontal unit normal as a vector of `ℝ³`. -/
def nu (f : E3 → ℝ) (p : E3) : E3 := nu1 f p • X1 p + nu2 f p • X2 p

/-- The horizontal mean curvature (1.2); meaningful where `Wf f p ≠ 0`. -/
def meanCurv (f : E3 → ℝ) (p : E3) : ℝ := dX1 (nu1 f) p + dX2 (nu2 f) p

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefiningFunction (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : IsC2α α f U
  zeroSet : S ∩ U = {p ∈ U | f p = 0}
  regular : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

/-- Embedded surface without boundary of class `C^{2,α}`. -/
def IsC2αSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

def tangentPlane (S : Set E3) (p : E3) : Submodule ℝ E3 :=
  Submodule.span ℝ (tangentConeAt ℝ S p)

def horizontalPlane (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {X1 p, X2 p}

/-- The characteristic set `C(S)`. -/
def charSet (S : Set E3) : Set E3 := {p ∈ S | tangentPlane S p = horizontalPlane p}

/-- All that is used about `σ`: it lives on `S` and is locally dominated by the
two-dimensional Hausdorff measure of `S`. Any Riemannian surface measure has this
property (`riemannian_dominated`), so theorems assuming it are stronger than the paper's. -/
def SurfaceDominated (σ : Measure E3) (S : Set E3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ p ∈ S, ∃ V : Set E3, IsOpen V ∧ p ∈ V ∧
    ∃ C : ℝ≥0, σ.restrict V ≤ C • (μH[2] : Measure E3).restrict (S ∩ V)

/-- A continuous Riemannian metric on `ℝ³`. -/
structure RMetric where
  g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  cont : Continuous g
  symm : ∀ p v w, g p v w = g p w v
  pos : ∀ p v, v ≠ 0 → 0 < g p v v

/-- `√det` of the Gram matrix of `G p` on a Euclidean-orthonormal basis of `T`. -/
def areaFactor (G : RMetric) (p : E3) (T : Submodule ℝ E3) : ℝ :=
  let b := stdOrthonormalBasis ℝ T
  Real.sqrt (Matrix.det (Matrix.of fun i j => G.g p (b i : E3) (b j : E3)))

/-- The surface measure of `G` (up to the constant `4/π` in Mathlib's normalisation
of `μH[2]`; this identification is the area formula and is not used in any proof). -/
def riemannianSurfaceMeasure (G : RMetric) (S : Set E3) : Measure E3 :=
  ((μH[2] : Measure E3).restrict S).withDensity
    fun p => ENNReal.ofReal (areaFactor G p (tangentPlane S p))

theorem riemannian_dominated {α : ℝ≥0} {S : Set E3} (hS : IsC2αSurface α S) (G : RMetric) :
    SurfaceDominated (riemannianSurfaceMeasure G S) S := sorry

/-- Converse domination: guards against the definition above being accidentally `0`. -/
theorem riemannian_dominates {α : ℝ≥0} {S : Set E3} (hS : IsC2αSurface α S) (G : RMetric) :
    ∀ p ∈ S, ∃ V : Set E3, IsOpen V ∧ p ∈ V ∧ ∃ C : ℝ≥0,
      (μH[2] : Measure E3).restrict (S ∩ V) ≤ C • (riemannianSurfaceMeasure G S).restrict V :=
  sorry

theorem mem_charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ S ∩ U) :
    p ∈ charSet S ↔ dX1 f p = 0 ∧ dX2 f p = 0 := sorry

/-! ## §2. Function spaces (not in Mathlib) -/

def dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : P → F) (z : P) : F :=
  fderiv ℝ u z (1, 0)
def dy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : P → F) (z : P) : F :=
  fderiv ℝ u z (0, 1)

structure IsTest (W : Set P) (φ : P → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ W

/-- `u ∈ BV(W)`: integrable with finite total variation. -/
def IsBVOn (u : P → ℝ) (W : Set P) : Prop :=
  IntegrableOn u W ∧ ∃ C : ℝ, ∀ φ ψ : P → ℝ, IsTest W φ → IsTest W ψ →
    (∀ z, φ z ^ 2 + ψ z ^ 2 ≤ 1) → |∫ z in W, u z * (dx φ z + dy ψ z)| ≤ C

/-- `(gx, gy)` is the weak gradient of `u` on `W`. -/
def HasWeakGradOn (u gx gy : P → ℝ) (W : Set P) : Prop :=
  IntegrableOn gx W ∧ IntegrableOn gy W ∧ ∀ φ : P → ℝ, IsTest W φ →
    (∫ z in W, u z * dx φ z) = -(∫ z in W, gx z * φ z) ∧
    (∫ z in W, u z * dy φ z) = -(∫ z in W, gy z * φ z)

def IsW11On (u : P → ℝ) (W : Set P) : Prop :=
  IntegrableOn u W ∧ ∃ gx gy, HasWeakGradOn u gx gy W

/-- The local version of a function space. -/
def LocOn (Q : (P → ℝ) → Set P → Prop) (u : P → ℝ) (Ω : Set P) : Prop :=
  ∀ z ∈ Ω, ∃ W : Set P, IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧ Q u W

/-- A `C²` local parametrisation of (part of) `M`. -/
structure IsChart (M : Set E3) (Ω : Set P) (ψ : P → E3) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  maps : MapsTo ψ Ω M
  inj : InjOn ψ Ω
  imm : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)

/-- Charts cover `S ∩ U`, so the quantification over all charts in `NuIn` is not vacuous. -/
theorem exists_chart {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) : ∃ Ω ψ, IsChart (S ∩ U) Ω ψ ∧ p ∈ ψ '' Ω := sorry

/-- "`ν ∈ Q_loc(M; ℝ³)`": componentwise in every `C²` chart. -/
def NuIn (Q : (P → ℝ) → Set P → Prop) (f : E3 → ℝ) (M : Set E3) : Prop :=
  ∀ Ω ψ, IsChart M Ω ψ → ∀ i : Fin 3, LocOn Q (fun z => nu f (ψ z) i) Ω

/-- A `C¹` diffeomorphism `W ≃ W'` with bounded derivatives both ways. -/
structure IsBddDiffeo (Φ Ψ : P → P) (W W' : Set P) : Prop where
  isOpen_dom : IsOpen W
  isOpen_cod : IsOpen W'
  maps : MapsTo Φ W W'
  maps_inv : MapsTo Ψ W' W
  left_inv : LeftInvOn Ψ Φ W
  right_inv : RightInvOn Ψ Φ W'
  smooth : ContDiffOn ℝ 1 Φ W
  smooth_inv : ContDiffOn ℝ 1 Ψ W'
  bounded : ∃ M : ℝ, (∀ z ∈ W, ‖fderiv ℝ Φ z‖ ≤ M) ∧ ∀ w ∈ W', ‖fderiv ℝ Ψ w‖ ≤ M

/-- STANDARD (Ambrosio–Fusco–Pallara, Theorem 3.16): invariance of BV. -/
axiom isBVOn_comp_diffeo {Φ Ψ : P → P} {W W' : Set P} (h : IsBddDiffeo Φ Ψ W W')
    {u : P → ℝ} (hu : IsBVOn u W') : IsBVOn (u ∘ Φ) W

/-- STANDARD (Ziemer, Weakly Differentiable Functions, Theorem 2.2.2): invariance of W^{1,1}. -/
axiom isW11On_comp_diffeo {Φ Ψ : P → P} {W W' : Set P} (h : IsBddDiffeo Φ Ψ W W')
    {u : P → ℝ} (hu : IsW11On u W') : IsW11On (u ∘ Φ) W

/-! ## §3. Reduction to a planar field (paper §2) -/

def leftTrans (a q : E3) : E3 := !₂[a 0 + q 0, a 1 + q 1, a 2 + q 2 + (a 0 * q 1 - a 1 * q 0) / 2]

/-- Linear part of `leftTrans a`. -/
def leftLin (a v : E3) : E3 := !₂[v 0, v 1, v 2 + (a 0 * v 1 - a 1 * v 0) / 2]

/-- Naturality under left translation. Everything else (invariance of surfaces, `C(S)`,
domination of `σ`) follows from this and the fact that `leftTrans a` is bi-Lipschitz
on bounded sets. -/
theorem leftTrans_naturality (a : E3) (f : E3 → ℝ) (q : E3)
    (hf : DifferentiableAt ℝ f q) :
    let f' := f ∘ leftTrans (-a)
    dX1 f' (leftTrans a q) = dX1 f q ∧ dX2 f' (leftTrans a q) = dX2 f q ∧
      nu f' (leftTrans a q) = leftLin a (nu f q) := sorry

theorem leftTrans_meanCurv {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (a : E3)
    (hf : IsDefiningFunction α S U f) {q : E3} (hq : q ∈ S ∩ U) (hW : Wf f q ≠ 0) :
    meanCurv (f ∘ leftTrans (-a)) (leftTrans a q) = meanCurv f q := sorry

def eucl (v : P) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
def unit (v : P) : P := (v.1 / eucl v, v.2 / eucl v)
/-- Frobenius norm of the derivative of a planar field. -/
def frobD (F : P → P) (z : P) : ℝ :=
  Real.sqrt ((dx F z).1 ^ 2 + (dx F z).2 ^ 2 + (dy F z).1 ^ 2 + (dy F z).2 ^ 2)

/-- The square `Q_r = (-r,r)²`. -/
def Qsq (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r

/-- The planar field (2.1) and the graph map. -/
def Vg (g : P → ℝ) (z : P) : P := (-(dx g z) - z.2 / 2, -(dy g z) + z.1 / 2)
def graphMap (g : P → ℝ) (z : P) : E3 := !₂[z.1, z.2, g z]

/-- Near the origin `S` is the graph of `g` over `Q_δ`. -/
structure CharGraph (α : ℝ≥0) (S W : Set E3) (δ : ℝ) (g : P → ℝ) : Prop where
  pos : 0 < δ
  smooth : IsC2α α g (Qsq δ)
  g_zero : g 0 = 0
  dg_zero : fderiv ℝ g 0 = 0
  isOpen : IsOpen W
  zero_mem : (0 : E3) ∈ W
  eq_graph : S ∩ W = graphMap g '' Qsq δ

theorem exists_charGraph {α : ℝ≥0} (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2αSurface α S)
    (h0 : (0 : E3) ∈ charSet S) : ∃ W δ g, CharGraph α S W δ g := sorry

/-- (2.3): `[X1,X2]f = 1`. -/
theorem curl_Vg {α : ℝ≥0} {g : P → ℝ} {δ : ℝ} (hg : IsC2α α g (Qsq δ)) {z : P}
    (hz : z ∈ Qsq δ) : dx (fun w => (Vg g w).2) z - dy (fun w => (Vg g w).1) z = 1 := sorry

/-- (2.2) for an ARBITRARY defining function `f`. The sign `ε` is that of `∂_t f`.
The statement on `meanCurv` is where "H depends only on S up to sign" gets proved. -/
theorem graph_formulas {α : ℝ≥0} {S U W : Set E3} {f : E3 → ℝ} {δ : ℝ} {g : P → ℝ}
    (hf : IsDefiningFunction α S U f) (hg : CharGraph α S W δ g) (h0 : (0 : E3) ∈ U) :
    ∃ δ' ε : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ (ε = 1 ∨ ε = -1) ∧ ∀ z ∈ Qsq δ',
      graphMap g z ∈ U ∧
      nu1 f (graphMap g z) = ε * (unit (Vg g z)).1 ∧
      nu2 f (graphMap g z) = ε * (unit (Vg g z)).2 ∧
      (graphMap g z ∈ charSet S ↔ Vg g z = 0) ∧
      (Vg g z ≠ 0 → meanCurv f (graphMap g z)
          = ε * (dx (fun w => (unit (Vg g w)).1) z + dy (fun w => (unit (Vg g w)).2) z)) :=
  sorry

/-- Transfer of `σ` to the parameter square (`graphMap g` is Lipschitz near `0`). -/
theorem sigma_le_graph {α : ℝ≥0} {S W : Set E3} {δ : ℝ} {g : P → ℝ} {σ : Measure E3}
    (hσ : SurfaceDominated σ S) (hg : CharGraph α S W δ g) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∃ V : Set E3, IsOpen V ∧ (0 : E3) ∈ V ∧ ∃ C : ℝ≥0,
      σ.restrict V ≤ C • Measure.map (graphMap g) (volume.restrict (Qsq δ')) := sorry

/-! ## §4. Normal form (paper Lemma 3.1) -/

/-- Data of §4 of the paper: `b ∈ C^{1,α}(Q_{r0})` with explicit constants. -/
structure NormalField (α : ℝ≥0) (r0 L K : ℝ) (b : P → ℝ) : Prop where
  α_pos : 0 < α
  α_le : α ≤ 1
  r0_pos : 0 < r0
  r0_le : r0 ≤ 1
  L_nonneg : 0 ≤ L
  K_nonneg : 0 ≤ K
  smooth : ContDiffOn ℝ 1 b (Qsq r0)
  b_zero : b 0 = 0
  bound_x : ∀ z ∈ Qsq r0, |dx b z| ≤ L
  bound_y : ∀ z ∈ Qsq r0, |dy b z| ≤ L
  holder_x : ∀ z ∈ Qsq r0, ∀ w ∈ Qsq r0, |dx b z - dx b w| ≤ K * ‖z - w‖ ^ (α : ℝ)
  holder_y : ∀ z ∈ Qsq r0, ∀ w ∈ Qsq r0, |dy b z - dy b w| ≤ K * ‖z - w‖ ^ (α : ℝ)

def field (b : P → ℝ) (z : P) : P := (z.1, b z)
def Nf (b : P → ℝ) (z : P) : P := unit (field b z)
def hb (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)
def hb' (b : P → ℝ) (y : ℝ) : ℝ := dy b (0, y)
def zeroSetE (b : P → ℝ) (r : ℝ) : Set ℝ := {y ∈ Ioo (-r) r | hb b y = 0}

/-- Lemma 3.1: `R (V (Ψ w)) = (w.1, b w)` with `R` orthogonal and `Ψ = Φ⁻¹`. -/
structure NormalForm (α : ℝ≥0) (V : P → P) where
  R : P ≃L[ℝ] P
  orth : ∀ v, eucl (R v) = eucl v
  Φ : P → P
  Ψ : P → P
  Ω : Set P
  Ω' : Set P
  diffeo : IsBddDiffeo Φ Ψ Ω Ω'
  zero_mem : (0 : P) ∈ Ω
  Φ_zero : Φ 0 = 0
  r0 : ℝ
  L : ℝ
  K : ℝ
  b : P → ℝ
  field_b : NormalField α r0 L K b
  sub : Qsq r0 ⊆ Ω'
  eq : ∀ w ∈ Qsq r0, R (V (Ψ w)) = field b w

theorem lemma_3_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {δ : ℝ} (hδ : 0 < δ) {g : P → ℝ}
    (hg : IsC2α α g (Qsq δ)) (h0 : fderiv ℝ g 0 = 0) :
    ∃ F : NormalForm α (Vg g), F.Ω ⊆ Qsq δ := sorry

/-- (3.3). -/
theorem eq_3_3 {α : ℝ≥0} {V : P → P} (F : NormalForm α V) :
    ∃ Λ C ρ : ℝ, 0 < Λ ∧ 0 ≤ C ∧ 0 < ρ ∧ Qsq ρ ⊆ F.Ω ∧ ∀ r, 0 < r → r ≤ ρ →
      MapsTo F.Φ (Qsq r) (Qsq (Λ * r)) ∧
      ∫⁻ z in Qsq r, ENNReal.ofReal (frobD (fun z => unit (V z)) z)
        ≤ ENNReal.ofReal C * ∫⁻ w in Qsq (Λ * r), ENNReal.ofReal (frobD (Nf F.b) w) := sorry

/-- End of §3: the projection of `C(S)` is Lebesgue-null near `0`. -/
theorem null_zeros {α : ℝ≥0} {V : P → P} (F : NormalForm α V) :
    ∃ ρ : ℝ, 0 < ρ ∧ Qsq ρ ⊆ F.Ω ∧ volume {z ∈ Qsq ρ | V z = 0} = 0 := sorry

/-! ## §5. Pointwise bound (paper §4) -/

theorem eq_4_2 {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b)
    {z : P} (hz : z ∈ Qsq r0) (hV : field b z ≠ 0) :
    let ρ3 := Real.sqrt (z.1 ^ 2 + b z ^ 2) ^ 3
    dx (Nf b) z = ((b z - z.1 * dx b z) / ρ3) • (b z, -z.1) ∧
    dy (Nf b) z = (z.1 * dy b z / ρ3) • (-b z, z.1) := sorry

theorem denom_bound {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b)
    {z : P} (hz : z ∈ Qsq r0) :
    z.1 ^ 2 + hb b z.2 ^ 2 ≤ (2 + 2 * L ^ 2) * (z.1 ^ 2 + b z ^ 2) := sorry

theorem numer_bound {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b)
    {z : P} (hz : z ∈ Qsq r0) :
    |b z - z.1 * dx b z| ≤ |hb b z.2| + K * |z.1| ^ (1 + (α : ℝ)) ∧
    |dy b z| ≤ |hb' b z.2| + K * |z.1| ^ (α : ℝ) := sorry

theorem lemma_4_1 {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Qsq r0, field b z ≠ 0 →
      frobD (Nf b) z ≤ C * (|hb b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |hb' b z.2|)
        / (z.1 ^ 2 + hb b z.2 ^ 2) := sorry

theorem slice_const {h r : ℝ} (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := sorry

theorem slice_log {h r : ℝ} (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := sorry

/-- Uses `lintegral`, so it also holds at `h = 0` without side conditions. -/
theorem slice_power {α h r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫⁻ x in Ioo (-r) r, ENNReal.ofReal (|x| ^ (1 + α) / (x ^ 2 + h ^ 2))
      ≤ ENNReal.ofReal (2 * r ^ α / α) := sorry

/-- Points with `h = 0`, `h' ≠ 0` are isolated in `h⁻¹(0)`, hence countable. -/
theorem ae_h'_eq_zero_of_h_eq_zero {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ}
    (H : NormalField α r0 L K b) :
    ∀ᵐ y ∂(volume.restrict (Ioo (-r0) r0)), hb b y = 0 → hb' b y = 0 := sorry

/-- (4.3). Where `hb b y = 0`, Lean's `r^2/0 = 0` makes the integrand `0`; by the previous
lemma this agrees a.e. with the paper's convention. -/
theorem eq_4_3 {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in Qsq r, ENNReal.ofReal (frobD (Nf b) z)
        ≤ ENNReal.ofReal (C * (2 * Real.pi * r + 4 / α * r ^ (1 + (α : ℝ))))
          + ENNReal.ofReal C * ∫⁻ y in Ioo (-r) r,
              ENNReal.ofReal (|hb' b y| * Real.log (1 + r ^ 2 / hb b y ^ 2)) := sorry

/-! ## §6. The logarithmic integral (paper §5) -/

/-- (5.2), as an identity of `p`-th powers. -/
theorem eq_5_2 {p L r : ℝ} (hp : 1 ≤ p) (hL : 0 < L) (hr : 0 < r) :
    (∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2) ^ p))
      = ENNReal.ofReal r *
          ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p) ∧
    (∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p)) < ⊤ := sorry

/-- Lemma 5.1. Self-contained one-variable real analysis: a good first target. -/
theorem lemma_5_1 {α r0 K : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr0 : 0 < r0) (hr01 : r0 ≤ 1)
    {h h' : ℝ → ℝ}
    (hd : ∀ y ∈ Icc (-r0) r0, HasDerivWithinAt h (h' y) (Icc (-r0) r0) y)
    (hH : ∀ y ∈ Icc (-r0) r0, ∀ z ∈ Icc (-r0) r0, |h' y - h' z| ≤ K * |y - z| ^ α)
    (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|h' y| * Real.log (1 + r ^ 2 / h y ^ 2))
        ≤ ENNReal.ofReal (C * r) := sorry

/-- (5.4). We stop at `r0/2` so that `hb b` lives on a closed interval inside `Q_{r0}`. -/
theorem eq_5_4 {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 / 2 →
      ∫⁻ z in Qsq r, ENNReal.ofReal (frobD (Nf b) z) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## §7. The distributional derivative (paper Proposition 7.1) -/

/-- The paper's mollification `N_ε`. -/
def Neps (b : P → ℝ) (ε : ℝ) (z : P) : P :=
  (z.1 / Real.sqrt (z.1 ^ 2 + b z ^ 2 + ε ^ 2), b z / Real.sqrt (z.1 ^ 2 + b z ^ 2 + ε ^ 2))

/-- THE PAPER'S STEP "`|∂x N_ε| ≤ |∂x N|`" IS FALSE. Take `b(x,y) = x` at `(1,0)`, `ε = 1`:
`∂x N = 0` but `∂x N_ε ≠ 0`. We therefore do not use it. -/
theorem paper_inequality_false :
    dx (Nf fun z => z.1) (1, 0) = 0 ∧ dx (Neps (fun z => z.1) 1) (1, 0) ≠ 0 := by
  have h1 : HasFDerivAt (fun z : P => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) :=
    hasFDerivAt_fst
  have key : ∀ e : ℝ, HasDerivAt (fun t : ℝ => t / Real.sqrt (t ^ 2 + t ^ 2 + e ^ 2))
      (e ^ 2 / Real.sqrt (2 + e ^ 2) ^ 3) 1 := by
    intro e
    have hpos : (0 : ℝ) < 1 ^ 2 + 1 ^ 2 + e ^ 2 := by positivity
    have hin : HasDerivAt (fun t : ℝ => t ^ 2 + t ^ 2 + e ^ 2) 4 1 := by
      have := ((hasDerivAt_pow 2 (1 : ℝ)).add (hasDerivAt_pow 2 (1 : ℝ))).add_const (e ^ 2)
      exact this.congr_deriv (by norm_num)
    have hs := hin.sqrt hpos.ne'
    have hne : Real.sqrt (1 ^ 2 + 1 ^ 2 + e ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine ((hasDerivAt_id (1 : ℝ)).div hs hne).congr_deriv ?_
    have h2 : (1 : ℝ) ^ 2 + 1 ^ 2 + e ^ 2 = 2 + e ^ 2 := by norm_num
    rw [h2] at hne ⊢
    have hsq : Real.sqrt (2 + e ^ 2) ^ 2 = 2 + e ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id]
    field_simp
    rw [hsq]; ring
  have comp : ∀ e : ℝ, HasFDerivAt
      (fun z : P => z.1 / Real.sqrt (z.1 ^ 2 + z.1 ^ 2 + e ^ 2))
      ((e ^ 2 / Real.sqrt (2 + e ^ 2) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) :=
    fun e => by
      have := HasDerivAt.comp_hasFDerivAt
        (h₂ := fun t : ℝ => t / Real.sqrt (t ^ 2 + t ^ 2 + e ^ 2))
        (f := fun z : P => z.1) ((1, 0) : P) (key e) h1
      exact this
  constructor
  · have h0 : (Nf fun z => z.1) = fun z : P =>
        (z.1 / Real.sqrt (z.1 ^ 2 + z.1 ^ 2 + 0 ^ 2),
          z.1 / Real.sqrt (z.1 ^ 2 + z.1 ^ 2 + 0 ^ 2)) := by
      funext z; simp [Nf, unit, field, eucl]
    have := (comp 0).prodMk (comp 0)
    rw [dx, h0, this.fderiv]
    simp
  · have := (comp 1).prodMk (comp 1)
    have h0 : Neps (fun z => z.1) 1 = fun z : P =>
        (z.1 / Real.sqrt (z.1 ^ 2 + z.1 ^ 2 + 1 ^ 2),
          z.1 / Real.sqrt (z.1 ^ 2 + z.1 ^ 2 + 1 ^ 2)) := rfl
    rw [dx, h0, this.fderiv]
    intro hc
    have := congrArg Prod.fst hc
    simp at this
    norm_num at this

/-- `N⁺ - N⁻` on the line `x = 0`. -/
def jump (b : P → ℝ) (y : ℝ) : P :=
  (2 / Real.sqrt (1 + dx b (0, y) ^ 2), 2 * dx b (0, y) / Real.sqrt (1 + dx b (0, y) ^ 2))

/-- (5.4) read as integrability of the classical derivative. -/
theorem integrable_DN {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b) :
    IntegrableOn (dx (Nf b)) (Qsq (r0 / 2)) ∧ IntegrableOn (dy (Nf b)) (Qsq (r0 / 2)) := sorry

/-- (7.1), proved directly: integrate by parts on `|x| > δ` and let `δ → 0`.
`π` is either coordinate projection `P → ℝ`. -/
theorem eq_7_1 {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b)
    (π : P →L[ℝ] ℝ) {φ : P → ℝ} (hφ : IsTest (Qsq (r0 / 2)) φ) :
    (∫ z in Qsq (r0 / 2), π (Nf b z) * dx φ z)
      = -(∫ z in Qsq (r0 / 2), π (dx (Nf b) z) * φ z)
        - ∫ y in zeroSetE b (r0 / 2), π (jump b y) * φ (0, y) ∧
    (∫ z in Qsq (r0 / 2), π (Nf b z) * dy φ z)
      = -(∫ z in Qsq (r0 / 2), π (dy (Nf b) z) * φ z) := sorry

theorem prop_7_1_BV {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b) :
    IsBVOn (fun z => (Nf b z).1) (Qsq (r0 / 2)) ∧
    IsBVOn (fun z => (Nf b z).2) (Qsq (r0 / 2)) := sorry

theorem prop_7_1_W11 {α : ℝ≥0} {r0 L K : ℝ} {b : P → ℝ} (H : NormalField α r0 L K b)
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ r0 / 2) :
    (IsW11On (fun z => (Nf b z).1) (Qsq r) ∧ IsW11On (fun z => (Nf b z).2) (Qsq r))
      ↔ volume (zeroSetE b r) = 0 := sorry

/-! ## §8. Local forms of Theorem 1.1 -/

/-- `H¹(C(S))` near `0` vanishes iff `E` is null near `0` (bi-Lipschitz image). -/
theorem hausdorff_iff_E {α : ℝ≥0} {S U W : Set E3} {f : E3 → ℝ} {δ : ℝ} {g : P → ℝ}
    (hf : IsDefiningFunction α S U f) (hg : CharGraph α S W δ g) (h0 : (0 : E3) ∈ U)
    (F : NormalForm α (Vg g)) (hF : F.Ω ⊆ Qsq δ) :
    (∃ W' : Set E3, IsOpen W' ∧ (0 : E3) ∈ W' ∧ (μH[1] : Measure E3) (charSet S ∩ W') = 0)
      ↔ ∃ r : ℝ, 0 < r ∧ r ≤ F.r0 / 2 ∧ volume (zeroSetE F.b r) = 0 := sorry

/-- Theorem 1.1(a) near one point (paper §6, including the translation to `0`
and the easy non-characteristic case). -/
theorem local_curvature {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsC2αSurface α S) {σ : Measure E3} (hσ : SurfaceDominated σ S)
    (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ S ∩ U) :
    ∃ W : Set E3, IsOpen W ∧ p ∈ W ∧ σ (charSet S ∩ W) = 0 ∧
      AEStronglyMeasurable (meanCurv f) (σ.restrict (S ∩ W)) ∧
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
        ∫⁻ q in S ∩ ball p r, ‖meanCurv f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- Theorem 1.1(b) near one point (paper §7). -/
theorem local_normal {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsC2αSurface α S) (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ S ∩ U) :
    (∃ W : Set E3, IsOpen W ∧ p ∈ W ∧ NuIn IsBVOn f (S ∩ U ∩ W)) ∧
    ((∃ W : Set E3, IsOpen W ∧ p ∈ W ∧ NuIn IsW11On f (S ∩ U ∩ W)) ↔
      ∃ W : Set E3, IsOpen W ∧ p ∈ W ∧ (μH[1] : Measure E3) (charSet S ∩ W) = 0) := sorry

/-! ## §9. Theorem 1.1 (assembled from the above; no `sorry` below this line) -/

/-- Every surface has a defining function through each of its points, so a set that is
locally `σ`-null at each point of `C(S)` is `σ`-null. -/
theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2αSurface α S) {σ : Measure E3} (hσ : SurfaceDominated σ S) :
    σ (charSet S) = 0 ∧
    ∀ U f, IsDefiningFunction α S U f →
      LocallyIntegrableOn (meanCurv f) (S ∩ U) σ ∧
      ∀ p ∈ S ∩ U, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
        ∫⁻ q in S ∩ ball p r, ‖meanCurv f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by
  constructor
  · refine measure_null_of_locally_null _ fun p hp => ?_
    obtain ⟨U, f, hpU, hf⟩ := hS p hp.1
    obtain ⟨W, hW, hpW, h0, -⟩ := local_curvature hα hα1 hS hσ hf ⟨hp.1, hpU⟩
    exact ⟨charSet S ∩ W, inter_mem_nhdsWithin _ (hW.mem_nhds hpW), h0⟩
  · intro U f hf
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨W, hW, hpW, -, hm, C, r₀, hr₀, hC⟩ := local_curvature hα hα1 hS hσ hf hp
      obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW p hpW
      set r := min ε r₀ / 2 with hr
      have hmin : 0 < min ε r₀ := lt_min hε hr₀
      have hr0 : 0 < r := by positivity
      have hrε : r ≤ ε := by have := min_le_left ε r₀; linarith
      have hrr : r < r₀ := by have := min_le_right ε r₀; linarith
      refine ⟨S ∩ ball p r, ?_, ?_, ?_⟩
      · exact mem_nhdsWithin.2 ⟨ball p r, isOpen_ball, mem_ball_self hr0,
          fun q hq => ⟨hq.2.1, hq.1⟩⟩
      · exact hm.mono_set (inter_subset_inter_right _ ((ball_subset_ball hrε).trans hεW))
      · exact (hC r hr0 hrr).trans_lt ENNReal.ofReal_lt_top
    · obtain ⟨W, -, -, -, -, h⟩ := local_curvature hα hα1 hS hσ hf hp
      exact h

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsC2αSurface α S) (hf : IsDefiningFunction α S U f) :
    NuIn IsBVOn f (S ∩ U) ∧
    (NuIn IsW11On f (S ∩ U) ↔ (μH[1] : Measure E3) (charSet S ∩ U) = 0) := by
  -- shrink a chart to the preimage of a neighbourhood `W`
  have restrict : ∀ {Ω ψ} {W : Set E3}, IsChart (S ∩ U) Ω ψ → IsOpen W →
      IsChart (S ∩ U ∩ W) (Ω ∩ ψ ⁻¹' W) ψ := by
    intro Ω ψ W h hW
    have ho : IsOpen (Ω ∩ ψ ⁻¹' W) := h.smooth.continuousOn.isOpen_inter_preimage h.isOpen hW
    exact ⟨ho, h.smooth.mono inter_subset_left, fun z hz => ⟨h.maps hz.1, hz.2⟩,
      h.inj.mono inter_subset_left, fun z hz => h.imm z hz.1⟩
  -- glue local regularity
  have glue : ∀ (Q : (P → ℝ) → Set P → Prop),
      (∀ p ∈ S ∩ U, ∃ W : Set E3, IsOpen W ∧ p ∈ W ∧ NuIn Q f (S ∩ U ∩ W)) →
      NuIn Q f (S ∩ U) := by
    intro Q hloc Ω ψ hψ i z hz
    obtain ⟨W, hW, hzW, h⟩ := hloc (ψ z) (hψ.maps hz)
    obtain ⟨W', hW', hzW', hsub, hQ⟩ := h _ _ (restrict hψ hW) i z ⟨hz, hzW⟩
    exact ⟨W', hW', hzW', hsub.trans inter_subset_left, hQ⟩
  refine ⟨glue _ fun p hp => (local_normal hα hα1 hS hf hp).1, fun h => ?_, fun h => ?_⟩
  · refine measure_null_of_locally_null _ fun p hp => ?_
    have hpS : p ∈ S ∩ U := ⟨hp.1.1, hp.2⟩
    obtain ⟨W, hW, hpW, h0⟩ := (local_normal hα hα1 hS hf hpS).2.1
      ⟨U, hf.isOpen, hp.2, by rwa [inter_assoc, inter_self]⟩
    refine ⟨charSet S ∩ W, ?_, h0⟩
    exact mem_nhdsWithin.2 ⟨W, hW, hpW, fun q hq => ⟨hq.2.1, hq.1⟩⟩
  · refine glue _ fun p hp => (local_normal hα hα1 hS hf hp).2.2
      ⟨U, hf.isOpen, hp.2, h⟩

/-! ## §10. Sanity tests of the definitions (paper Example 8.1; not needed for Theorem 1.1) -/

def plane81 : Set E3 := {p | p 2 = -(p 0) ^ 2 / 2 - p 0 * p 1 / 2}

theorem example_8_1 :
    IsC2αSurface 1 plane81 ∧ charSet plane81 = {p ∈ plane81 | p 0 = 0} ∧
    ∀ f U, IsDefiningFunction 1 plane81 U f →
      (∀ p ∈ plane81 ∩ U, p 0 ≠ 0 → meanCurv f p = 0) ∧
      ((0 : E3) ∈ U → ¬ NuIn IsW11On f (plane81 ∩ U)) := sorry

/-- The hypotheses of §5–§7 are satisfiable. -/
example : NormalField 1 1 1 0 (fun z => z.1) := by
  have hx : ∀ z : P, dx (fun z : P => z.1) z = 1 := fun z => by simp [dx, fderiv_fst]
  have hy : ∀ z : P, dy (fun z : P => z.1) z = 0 := fun z => by simp [dy, fderiv_fst]
  exact
    { α_pos := one_pos, α_le := le_rfl, r0_pos := one_pos, r0_le := le_rfl
      L_nonneg := zero_le_one, K_nonneg := le_rfl
      smooth := contDiff_fst.contDiffOn, b_zero := rfl
      bound_x := fun z _ => by simp [hx]
      bound_y := fun z _ => by simp [hy]
      holder_x := fun z _ w _ => by simp [hx]
      holder_y := fun z _ w _ => by simp [hy] }

#print axioms theorem_1_1_a
#print axioms theorem_1_1_b

end HeisenbergMC
