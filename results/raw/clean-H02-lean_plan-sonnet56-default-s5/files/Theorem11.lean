import Mathlib

/-!
# Theorem 1.1: horizontal mean curvature near characteristic points in ℍ¹

Statement skeleton.  Every `sorry` is a proof obligation.  The only `axiom`s are two
textbook facts (composition of BV / W^{1,1} maps with C¹ diffeomorphisms).
-/

open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal ContDiff

noncomputable section
namespace Heis

/-- The coordinate plane.  (Its Mathlib norm is the sup norm, hence `enorm2` below.) -/
abbrev P2 := ℝ × ℝ
/-- ℝ³ with the Euclidean metric, so that `Metric.ball` is the ball of the paper. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## 0. Regularity -/

section Regularity
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def LocallyHolderOn (α : ℝ≥0) (f : X → Y) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[U] x, HolderOnWith C α f t

/-- `f ∈ C^{k,α}(U)`; only used for open `U`. -/
def IsCkα (k : ℕ) (α : ℝ≥0) (f : X → Y) (U : Set X) : Prop :=
  ContDiffOn ℝ k f U ∧ LocallyHolderOn α (iteratedFDeriv ℝ k f) U
end Regularity

/-! ## 1. Heisenberg group, surfaces, characteristic set -/

def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

def X1f (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1 p)
def X2f (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2 p)
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1f f p ^ 2 + X2f f p ^ 2)

/-- Horizontal unit normal (1.2); junk value `0` where `W = 0`. -/
def nu (f : E3 → ℝ) (p : E3) : E3 :=
  (X1f f p / W f p) • X1 p + (X2f f p / W f p) • X2 p

/-- Horizontal mean curvature (1.2). -/
def Hf (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (fun q => X1f f q / W f q) p (X1 p)
    + fderiv ℝ (fun q => X2f f q / W f q) p (X2 p)

/-- `f` is a `C^{2,α}` defining function for `S` on the open set `U`. -/
structure IsDefiningFn (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  reg : IsCkα 2 α f U
  zero_iff : ∀ x ∈ U, (x ∈ S ↔ f x = 0)
  grad_ne : ∀ x ∈ U ∩ S, fderiv ℝ f x ≠ 0

/-- Embedded `C^{2,α}` surface without boundary (not assumed closed). -/
def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFn α S U f

def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ ∃ U f, p ∈ U ∧ IsDefiningFn α S U f ∧ X1f f p = 0 ∧ X2f f p = 0}

/-! ## 2. Charts and Riemannian surface measure -/

def pd1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : P2 → F) (z : P2) : F :=
  fderiv ℝ u z (1, 0)
def pd2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : P2 → F) (z : P2) : F :=
  fderiv ℝ u z (0, 1)

/-- A `C²` local parametrisation of a relatively open piece of `S`. -/
structure Chart (S : Set E3) where
  dom : Set P2
  φ : P2 → E3
  isOpen_dom : IsOpen dom
  smooth : ContDiffOn ℝ 2 φ dom
  inj : InjOn φ dom
  immersion : ∀ z ∈ dom, Function.Injective (fderiv ℝ φ z)
  relOpen : ∃ U : Set E3, IsOpen U ∧ φ '' dom = S ∩ U

structure Metric3 where
  g : E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ)
  smooth : ContDiff ℝ ∞ g
  symm : ∀ x v w, g x v w = g x w v
  posdef : ∀ x v, v ≠ 0 → 0 < g x v v

/-- Area density `√det(Dφᵀ G Dφ)`. -/
def areaDensity (G : Metric3) (φ : P2 → E3) (z : P2) : ℝ :=
  Real.sqrt (G.g (φ z) (pd1 φ z) (pd1 φ z) * G.g (φ z) (pd2 φ z) (pd2 φ z)
    - G.g (φ z) (pd1 φ z) (pd2 φ z) ^ 2)

structure IsSurfaceMeasure (S : Set E3) (G : Metric3) (σ : Measure E3) : Prop where
  concentrated : σ Sᶜ = 0
  chart : ∀ c : Chart S, ∀ A : Set E3, MeasurableSet A →
    σ (A ∩ c.φ '' c.dom) =
      ∫⁻ z in c.dom ∩ c.φ ⁻¹' A, ENNReal.ofReal (areaDensity G c.φ z)

/-- Non-vacuity: without this, statements "for every surface measure σ" could be empty. -/
theorem existsUnique_surfaceMeasure {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S)
    (G : Metric3) : ∃! σ : Measure E3, IsSurfaceMeasure S G σ := by sorry

theorem exists_chart_at {α : ℝ≥0} {S U : Set E3} (hS : IsSurface α S) (hU : IsOpen U)
    {p : E3} (hp : p ∈ S ∩ U) : ∃ c : Chart S, p ∈ c.φ '' c.dom ∧ c.φ '' c.dom ⊆ U := by
  sorry

/-! ## 3. BV and W^{1,1} on open subsets of the plane -/

section FunctionSpaces
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure IsTest (Ω : Set P2) (ψ : P2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  supp : tsupport ψ ⊆ Ω

/-- `g` is the distributional derivative of `u` in direction `v` on `Ω`. -/
def HasWeakDirDeriv (Ω : Set P2) (u g : P2 → F) (v : P2) : Prop :=
  ∀ ψ, IsTest Ω ψ → ∫ z, fderiv ℝ ψ z v • u z = -∫ z, ψ z • g z

def MemW11 (u : P2 → F) (Ω : Set P2) : Prop :=
  IntegrableOn u Ω ∧ ∀ v, ∃ g : P2 → F, IntegrableOn g Ω ∧ HasWeakDirDeriv Ω u g v

/-- Finite variation (dual formulation). -/
def MemBV (u : P2 → F) (Ω : Set P2) : Prop :=
  IntegrableOn u Ω ∧ ∀ v : P2, ∃ C : ℝ, ∀ ψ, IsTest Ω ψ → (∀ z, |ψ z| ≤ 1) →
    ‖∫ z, fderiv ℝ ψ z v • u z‖ ≤ C

def MemW11loc (u : P2 → F) (Ω : Set P2) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ MemW11 u V

def MemBVloc (u : P2 → F) (Ω : Set P2) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ MemBV u V

theorem MemW11.memBV {u : P2 → F} {Ω : Set P2} (h : MemW11 u Ω) : MemBV u Ω := by sorry

theorem MemBV.mono {u : P2 → F} {Ω Ω' : Set P2} (h : MemBV u Ω) (hs : Ω' ⊆ Ω) :
    MemBV u Ω' := by sorry

theorem MemW11.mono {u : P2 → F} {Ω Ω' : Set P2} (h : MemW11 u Ω) (hs : Ω' ⊆ Ω) :
    MemW11 u Ω' := by sorry

/-- Multiplication by a smooth coefficient, bounded with its derivative. -/
theorem MemBV.smooth_smul {u : P2 → F} {Ω : Set P2} (h : MemBV u Ω) {a : P2 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ∃ M, ∀ z ∈ Ω, |a z| ≤ M ∧ ‖fderiv ℝ a z‖ ≤ M) :
    MemBV (fun z => a z • u z) Ω := by sorry

theorem MemW11.smooth_smul {u : P2 → F} {Ω : Set P2} (h : MemW11 u Ω) {a : P2 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ∃ M, ∀ z ∈ Ω, |a z| ≤ M ∧ ‖fderiv ℝ a z‖ ≤ M) :
    MemW11 (fun z => a z • u z) Ω := by sorry

/-- Post-composition with a linear map: constant matrices, signs, coordinate projections. -/
theorem MemBV.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {u : P2 → F} {Ω : Set P2}
    (h : MemBV u Ω) (A : F →L[ℝ] G) : MemBV (A ∘ u) Ω := by sorry

theorem MemW11.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {u : P2 → F} {Ω : Set P2}
    (h : MemW11 u Ω) (A : F →L[ℝ] G) : MemW11 (A ∘ u) Ω := by sorry

/-- A `C¹` diffeomorphism `Ω → Ω'` with bounded derivatives in both directions. -/
structure BddDiffeo (Ω Ω' : Set P2) where
  toFun : P2 → P2
  invFun : P2 → P2
  isOpen_src : IsOpen Ω
  isOpen_tgt : IsOpen Ω'
  mapsTo : MapsTo toFun Ω Ω'
  mapsTo_inv : MapsTo invFun Ω' Ω
  left_inv : ∀ z ∈ Ω, invFun (toFun z) = z
  right_inv : ∀ w ∈ Ω', toFun (invFun w) = w
  smooth : ContDiffOn ℝ 1 toFun Ω
  smooth_inv : ContDiffOn ℝ 1 invFun Ω'
  bdd : ∃ M : ℝ, (∀ z ∈ Ω, ‖fderiv ℝ toFun z‖ ≤ M) ∧ (∀ w ∈ Ω', ‖fderiv ℝ invFun w‖ ≤ M)

/-- LITERATURE: Ambrosio–Fusco–Pallara, Theorem 3.16. -/
axiom MemBV.comp_diffeo [FiniteDimensional ℝ F] {Ω Ω' : Set P2} (θ : BddDiffeo Ω Ω')
    {u : P2 → F} (h : MemBV u Ω') : MemBV (u ∘ θ.toFun) Ω

/-- LITERATURE: Ziemer, *Weakly Differentiable Functions*, Theorem 2.2.2. -/
axiom MemW11.comp_diffeo [FiniteDimensional ℝ F] {Ω Ω' : Set P2} (θ : BddDiffeo Ω Ω')
    {u : P2 → F} (h : MemW11 u Ω') : MemW11 (u ∘ θ.toFun) Ω

end FunctionSpaces

theorem surfaceMeasure_restrict {S : Set E3} {G : Metric3} {σ : Measure E3}
    (hσ : IsSurfaceMeasure S G σ) (c : Chart S) :
    σ.restrict (c.φ '' c.dom) = Measure.map c.φ
      ((volume.restrict c.dom).withDensity fun z => ENNReal.ofReal (areaDensity G c.φ z)) := by
  sorry

theorem areaDensity_pos_continuous {S : Set E3} (G : Metric3) (c : Chart S) :
    ContinuousOn (areaDensity G c.φ) c.dom ∧ ∀ z ∈ c.dom, 0 < areaDensity G c.φ z := by sorry

/-- Quadratic area growth, used at non-characteristic points. -/
theorem surfaceMeasure_ball_le {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S) {G : Metric3}
    {σ : Measure E3} (hσ : IsSurfaceMeasure S G σ) {p : E3} (hp : p ∈ S) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r ∈ Ioo 0 rp, σ (S ∩ ball p r) ≤ ENNReal.ofReal (C * r ^ 2) := by
  sorry

/-! ## 4. Planar fields and reduction to a graph (paper §2)

Unlike the paper we do not left-translate `p` to the origin: the graph representation
and the normal form are taken at the base point `z₀` directly. -/

def enorm2 (v : P2) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- `V/|V|`; junk value `0` where `V = 0`. -/
def unit (V : P2 → P2) (z : P2) : P2 := (enorm2 (V z))⁻¹ • V z

def Vg (g : P2 → ℝ) (z : P2) : P2 := (-(pd1 g z) - z.2 / 2, -(pd2 g z) + z.1 / 2)

def Hpl (V : P2 → P2) (z : P2) : ℝ :=
  pd1 (fun w => (unit V w).1) z + pd2 (fun w => (unit V w).2) z

def graphPt (g : P2 → ℝ) (z : P2) : E3 := !₂[z.1, z.2, g z]
def proj (p : E3) : P2 := (p 0, p 1)

/-- Local graph representation at a characteristic point. -/
structure GraphData (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) (p : E3) where
  nbhd : Set E3
  dom : Set P2
  g : P2 → ℝ
  s : ℝ                       -- the (constant) sign of ∂_t f
  isOpen_nbhd : IsOpen nbhd
  isOpen_dom : IsOpen dom
  mem : p ∈ nbhd
  sub : nbhd ⊆ U
  base : proj p ∈ dom
  reg : IsCkα 2 α g dom
  graph_eq : S ∩ nbhd = graphPt g '' dom
  sign : s = 1 ∨ s = -1
  crit : Vg g (proj p) = 0
  char_iff : ∀ z ∈ dom, (graphPt g z ∈ charSet α S ↔ Vg g z = 0)
  /-- `(X₁f, X₂f) / W = s · V/|V|` on the graph. -/
  normal_eq : ∀ z ∈ dom, Vg g z ≠ 0 →
    (X1f f (graphPt g z) / W f (graphPt g z), X2f f (graphPt g z) / W f (graphPt g z))
      = s • unit (Vg g) z
  /-- (2.2); needs that `H` only involves derivatives of `ν` tangent to `S`. -/
  H_eq : ∀ z ∈ dom, Vg g z ≠ 0 → Hf f (graphPt g z) = s * Hpl (Vg g) z

theorem exists_graphData {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S U f)
    {p : E3} (hpU : p ∈ U) (hpS : p ∈ S) (h1 : X1f f p = 0) (h2 : X2f f p = 0) :
    Nonempty (GraphData α S U f p) := by sorry

def GraphData.toChart {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} {p : E3}
    (d : GraphData α S U f p) : Chart S where
  dom := d.dom
  φ := graphPt d.g
  isOpen_dom := d.isOpen_dom
  smooth := by sorry
  inj := by sorry
  immersion := by sorry
  relOpen := ⟨d.nbhd, d.isOpen_nbhd, d.graph_eq.symm⟩

/-- `ν = (N₁, N₂, (x N₂ − y N₁)/2)` on the graph, up to the constant sign. -/
def nuPlane (N : P2 → P2) (z : P2) : E3 :=
  !₂[(N z).1, (N z).2, (z.1 * (N z).2 - z.2 * (N z).1) / 2]

theorem nu_graph {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} {p : E3} (d : GraphData α S U f p)
    {z : P2} (hz : z ∈ d.dom) (h : Vg d.g z ≠ 0) :
    nu f (graphPt d.g z) = d.s • nuPlane (unit (Vg d.g)) z := by sorry

/-- `charSet` does not depend on the choice of defining function. -/
theorem mem_charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S U f)
    {p : E3} (hp : p ∈ U) : p ∈ charSet α S ↔ p ∈ S ∧ X1f f p = 0 ∧ X2f f p = 0 := by sorry

/-- (2.3): `∂ₓV₂ − ∂ᵧV₁ = 1`. -/
theorem curl_Vg {g : P2 → ℝ} {Ω : Set P2} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ z ∈ Ω, pd1 (fun w => (Vg g w).2) z - pd2 (fun w => (Vg g w).1) z = 1 := by sorry

/-! ## 5. Normal form (Lemma 3.1) -/

structure NormalForm (α : ℝ≥0) (V : P2 → P2) (z₀ : P2) where
  R : P2 ≃L[ℝ] P2
  ortho : ∀ v, enorm2 (R v) = enorm2 v
  Φ : OpenPartialHomeomorph P2 P2
  b : P2 → ℝ
  base : z₀ ∈ Φ.source
  map_base : Φ z₀ = 0
  reg : IsCkα 1 α Φ Φ.source
  reg_inv : IsCkα 1 α Φ.symm Φ.target
  bdd : ∃ M : ℝ, (∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧
    (∀ q ∈ Φ.target, ‖fderiv ℝ Φ.symm q‖ ≤ M)
  regb : IsCkα 1 α b Φ.target
  b0 : b 0 = 0
  eq : ∀ q ∈ Φ.target, R (V (Φ.symm q)) = (q.1, b q)

theorem lemma_3_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P2 → P2} {Ω : Set P2}
    (hΩ : IsOpen Ω) {z₀ : P2} (hz : z₀ ∈ Ω) (hV : IsCkα 1 α V Ω) (h0 : V z₀ = 0)
    (hcurl : ∀ z ∈ Ω, pd1 (fun w => (V w).2) z - pd2 (fun w => (V w).1) z = 1) :
    ∃ nf : NormalForm α V z₀, nf.Φ.source ⊆ Ω := by sorry

/-! ## 6. The pointwise bound (Lemma 4.1) -/

def Q (r : ℝ) : Set P2 := Ioo (-r) r ×ˢ Ioo (-r) r

/-- The standing assumptions of §4, with uniform constants on `Q r₀`. -/
structure Model (α : ℝ≥0) where
  b : P2 → ℝ
  r₀ : ℝ
  L : ℝ≥0
  K : ℝ≥0
  α_pos : 0 < α
  α_le : α ≤ 1
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  smooth : ContDiffOn ℝ 1 b (Q r₀)
  lip : ∀ q ∈ Q r₀, ‖fderiv ℝ b q‖ ≤ L
  holder : HolderOnWith K α (fderiv ℝ b) (Q r₀)
  b0 : b 0 = 0

namespace Model
variable {α : ℝ≥0} (m : Model α)
def V (q : P2) : P2 := (q.1, m.b q)
def N : P2 → P2 := unit m.V
def h (y : ℝ) : ℝ := m.b (0, y)
def E : Set ℝ := {y | y ∈ Ioo (-m.r₀) m.r₀ ∧ m.h y = 0}
/-- (7.2); `N⁻ = -N⁺`. -/
def Nplus (y : ℝ) : P2 := (Real.sqrt (1 + pd1 m.b (0, y) ^ 2))⁻¹ • (1, pd1 m.b (0, y))
end Model

/-- Shrinking the target of the normal form produces the model. -/
theorem NormalForm.exists_model {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P2 → P2}
    {z₀ : P2} (nf : NormalForm α V z₀) :
    ∃ m : Model α, m.b = nf.b ∧ Q m.r₀ ⊆ nf.Φ.target := by sorry

theorem lemma_4_1 {α : ℝ≥0} (m : Model α) :
    ∃ C : ℝ, ∀ q ∈ Q m.r₀, m.V q ≠ 0 →
      ‖fderiv ℝ m.N q‖ ≤ C *
        (|m.h q.2| + |q.1| ^ (1 + (α : ℝ)) + |q.1| * |deriv m.h q.2|)
          / (q.1 ^ 2 + m.h q.2 ^ 2) := by sorry

/-! ## 7. The logarithmic integral (Lemma 5.1) -/

/-- `F_r(τ) = log(1 + r²/τ²)`.  At `τ = 0` Lean gives `0`; only a null set is affected. -/
def Fr (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (5.2), including the finiteness of `c_p`. -/
theorem integral_Fr_rpow {L r p : ℝ} (hL : 0 < L) (hr : 0 < r) (hp : 1 ≤ p) :
    IntegrableOn (fun s => Fr 1 s ^ p) (Ioo (-L) L) ∧
    IntegrableOn (fun τ => Fr r τ ^ p) (Ioo (-(L * r)) (L * r)) ∧
    ∫ τ in Ioo (-(L * r)) (L * r), Fr r τ ^ p = r * ∫ s in Ioo (-L) L, Fr 1 s ^ p := by
  sorry

/-- The estimate on one component of `{h' ≠ 0}`: `h'` vanishes (in the limit) at an end. -/
theorem lemma_5_1_component {α L K : ℝ≥0} (hα : 0 < α) {h : ℝ → ℝ} {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) (hsub : Ioo a b ⊆ Ioo (-r) r)
    (hd : ∀ y ∈ Ioo a b, DifferentiableAt ℝ h y) (hne : ∀ y ∈ Ioo a b, deriv h y ≠ 0)
    (hbound : MapsTo h (Ioo a b) (Ioo (-(L * r)) (L * r)))
    (hK : HolderOnWith K α (deriv h) (Ioo a b))
    (hend : Tendsto (deriv h) (𝓝[>] a) (𝓝 0) ∨ Tendsto (deriv h) (𝓝[<] b) (𝓝 0)) :
    let p : ℝ := (1 + α) / α
    IntegrableOn (fun y => |deriv h y| * Fr r (h y)) (Ioo a b) ∧
    ∫ y in Ioo a b, |deriv h y| * Fr r (h y) ≤
      (∫ s in Ioo (-(L : ℝ)) L, Fr 1 s ^ p) ^ (1 / p) * r ^ (1 / p)
        * (K : ℝ) ^ (1 / (1 + (α : ℝ))) * (b - a) := by sorry

theorem lemma_5_1 {α L K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {h : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (h0 : h 0 = 0)
    (hd : ∀ y ∈ Ioo (-r₀) r₀, DifferentiableAt ℝ h y)
    (hL : ∀ y ∈ Ioo (-r₀) r₀, |deriv h y| ≤ L)
    (hK : HolderOnWith K α (deriv h) (Ioo (-r₀) r₀)) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      IntegrableOn (fun y => |deriv h y| * Fr r (h y)) (Ioo (-r) r) ∧
      ∫ y in Ioo (-r) r, |deriv h y| * Fr r (h y) ≤ C * r := by sorry

/-- (5.4), the main estimate. -/
theorem model_estimate {α : ℝ≥0} (m : Model α) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 m.r₀,
      IntegrableOn (fun q => ‖fderiv ℝ m.N q‖) (Q r) ∧
      ∫ q in Q r, ‖fderiv ℝ m.N q‖ ≤ C * r := by sorry

/-! ## 8. Part (a) -/

/-- (3.3) + (5.4): the estimate back in the graph coordinates, on discs. -/
theorem planar_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g : P2 → ℝ} {Ω : Set P2}
    (hΩ : IsOpen Ω) {z₀ : P2} (hz : z₀ ∈ Ω) (hg : IsCkα 2 α g Ω) (h0 : Vg g z₀ = 0) :
    ∃ C r₁ : ℝ, 0 < r₁ ∧ volume {z | z ∈ ball z₀ r₁ ∧ Vg g z = 0} = 0 ∧
      ∀ r ∈ Ioc 0 r₁,
        IntegrableOn (Hpl (Vg g)) {z | enorm2 (z - z₀) < r} ∧
        ∫ z in {z | enorm2 (z - z₀) < r}, |Hpl (Vg g) z| ≤ C * r := by sorry

theorem mass_char {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefiningFn α S U f) {G : Metric3} {σ : Measure E3}
    (hσ : IsSurfaceMeasure S G σ) {p : E3} (hpU : p ∈ U) (hp : p ∈ charSet α S) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r ∈ Ioo 0 rp,
      IntegrableOn (Hf f) (S ∩ ball p r) σ ∧ ∫ x in S ∩ ball p r, |Hf f x| ∂σ ≤ C * r := by
  sorry

theorem mass_noncar {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefiningFn α S U f) {G : Metric3} {σ : Measure E3}
    (hσ : IsSurfaceMeasure S G σ) {p : E3} (hpU : p ∈ U) (hpS : p ∈ S)
    (hp : p ∉ charSet α S) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r ∈ Ioo 0 rp,
      IntegrableOn (Hf f) (S ∩ ball p r) σ ∧ ∫ x in S ∩ ball p r, |Hf f x| ∂σ ≤ C * r := by
  sorry

theorem theorem_1_1_a_null {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsSurface α S) {G : Metric3} {σ : Measure E3} (hσ : IsSurfaceMeasure S G σ) :
    σ (charSet α S) = 0 := by sorry

theorem theorem_1_1_a_mass {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefiningFn α S U f) {G : Metric3} {σ : Measure E3}
    (hσ : IsSurfaceMeasure S G σ) {p : E3} (hpU : p ∈ U) (hpS : p ∈ S) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r ∈ Ioo 0 rp,
      IntegrableOn (Hf f) (S ∩ ball p r) σ ∧ ∫ x in S ∩ ball p r, |Hf f x| ∂σ ≤ C * r := by
  by_cases hp : p ∈ charSet α S
  · exact mass_char hα hα1 hS hf hσ hpU hp
  · exact mass_noncar hα hα1 hS hf hσ hpU hpS hp

/-! ## 9. Part (b) -/

/-- Proposition 7.1, formula (7.1), tested against `ψ`.  Proved by integrating by parts
on each coordinate line; no BV trace theory is needed. -/
theorem prop_7_1_formula {α : ℝ≥0} (m : Model α) {ψ : P2 → ℝ} (hψ : IsTest (Q m.r₀) ψ) :
    (∫ q, pd1 ψ q • m.N q
      = -(∫ q, ψ q • pd1 m.N q) - ∫ y in m.E, ψ (0, y) • (2 : ℝ) • m.Nplus y) ∧
    (∫ q, pd2 ψ q • m.N q = -∫ q, ψ q • pd2 m.N q) := by sorry

theorem prop_7_1_BV {α : ℝ≥0} (m : Model α) : MemBV m.N (Q m.r₀) := by sorry

theorem prop_7_1_W11_iff {α : ℝ≥0} (m : Model α) {r : ℝ} (hr : r ∈ Ioc 0 m.r₀) :
    MemW11 m.N (Q r) ↔ volume (m.E ∩ Ioo (-r) r) = 0 := by sorry

/-- Transfer to graph coordinates, using `N = Rᵀ Ñ ∘ Φ` (3.2), and `H¹` of the graph. -/
theorem planar_normal {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g : P2 → ℝ} {Ω : Set P2}
    (hΩ : IsOpen Ω) {z₀ : P2} (hz : z₀ ∈ Ω) (hg : IsCkα 2 α g Ω) (h0 : Vg g z₀ = 0) :
    ∃ Ω₀, IsOpen Ω₀ ∧ z₀ ∈ Ω₀ ∧ Ω₀ ⊆ Ω ∧ MemBV (unit (Vg g)) Ω₀ ∧
      (μH[1] (graphPt g '' {z | z ∈ Ω₀ ∧ Vg g z = 0}) = 0 → MemW11 (unit (Vg g)) Ω₀) ∧
      (MemW11loc (unit (Vg g)) Ω₀ →
        ∃ Ω₁, IsOpen Ω₁ ∧ z₀ ∈ Ω₁ ∧ Ω₁ ⊆ Ω₀ ∧
          μH[1] (graphPt g '' {z | z ∈ Ω₁ ∧ Vg g z = 0}) = 0) := by sorry

/-- Every `C²` chart is locally the graph chart precomposed with a diffeomorphism. -/
theorem chart_transition {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} {p : E3}
    (d : GraphData α S U f p) (c : Chart S) {Ω₀ : Set P2} (hΩ : IsOpen Ω₀) (hs : Ω₀ ⊆ d.dom)
    {z : P2} (hz : z ∈ c.dom) (hzp : c.φ z ∈ graphPt d.g '' Ω₀) :
    ∃ (Ω' Ω'' : Set P2) (θ : BddDiffeo Ω' Ω''), z ∈ Ω' ∧ Ω' ⊆ c.dom ∧ Ω'' ⊆ Ω₀ ∧
      ∀ w ∈ Ω', c.φ w = graphPt d.g (θ.toFun w) := by sorry

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefiningFn α S U f) :
    (∀ c : Chart S, c.φ '' c.dom ⊆ U → MemBVloc (nu f ∘ c.φ) c.dom) ∧
    ((∀ c : Chart S, c.φ '' c.dom ⊆ U → MemW11loc (nu f ∘ c.φ) c.dom) ↔
      μH[1] (charSet α S ∩ U) = 0) := by sorry

end Heis
