/-
Formalisation skeleton for Theorem 1.1 of "Horizontal mean curvature and the horizontal
normal near characteristic points in the Heisenberg group".

* `sorry`  = to be proved in the project.
* `axiom`  = standard literature result not in Mathlib (there are exactly three).
* §9 contains complete proofs showing that one inequality used in the paper is false.

Numbers such as (4.3) refer to the paper.
-/
import Mathlib

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff MeasureTheory RealInnerProductSpace

namespace HeisenbergPlan

noncomputable section

/-- Ambient space, with the Euclidean metric (needed for `B(p,r)` and Hausdorff measure). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Parameter plane. NB: Mathlib's norm on `ℝ × ℝ` is the sup norm. -/
abbrev R2 := ℝ × ℝ

/-! ## §0 Hölder classes -/

section Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f ∈ C^{1,α}_loc(U)`. -/
structure IsC1Holder (α : ℝ≥0) (f : E → F) (U : Set E) : Prop where
  contDiffOn : ContDiffOn ℝ 1 f U
  holder : ∀ p ∈ U, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 p, HolderOnWith K α (fderiv ℝ f) t

/-- `f ∈ C^{2,α}_loc(U)`. -/
structure IsC2Holder (α : ℝ≥0) (f : E → F) (U : Set E) : Prop where
  contDiffOn : ContDiffOn ℝ 2 f U
  holder : ∀ p ∈ U, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 p, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) t

end Holder

/-! ## §1 Heisenberg group, surfaces, characteristic set, ν and H -/

def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

def D1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1 p)
def D2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2 p)

def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (D1 f p ^ 2 + D2 f p ^ 2)
def n1 (f : E3 → ℝ) (p : E3) : ℝ := D1 f p / W f p
def n2 (f : E3 → ℝ) (p : E3) : ℝ := D2 f p / W f p

/-- (1.2). Takes the junk value `0` where `W = 0`. -/
def nu (f : E3 → ℝ) (p : E3) : E3 := n1 f p • X1 p + n2 f p • X2 p
def curv (f : E3 → ℝ) (p : E3) : ℝ := D1 (n1 f) p + D2 (n2 f) p

structure IsDefiningFunction (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  regular : IsC2Holder α f U
  fderiv_ne : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  eq_zeroSet : S ∩ U = {p ∈ U | f p = 0}

/-- Embedded `C^{2,α}` surface without boundary (not necessarily closed or orientable). -/
def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f ∧ D1 f p = 0 ∧ D2 f p = 0}

open Classical in
/-- `|H|` as a function on `S`, independent of any choice (see `absCurv_eq`). -/
def absCurv (α : ℝ≥0) (S : Set E3) (p : E3) : ℝ :=
  if h : ∃ f : E3 → ℝ, ∃ U : Set E3, p ∈ U ∧ IsDefiningFunction α S U f
  then |curv h.choose p| else 0

/-- Gradients of two defining functions are proportional on `S`. -/
theorem defining_fderiv_proportional {α S U₁ U₂ f₁ f₂}
    (h₁ : IsDefiningFunction α S U₁ f₁) (h₂ : IsDefiningFunction α S U₂ f₂)
    {p : E3} (hp : p ∈ S) (hp₁ : p ∈ U₁) (hp₂ : p ∈ U₂) :
    ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ f₂ p = c • fderiv ℝ f₁ p := sorry

theorem mem_charSet_iff {α S U f} (hf : IsDefiningFunction α S U f) {p : E3}
    (hp : p ∈ S) (hpU : p ∈ U) : p ∈ charSet α S ↔ D1 f p = 0 ∧ D2 f p = 0 := sorry

/-- Asserted without proof in the paper ("depend on f only up to a common sign").
For `curv` this needs `|N| = 1`, which kills the normal-derivative term. -/
theorem absCurv_eq {α S U f} (hf : IsDefiningFunction α S U f) {p : E3}
    (hp : p ∈ S) (hpU : p ∈ U) (hc : p ∉ charSet α S) : absCurv α S p = |curv f p| := sorry

/-- Up to a locally constant sign, `ν` does not depend on the defining function. -/
theorem nu_eq_or_neg {α S U₁ U₂ f₁ f₂}
    (h₁ : IsDefiningFunction α S U₁ f₁) (h₂ : IsDefiningFunction α S U₂ f₂)
    {p : E3} (hp : p ∈ S) (hp₁ : p ∈ U₁) (hp₂ : p ∈ U₂) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ q in 𝓝[S] p, nu f₂ q = ε • nu f₁ q := sorry

/-! ## §2 Surface measure -/

structure RiemMetric where
  G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  smooth : ContDiff ℝ ∞ G
  symm : ∀ p v w, G p v w = G p w v
  pos : ∀ p v, v ≠ 0 → 0 < G p v v

/-- A `C^k` parametrisation of a piece of `S`. -/
structure IsChart (k : ℕ) (S : Set E3) (ψ : R2 → E3) (D : Set R2) : Prop where
  isOpen : IsOpen D
  contDiffOn : ContDiffOn ℝ k ψ D
  injOn : InjOn ψ D
  immersion : ∀ z ∈ D, Function.Injective (fderiv ℝ ψ z)
  mapsTo : MapsTo ψ D S

def gramJac (g : RiemMetric) (ψ : R2 → E3) (z : R2) : ℝ :=
  let a := fderiv ℝ ψ z (1, 0)
  let b := fderiv ℝ ψ z (0, 1)
  Real.sqrt (g.G (ψ z) a a * g.G (ψ z) b b - g.G (ψ z) a b ^ 2)

/-- `σ` is the area measure of `S` for the metric `g`. -/
structure IsSurfaceMeasure (g : RiemMetric) (S : Set E3) (σ : Measure E3) : Prop where
  null_compl : σ Sᶜ = 0
  chart : ∀ ψ D, IsChart 1 S ψ D → ∀ A ⊆ D, MeasurableSet A →
    σ (ψ '' A) = ∫⁻ z in A, ENNReal.ofReal (gramJac g ψ z)

/-- AXIOM 1. Area formula, Federer, *Geometric Measure Theory*, Thm. 3.2.3. -/
axiom area_formula (ψ : R2 → E3) (D A : Set R2) (hD : IsOpen D)
    (hψ : ContDiffOn ℝ 1 ψ D) (hinj : InjOn ψ D) (hA : MeasurableSet A) (hAD : A ⊆ D) :
    μHE[2] (ψ '' A) = ∫⁻ z in A, ENNReal.ofReal (Real.sqrt
      (‖fderiv ℝ ψ z (1, 0)‖ ^ 2 * ‖fderiv ℝ ψ z (0, 1)‖ ^ 2
        - ⟪fderiv ℝ ψ z (1, 0), fderiv ℝ ψ z (0, 1)⟫ ^ 2))

/-- Guards against Theorem 1.1(a) being vacuous. -/
theorem exists_surfaceMeasure {α S} (hS : IsSurface α S) (g : RiemMetric) :
    ∃ σ, IsSurfaceMeasure g S σ := sorry

/-- Guards against Theorem 1.1(b) being vacuous: `C²` charts cover `S`. -/
theorem exists_chart {α S} (hS : IsSurface α S) {p : E3} (hp : p ∈ S) :
    ∃ ψ D, IsChart 2 S ψ D ∧ p ∈ ψ '' D ∧ ψ '' D ∈ 𝓝[S] p := sorry

/-! ## §3 BV and W^{1,1} in the plane -/

def dx (u : R2 → ℝ) (z : R2) : ℝ := fderiv ℝ u z (1, 0)
def dy (u : R2 → ℝ) (z : R2) : ℝ := fderiv ℝ u z (0, 1)

def dirs : Set R2 := {(1, 0), (0, 1)}

structure IsTest (φ : R2 → ℝ) (Ω : Set R2) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  subset : tsupport φ ⊆ Ω

def IsBVOn (u : R2 → ℝ) (Ω : Set R2) : Prop :=
  IntegrableOn u Ω ∧ ∀ v ∈ dirs, ∃ C : ℝ, ∀ φ, IsTest φ Ω → (∀ z, |φ z| ≤ 1) →
    |∫ z in Ω, u z * fderiv ℝ φ z v| ≤ C

def HasWeakDerivOn (u g : R2 → ℝ) (v : R2) (Ω : Set R2) : Prop :=
  IntegrableOn g Ω ∧ ∀ φ, IsTest φ Ω →
    ∫ z in Ω, u z * fderiv ℝ φ z v = -∫ z in Ω, g z * φ z

def IsW11On (u : R2 → ℝ) (Ω : Set R2) : Prop :=
  IntegrableOn u Ω ∧ ∀ v ∈ dirs, ∃ g, HasWeakDerivOn u g v Ω

def IsBVLoc (u : R2 → ℝ) (D : Set R2) : Prop :=
  ∀ z ∈ D, ∃ Ω, IsOpen Ω ∧ z ∈ Ω ∧ Ω ⊆ D ∧ IsBVOn u Ω

def IsW11Loc (u : R2 → ℝ) (D : Set R2) : Prop :=
  ∀ z ∈ D, ∃ Ω, IsOpen Ω ∧ z ∈ Ω ∧ Ω ⊆ D ∧ IsW11On u Ω

/-- Function spaces on a surface, through all `C²` coordinates. -/
def BVLocOnSurface (S : Set E3) (F : E3 → ℝ) : Prop :=
  ∀ ψ D, IsChart 2 S ψ D → IsBVLoc (F ∘ ψ) D
def W11LocOnSurface (S : Set E3) (F : E3 → ℝ) : Prop :=
  ∀ ψ D, IsChart 2 S ψ D → IsW11Loc (F ∘ ψ) D

/-- A `C¹` diffeomorphism `Ω → Ω'` with bounded derivatives in both directions. -/
structure BoundedDiffeo (Φ Ψ : R2 → R2) (Ω Ω' : Set R2) : Prop where
  isOpen_source : IsOpen Ω
  isOpen_target : IsOpen Ω'
  mapsTo : MapsTo Φ Ω Ω'
  mapsTo_inv : MapsTo Ψ Ω' Ω
  left_inv : LeftInvOn Ψ Φ Ω
  right_inv : RightInvOn Ψ Φ Ω'
  contDiffOn : ContDiffOn ℝ 1 Φ Ω
  contDiffOn_inv : ContDiffOn ℝ 1 Ψ Ω'
  bound : ∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M
  bound_inv : ∃ M, ∀ w ∈ Ω', ‖fderiv ℝ Ψ w‖ ≤ M

/-- AXIOM 2. Ambrosio–Fusco–Pallara, Thm. 3.16. -/
axiom isBVOn_comp {Φ Ψ Ω Ω'} (h : BoundedDiffeo Φ Ψ Ω Ω') {u : R2 → ℝ} :
    IsBVOn u Ω' → IsBVOn (u ∘ Φ) Ω

/-- AXIOM 3. Adams–Fournier, *Sobolev Spaces*, Thm. 3.41. -/
axiom isW11On_comp {Φ Ψ Ω Ω'} (h : BoundedDiffeo Φ Ψ Ω Ω') {u : R2 → ℝ} :
    IsW11On u Ω' → IsW11On (u ∘ Φ) Ω

/-- Needed for the third component `(x N₂ - y N₁)/2` of `ν`. -/
theorem isBVOn_mul {a u : R2 → ℝ} {Ω} (ha : ContDiff ℝ ∞ a) (hΩ : Bornology.IsBounded Ω) :
    IsBVOn u Ω → IsBVOn (fun z => a z * u z) Ω := sorry
theorem isW11On_mul {a u : R2 → ℝ} {Ω} (ha : ContDiff ℝ ∞ a) (hΩ : Bornology.IsBounded Ω) :
    IsW11On u Ω → IsW11On (fun z => a z * u z) Ω := sorry

/-! ## §4 Planar fields (paper §2) -/

def Q (r : ℝ) : Set R2 := Ioo (-r) r ×ˢ Ioo (-r) r
def enorm2 (v : R2) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
def normalize (V : R2 → R2) (z : R2) : R2 :=
  ((V z).1 / enorm2 (V z), (V z).2 / enorm2 (V z))
/-- Frobenius norm of `DF`. -/
def dnorm (F : R2 → R2) (z : R2) : ℝ :=
  Real.sqrt (enorm2 (fderiv ℝ F z (1, 0)) ^ 2 + enorm2 (fderiv ℝ F z (0, 1)) ^ 2)

/-- (2.1) -/
def graphField (g : R2 → ℝ) (z : R2) : R2 := (-(dx g z) - z.2 / 2, -(dy g z) + z.1 / 2)
def curl (V : R2 → R2) (z : R2) : ℝ := dx (fun w => (V w).2) z - dy (fun w => (V w).1) z

/-- (2.3) -/
theorem curl_graphField {g : R2 → ℝ} {U} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) :
    ∀ z ∈ U, curl (graphField g) z = 1 := sorry

/-- At a characteristic point `S` is a graph `t = g(x,y)`. No left translation is needed:
we work at `z₀ = (p₀, p₁)` instead of at the origin. -/
theorem exists_graph_at_char {α S} (hS : IsSurface α S) {p : E3} (hp : p ∈ charSet α S) :
    ∃ (g : R2 → ℝ) (D : Set R2) (U : Set E3), IsOpen D ∧ IsOpen U ∧ p ∈ U ∧
      (p 0, p 1) ∈ D ∧ IsC2Holder α g D ∧
      S ∩ U = (fun z : R2 => (!₂[z.1, z.2, g z] : E3)) '' D ∧
      IsDefiningFunction α S U (fun q => q 2 - g (q 0, q 1)) ∧
      graphField g (p 0, p 1) = 0 := sorry

theorem graphField_isC1Holder {α : ℝ≥0} (hα1 : α ≤ 1) {g : R2 → ℝ} {D : Set R2} (hD : IsOpen D)
    (hg : IsC2Holder α g D) : IsC1Holder α (graphField g) D := sorry

/-! ## §5 Normal form (paper §3) -/

/-- Rotation; an `R ∈ SO(2)` always suffices in Lemma 3.1. -/
def rot (c s : ℝ) (v : R2) : R2 := (c * v.1 + s * v.2, -s * v.1 + c * v.2)

/-- Lemma 3.1. -/
theorem normal_form {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : R2 → R2} {D : Set R2} {z₀ : R2}
    (hD : IsOpen D) (hz : z₀ ∈ D) (hV : IsC1Holder α V D) (h0 : V z₀ = 0)
    (hcurl : curl V z₀ = 1) :
    ∃ (c s : ℝ) (Φ Ψ : R2 → R2) (Ω Ω' : Set R2) (b : R2 → ℝ),
      c ^ 2 + s ^ 2 = 1 ∧ z₀ ∈ Ω ∧ Ω ⊆ D ∧ BoundedDiffeo Φ Ψ Ω Ω' ∧ Φ z₀ = 0 ∧
      IsC1Holder α b Ω' ∧ b 0 = 0 ∧ ∀ w ∈ Ω', rot c s (V (Ψ w)) = (w.1, b w) := sorry

/-- Quantitative data of paper §4. -/
structure NormalData (α : ℝ≥0) where
  b : R2 → ℝ
  dom : Set R2
  r₀ : ℝ
  L : ℝ
  K : ℝ
  α_pos : 0 < α
  α_le : α ≤ 1
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  L_nonneg : 0 ≤ L
  K_nonneg : 0 ≤ K
  isOpen_dom : IsOpen dom
  closure_sub : closure (Q r₀) ⊆ dom
  smooth : ContDiffOn ℝ 1 b dom
  bound_x : ∀ z ∈ Q r₀, |dx b z| ≤ L
  bound_y : ∀ z ∈ Q r₀, |dy b z| ≤ L
  holder_x : ∀ z ∈ Q r₀, ∀ w ∈ Q r₀, |dx b z - dx b w| ≤ K * dist z w ^ (α : ℝ)
  holder_y : ∀ z ∈ Q r₀, ∀ w ∈ Q r₀, |dy b z - dy b w| ≤ K * dist z w ^ (α : ℝ)
  b_zero : b 0 = 0

/-- The data exist on a small enough square. -/
theorem exists_normalData {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : R2 → ℝ} {Ω : Set R2}
    (hΩ : IsOpen Ω) (h0 : (0 : R2) ∈ Ω) (hb : IsC1Holder α b Ω) (hb0 : b 0 = 0) :
    ∃ d : NormalData α, d.b = b ∧ d.dom = Ω := sorry

namespace NormalData
variable {α : ℝ≥0} (d : NormalData α)

def V (z : R2) : R2 := (z.1, d.b z)
def N : R2 → R2 := normalize d.V
def h (y : ℝ) : ℝ := d.b (0, y)
def h' (y : ℝ) : ℝ := dy d.b (0, y)
def E : Set ℝ := {y | y ∈ Ioo (-d.r₀) d.r₀ ∧ d.h y = 0}
/-- `N⁺ - N⁻` from (7.2). -/
def jump (y : ℝ) : R2 :=
  (2 / Real.sqrt (1 + dx d.b (0, y) ^ 2), 2 * dx d.b (0, y) / Real.sqrt (1 + dx d.b (0, y) ^ 2))

/-! ## §6 Pointwise bound (paper §4) -/

/-- (4.2) -/
theorem norm_dx_N {z : R2} (hz : z ∈ Q d.r₀) (hV : d.V z ≠ 0) :
    enorm2 (fderiv ℝ d.N z (1, 0)) = |d.b z - z.1 * dx d.b z| / (z.1 ^ 2 + d.b z ^ 2) := sorry
theorem norm_dy_N {z : R2} (hz : z ∈ Q d.r₀) (hV : d.V z ≠ 0) :
    enorm2 (fderiv ℝ d.N z (0, 1)) = |z.1 * dy d.b z| / (z.1 ^ 2 + d.b z ^ 2) := sorry

theorem denom_bound {z : R2} (hz : z ∈ Q d.r₀) :
    z.1 ^ 2 + d.h z.2 ^ 2 ≤ (2 + 2 * d.L ^ 2) * (z.1 ^ 2 + d.b z ^ 2) := sorry

theorem numer_bound {z : R2} (hz : z ∈ Q d.r₀) :
    |d.b z - z.1 * dx d.b z| ≤ |d.h z.2| + d.K * |z.1| ^ (1 + (α : ℝ)) := sorry

theorem dy_bound {z : R2} (hz : z ∈ Q d.r₀) :
    |dy d.b z| ≤ |d.h' z.2| + d.K * |z.1| ^ (α : ℝ) := sorry

def C41 : ℝ := (2 + 2 * d.L ^ 2) * max 1 (2 * d.K)

/-- Lemma 4.1. -/
theorem pointwise_bound {z : R2} (hz : z ∈ Q d.r₀) (hV : d.V z ≠ 0) :
    dnorm d.N z ≤ d.C41 *
      (|d.h z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |d.h' z.2|) / (z.1 ^ 2 + d.h z.2 ^ 2) := sorry

theorem integral_h_term {a r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |a| / (x ^ 2 + a ^ 2) ≤ Real.pi := sorry
theorem integral_x_term {a r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + a ^ 2) = Real.log (1 + r ^ 2 / a ^ 2) := sorry
theorem lintegral_holder_term {β r a : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ∫⁻ x in Ioo (-r) r, ENNReal.ofReal (|x| ^ (1 + β) / (x ^ 2 + a ^ 2))
      ≤ ENNReal.ofReal (2 * r ^ β / β) := sorry

/-- The exceptional set of §4 is countable, hence null. -/
theorem countable_simple_zeros : {y ∈ d.E | d.h' y ≠ 0}.Countable := sorry

/-- (4.3). Lean's `r ^ 2 / 0 = 0` makes the logarithm vanish on `{h = 0}`; that set only
matters where `h' = 0` or on a countable set, so the statement is the intended one. -/
theorem reduction_1D {r : ℝ} (hr : 0 < r) (hr' : r ≤ d.r₀) :
    ∫⁻ z in Q r, ENNReal.ofReal (dnorm d.N z) ≤ ENNReal.ofReal d.C41 *
      (ENNReal.ofReal (2 * Real.pi * r + 4 / (α : ℝ) * r ^ (1 + (α : ℝ))) +
        ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|d.h' y| * Real.log (1 + r ^ 2 / d.h y ^ 2))) := sorry

end NormalData

/-- (3.3) -/
theorem transport_bound {c s : ℝ} (hrot : c ^ 2 + s ^ 2 = 1) {Φ Ψ V : R2 → R2} {Ω Ω' : Set R2}
    {b : R2 → ℝ} {z₀ : R2} (h : BoundedDiffeo Φ Ψ Ω Ω') (hz : z₀ ∈ Ω) (h0 : Φ z₀ = 0)
    (hb : ContDiffOn ℝ 1 b Ω') (hV : ∀ w ∈ Ω', rot c s (V (Ψ w)) = (w.1, b w)) :
    ∃ C Λ r₁ : ℝ, 0 ≤ C ∧ 0 < Λ ∧ 0 < r₁ ∧ ∀ r, 0 < r → r < r₁ →
      ∫⁻ z in ball z₀ r, ENNReal.ofReal (dnorm (normalize V) z) ≤ ENNReal.ofReal C *
        ∫⁻ w in Q (Λ * r), ENNReal.ofReal (dnorm (normalize fun w => (w.1, b w)) w) := sorry

/-! ## §7 The logarithmic integral (paper §5) -/

def F (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- Finiteness of `c_p` in (5.2). -/
theorem integrableOn_log_pow {p L : ℝ} (hp : 1 ≤ p) (hL : 0 < L) :
    IntegrableOn (fun s => F 1 s ^ p) (Ioo (-L) L) := sorry

/-- (5.2), in `p`-th power form. -/
theorem integral_F_pow_scaling {p L r : ℝ} (hp : 1 ≤ p) (hL : 0 < L) (hr : 0 < r) :
    ∫ τ in Ioo (-(L * r)) (L * r), F r τ ^ p = r * ∫ s in Ioo (-L) L, F 1 s ^ p := sorry

/-- (5.3): substitution on an interval of monotonicity. -/
theorem lintegral_subst {h h' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected)
    (hd : ∀ y ∈ I, HasDerivAt h (h' y) y) (hcont : ContinuousOn h' I)
    (hne : ∀ y ∈ I, h' y ≠ 0) (r : ℝ) :
    ∫⁻ y in I, ENNReal.ofReal (|h' y| * F r (h y))
      = ∫⁻ τ in h '' I, ENNReal.ofReal (F r τ) := sorry

/-- Hölder's inequality with `p = (1+α)/α`. -/
theorem lintegral_F_le {α L r : ℝ} (hα : 0 < α) (hL : 0 < L) (hr : 0 < r) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJL : J ⊆ Icc (-(L * r)) (L * r)) :
    ∫⁻ τ in J, ENNReal.ofReal (F r τ) ≤
      ENNReal.ofReal (((∫ s in Ioo (-L) L, F 1 s ^ ((1 + α) / α)) * r) ^ (α / (1 + α)))
        * volume J ^ (1 / (1 + α)) := sorry

/-- A component of `{h' ≠ 0}` with an endpoint in `{h' = 0}` has a short image. -/
theorem volume_image_le {h h' : ℝ → ℝ} {a b α K : ℝ} (hab : a < b) (hα : 0 < α) (hK : 0 ≤ K)
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt h (h' y) (Icc a b) y)
    (hH : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |h' x - h' y| ≤ K * |x - y| ^ α)
    (hz : h' a = 0 ∨ h' b = 0) :
    volume (h '' Ioo a b) ≤ ENNReal.ofReal (K * (b - a) ^ (1 + α)) := sorry

/-- The intervals `I_j`: components of `(-r,r) \ Z`, each with an endpoint in `Z`. -/
theorem components_with_endpoint {r : ℝ} {Z : Set ℝ} (hZ : IsClosed Z)
    (hne : (Z ∩ Ioo (-r) r).Nonempty) :
    ∃ J : Set (ℝ × ℝ), J.Countable ∧ J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
      (⋃ p ∈ J, Ioo p.1 p.2) = Ioo (-r) r \ Z ∧
      ∀ p ∈ J, -r ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ r ∧ (p.1 ∈ Z ∨ p.2 ∈ Z) := sorry

/-- Lemma 5.1. -/
theorem log_integral_bound {α r₀ K : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hr1 : r₀ ≤ 1) (hK : 0 ≤ K)
    {h h' : ℝ → ℝ} (hd : ∀ y ∈ Icc (-r₀) r₀, HasDerivWithinAt h (h' y) (Icc (-r₀) r₀) y)
    (hH : ∀ x ∈ Icc (-r₀) r₀, ∀ y ∈ Icc (-r₀) r₀, |h' x - h' y| ≤ K * |x - y| ^ α)
    (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|h' y| * F r (h y)) ≤ ENNReal.ofReal (C * r) := sorry

/-- (5.4): the main planar estimate. -/
theorem planar_estimate {α} (d : NormalData α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ d.r₀ →
      ∫⁻ z in Q r, ENNReal.ofReal (dnorm d.N z) ≤ ENNReal.ofReal (C * r) := sorry

/-- (3.3) + (5.4) + the null set statement, back in graph coordinates. -/
theorem local_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : R2 → R2} {D : Set R2}
    {z₀ : R2} (hD : IsOpen D) (hz : z₀ ∈ D) (hV : IsC1Holder α V D) (h0 : V z₀ = 0)
    (hcurl : curl V z₀ = 1) :
    ∃ C r₁ : ℝ, 0 ≤ C ∧ 0 < r₁ ∧ volume {z ∈ ball z₀ r₁ | V z = 0} = 0 ∧
      ∀ r, 0 < r → r < r₁ →
        ∫⁻ z in ball z₀ r, ENNReal.ofReal (dnorm (normalize V) z)
          ≤ ENNReal.ofReal (C * r) := sorry

/-! ## §8 The distributional derivative (Proposition 7.1, repaired proof) -/

/-- One-dimensional integration by parts across a jump. -/
theorem integral_by_parts_jump {u u' φ : ℝ → ℝ} {r um up : ℝ} (hr : 0 < r)
    (hu : ∀ x ∈ Ioo (-r) r, x ≠ 0 → HasDerivAt u (u' x) x)
    (hu' : IntegrableOn u' (Ioo (-r) r))
    (hm : Tendsto u (𝓝[<] 0) (𝓝 um)) (hp : Tendsto u (𝓝[>] 0) (𝓝 up))
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ Ioo (-r) r) :
    ∫ x in Ioo (-r) r, u x * deriv φ x
      = -(∫ x in Ioo (-r) r, u' x * φ x) - (up - um) * φ 0 := sorry

namespace NormalData
variable {α : ℝ≥0} (d : NormalData α)

/-- (7.1), first column. `π` is `Prod.fst` or `Prod.snd`, the component of `N`. -/
theorem jump_formula_x {π : R2 →L[ℝ] ℝ} {φ : R2 → ℝ} (hφ : IsTest φ (Q d.r₀)) :
    ∫ z in Q d.r₀, π (d.N z) * dx φ z
      = -(∫ z in Q d.r₀, dx (π ∘ d.N) z * φ z) - ∫ y in d.E, π (d.jump y) * φ (0, y) := sorry

/-- (7.1), second column: no singular part. -/
theorem jump_formula_y {π : R2 →L[ℝ] ℝ} {φ : R2 → ℝ} (hφ : IsTest φ (Q d.r₀)) :
    ∫ z in Q d.r₀, π (d.N z) * dy φ z = -(∫ z in Q d.r₀, dy (π ∘ d.N) z * φ z) := sorry

theorem isBVOn_N :
    IsBVOn (fun z => (d.N z).1) (Q d.r₀) ∧ IsBVOn (fun z => (d.N z).2) (Q d.r₀) := sorry

theorem isW11On_N_iff {r : ℝ} (hr : 0 < r) (hr' : r ≤ d.r₀) :
    (IsW11On (fun z => (d.N z).1) (Q r) ∧ IsW11On (fun z => (d.N z).2) (Q r))
      ↔ volume (d.E ∩ Ioo (-r) r) = 0 := sorry

end NormalData

/-! ## §9 The paper's proof of N ∈ BV uses a false inequality -/

/-- The paper's regularisation `N_ε`. -/
def Neps (b : R2 → ℝ) (ε : ℝ) (z : R2) : R2 :=
  (z.1 / Real.sqrt (z.1 ^ 2 + b z ^ 2 + ε ^ 2), b z / Real.sqrt (z.1 ^ 2 + b z ^ 2 + ε ^ 2))

/-- For `b(x,y) = x` (Example 8.1) the paper's bound `|∂ₓN_ε| ≤ |b - x bₓ| / (x² + b²)` has
right-hand side `0`, but `∂ₓ(N_ε)₁ ≠ 0` at `x = ε = 1`. -/
theorem paper_inequality_false :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun x : ℝ => (Neps (fun z => z.1) 1 (x, 0)).1) c 1 := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 + x ^ 2 + 1) 4 1 := by
    have h := ((hasDerivAt_pow 2 (1 : ℝ)).add (hasDerivAt_pow 2 (1 : ℝ))).add_const 1
    exact h.congr_deriv (by norm_num)
  have hs := hq.sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ≠ 0 := by positivity
  have h := (hasDerivAt_id (1 : ℝ)).div hs (by norm_num [h3'])
  refine ⟨_, ?_, by simpa [Neps, Pi.div_def] using h⟩
  norm_num [h3, h3']
  intro hc
  field_simp at hc
  rw [h3] at hc
  norm_num at hc

/-- The inequality fails after integration too: for every `ε > 0` the variation of
`(N_ε)₁` across `(-1,1)` is `2/√(2+ε²) → √2`, although `∂ₓN = 0` off `x = 0`. -/
theorem variation_survives (ε : ℝ) :
    (Neps (fun z => z.1) ε (1, 0)).1 - (Neps (fun z => z.1) ε (-1, 0)).1
      = 2 / Real.sqrt (2 + ε ^ 2) := by
  have : (1 : ℝ) + 1 + ε ^ 2 = 2 + ε ^ 2 := by ring
  simp [Neps, this]
  ring

/-- Optional: the minimal repair, if one wants to keep the paper's route. The extra term has
integral in `x` bounded uniformly in `ε`. Not needed by the route of §8. -/
theorem NormalData.dnorm_Neps_le {α} (d : NormalData α) {ε : ℝ} (hε : 0 < ε) {z : R2}
    (hz : z ∈ Q d.r₀) (hV : d.V z ≠ 0) :
    dnorm (Neps d.b ε) z ≤ dnorm d.N z * Real.sqrt 2 +
      (Real.sqrt (1 + d.L ^ 2) + d.L) * (ε ^ 2 / Real.sqrt (z.1 ^ 2 + ε ^ 2) ^ 3) := sorry

/-- Used in (b): a bi-Lipschitz curve preserves and reflects length-zero sets. -/
theorem length_null_iff {γ : ℝ → E3} {I A : Set ℝ} {K K' : ℝ≥0} (hL : LipschitzOnWith K γ I)
    (hA : AntilipschitzWith K' (I.domRestrict γ)) (hAI : A ⊆ I) :
    μH[1] (γ '' A) = 0 ↔ volume A = 0 := sorry

/-! ## §10 Theorem 1.1 -/

theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    (g : RiemMetric) {σ : Measure E3} (hσ : IsSurfaceMeasure g S σ) :
    σ (charSet α S) = 0 ∧ LocallyIntegrableOn (absCurv α S) S σ ∧
      ∀ p ∈ S, ∃ C r₁ : ℝ, 0 ≤ C ∧ 0 < r₁ ∧ ∀ r, 0 < r → r < r₁ →
        ∫⁻ q in S ∩ ball p r, ENNReal.ofReal (absCurv α S q) ∂σ
          ≤ ENNReal.ofReal (C * r) := sorry

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} (hS : IsSurface α S)
    {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    (∀ i : Fin 3, BVLocOnSurface (S ∩ U) (fun p => nu f p i)) ∧
      ((∀ i : Fin 3, W11LocOnSurface (S ∩ U) (fun p => nu f p i)) ↔
        μH[1] (charSet α S ∩ U) = 0) := sorry

#print axioms paper_inequality_false
#print axioms variation_survives

end

end HeisenbergPlan
