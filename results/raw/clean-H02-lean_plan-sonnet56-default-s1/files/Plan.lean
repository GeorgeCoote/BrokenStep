/-
Statement skeleton for Theorem 1.1 of
"Horizontal mean curvature and the horizontal normal near characteristic points
in the Heisenberg group".  Every proof is `sorry`; there are no `axiom`s.
See PLAN.md for proof strategies, dependencies and deviations from the paper.
-/
import Mathlib

open MeasureTheory Set Metric
open scoped ENNReal NNReal Topology Matrix ContDiff

noncomputable section

namespace HMC

/-- Ambient space, with the Euclidean norm (so `ball` is the paper's `B(p,r)`). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Parameter plane (sup norm: `ball` is a square; all claims are insensitive to this). -/
abbrev P := ℝ × ℝ

/-! ## 0. Hölder classes -/

section Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def LocHolderOn (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, HolderOnWith K α f t

def C1Holder (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 f U ∧ LocHolderOn α (fderiv ℝ f) U

def C2Holder (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 f U ∧ LocHolderOn α (fderiv ℝ (fderiv ℝ f)) U
end Holder

/-! ## 1. Heisenberg structure and surfaces -/

def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

def X1f (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1 p)
def X2f (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2 p)
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1f f p ^ 2 + X2f f p ^ 2)
def N1 (f : E3 → ℝ) (p : E3) : ℝ := X1f f p / Wf f p
def N2 (f : E3 → ℝ) (p : E3) : ℝ := X2f f p / Wf f p

/-- The horizontal unit normal, as a map into `ℝ³` (junk value `0` where `W = 0`). -/
def nu (f : E3 → ℝ) (p : E3) : E3 := N1 f p • X1 p + N2 f p • X2 p

/-- The horizontal mean curvature (junk where `W = 0`, a `σ`-null set). -/
def meanCurv (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (N1 f) p (X1 p) + fderiv ℝ (N2 f) p (X2 p)

structure IsDefFn (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  reg : C2Holder α f U
  zero : S ∩ U = U ∩ f ⁻¹' {0}
  regular : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

/-- Embedded `C^{2,α}` surface without boundary (not assumed closed). -/
def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefFn α S U f

/-- Characteristic set.  Does not depend on `α` or on a choice of defining function. -/
def charSet (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 f U ∧
    S ∩ U = U ∩ f ⁻¹' {0} ∧ fderiv ℝ f p ≠ 0 ∧ X1f f p = 0 ∧ X2f f p = 0}

/-! ## 2. Charts and Riemannian surface measure -/

def e : Fin 2 → P := ![(1, 0), (0, 1)]

structure IsChart (S : Set E3) (F : P → E3) (Ω : Set P) : Prop where
  isOpen : IsOpen Ω
  reg : ContDiffOn ℝ 2 F Ω
  inj : InjOn F Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ F z)
  image : ∃ V : Set E3, IsOpen V ∧ F '' Ω = S ∩ V

structure RiemMetric where
  G : E3 → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ fun x => G x i j
  posDef : ∀ x, (G x).PosDef

def jac (F : P → E3) (z : P) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j => fderiv ℝ F z (e j) i

def areaDensity (g : RiemMetric) (F : P → E3) (z : P) : ℝ :=
  Real.sqrt ((jac F z)ᵀ * g.G (F z) * jac F z).det

/-- `σ` is the Riemannian area measure of `S`, characterised by the area formula. -/
structure IsSurfaceMeasure (S : Set E3) (g : RiemMetric) (σ : Measure E3) : Prop where
  carried : σ Sᶜ = 0
  area : ∀ F Ω, IsChart S F Ω → ∀ A ⊆ Ω, MeasurableSet A →
    σ (F '' A) = ∫⁻ z in A, ENNReal.ofReal (areaDensity g F z)

/-- Non-vacuity of the hypotheses of the main theorem. -/
theorem surfaceMeasure_existsUnique {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S)
    (g : RiemMetric) : ∃! σ, IsSurfaceMeasure S g σ := by sorry

/-- Non-vacuity of the chart-wise function spaces. -/
theorem exists_chart {α : ℝ≥0} {S U : Set E3} (hS : IsSurface α S) (hU : IsOpen U)
    {p : E3} (hp : p ∈ S ∩ U) :
    ∃ F Ω, IsChart S F Ω ∧ p ∈ F '' Ω ∧ F '' Ω ⊆ U := by sorry

/-! ## 3. BV and W^{1,1} on open subsets of the plane, and on `S` -/

def pd (j : Fin 2) (φ : P → ℝ) (z : P) : ℝ := fderiv ℝ φ z (e j)

structure IsTest (Ω : Set P) (φ : P → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ Ω

/-- Distributional gradient is a finite measure (dual-norm form, AFP Prop. 3.6). -/
def IsBV (Ω : Set P) (u : P → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ, IsTest Ω φ → ∀ M : ℝ, (∀ z, |φ z| ≤ M) →
    ∀ j, |∫ z in Ω, u z * pd j φ z| ≤ C * M

def IsW11 (Ω : Set P) (u : P → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ G : Fin 2 → P → ℝ, (∀ j, IntegrableOn (G j) Ω) ∧
    ∀ φ, IsTest Ω φ → ∀ j, ∫ z in Ω, u z * pd j φ z = -∫ z in Ω, G j z * φ z

def Locally (Q : Set P → (P → ℝ) → Prop) (Ω : Set P) (u : P → ℝ) : Prop :=
  ∀ z ∈ Ω, ∃ W : Set P, IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧ Q W u

/-- `u : S ∩ U → ℝ³` is locally in the class `Q`, in every `C²` chart. -/
def OnSurface (Q : Set P → (P → ℝ) → Prop) (S U : Set E3) (u : E3 → E3) : Prop :=
  ∀ F Ω, IsChart S F Ω → F '' Ω ⊆ U → ∀ i : Fin 3, Locally Q Ω fun z => u (F z) i

/-! ## 4. Planar normalised fields -/

def enorm2 (v : P) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
/-- `V/|V|` with the Euclidean norm (`0` where `V = 0`). -/
def nrm (V : P → P) (z : P) : P := (enorm2 (V z))⁻¹ • V z
def pr (i : Fin 2) (v : P) : ℝ := ![v.1, v.2] i
/-- Rotation; `rot c (-s)` is the inverse when `c² + s² = 1`. -/
def rot (c s : ℝ) (v : P) : P := (c * v.1 + s * v.2, -s * v.1 + c * v.2)

def sq (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r

/-! ### Lemma 3.1: normal form -/

structure NormalForm (α : ℝ≥0) (V : P → P) (Ω : Set P) (z₀ : P) where
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1
  Φ : OpenPartialHomeomorph P P
  mem : z₀ ∈ Φ.source
  sub : Φ.source ⊆ Ω
  map_base : Φ z₀ = 0
  regΦ : C1Holder α Φ Φ.source
  regΨ : C1Holder α Φ.symm Φ.target
  b : P → ℝ
  regb : C1Holder α b Φ.target
  eq : ∀ z ∈ Φ.source, rot c s (V z) = ((Φ z).1, b (Φ z))

theorem lemma_3_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → P} {Ω : Set P}
    (hΩ : IsOpen Ω) (hV : C1Holder α V Ω) {z₀ : P} (hz : z₀ ∈ Ω) (h0 : V z₀ = 0)
    (hD : fderiv ℝ V z₀ ≠ 0) : Nonempty (NormalForm α V Ω z₀) := by sorry

/-! ### Sections 4–5: analysis of `(x, b(x,y))` -/

/-- The data fixed at the start of Section 4. -/
structure Box (α : ℝ≥0) (b : P → ℝ) (r₀ : ℝ) : Prop where
  pos : 0 < r₀
  le_one : r₀ ≤ 1
  reg : ∃ W : Set P, IsOpen W ∧ Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀ ⊆ W ∧ ContDiffOn ℝ 1 b W
  zero : b 0 = 0
  lip : ∃ L : ℝ, ∀ z ∈ sq r₀, ∀ j, |pd j b z| ≤ L
  holder : ∃ K : ℝ≥0, ∀ j, HolderOnWith K α (pd j b) (sq r₀)

/-- `N = (x,b)/|(x,b)|`. -/
def nf (b : P → ℝ) : P → P := nrm fun z => (z.1, b z)

theorem lemma_4_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ}
    (hb : Box α b r₀) :
    ∃ C : ℝ, ∀ z ∈ sq r₀, (z.1, b z) ≠ 0 →
      ‖fderiv ℝ (nf b) z‖ ≤
        C * (|b (0, z.2)| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |pd 1 b (0, z.2)|)
          / (z.1 ^ 2 + b (0, z.2) ^ 2) := by sorry

/-- The integrand of (5.1).  Where `h = 0` Lean gives `log 1 = 0`; the paper's value
differs only at the countably many zeros with `h' ≠ 0`. -/
def logTerm (h h' : ℝ → ℝ) (r y : ℝ) : ℝ := |h' y| * Real.log (1 + r ^ 2 / h y ^ 2)

/-- Estimate (4.3). -/
theorem estimate_4_3 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ}
    (hb : Box α b r₀) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in sq r, ‖fderiv ℝ (nf b) z‖ₑ ≤
        C * (ENNReal.ofReal (2 * Real.pi * r + 4 / α * r ^ (1 + (α : ℝ))) +
          ∫⁻ y in Ioo (-r) r, ENNReal.ofReal
            (logTerm (fun y => b (0, y)) (fun y => pd 1 b (0, y)) r y)) := by sorry

theorem lemma_5_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr : 0 < r₀) (hr1 : r₀ ≤ 1)
    {h h' : ℝ → ℝ} (hd : ∀ y ∈ Icc (-r₀) r₀, HasDerivWithinAt h (h' y) (Icc (-r₀) r₀) y)
    {K : ℝ≥0} (hK : HolderOnWith K α h' (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm h h' r y) ≤ ENNReal.ofReal (C * r) := by sorry

/-- Estimate (5.4). -/
theorem estimate_5_4 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ}
    (hb : Box α b r₀) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in sq r, ‖fderiv ℝ (nf b) z‖ₑ ≤ ENNReal.ofReal (C * r) := by sorry

/-! ### Proposition 7.1 -/

def zeros (b : P → ℝ) (r₀ : ℝ) : Set ℝ := {y | y ∈ Ioo (-r₀) r₀ ∧ b (0, y) = 0}

/-- `N⁺` of (7.2); `N⁻ = -N⁺`. -/
def Nplus (b : P → ℝ) (y : ℝ) : P :=
  (Real.sqrt (1 + pd 0 b (0, y) ^ 2))⁻¹ • (1, pd 0 b (0, y))

/-- Formula (7.1), tested against `φ`. -/
theorem prop_7_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ}
    (hb : Box α b r₀) {φ : P → ℝ} (hφ : IsTest (sq r₀) φ) (i j : Fin 2) :
    ∫ z in sq r₀, pr i (nf b z) * pd j φ z =
      -(∫ z in sq r₀, pd j (fun w => pr i (nf b w)) z * φ z)
      - (if j = 0 then ∫ y in zeros b r₀, 2 * pr i (Nplus b y) * φ (0, y) else 0) := by sorry

theorem prop_7_1_bv {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ}
    (hb : Box α b r₀) (i : Fin 2) : IsBV (sq r₀) fun z => pr i (nf b z) := by sorry

/-! ### The same formula in the original coordinates (replaces BV composition) -/

/-- A normal form together with compatible radii. -/
structure Setup (α : ℝ≥0) (V : P → P) (Ω : Set P) (z₀ : P) extends NormalForm α V Ω z₀ where
  r₀ : ℝ
  r : ℝ
  box : Box α b r₀
  closedSq_sub : Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀ ⊆ Φ.target
  r_pos : 0 < r
  ball_sub : ball z₀ r ⊆ Φ.source
  maps : MapsTo Φ (ball z₀ r) (sq r₀)

theorem exists_setup {α : ℝ≥0} {V : P → P} {Ω : Set P} {z₀ : P}
    (n : NormalForm α V Ω z₀) (h0 : V z₀ = 0) : Nonempty (Setup α V Ω z₀) := by sorry

/-- The jump measure of `∂_j (V/|V|)_i`, pushed to the original coordinates. -/
def jumpTerm {α V Ω z₀} (n : Setup α V Ω z₀) (i j : Fin 2) (φ : P → ℝ) : ℝ :=
  ∫ v in zeros n.b n.r₀,
    2 * pr i (rot n.c (-n.s) (Nplus n.b v)) * pd j (fun z => (n.Φ z).1) (n.Φ.symm (0, v))
      * φ (n.Φ.symm (0, v)) * |(fderiv ℝ n.Φ.symm (0, v)).det|

theorem jump_formula {α V Ω z₀} (hα : 0 < α) (hα1 : α ≤ 1) (n : Setup α V Ω z₀)
    {φ : P → ℝ} (hφ : IsTest (ball z₀ n.r) φ) (i j : Fin 2) :
    ∫ z in ball z₀ n.r, pr i (nrm V z) * pd j φ z =
      -(∫ z in ball z₀ n.r, pd j (fun w => pr i (nrm V w)) z * φ z) - jumpTerm n i j φ := by
  sorry

/-- Everything Theorem 1.1 needs about planar fields. -/
theorem planar_main {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → P} {Ω : Set P}
    (hΩ : IsOpen Ω) (hV : C1Holder α V Ω) {z₀ : P} (hz : z₀ ∈ Ω) (h0 : V z₀ = 0)
    (hD : fderiv ℝ V z₀ ≠ 0) :
    ∃ r > 0, ball z₀ r ⊆ Ω ∧
      volume {z | z ∈ ball z₀ r ∧ V z = 0} = 0 ∧
      (∃ C : ℝ, ∀ ρ ∈ Ioc 0 r,
        ∫⁻ z in ball z₀ ρ, ‖fderiv ℝ (nrm V) z‖ₑ ≤ ENNReal.ofReal (C * ρ)) ∧
      (∀ i, IsBV (ball z₀ r) fun z => pr i (nrm V z)) ∧
      (∀ ρ ∈ Ioc 0 r,
        (∀ i, IsW11 (ball z₀ ρ) fun z => pr i (nrm V z)) ↔
          μH[1] {z | z ∈ ball z₀ ρ ∧ V z = 0} = 0) := by sorry

/-! ## 5. From the surface to the plane -/

def proj (p : E3) : P := (p 0, p 1)
def graphField (g : P → ℝ) (z : P) : P := (-pd 0 g z - z.2 / 2, -pd 1 g z + z.1 / 2)

/-- Section 2, without the left translation. -/
theorem graph_at_char {α : ℝ≥0} (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S) {p : E3}
    (hp : p ∈ charSet S) :
    ∃ (Ω : Set P) (g : P → ℝ) (U : Set E3), IsOpen Ω ∧ proj p ∈ Ω ∧ C2Holder α g Ω ∧
      IsOpen U ∧ p ∈ U ∧ S ∩ U = {q | q ∈ U ∧ proj q ∈ Ω ∧ q 2 = g (proj q)} ∧
      graphField g (proj p) = 0 := by sorry

/-- (2.3) and the regularity of `V`. -/
theorem graphField_props {α : ℝ≥0} {Ω : Set P} (hΩ : IsOpen Ω) {g : P → ℝ}
    (hg : C2Holder α g Ω) :
    C1Holder α (graphField g) Ω ∧
      ∀ z ∈ Ω, pd 0 (fun w => (graphField g w).2) z - pd 1 (fun w => (graphField g w).1) z
        = 1 := by sorry

/-- The horizontal gradient read in an arbitrary chart. -/
def chartField (f : E3 → ℝ) (F : P → E3) (z : P) : P := (X1f f (F z), X2f f (F z))

theorem chartField_props {α : ℝ≥0} (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefFn α S U f) {F : P → E3} {Ω : Set P} (hF : IsChart S F Ω) (hU : F '' Ω ⊆ U) :
    C1Holder α (chartField f F) Ω ∧
      (∀ z ∈ Ω, chartField f F z = 0 ↔ F z ∈ charSet S) ∧
      ∀ z ∈ Ω, chartField f F z = 0 → fderiv ℝ (chartField f F) z ≠ 0 := by sorry

/-- "`H` depends on `f` only up to sign". -/
theorem abs_meanCurv_indep {α : ℝ≥0} {S U U' : Set E3} {f f' : E3 → ℝ}
    (hf : IsDefFn α S U f) (hf' : IsDefFn α S U' f') {p : E3} (hp : p ∈ S ∩ U ∩ U')
    (hc : p ∉ charSet S) : |meanCurv f p| = |meanCurv f' p| := by sorry

/-! ## 6. Theorem 1.1 -/

theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    (g : RiemMetric) {σ : Measure E3} (hσ : IsSurfaceMeasure S g σ) :
    σ (charSet S) = 0 ∧
      ∀ p ∈ S, ∀ (U : Set E3) (f : E3 → ℝ), IsDefFn α S U f → p ∈ U →
        ∃ C : ℝ, ∃ rp > 0, ∀ r ∈ Ioo 0 rp,
          ∫⁻ q in ball p r, ‖meanCurv f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by sorry

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3}
    (hS : IsSurface α S) {f : E3 → ℝ} (hf : IsDefFn α S U f) :
    OnSurface IsBV S U (nu f) ∧
      (OnSurface IsW11 S U (nu f) ↔ μH[1] (charSet S ∩ U) = 0) := by sorry

/-! ## 7. Acceptance test (Example 8.1): the definitions are not degenerate -/

/-- `t = -x²/2 - x y/2`. -/
def f81 (p : E3) : ℝ := p 2 + p 0 ^ 2 / 2 + p 0 * p 1 / 2

theorem example_8_1 :
    IsSurface 1 {p | f81 p = 0} ∧
      charSet {p | f81 p = 0} = {p | f81 p = 0 ∧ p 0 = 0} ∧
      (∀ p, f81 p = 0 → p 0 ≠ 0 → meanCurv f81 p = 0) ∧
      ¬ OnSurface IsW11 {p | f81 p = 0} univ (nu f81) := by sorry

end HMC
