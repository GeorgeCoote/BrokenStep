/-
Statement skeleton for Theorem 1.1 ("Horizontal mean curvature and the horizontal
normal near characteristic points in the Heisenberg group").

`sorry` = to be proved.  `axiom` = literature result, not proved in the paper.
Section numbers and equation numbers refer to the paper.
-/
import Mathlib

open MeasureTheory Measure Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace HorizontalCurvature

/-! ## 0. Ambient spaces and regularity classes -/

/-- ℍ as a set is Euclidean ℝ³, so that `Metric.ball` is the paper's `B(p,r)`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The coordinate plane.  The product (sup) norm is used; all uses are up to constants. -/
abbrev P := ℝ × ℝ

def mk3 (x y t : ℝ) : E3 := !₂[x, y, t]

/-- Class C^{k,α} on an open set: C^k with locally α-Hölder k-th derivative. -/
def IsCkα {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ x ∈ U, ∃ C : ℝ≥0, ∃ V ∈ 𝓝 x, HolderOnWith C α (iteratedFDeriv ℝ k f) (V ∩ U)

/-! ## 1. Heisenberg group, surfaces, characteristic set, ν and H -/

def X1 (q : E3) : E3 := mk3 1 0 (-(q 1) / 2)
def X2 (q : E3) : E3 := mk3 0 1 ((q 0) / 2)

/-- `(X₁f, X₂f)` -/
def hgrad (f : E3 → ℝ) (q : E3) : P := (fderiv ℝ f q (X1 q), fderiv ℝ f q (X2 q))

/-- Euclidean length in the plane. -/
def len (v : P) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
/-- `v / |v|`; equals `0` at `v = 0` (Lean division), which only matters on null sets. -/
def unit2 (v : P) : P := (v.1 / len v, v.2 / len v)

/-- Components of ν in the frame `X₁, X₂`. -/
def hN (f : E3 → ℝ) (q : E3) : P := unit2 (hgrad f q)
/-- ν as a map into ℝ³, (1.2). -/
def nu (f : E3 → ℝ) (q : E3) : E3 := (hN f q).1 • X1 q + (hN f q).2 • X2 q
/-- H, (1.2). -/
def meanCurv (f : E3 → ℝ) (q : E3) : ℝ :=
  fderiv ℝ (fun p => (hN f p).1) q (X1 q) + fderiv ℝ (fun p => (hN f p).2) q (X2 q)

structure IsDefiningFunction (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : IsCkα 2 α f U
  inter_eq : S ∩ U = {q | q ∈ U ∧ f q = 0}
  fderiv_ne : ∀ q ∈ S ∩ U, fderiv ℝ f q ≠ 0

/-- Embedded C^{2,α} surface without boundary: locally a regular level set. -/
def IsC2αSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

/-- Characteristic set, intrinsically: `T_p S = D_p`. -/
def charSet (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ tangentConeAt ℝ S p = (Submodule.span ℝ {X1 p, X2 p} : Set E3)}

lemma mem_charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) : p ∈ charSet S ↔ hgrad f p = 0 := by
  sorry

open Classical in
/-- |H| as a function on S.  H itself is only defined up to a local sign. -/
def absMeanCurv (α : ℝ≥0) (S : Set E3) (p : E3) : ℝ :=
  if h : ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f then
    |meanCurv h.choose_spec.choose p|
  else 0

/-- ν and H depend on the defining function only up to a locally constant sign.
    (Asserted, not proved, in the paper.) -/
lemma exists_sign {α : ℝ≥0} (hα : 0 < α) {S U₁ U₂ : Set E3} {f₁ f₂ : E3 → ℝ}
    (h₁ : IsDefiningFunction α S U₁ f₁) (h₂ : IsDefiningFunction α S U₂ f₂)
    {p : E3} (hp : p ∈ S ∩ U₁ ∩ U₂) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ q ∈ S ∩ O, nu f₂ q = ε • nu f₁ q) ∧
      (∀ q ∈ (S ∩ O) \ charSet S, meanCurv f₂ q = ε * meanCurv f₁ q) := by
  sorry

lemma absMeanCurv_eq {α : ℝ≥0} (hα : 0 < α) {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) {q : E3} (hq : q ∈ (S ∩ U) \ charSet S) :
    absMeanCurv α S q = |meanCurv f q| := by
  sorry

/-! ## 2. Parametrisations and Riemannian surface measure -/

structure IsRiemMetric (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun q => G q i j)
  posDef : ∀ q, (G q).PosDef

def inner_G (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (q v w : E3) : ℝ := ∑ i, ∑ j, v i * G q i j * w j

def areaDensity (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (φ : P → E3) (z : P) : ℝ :=
  let a := fderiv ℝ φ z (1, 0)
  let b := fderiv ℝ φ z (0, 1)
  Real.sqrt (inner_G G (φ z) a a * inner_G G (φ z) b b - inner_G G (φ z) a b ^ 2)

/-- A C¹ parametrisation of a relatively open piece of S. -/
structure IsParam (S : Set E3) (φ : P → E3) (Ω : Set P) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 1 φ Ω
  injOn : InjOn φ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)
  image : ∃ O, IsOpen O ∧ φ '' Ω = S ∩ O

/-- σ is the surface measure of S for the metric G (area formula in every chart). -/
structure IsSurfaceMeasure (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (S : Set E3)
    (σ : Measure E3) : Prop where
  concentrated : σ Sᶜ = 0
  chart : ∀ φ Ω, IsParam S φ Ω →
    σ.restrict (φ '' Ω) =
      Measure.map φ ((volume.restrict Ω).withDensity fun z => ENNReal.ofReal (areaDensity G φ z))

/-- Non-vacuity of the hypothesis on σ in the main theorem. -/
theorem existsUnique_surfaceMeasure {α : ℝ≥0} {S : Set E3} (hS : IsC2αSurface α S)
    {G} (hG : IsRiemMetric G) : ∃! σ : Measure E3, IsSurfaceMeasure G S σ := by
  sorry

/-! ## 3. Sobolev and BV functions (not in Mathlib in the form needed) -/

def d1 (φ : P → ℝ) (z : P) : ℝ := fderiv ℝ φ z (1, 0)
def d2 (φ : P → ℝ) (z : P) : ℝ := fderiv ℝ φ z (0, 1)

structure IsTest (Ω : Set P) (φ : P → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  subset : tsupport φ ⊆ Ω

def MemBV (u : P → ℝ) (Ω : Set P) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ ψ, IsTest Ω φ → IsTest Ω ψ → (∀ z, φ z ^ 2 + ψ z ^ 2 ≤ 1) →
    ∫ z in Ω, u z * (d1 φ z + d2 ψ z) ≤ C

def MemW11 (u : P → ℝ) (Ω : Set P) : Prop :=
  IntegrableOn u Ω ∧ ∃ g₁ g₂ : P → ℝ, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧
    ∀ φ, IsTest Ω φ →
      (∫ z in Ω, u z * d1 φ z) = -(∫ z in Ω, g₁ z * φ z) ∧
      (∫ z in Ω, u z * d2 φ z) = -(∫ z in Ω, g₂ z * φ z)

def Loc (M : (P → ℝ) → Set P → Prop) (u : P → ℝ) (Ω : Set P) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ M u V

/-- "Function spaces on S are defined through local coordinates of class C²". -/
def OnSurface (M : (P → ℝ) → Set P → Prop) (u : E3 → ℝ) (S : Set E3) : Prop :=
  ∀ φ Ω, IsParam S φ Ω → ContDiffOn ℝ 2 φ Ω → Loc M (u ∘ φ) Ω

/-- Without this, `OnSurface` could hold vacuously. -/
lemma exists_C2_param {α : ℝ≥0} {S : Set E3} (hS : IsC2αSurface α S) {p : E3} (hp : p ∈ S) :
    ∃ φ Ω, IsParam S φ Ω ∧ ContDiffOn ℝ 2 φ Ω ∧ p ∈ φ '' Ω := by
  sorry

/- The only two axioms: invariance under C¹ bi-Lipschitz changes of variables.
   BV: Ambrosio–Fusco–Pallara, Thm 3.16.  W^{1,1}: Ziemer, Weakly Differentiable
   Functions, Thm 2.2.2. -/
structure IsBiLipDiffeo (Φ Ψ : P → P) (Ω Ω' : Set P) : Prop where
  isOpen : IsOpen Ω
  isOpen' : IsOpen Ω'
  mapsTo : MapsTo Φ Ω Ω'
  mapsTo' : MapsTo Ψ Ω' Ω
  left_inv : LeftInvOn Ψ Φ Ω
  right_inv : RightInvOn Ψ Φ Ω'
  smooth : ContDiffOn ℝ 1 Φ Ω
  smooth' : ContDiffOn ℝ 1 Ψ Ω'
  lip : ∃ K, LipschitzOnWith K Φ Ω
  lip' : ∃ K, LipschitzOnWith K Ψ Ω'

axiom memBV_comp {Φ Ψ Ω Ω'} (h : IsBiLipDiffeo Φ Ψ Ω Ω') {u : P → ℝ} :
  MemBV u Ω' → MemBV (u ∘ Φ) Ω

axiom memW11_comp {Φ Ψ Ω Ω'} (h : IsBiLipDiffeo Φ Ψ Ω Ω') {u : P → ℝ} :
  MemW11 u Ω' → MemW11 (u ∘ Φ) Ω

/-! Elementary closure properties (to be proved from the definitions). -/

lemma memBV_of_memW11 {u : P → ℝ} {Ω : Set P} (hu : MemW11 u Ω) : MemBV u Ω := by
  sorry

lemma memBV_add {u v : P → ℝ} {Ω : Set P} (hu : MemBV u Ω) (hv : MemBV v Ω) :
    MemBV (fun z => u z + v z) Ω := by
  sorry

lemma memW11_add {u v : P → ℝ} {Ω : Set P} (hu : MemW11 u Ω) (hv : MemW11 v Ω) :
    MemW11 (fun z => u z + v z) Ω := by
  sorry

lemma memBV_mul {u a : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ 1 a Ω) {C : ℝ}
    (hC : ∀ z ∈ Ω, |a z| ≤ C ∧ ‖fderiv ℝ a z‖ ≤ C) (hu : MemBV u Ω) :
    MemBV (fun z => a z * u z) Ω := by
  sorry

lemma memW11_mul {u a : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ 1 a Ω) {C : ℝ}
    (hC : ∀ z ∈ Ω, |a z| ≤ C ∧ ‖fderiv ℝ a z‖ ≤ C) (hu : MemW11 u Ω) :
    MemW11 (fun z => a z * u z) Ω := by
  sorry

lemma loc_memW11_of_contDiffOn {u : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) : Loc MemW11 u Ω := by
  sorry

/-! ## 4. Section 2: reduction to a planar field -/

def leftTrans (a p : E3) : E3 :=
  mk3 (a 0 + p 0) (a 1 + p 1) (a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2)

/-- The linear part of `leftTrans a`; constant in the base point. -/
def leftTransLin (a v : E3) : E3 :=
  mk3 (v 0) (v 1) (v 2 + (a 0 * v 1 - a 1 * v 0) / 2)

lemma hgrad_comp_leftTrans (a : E3) (f : E3 → ℝ) (p : E3)
    (hf : DifferentiableAt ℝ f (leftTrans a p)) :
    hgrad (f ∘ leftTrans a) p = hgrad f (leftTrans a p) := by
  sorry

lemma nu_leftTrans (a : E3) (f : E3 → ℝ) (p : E3) (hf : DifferentiableAt ℝ f (leftTrans a p)) :
    nu f (leftTrans a p) = leftTransLin a (nu (f ∘ leftTrans a) p) := by
  sorry

lemma meanCurv_comp_leftTrans (a : E3) (f : E3 → ℝ) (p : E3)
    (hf : ContDiffAt ℝ 2 f (leftTrans a p)) (hW : hgrad f (leftTrans a p) ≠ 0) :
    meanCurv (f ∘ leftTrans a) p = meanCurv f (leftTrans a p) := by
  sorry

def graphMap (g : P → ℝ) (z : P) : E3 := mk3 z.1 z.2 (g z)

/-- (2.1) -/
def Vg (g : P → ℝ) (z : P) : P := (-(d1 g z) - z.2 / 2, -(d2 g z) + z.1 / 2)

/-- At a characteristic point at the origin, S is locally a graph with ∇g(0)=0. -/
lemma exists_graph {α : ℝ≥0} {S : Set E3} (hS : IsC2αSurface α S) (h0 : (0 : E3) ∈ charSet S) :
    ∃ (Ω : Set P) (g : P → ℝ) (O : Set E3), IsOpen Ω ∧ (0 : P) ∈ Ω ∧ IsCkα 2 α g Ω ∧
      g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧ IsOpen O ∧ (0 : E3) ∈ O ∧ S ∩ O = graphMap g '' Ω ∧
      IsParam S (graphMap g) Ω ∧
      IsDefiningFunction α S O (fun q => q 2 - g (q 0, q 1)) := by
  sorry

/-- (2.3) -/
lemma curl_Vg {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) {z : P}
    (hz : z ∈ Ω) : d1 (fun w => (Vg g w).2) z - d2 (fun w => (Vg g w).1) z = 1 := by
  sorry

/-- Frobenius norm of the derivative of a planar field. -/
def DNnorm (N : P → P) (z : P) : ℝ :=
  Real.sqrt (d1 (fun w => (N w).1) z ^ 2 + d2 (fun w => (N w).1) z ^ 2 +
    d1 (fun w => (N w).2) z ^ 2 + d2 (fun w => (N w).2) z ^ 2)

/-- (2.2) -/
lemma graph_formulas {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {z : P} (hz : z ∈ Ω) (hV : Vg g z ≠ 0) :
    let f : E3 → ℝ := fun q => q 2 - g (q 0, q 1)
    let N : P → P := fun w => unit2 (Vg g w)
    hN f (graphMap g z) = N z ∧
    meanCurv f (graphMap g z) = d1 (fun w => (N w).1) z + d2 (fun w => (N w).2) z ∧
    meanCurv f (graphMap g z) ^ 2 ≤ 2 * DNnorm N z ^ 2 := by
  sorry

/-! ## 5. Section 3: normal form -/

def rot (R : Matrix (Fin 2) (Fin 2) ℝ) (v : P) : P :=
  (R 0 0 * v.1 + R 0 1 * v.2, R 1 0 * v.1 + R 1 1 * v.2)

/-- Lemma 3.1 as a data structure. `Ψ` is `Φ⁻¹`. -/
structure NormalForm (α : ℝ≥0) (V : P → P) where
  Ω : Set P
  Ω' : Set P
  R : Matrix (Fin 2) (Fin 2) ℝ
  Φ : P → P
  Ψ : P → P
  b : P → ℝ
  orth : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ
  diffeo : IsBiLipDiffeo Φ Ψ Ω Ω'
  zero_mem : (0 : P) ∈ Ω
  Φ_zero : Φ 0 = 0
  Φ_smooth : IsCkα 1 α Φ Ω
  Ψ_smooth : IsCkα 1 α Ψ Ω'
  b_smooth : IsCkα 1 α b Ω'
  b_zero : b 0 = 0
  eq : ∀ w ∈ Ω', rot R (V (Ψ w)) = (w.1, b w)

/-- Lemma 3.1. -/
theorem exists_normalForm {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → P} {U : Set P}
    (hU : IsOpen U) (h0U : (0 : P) ∈ U) (hV : IsCkα 1 α V U) (h0 : V 0 = 0)
    (hD : fderiv ℝ V 0 ≠ 0) : ∃ nf : NormalForm α V, nf.Ω ⊆ U := by
  sorry

/-! ## 6. Sections 4 and 5: the estimates in the normal form -/

def Q (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r
def disc (r : ℝ) : Set P := {z | z.1 ^ 2 + z.2 ^ 2 < r ^ 2}

/-- The standing hypotheses of Section 4. -/
structure Model (α : ℝ≥0) where
  b : P → ℝ
  r₀ : ℝ
  L : ℝ≥0
  K : ℝ≥0
  α_pos : 0 < α
  α_le : α ≤ 1
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  smooth : ∃ O, IsOpen O ∧ closure (Q r₀) ⊆ O ∧ ContDiffOn ℝ 1 b O
  bound : ∀ z ∈ closure (Q r₀), |d1 b z| ≤ L ∧ |d2 b z| ≤ L
  holder₁ : HolderOnWith K α (d1 b) (closure (Q r₀))
  holder₂ : HolderOnWith K α (d2 b) (closure (Q r₀))
  b_zero : b 0 = 0

lemma NormalForm.exists_model {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → P}
    (nf : NormalForm α V) : ∃ M : Model α, M.b = nf.b ∧ Q M.r₀ ⊆ nf.Ω' := by
  sorry

namespace Model
variable {α : ℝ≥0} (M : Model α)

def V (z : P) : P := (z.1, M.b z)
def N (z : P) : P := unit2 (M.V z)
def h (y : ℝ) : ℝ := M.b (0, y)
def h' (y : ℝ) : ℝ := d2 M.b (0, y)
def E : Set ℝ := {y | y ∈ Ioo (-M.r₀) M.r₀ ∧ M.h y = 0}

/-- (4.2), x-derivative. -/
lemma fderiv_N_x {z : P} (hz : z ∈ Q M.r₀) (hV : M.V z ≠ 0) :
    let x := z.1; let b := M.b z; let c := b - x * d1 M.b z
    d1 (fun w => (M.N w).1) z = c * b / len (M.V z) ^ 3 ∧
    d1 (fun w => (M.N w).2) z = -(c * x) / len (M.V z) ^ 3 := by
  sorry

/-- (4.2), y-derivative. -/
lemma fderiv_N_y {z : P} (hz : z ∈ Q M.r₀) (hV : M.V z ≠ 0) :
    let x := z.1; let b := M.b z; let c := x * d2 M.b z
    d2 (fun w => (M.N w).1) z = -(c * b) / len (M.V z) ^ 3 ∧
    d2 (fun w => (M.N w).2) z = c * x / len (M.V z) ^ 3 := by
  sorry

/-- Lemma 4.1. -/
theorem pointwise_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q M.r₀, M.V z ≠ 0 →
    DNnorm M.N z ≤ C * (|M.h z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |M.h' z.2|)
      / (z.1 ^ 2 + M.h z.2 ^ 2) := by
  sorry

end Model

lemma integral_poisson {a r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |a| / (x ^ 2 + a ^ 2) ≤ Real.pi := by
  sorry

lemma integral_log {a r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + a ^ 2) = Real.log (1 + r ^ 2 / a ^ 2) := by
  sorry

lemma lintegral_rpow_sym {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫⁻ x in Ioo (-r) r, ENNReal.ofReal (|x| ^ (α - 1)) = ENNReal.ofReal (2 * r ^ α / α) := by
  sorry

/-- The logarithmic integrand.  In Lean `r²/0 = 0`, so it vanishes where `h = 0`;
    the points with `h = 0, h' ≠ 0` are a null set. -/
def logTerm (h h' : ℝ → ℝ) (r y : ℝ) : ℝ := |h' y| * Real.log (1 + r ^ 2 / h y ^ 2)

/-- (4.3).  `lintegral` so that the bound also asserts integrability. -/
theorem Model.integral_bound {α : ℝ≥0} (M : Model α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 M.r₀,
    ∫⁻ z in Q r, ENNReal.ofReal (DNnorm M.N z) ≤
      ENNReal.ofReal C *
        (ENNReal.ofReal (2 * Real.pi * r + 4 / (α : ℝ) * r ^ (1 + (α : ℝ))) +
          ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm M.h M.h' r y)) := by
  sorry

/-! ### Lemma 5.1 and its steps -/

def Fr (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- `c_p ^ p < ∞` in (5.2). -/
lemma Fr_one_memLp (L p : ℝ) (hL : 0 < L) (hp : 1 ≤ p) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Fr 1 s ^ p) < ∞ := by
  sorry

/-- (5.2), scaling. -/
lemma Fr_scaling (L p r : ℝ) (hL : 0 < L) (hp : 1 ≤ p) (hr : 0 < r) :
    ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Fr r τ ^ p) =
      ENNReal.ofReal r * ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Fr 1 s ^ p) := by
  sorry

/-- (5.3) together with Hölder on one component of `{h' ≠ 0}`. -/
lemma component_bound {α K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h h' : ℝ → ℝ) (r a b : ℝ), 0 < r → r ≤ 1 → a < b →
      (∀ y ∈ Icc a b, HasDerivWithinAt h (h' y) (Icc a b) y) →
      HolderOnWith K α h' (Icc a b) → (∀ y ∈ Ioo a b, h' y ≠ 0) → (h' a = 0 ∨ h' b = 0) →
      (∀ y ∈ Icc a b, |h y| ≤ L * r) →
      ∫⁻ y in Ioo a b, ENNReal.ofReal (logTerm h h' r y) ≤ ENNReal.ofReal (C * (b - a)) := by
  sorry

/-- The case `Z = ∅` of Lemma 5.1 (a single interval, no critical point). -/
lemma whole_interval_bound {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h h' : ℝ → ℝ) (r : ℝ),
    0 < r → (∀ y ∈ Icc (-r) r, HasDerivWithinAt h (h' y) (Icc (-r) r) y) →
    ContinuousOn h' (Icc (-r) r) → (∀ y ∈ Ioo (-r) r, h' y ≠ 0) → (∀ y ∈ Icc (-r) r, |h y| ≤ L * r) →
    ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm h h' r y) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- Lemma 5.1. -/
theorem log_integral {α K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) {h h' : ℝ → ℝ}
    (hd : ∀ y ∈ Icc (-r₀) r₀, HasDerivWithinAt h (h' y) (Icc (-r₀) r₀) y)
    (hK : HolderOnWith K α h' (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm h h' r y) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- The one-variable data of a model satisfy the hypotheses of Lemma 5.1. -/
lemma Model.h_regular {α : ℝ≥0} (M : Model α) :
    (∀ y ∈ Icc (-M.r₀) M.r₀, HasDerivWithinAt M.h (M.h' y) (Icc (-M.r₀) M.r₀) y) ∧
    HolderOnWith M.K α M.h' (Icc (-M.r₀) M.r₀) ∧ M.h 0 = 0 := by
  sorry

/-- (5.4).  Proved here from (4.3) and Lemma 5.1, as a check that the statements compose. -/
theorem Model.main_estimate {α : ℝ≥0} (M : Model α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 M.r₀,
    ∫⁻ z in Q r, ENNReal.ofReal (DNnorm M.N z) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨C₁, hC₁, h₁⟩ := M.integral_bound
  obtain ⟨hd, hK, h0⟩ := M.h_regular
  obtain ⟨C₂, hC₂, h₂⟩ := log_integral M.α_pos M.α_le M.r₀_pos M.r₀_le hd hK h0
  have hα : (0 : ℝ) < α := by exact_mod_cast M.α_pos
  have hc : 0 ≤ 2 * Real.pi + 4 / (α : ℝ) + C₂ := by positivity
  refine ⟨C₁ * (2 * Real.pi + 4 / (α : ℝ) + C₂), mul_nonneg hC₁ hc, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans M.r₀_le
  have hpow : r ^ (1 + (α : ℝ)) ≤ r := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith : (1 : ℝ) ≤ 1 + α)
  refine (h₁ r hr).trans ?_
  refine (mul_le_mul_right (add_le_add_right (h₂ r hr) _) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hC₂ hr0.le), ← ENNReal.ofReal_mul hC₁]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc C₁]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 4 / α)
  nlinarith

/-! ## 7. Section 6: transfer back, and part (a) -/

/-- (3.2). -/
lemma NormalForm.N_eq {α : ℝ≥0} {V : P → P} (nf : NormalForm α V) {M : Model α}
    (hb : M.b = nf.b) {z : P} (hz : z ∈ nf.Ω) :
    unit2 (V z) = rot nf.R.transpose (M.N (nf.Φ z)) := by
  sorry

/-- (3.3) and (5.4): the estimate for the original planar field. -/
theorem planar_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → P} (nf : NormalForm α V) :
    ∃ C r₁ : ℝ, 0 < r₁ ∧ disc r₁ ⊆ nf.Ω ∧ ∀ r ∈ Ioo 0 r₁,
      ∫⁻ z in disc r, ENNReal.ofReal (DNnorm (fun w => unit2 (V w)) z) ≤
        ENNReal.ofReal (C * r) := by
  sorry

/-- End of Section 3: the zero set of V is Lebesgue-null near 0. -/
theorem zeroSet_null {α : ℝ≥0} {V : P → P} (nf : NormalForm α V) :
    volume {z | z ∈ nf.Ω ∧ V z = 0} = 0 := by
  sorry

/-! ### Transport by left translations (Section 2) -/

/-- Pull-back of the metric by `leftTrans a`. -/
def pullMetric (a : E3) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (q : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => inner_G G (leftTrans a q) (leftTransLin a (EuclideanSpace.single i 1))
    (leftTransLin a (EuclideanSpace.single j 1))

lemma isRiemMetric_pull (a : E3) {G} (hG : IsRiemMetric G) : IsRiemMetric (pullMetric a G) := by
  sorry

lemma isDefiningFunction_leftTrans {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) (a : E3) :
    IsDefiningFunction α (leftTrans a ⁻¹' S) (leftTrans a ⁻¹' U) (f ∘ leftTrans a) := by
  sorry

lemma charSet_leftTrans {α : ℝ≥0} {S : Set E3} (hS : IsC2αSurface α S) (a : E3) :
    charSet (leftTrans a ⁻¹' S) = leftTrans a ⁻¹' charSet S := by
  sorry

/-- `leftTrans (-a)` is the inverse of `leftTrans a`. -/
lemma isSurfaceMeasure_leftTrans (a : E3) {G S σ} (hσ : IsSurfaceMeasure G S σ) :
    IsSurfaceMeasure (pullMetric a G) (leftTrans a ⁻¹' S) (σ.map (leftTrans (-a))) := by
  sorry

/-! ### The two local cases of part (a) -/

lemma estimate_noncharacteristic {α : ℝ≥0} (hα : 0 < α) {S : Set E3} (hS : IsC2αSurface α S)
    {G} (hG : IsRiemMetric G) {σ : Measure E3} (hσ : IsSurfaceMeasure G S σ)
    {p : E3} (hp : p ∈ S \ charSet S) :
    ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r ∈ Ioo 0 r_p,
      ∫⁻ q in S ∩ ball p r, ENNReal.ofReal (absMeanCurv α S q) ∂σ ≤ ENNReal.ofReal (C * r ^ 2) := by
  sorry

lemma estimate_char_origin {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2αSurface α S) {G} (hG : IsRiemMetric G) {σ : Measure E3}
    (hσ : IsSurfaceMeasure G S σ) (h0 : (0 : E3) ∈ charSet S) :
    ∃ C r_p : ℝ, 0 < r_p ∧ σ (charSet S ∩ ball 0 r_p) = 0 ∧ ∀ r ∈ Ioo 0 r_p,
      ∫⁻ q in S ∩ ball 0 r, ENNReal.ofReal (absMeanCurv α S q) ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- Theorem 1.1 (a). -/
theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2αSurface α S)
    {G} (hG : IsRiemMetric G) {σ : Measure E3} (hσ : IsSurfaceMeasure G S σ) :
    σ (charSet S) = 0 ∧
    LocallyIntegrableOn (absMeanCurv α S) S σ ∧
    ∀ p ∈ S, ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r ∈ Ioo 0 r_p,
      ∫⁻ q in S ∩ ball p r, ENNReal.ofReal (absMeanCurv α S q) ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 8. Section 7: part (b) -/

namespace Model
variable {α : ℝ≥0} (M : Model α)

/-- `N⁺ - N⁻` on the set `E`, from (7.2). -/
def jump (y : ℝ) : P :=
  let c := d1 M.b (0, y)
  (2 / Real.sqrt (1 + c ^ 2), 2 * c / Real.sqrt (1 + c ^ 2))

/-- (7.1), first component.  Proved by integrating by parts on `{|x| > δ}`, δ → 0. -/
theorem weakDeriv_N1 {φ : P → ℝ} (hφ : IsTest (Q M.r₀) φ) :
    (∫ z in Q M.r₀, (M.N z).1 * d1 φ z) =
      -(∫ z in Q M.r₀, d1 (fun w => (M.N w).1) z * φ z)
        - (∫ y in M.E, (M.jump y).1 * φ (0, y)) ∧
    (∫ z in Q M.r₀, (M.N z).1 * d2 φ z) =
      -(∫ z in Q M.r₀, d2 (fun w => (M.N w).1) z * φ z) := by
  sorry

/-- (7.1), second component. -/
theorem weakDeriv_N2 {φ : P → ℝ} (hφ : IsTest (Q M.r₀) φ) :
    (∫ z in Q M.r₀, (M.N z).2 * d1 φ z) =
      -(∫ z in Q M.r₀, d1 (fun w => (M.N w).2) z * φ z)
        - (∫ y in M.E, (M.jump y).2 * φ (0, y)) ∧
    (∫ z in Q M.r₀, (M.N z).2 * d2 φ z) =
      -(∫ z in Q M.r₀, d2 (fun w => (M.N w).2) z * φ z) := by
  sorry

/-- Proposition 7.1, BV part. -/
theorem memBV_N : MemBV (fun z => (M.N z).1) (Q M.r₀) ∧ MemBV (fun z => (M.N z).2) (Q M.r₀) := by
  sorry

/-- A measure on the line {x = 0} is represented by an L¹ function only if it vanishes. -/
lemma line_measure_not_L1 {r : ℝ} (hr : 0 < r) {c : ℝ → ℝ} (hc : IntegrableOn c (Ioo (-r) r))
    {g : P → ℝ} (hg : IntegrableOn g (Q r))
    (H : ∀ φ, IsTest (Q r) φ → (∫ z in Q r, g z * φ z) = ∫ y in Ioo (-r) r, c y * φ (0, y)) :
    ∀ᵐ y ∂(volume.restrict (Ioo (-r) r)), c y = 0 := by
  sorry

/-- Sobolev criterion in the normal form. -/
theorem memW11_N_iff {r : ℝ} (hr : r ∈ Ioc 0 M.r₀) :
    (MemW11 (fun z => (M.N z).1) (Q r) ∧ MemW11 (fun z => (M.N z).2) (Q r)) ↔
      volume (M.E ∩ Ioo (-r) r) = 0 := by
  sorry

end Model

/-- Bi-Lipschitz step: length of the characteristic set versus length of E. -/
theorem length_charSet_iff {α : ℝ≥0} {g : P → ℝ} {Ω : Set P} (hg : ContDiffOn ℝ 2 g Ω)
    (nf : NormalForm α (Vg g)) (hΩ : nf.Ω ⊆ Ω) (M : Model α) (hb : M.b = nf.b)
    (hQ : Q M.r₀ ⊆ nf.Ω') {r : ℝ} (hr : r ∈ Ioo 0 M.r₀) :
    μH[1] ((graphMap g ∘ nf.Ψ) '' ((fun y => ((0 : ℝ), y)) '' (M.E ∩ Ioo (-r) r))) = 0 ↔
      volume (M.E ∩ Ioo (-r) r) = 0 := by
  sorry

/-- `Ṽ(u,v) = 0` iff `u = 0` and `h(v) = 0`, pulled back by `Φ`. -/
lemma NormalForm.zero_iff {α : ℝ≥0} {V : P → P} (nf : NormalForm α V) {z : P} (hz : z ∈ nf.Ω) :
    V z = 0 ↔ (nf.Φ z).1 = 0 ∧ nf.b (0, (nf.Φ z).2) = 0 := by
  sorry

lemma graph_mem_charSet_iff {α : ℝ≥0} {S : Set E3} {g : P → ℝ} {Ω : Set P} {O : Set E3}
    (hg : ContDiffOn ℝ 2 g Ω) (hΩ : IsOpen Ω) (hSO : S ∩ O = graphMap g '' Ω)
    (hf : IsDefiningFunction α S O (fun q => q 2 - g (q 0, q 1)))
    {z : P} (hz : z ∈ Ω) (hzO : graphMap g z ∈ O) :
    graphMap g z ∈ charSet S ↔ Vg g z = 0 := by
  sorry

/-! ### The local statements behind part (b) -/

lemma local_normal_regularity {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ charSet S ∩ U) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      (∀ i : Fin 3, OnSurface MemBV (fun q => nu f q i) (S ∩ O)) ∧
      (μH[1] (charSet S ∩ O) = 0 → ∀ i : Fin 3, OnSurface MemW11 (fun q => nu f q i) (S ∩ O)) := by
  sorry

lemma local_length_zero_of_W11 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ charSet S ∩ U)
    (hW : ∀ i : Fin 3, OnSurface MemW11 (fun q => nu f q i) (S ∩ U)) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ μH[1] (charSet S ∩ O) = 0 := by
  sorry

/-- Theorem 1.1 (b). -/
theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3}
    (hS : IsC2αSurface α S) {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    (∀ i : Fin 3, OnSurface MemBV (fun q => nu f q i) (S ∩ U)) ∧
    ((∀ i : Fin 3, OnSurface MemW11 (fun q => nu f q i) (S ∩ U)) ↔ μH[1] (charSet S ∩ U) = 0) := by
  sorry

end HorizontalCurvature
