import Mathlib

/-!
# Horizontal mean curvature near characteristic points in the Heisenberg group

Statement skeleton for Theorem 1.1. Every `theorem`/`lemma` is `sorry`; the only `axiom`s are
three results from the literature (Section 0). Section numbers follow the paper.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal ContDiff Topology

namespace HeisenbergMC

abbrev E2 := ℝ × ℝ
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def mk3 (x y t : ℝ) : E3 := !₂[x, y, t]

/-! ## Planar notation -/

/-- Euclidean norm on `ℝ × ℝ` (the instance norm on a product is the sup norm). -/
def nrm (v : E2) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- `v / |v|`, equal to `0` at `v = 0`. -/
def unit (v : E2) : E2 := (nrm v)⁻¹ • v

def basisE (i : Fin 2) : E2 := ![((1 : ℝ), (0 : ℝ)), (0, 1)] i

/-- Partial derivative; `pd 0 = ∂x`, `pd 1 = ∂y`. -/
def pd (i : Fin 2) (u : E2 → ℝ) (z : E2) : ℝ := fderiv ℝ u z (basisE i)

def comp (j : Fin 2) (v : E2) : ℝ := ![v.1, v.2] j

/-- A norm of `DN` comparable to the Frobenius norm. -/
def dnorm (N : E2 → E2) (z : E2) : ℝ := ∑ i, ∑ j, |pd i (fun w => comp j (N w)) z|

def disc (r : ℝ) : Set E2 := {z | nrm z < r}
def Q (r : ℝ) : Set E2 := Ioo (-r) r ×ˢ Ioo (-r) r

/-! ## Hölder classes (on open sets) -/

section Holder
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def LocHolder (α : ℝ≥0) (g : X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] x, HolderOnWith C α g t

def C1a (α : ℝ≥0) (f : X → Y) (s : Set X) : Prop :=
  ContDiffOn ℝ 1 f s ∧ LocHolder α (fderiv ℝ f) s

def C2a (α : ℝ≥0) (f : X → Y) (s : Set X) : Prop :=
  ContDiffOn ℝ 2 f s ∧ LocHolder α (fderiv ℝ (fderiv ℝ f)) s

end Holder

/-! ## Heisenberg structure -/

def X1 (p : E3) : E3 := mk3 1 0 (-(p 1) / 2)
def X2 (p : E3) : E3 := mk3 0 1 (p 0 / 2)

/-- `(X1 f, X2 f)`. -/
def hgrad (f : E3 → ℝ) (p : E3) : E2 := (fderiv ℝ f p (X1 p), fderiv ℝ f p (X2 p))

/-- Coefficients of the horizontal normal in the frame `X1, X2`. -/
def hN (f : E3 → ℝ) (p : E3) : E2 := unit (hgrad f p)

/-- The horizontal unit normal as a vector of `ℝ³`. -/
def nu (f : E3 → ℝ) (p : E3) : E3 := (hN f p).1 • X1 p + (hN f p).2 • X2 p

/-- Horizontal mean curvature (1.2). -/
def hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (fun q => (hN f q).1) p (X1 p) + fderiv ℝ (fun q => (hN f q).2) p (X2 p)

/-! ## Surfaces -/

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefiningFn (α : ℝ≥0) (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop where
  isOpen : IsOpen U
  reg : C2a α f U
  grad_ne : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0
  zero_set : S ∩ U = {p ∈ U | f p = 0}

/-- Embedded `C^{2,α}` surface without boundary (not necessarily closed or orientable). -/
def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefiningFn α S f U

def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ f U, p ∈ U ∧ IsDefiningFn α S f U ∧ hgrad f p = 0}

/-- A `C^k` local parametrisation (inverse of a coordinate chart). -/
structure IsPatch (k : ℕ∞) (S : Set E3) (φ : E2 → E3) (W : Set E2) : Prop where
  isOpen : IsOpen W
  contDiff : ContDiffOn ℝ k φ W
  injOn : InjOn φ W
  immersion : ∀ z ∈ W, Function.Injective (fderiv ℝ φ z)
  mapsTo : MapsTo φ W S

/-! ## Riemannian surface measure -/

structure SmoothMetric where
  G : E3 → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (fun p => G p i j)
  posDef : ∀ p, (G p).PosDef

def SmoothMetric.inner (m : SmoothMetric) (p v w : E3) : ℝ := ∑ i, ∑ j, v i * m.G p i j * w j

def areaDensity (m : SmoothMetric) (φ : E2 → E3) (z : E2) : ℝ :=
  let a := fderiv ℝ φ z (1, 0)
  let c := fderiv ℝ φ z (0, 1)
  Real.sqrt (m.inner (φ z) a a * m.inner (φ z) c c - m.inner (φ z) a c ^ 2)

/-- `σ` is the area measure that `m` induces on `S`: carried by `S`, given by
`√det(Gram) dx dy` in every `C¹` parametrisation. -/
structure IsSurfaceMeasure (m : SmoothMetric) (S : Set E3) (σ : Measure E3) : Prop where
  null_compl : σ Sᶜ = 0
  patch : ∀ φ W, IsPatch 1 S φ W →
    σ.restrict (φ '' W) =
      Measure.map φ ((volume.restrict W).withDensity fun z => ENNReal.ofReal (areaDensity m φ z))

/-! ## BV and W^{1,1} on planar open sets -/

structure IsTest (φ : E2 → ℝ) (Ω : Set E2) : Prop where
  contDiff : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ω

def BVOn (u : E2 → ℝ) (Ω : Set E2) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ, IsTest φ Ω → (∀ z, |φ z| ≤ 1) →
    ∀ i, |∫ z in Ω, u z * pd i φ z| ≤ C

def HasWeakGrad (u : E2 → ℝ) (Du : Fin 2 → E2 → ℝ) (Ω : Set E2) : Prop :=
  IntegrableOn u Ω ∧ (∀ i, IntegrableOn (Du i) Ω) ∧
    ∀ φ, IsTest φ Ω → ∀ i, ∫ z in Ω, u z * pd i φ z = -∫ z in Ω, Du i z * φ z

def BVLoc (u : E2 → ℝ) (W : Set E2) : Prop :=
  ∀ z ∈ W, ∃ Ω, IsOpen Ω ∧ z ∈ Ω ∧ Ω ⊆ W ∧ BVOn u Ω

def W11Loc (u : E2 → ℝ) (W : Set E2) : Prop :=
  ∀ z ∈ W, ∃ Ω, IsOpen Ω ∧ z ∈ Ω ∧ Ω ⊆ W ∧ ∃ Du, HasWeakGrad u Du Ω

/-! ## 0. Axioms: literature results missing from Mathlib -/

/-- Area formula for `C¹` injective immersions of a planar open set into `ℝ³`
(Federer 3.2.3, 3.2.5). Used only to show that a surface measure exists. -/
axiom area_formula (φ : E2 → E3) (W : Set E2) (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W)
    (hinj : InjOn φ W) :
    (μHE[2] : Measure E3).restrict (φ '' W) =
      Measure.map φ ((volume.restrict W).withDensity fun z => ENNReal.ofReal
        (Real.sqrt (‖fderiv ℝ φ z (1, 0)‖ ^ 2 * ‖fderiv ℝ φ z (0, 1)‖ ^ 2
          - (inner ℝ (fderiv ℝ φ z (1, 0)) (fderiv ℝ φ z (0, 1))) ^ 2)))

/-- `BV_loc` is invariant under `C¹` diffeomorphisms (Ambrosio–Fusco–Pallara, Thm. 3.16). -/
axiom BVLoc_comp (u : E2 → ℝ) (Φ : OpenPartialHomeomorph E2 E2)
    (h₁ : ContDiffOn ℝ 1 Φ Φ.source) (h₂ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hu : BVLoc u Φ.target) : BVLoc (u ∘ Φ) Φ.source

/-- `W^{1,1}_loc` is invariant under `C¹` diffeomorphisms (Ziemer, Thm. 2.2.2). -/
axiom W11Loc_comp (u : E2 → ℝ) (Φ : OpenPartialHomeomorph E2 E2)
    (h₁ : ContDiffOn ℝ 1 Φ Φ.source) (h₂ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hu : W11Loc u Φ.target) : W11Loc (u ∘ Φ) Φ.source

/-! ## Foundations (implicit in the paper) -/

theorem exists_surfaceMeasure {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S) (m : SmoothMetric) :
    ∃ σ, IsSurfaceMeasure m S σ := by sorry

/-- Characteristic points and `|H|` do not depend on the defining function. -/
theorem defining_indep {α : ℝ≥0} {S U U' : Set E3} {f g : E3 → ℝ}
    (hf : IsDefiningFn α S f U) (hg : IsDefiningFn α S g U') {p : E3} (hp : p ∈ S ∩ U ∩ U') :
    (hgrad f p = 0 ↔ hgrad g p = 0) ∧ (hgrad f p ≠ 0 → |hmc f p| = |hmc g p|) := by sorry

/-- `ν` depends on the defining function only through a locally constant sign. -/
theorem nu_sign {α : ℝ≥0} {S U U' : Set E3} {f g : E3 → ℝ}
    (hf : IsDefiningFn α S f U) (hg : IsDefiningFn α S g U') {p : E3} (hp : p ∈ S ∩ U ∩ U') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ q in 𝓝[S] p, nu g q = ε • nu f q := by sorry

theorem W11Loc_of_contDiffOn {u : E2 → ℝ} {W : Set E2} (hW : IsOpen W)
    (hu : ContDiffOn ℝ 1 u W) : W11Loc u W := by sorry

theorem W11Loc.bvLoc {u : E2 → ℝ} {W : Set E2} (hu : W11Loc u W) : BVLoc u W := by sorry

theorem BVLoc_add {u v : E2 → ℝ} {W : Set E2} (hu : BVLoc u W) (hv : BVLoc v W) :
    BVLoc (u + v) W := by sorry

theorem BVLoc_mul {a u : E2 → ℝ} {W : Set E2} (ha : ContDiffOn ℝ 1 a W) (hW : IsOpen W)
    (hu : BVLoc u W) : BVLoc (a * u) W := by sorry

theorem W11Loc_add {u v : E2 → ℝ} {W : Set E2} (hu : W11Loc u W) (hv : W11Loc v W) :
    W11Loc (u + v) W := by sorry

theorem W11Loc_mul {a u : E2 → ℝ} {W : Set E2} (ha : ContDiffOn ℝ 1 a W) (hW : IsOpen W)
    (hu : W11Loc u W) : W11Loc (a * u) W := by sorry

/-! ## 2. Reduction to a planar field -/

def leftTr (a p : E3) : E3 :=
  mk3 (a 0 + p 0) (a 1 + p 1) (a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2)

/-- Linear part of `leftTr a`. -/
def leftTrLin (a v : E3) : E3 := mk3 (v 0) (v 1) (v 2 + (a 0 * v 1 - a 1 * v 0) / 2)

def graphFn (g : E2 → ℝ) (p : E3) : ℝ := p 2 - g (p 0, p 1)
def graphMap (g : E2 → ℝ) (z : E2) : E3 := mk3 z.1 z.2 (g z)

/-- The planar field (2.1). -/
def Vg (g : E2 → ℝ) (z : E2) : E2 := (-(pd 0 g z) - z.2 / 2, -(pd 1 g z) + z.1 / 2)

theorem hgrad_leftTr (f : E3 → ℝ) (a p : E3) (hf : DifferentiableAt ℝ f (leftTr a p)) :
    hgrad (f ∘ leftTr a) p = hgrad f (leftTr a p) := by sorry

theorem hmc_leftTr (f : E3 → ℝ) (a p : E3) (hf : ContDiffAt ℝ 2 f (leftTr a p)) :
    hmc (f ∘ leftTr a) p = hmc f (leftTr a p) := by sorry

theorem nu_leftTr (f : E3 → ℝ) (a p : E3) (hf : DifferentiableAt ℝ f (leftTr a p)) :
    leftTrLin a (nu (f ∘ leftTr a) p) = nu f (leftTr a p) := by sorry

/-- After translation to a characteristic point, `S` is locally a graph with `∇g(0) = 0`. -/
theorem exists_graph_at_char {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsSurface α S) {p : E3} (hp : p ∈ charSet α S) :
    ∃ (g : E2 → ℝ) (W : Set E2) (O : Set E3), IsOpen W ∧ (0 : E2) ∈ W ∧ IsOpen O ∧ p ∈ O ∧
      C2a α g W ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧ S ∩ O = leftTr p '' (graphMap g '' W) := by sorry

/-- The translated graph supplies both a defining function and a `C²` patch. -/
theorem graph_isDefiningFn_isPatch {α : ℝ≥0} {S O : Set E3} {g : E2 → ℝ} {W : Set E2} {p : E3}
    (hW : IsOpen W) (hO : IsOpen O) (hg : C2a α g W) (hS : S ∩ O = leftTr p '' (graphMap g '' W)) :
    IsDefiningFn α S (graphFn g ∘ leftTr (-p)) (O ∩ {q | (leftTr (-p) q 0, leftTr (-p) q 1) ∈ W}) ∧
    IsPatch 2 S (leftTr p ∘ graphMap g) W := by sorry

theorem C1a_Vg {α : ℝ≥0} {g : E2 → ℝ} {W : Set E2} (hW : IsOpen W) (hg : C2a α g W) :
    C1a α (Vg g) W := by sorry

theorem hgrad_graphFn (g : E2 → ℝ) (p : E3) (hg : DifferentiableAt ℝ g (p 0, p 1)) :
    hgrad (graphFn g) p = Vg g (p 0, p 1) := by sorry

/-- (2.2). -/
theorem hmc_graphFn (g : E2 → ℝ) (z : E2) (hg : ContDiffAt ℝ 2 g z) (hV : Vg g z ≠ 0) :
    hmc (graphFn g) (graphMap g z) =
      pd 0 (fun w => (unit (Vg g w)).1) z + pd 1 (fun w => (unit (Vg g w)).2) z := by sorry

theorem abs_hmc_graphFn_le (g : E2 → ℝ) (z : E2) (hg : ContDiffAt ℝ 2 g z) (hV : Vg g z ≠ 0) :
    |hmc (graphFn g) (graphMap g z)| ≤ dnorm (fun w => unit (Vg g w)) z := by sorry

/-- (2.3): this is where `[X1, X2] = ∂t` enters. It gives `DV(0) ≠ 0`. -/
theorem curl_Vg (g : E2 → ℝ) (z : E2) (hg : ContDiffAt ℝ 2 g z) :
    pd 0 (fun w => (Vg g w).2) z - pd 1 (fun w => (Vg g w).1) z = 1 := by sorry

theorem nu_graphFn (g : E2 → ℝ) (z : E2) (hg : DifferentiableAt ℝ g z) :
    nu (graphFn g) (graphMap g z) =
      mk3 (unit (Vg g z)).1 (unit (Vg g z)).2
        ((z.1 * (unit (Vg g z)).2 - z.2 * (unit (Vg g z)).1) / 2) := by sorry

/-! ## 3. Normal form -/

/-- Lemma 3.1. -/
theorem normal_form {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (V : E2 → E2) (Ω : Set E2)
    (hΩ : IsOpen Ω) (h0 : (0 : E2) ∈ Ω) (hV : C1a α V Ω) (hV0 : V 0 = 0)
    (hDV : fderiv ℝ V 0 ≠ 0) :
    ∃ (R : E2 ≃L[ℝ] E2) (Φ : OpenPartialHomeomorph E2 E2) (b : E2 → ℝ),
      (∀ v, nrm (R v) = nrm v) ∧ (0 : E2) ∈ Φ.source ∧ Φ.source ⊆ Ω ∧ Φ 0 = 0 ∧
      C1a α Φ Φ.source ∧ C1a α Φ.symm Φ.target ∧ C1a α b Φ.target ∧ b 0 = 0 ∧
      ∀ z ∈ Φ.source, R (V z) = ((Φ z).1, b (Φ z)) := by sorry

/-- The data fixed at the start of Section 4, with uniform bounds. -/
structure NormalForm (α : ℝ≥0) where
  b : E2 → ℝ
  r₀ : ℝ
  L : ℝ
  K : ℝ
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  L_nonneg : 0 ≤ L
  K_nonneg : 0 ≤ K
  contDiff : ContDiffOn ℝ 1 b (Q r₀)
  b_zero : b 0 = 0
  bound : ∀ z ∈ Q r₀, ∀ i, |pd i b z| ≤ L
  holder : ∀ z ∈ Q r₀, ∀ w ∈ Q r₀, ∀ i, |pd i b z - pd i b w| ≤ K * dist z w ^ (α : ℝ)

/-- Shrink to a square on which the constants of Section 4 are uniform. -/
theorem exists_normalForm {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (b : E2 → ℝ) (T : Set E2)
    (hT : IsOpen T) (h0 : (0 : E2) ∈ T) (hb : C1a α b T) (hb0 : b 0 = 0) :
    ∃ F : NormalForm α, F.b = b ∧ Q F.r₀ ⊆ T := by sorry

namespace NormalForm
variable {α : ℝ≥0} (F : NormalForm α)

def V (z : E2) : E2 := (z.1, F.b z)
def N (z : E2) : E2 := unit (F.V z)
def Nj (j : Fin 2) (z : E2) : ℝ := comp j (F.N z)
def h (y : ℝ) : ℝ := F.b (0, y)
def E : Set ℝ := {y ∈ Ioo (-F.r₀) F.r₀ | F.h y = 0}

/-! ## 4. Pointwise bound -/

/-- (4.2). -/
theorem norm_pd_N (z : E2) (hz : z ∈ Q F.r₀) (hV : F.V z ≠ 0) :
    nrm (pd 0 (F.Nj 0) z, pd 0 (F.Nj 1) z)
        = |F.b z - z.1 * pd 0 F.b z| / (z.1 ^ 2 + F.b z ^ 2) ∧
    nrm (pd 1 (F.Nj 0) z, pd 1 (F.Nj 1) z)
        = |z.1 * pd 1 F.b z| / (z.1 ^ 2 + F.b z ^ 2) := by sorry

/-- Lemma 4.1. -/
theorem pointwise_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q F.r₀, F.V z ≠ 0 →
      dnorm F.N z ≤ C *
        ((|F.h z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv F.h z.2|) /
          (z.1 ^ 2 + F.h z.2 ^ 2)) := by sorry

/-- (4.3). At `h y = 0` Lean's `r^2 / 0 = 0` makes the logarithm `0`; harmless, see Lemma 5.1. -/
theorem integrated_bound (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 F.r₀,
      ∫⁻ z in Q r, ENNReal.ofReal (dnorm F.N z) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + (α : ℝ)))) +
        ENNReal.ofReal C * ∫⁻ y in Ioo (-r) r,
          ENNReal.ofReal (|deriv F.h y| * Real.log (1 + r ^ 2 / F.h y ^ 2)) := by sorry

end NormalForm

/-! ## 5. The logarithmic integral -/

def logKer (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (5.2). -/
theorem logKer_scaling (L r p : ℝ) (hL : 0 < L) (hr : 0 < r) (hp : 1 ≤ p) :
    ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (logKer r τ ^ p)
      = ENNReal.ofReal r * ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (logKer 1 s ^ p) := by sorry

theorem logKer_memLp (L p : ℝ) (hp : 1 ≤ p) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (logKer 1 s ^ p) < ⊤ := by sorry

/-- Estimate on one interval of monotonicity: substitution `τ = h y`, then Hölder. -/
theorem monotone_piece (α : ℝ≥0) (hα : 0 < α) (h : ℝ → ℝ) (a c K M r : ℝ) (hac : a < c)
    (hK : 0 ≤ K) (hd : DifferentiableOn ℝ h (Ioo a c)) (hne : ∀ y ∈ Ioo a c, deriv h y ≠ 0)
    (hder : ∀ y ∈ Ioo a c, |deriv h y| ≤ K * (c - a) ^ (α : ℝ))
    (hM : ∀ y ∈ Ioo a c, |h y| ≤ M) :
    ∫⁻ y in Ioo a c, ENNReal.ofReal (|deriv h y| * logKer r (h y)) ≤
      ENNReal.ofReal (K ^ (1 / (1 + (α : ℝ))) * (c - a)) *
        (∫⁻ τ in Ioo (-M) M, ENNReal.ofReal (logKer r τ ^ ((1 + (α : ℝ)) / α)))
          ^ ((α : ℝ) / (1 + α)) := by sorry

/-- Lemma 5.1. -/
theorem log_integral (α : ℝ≥0) (hα : 0 < α) (h : ℝ → ℝ) (r₀ L K : ℝ) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (hd : DifferentiableOn ℝ h (Ioo (-r₀) r₀))
    (hL : ∀ y ∈ Ioo (-r₀) r₀, |deriv h y| ≤ L)
    (hK : ∀ y ∈ Ioo (-r₀) r₀, ∀ y' ∈ Ioo (-r₀) r₀,
      |deriv h y - deriv h y'| ≤ K * |y - y'| ^ (α : ℝ))
    (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * logKer r (h y))
        ≤ ENNReal.ofReal (C * r) := by sorry

/-- (5.4). -/
theorem NormalForm.main_estimate {α : ℝ≥0} (F : NormalForm α) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 F.r₀,
      ∫⁻ z in Q r, ENNReal.ofReal (dnorm F.N z) ≤ ENNReal.ofReal (C * r) := by sorry

/-! ## 6. Integrability of the curvature -/

/-- (3.3) + (5.4), and nullity of the zero set, back in the original planar coordinates. -/
theorem planar_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (V : E2 → E2) (Ω : Set E2)
    (hΩ : IsOpen Ω) (h0 : (0 : E2) ∈ Ω) (hV : C1a α V Ω) (hV0 : V 0 = 0)
    (hDV : fderiv ℝ V 0 ≠ 0) :
    ∃ C ρ : ℝ, 0 < ρ ∧ disc ρ ⊆ Ω ∧ volume {z ∈ disc ρ | V z = 0} = 0 ∧
      ∀ r ∈ Ioo 0 ρ,
        ∫⁻ z in disc r, ENNReal.ofReal (dnorm (fun w => unit (V w)) z)
          ≤ ENNReal.ofReal (C * r) := by sorry

/-- The non-characteristic case of (a). -/
theorem estimate_noncharacteristic {α : ℝ≥0} (hα : 0 < α) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefiningFn α S f U) (m : SmoothMetric) (σ : Measure E3)
    (hσ : IsSurfaceMeasure m S σ) {p : E3} (hp : p ∈ S ∩ U) (hnc : hgrad f p ≠ 0) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ContinuousOn (hmc f) (ball p r₀) ∧
      ∀ r ∈ Ioo 0 r₀, σ (ball p r) ≤ ENNReal.ofReal (C * r ^ 2) := by sorry

/-! ## 7. The horizontal normal -/

namespace NormalForm
variable {α : ℝ≥0} (F : NormalForm α)

/-- `N⁺ - N⁻` on `{0} × E`. -/
def jump (j : Fin 2) (y : ℝ) : ℝ :=
  comp j ((2 / Real.sqrt (1 + pd 0 F.b (0, y) ^ 2)) • ((1 : ℝ), pd 0 F.b (0, y)))

/-- (7.2). -/
theorem traces (y : ℝ) (hy : y ∈ F.E) :
    Tendsto (fun x => F.N (x, y)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt (1 + pd 0 F.b (0, y) ^ 2))⁻¹ • ((1 : ℝ), pd 0 F.b (0, y)))) ∧
    Tendsto (fun x => F.N (x, y)) (𝓝[<] 0)
      (𝓝 (-((Real.sqrt (1 + pd 0 F.b (0, y) ^ 2))⁻¹ • ((1 : ℝ), pd 0 F.b (0, y))))) := by sorry

theorem integrable_pd_N (hα : 0 < α) (i j : Fin 2) : IntegrableOn (pd i (F.Nj j)) (Q F.r₀) := by
  sorry

/-- (7.1), `x`-derivative: FTC in `x` on each side of `0`, then Fubini. -/
theorem distrib_x (hα : 0 < α) (j : Fin 2) (φ : E2 → ℝ) (hφ : IsTest φ (Q F.r₀)) :
    ∫ z in Q F.r₀, F.Nj j z * pd 0 φ z =
      -(∫ z in Q F.r₀, pd 0 (F.Nj j) z * φ z) - ∫ y in F.E, F.jump j y * φ (0, y) := by sorry

/-- (7.1), `y`-derivative: no jump, since `N (x, ·)` is `C¹` for every `x ≠ 0`. -/
theorem distrib_y (hα : 0 < α) (j : Fin 2) (φ : E2 → ℝ) (hφ : IsTest φ (Q F.r₀)) :
    ∫ z in Q F.r₀, F.Nj j z * pd 1 φ z = -∫ z in Q F.r₀, pd 1 (F.Nj j) z * φ z := by sorry

theorem N_BV (hα : 0 < α) (j : Fin 2) : BVOn (F.Nj j) (Q F.r₀) := by sorry

theorem N_W11_iff (hα : 0 < α) (r : ℝ) (hr : r ∈ Ioc 0 F.r₀) :
    (∀ j, ∃ Du, HasWeakGrad (F.Nj j) Du (Q r)) ↔ volume (F.E ∩ Ioo (-r) r) = 0 := by sorry

end NormalForm

/-- Length of the characteristic set versus length of `E`. -/
theorem char_length_iff (g : E2 → ℝ) (Φ : OpenPartialHomeomorph E2 E2)
    (h₁ : ContDiffOn ℝ 1 Φ Φ.source) (h₂ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hg : ContDiffOn ℝ 1 g Φ.source) (A : Set ℝ) (hA : ∀ v ∈ A, ((0 : ℝ), v) ∈ Φ.target) :
    μH[1] ((fun v => graphMap g (Φ.symm (0, v))) '' A) = 0 ↔ volume A = 0 := by sorry

/-! ## Theorem 1.1 -/

theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    (m : SmoothMetric) (σ : Measure E3) (hσ : IsSurfaceMeasure m S σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∀ f U, p ∈ U → IsDefiningFn α S f U →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
        IntegrableOn (hmc f) (ball p r) σ ∧ ∫ q in ball p r, |hmc f q| ∂σ ≤ C * r := by sorry

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefiningFn α S f U) :
    (∀ φ W, IsPatch 2 (S ∩ U) φ W → ∀ j : Fin 3, BVLoc (fun z => nu f (φ z) j) W) ∧
    ((∀ φ W, IsPatch 2 (S ∩ U) φ W → ∀ j : Fin 3, W11Loc (fun z => nu f (φ z) j) W) ↔
      μH[1] (charSet α S ∩ U) = 0) := by sorry

end HeisenbergMC
