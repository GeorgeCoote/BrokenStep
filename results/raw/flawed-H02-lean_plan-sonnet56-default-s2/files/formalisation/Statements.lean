/-
Skeleton for Theorem 1.1 of "Horizontal mean curvature and the horizontal normal near
characteristic points in the Heisenberg group".  Every `theorem` is a proof obligation
(`sorry`).  The only `axiom`s are two textbook facts in section `Literature`.
Sections correspond to the proposed modules (see PLAN.md).
-/
import Mathlib

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace HHMC

abbrev R2 := ℝ × ℝ               -- planar coordinates (product norm; Fubini is easy)
abbrev R3 := EuclideanSpace ℝ (Fin 3)   -- Euclidean balls and Hausdorff measure

/-! ## M1. Hölder classes -/

def LocHolderOn {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ C : ℝ≥0, ∃ t ∈ 𝓝 x, HolderOnWith C α f t

/-- `C^{1,α}` on an open set `U`. -/
def C1Holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 f U ∧ LocHolderOn α (fderiv ℝ f) U

/-- `C^{2,α}` on an open set `U`. -/
def C2Holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 f U ∧ LocHolderOn α (fderiv ℝ (fderiv ℝ f)) U

/-! ## M2. Heisenberg group, surfaces, ν and H -/

def X1 (q : R3) : R3 := !₂[1, 0, -(q 1) / 2]
def X2 (q : R3) : R3 := !₂[0, 1, q 0 / 2]

/-- Left translation by `a`. -/
def leftTr (a q : R3) : R3 :=
  !₂[a 0 + q 0, a 1 + q 1, a 2 + q 2 + (a 0 * q 1 - a 1 * q 0) / 2]

def hgrad (f : R3 → ℝ) (q : R3) : R2 := (fderiv ℝ f q (X1 q), fderiv ℝ f q (X2 q))

def enorm2 (v : R2) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- `v/|v|`, Euclidean; junk value `0` at `v = 0`. -/
def normalize2 (v : R2) : R2 := (v.1 / enorm2 v, v.2 / enorm2 v)

def hnu (f : R3 → ℝ) (q : R3) : R2 := normalize2 (hgrad f q)

/-- The horizontal unit normal as a map into `ℝ³`. -/
def nuVec (f : R3 → ℝ) (q : R3) : R3 := (hnu f q).1 • X1 q + (hnu f q).2 • X2 q

/-- The horizontal mean curvature (formula (1.2)). -/
def hmc (f : R3 → ℝ) (q : R3) : ℝ :=
  fderiv ℝ (fun x => (hnu f x).1) q (X1 q) + fderiv ℝ (fun x => (hnu f x).2) q (X2 q)

structure IsLocalEquation (S U : Set R3) (f : R3 → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ 1 f U
  regular : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zeroSet : S ∩ U = {q | q ∈ U ∧ f q = 0}

structure IsDefiningFunction (α : ℝ≥0) (S U : Set R3) (f : R3 → ℝ) : Prop
    extends IsLocalEquation S U f where
  holder : C2Holder α f U

/-- Embedded surface without boundary of class `C^{2,α}` (not necessarily closed). -/
def IsSurface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

/-- Characteristic set. -/
def charSet (S : Set R3) : Set R3 :=
  {p | p ∈ S ∧ ∃ U f, p ∈ U ∧ IsLocalEquation S U f ∧ hgrad f p = 0}

theorem measurableSet_surface {α : ℝ≥0} {S : Set R3} (hS : IsSurface α S) :
    MeasurableSet S := sorry

/-- Any measure on `S` with locally two-sided bounded density w.r.t. `μH[2]`.
Riemannian surface measures are of this form (`riemannian_isSurfaceMeasure`). -/
def IsSurfaceMeasure (S : Set R3) (σ : Measure R3) : Prop :=
  ∃ w : R3 → ℝ≥0∞, Measurable w ∧
    (∀ K : Set R3, IsCompact K → ∃ c C : ℝ≥0, 0 < c ∧ ∀ x ∈ K ∩ S, (c : ℝ≥0∞) ≤ w x ∧ w x ≤ C) ∧
    σ = (μH[2].restrict S).withDensity w

/-- Density of the area of metric `G` on the plane `n^⊥` (`|n| = 1`): `√(nᵀ adj(G) n)`. -/
def areaDensity (G : Matrix (Fin 3) (Fin 3) ℝ) (n : R3) : ℝ :=
  Real.sqrt (∑ i, ∑ j, n i * G.adjugate i j * n j)

def IsUnitNormal (S : Set R3) (n : R3 → R3) : Prop :=
  Measurable n ∧ ∀ p ∈ S, ‖n p‖ = 1 ∧
    ∀ U f, p ∈ U → IsLocalEquation S U f → ∀ v : R3, inner ℝ (n p) v = 0 → fderiv ℝ f p v = 0

/-- `π/4` normalises Mathlib's `μH[2]` (which uses `diam ^ 2`) to Lebesgue area. -/
def riemannianSurfaceMeasure (S : Set R3) (G : R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (n : R3 → R3) : Measure R3 :=
  (μH[2].restrict S).withDensity fun q => ENNReal.ofReal (Real.pi / 4 * areaDensity (G q) (n q))

theorem riemannian_isSurfaceMeasure {α : ℝ≥0} {S : Set R3} (hS : IsSurface α S)
    (G : R3 → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ i j, ContDiff ℝ ∞ fun q => G q i j)
    (hpos : ∀ q, (G q).PosDef) (n : R3 → R3) (hn : IsUnitNormal S n) :
    IsSurfaceMeasure S (riemannianSurfaceMeasure S G n) := sorry

/-- Non-vacuity of the hypothesis `IsUnitNormal`. -/
theorem exists_unitNormal {α : ℝ≥0} {S : Set R3} (hS : IsSurface α S) :
    ∃ n, IsUnitNormal S n := sorry

/-! ## M3. Weak derivatives, `W^{1,1}_loc`, `BV_loc` (not in Mathlib in this form) -/

def ex : R2 := (1, 0)
def ey : R2 := (0, 1)

def IsTest (Ω : Set R2) (φ : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def HasWeakGrad (Ω : Set R2) (u : R2 → ℝ) (g : R2 → R2) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ, IsTest Ω φ →
    (∫ z, u z * fderiv ℝ φ z ex) = -(∫ z, (g z).1 * φ z) ∧
    (∫ z, u z * fderiv ℝ φ z ey) = -(∫ z, (g z).2 * φ z)

def W11loc (Ω : Set R2) (u : R2 → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- Distributional partials have locally finite total variation. -/
def BVloc (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ,
    ∀ φ, IsTest Ω φ → tsupport φ ⊆ K → (∀ z, |φ z| ≤ 1) →
      |∫ z, u z * fderiv ℝ φ z ex| ≤ C ∧ |∫ z, u z * fderiv ℝ φ z ey| ≤ C

structure IsC2Chart (S U : Set R3) (Ω : Set R2) (ψ : R2 → R3) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  injOn : InjOn ψ Ω
  mapsTo : MapsTo ψ Ω (S ∩ U)

def W11locOn (S U : Set R3) (w : R3 → R3) : Prop :=
  ∀ Ω ψ, IsC2Chart S U Ω ψ → ∀ i : Fin 3, W11loc Ω fun z => w (ψ z) i

def BVlocOn (S U : Set R3) (w : R3 → R3) : Prop :=
  ∀ Ω ψ, IsC2Chart S U Ω ψ → ∀ i : Fin 3, BVloc Ω fun z => w (ψ z) i

/-! ## Literature (axioms).  Ambrosio–Fusco–Pallara Thm 3.16; Ziemer Thm 2.2.2. -/

structure IsC1Diffeo (U V : Set R2) (Φ Ψ : R2 → R2) : Prop where
  isOpen_source : IsOpen U
  isOpen_target : IsOpen V
  mapsTo : MapsTo Φ U V
  mapsTo_inv : MapsTo Ψ V U
  left_inv : ∀ x ∈ U, Ψ (Φ x) = x
  right_inv : ∀ y ∈ V, Φ (Ψ y) = y
  smooth : ContDiffOn ℝ 1 Φ U
  smooth_inv : ContDiffOn ℝ 1 Ψ V

axiom W11loc_comp {U V : Set R2} {Φ Ψ : R2 → R2} {u : R2 → ℝ}
  (h : IsC1Diffeo U V Φ Ψ) (hu : W11loc V u) : W11loc U (u ∘ Φ)

axiom BVloc_comp {U V : Set R2} {Φ Ψ : R2 → R2} {u : R2 → ℝ}
  (h : IsC1Diffeo U V Φ Ψ) (hu : BVloc V u) : BVloc U (u ∘ Φ)

/-! ### Facts about our own definitions, to be proved -/

theorem W11loc_of_locally {Ω : Set R2} {u : R2 → ℝ} (hΩ : IsOpen Ω)
    (h : ∀ z ∈ Ω, ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧ W11loc W u) : W11loc Ω u := sorry

theorem BVloc_of_locally {Ω : Set R2} {u : R2 → ℝ} (hΩ : IsOpen Ω)
    (h : ∀ z ∈ Ω, ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧ BVloc W u) : BVloc Ω u := sorry

theorem W11loc_mul_C1 {Ω : Set R2} {u a : R2 → ℝ} (hΩ : IsOpen Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (hu : W11loc Ω u) : W11loc Ω fun z => a z * u z := sorry

theorem BVloc_mul_C1 {Ω : Set R2} {u a : R2 → ℝ} (hΩ : IsOpen Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (hu : BVloc Ω u) : BVloc Ω fun z => a z * u z := sorry

theorem W11loc_add {Ω : Set R2} {u v : R2 → ℝ} (hu : W11loc Ω u) (hv : W11loc Ω v) :
    W11loc Ω fun z => u z + v z := sorry

theorem BVloc_add {Ω : Set R2} {u v : R2 → ℝ} (hu : BVloc Ω u) (hv : BVloc Ω v) :
    BVloc Ω fun z => u z + v z := sorry

theorem W11loc_congr_ae {Ω : Set R2} {u v : R2 → ℝ} (h : u =ᵐ[volume.restrict Ω] v)
    (hu : W11loc Ω u) : W11loc Ω v := sorry

theorem BVloc_congr_ae {Ω : Set R2} {u v : R2 → ℝ} (h : u =ᵐ[volume.restrict Ω] v)
    (hu : BVloc Ω u) : BVloc Ω v := sorry

/-! ## M4. Reduction to a planar field (§2) -/

/-- The planar field (2.1) of the graph `t = g(x,y)`. -/
def planarV (g : R2 → ℝ) (z : R2) : R2 :=
  (-(fderiv ℝ g z ex) - z.2 / 2, -(fderiv ℝ g z ey) + z.1 / 2)

def div2 (N : R2 → R2) (z : R2) : ℝ := (fderiv ℝ N z ex).1 + (fderiv ℝ N z ey).2

def graphPt (g : R2 → ℝ) (z : R2) : R3 := !₂[z.1, z.2, g z]

/-- (2.3) -/
theorem curl_planarV {α : ℝ≥0} {g : R2 → ℝ} {Ω : Set R2} (hΩ : IsOpen Ω)
    (hg : C2Holder α g Ω) {z : R2} (hz : z ∈ Ω) :
    (fderiv ℝ (planarV g) z ex).2 - (fderiv ℝ (planarV g) z ey).1 = 1 := sorry

/-- `H` is independent of the defining function up to sign.  The paper only asserts this.
Proof: `H = Hess_h f (J∇_h f, J∇_h f) / W³` and, on `S`, `D²f₂ = λ D²f₁ + dλ ⊗ df₁ + df₁ ⊗ dλ`. -/
theorem abs_hmc_congr {α : ℝ≥0} {S U₁ U₂ : Set R3} {f₁ f₂ : R3 → ℝ}
    (h₁ : IsDefiningFunction α S U₁ f₁) (h₂ : IsDefiningFunction α S U₂ f₂)
    {q : R3} (hq : q ∈ S ∩ U₁ ∩ U₂) (hc : q ∉ charSet S) : |hmc f₁ q| = |hmc f₂ q| := sorry

/-- The sign relating two normals is locally constant, also across characteristic points. -/
theorem nuVec_congr {S U₁ U₂ : Set R3} {f₁ f₂ : R3 → ℝ}
    (h₁ : IsLocalEquation S U₁ f₁) (h₂ : IsLocalEquation S U₂ f₂)
    {p : R3} (hp : p ∈ S ∩ U₁ ∩ U₂) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ q in 𝓝[S] p, nuVec f₂ q = s • nuVec f₁ q := sorry

theorem mem_charSet_iff {S U : Set R3} {f : R3 → ℝ} (h : IsLocalEquation S U f)
    {p : R3} (hp : p ∈ S ∩ U) : p ∈ charSet S ↔ hgrad f p = 0 := sorry

/-- Translated graph chart at a characteristic point. -/
structure CharChart (α : ℝ≥0) (S : Set R3) (p : R3) (Ω : Set R2) (g : R2 → ℝ) : Prop where
  isOpen : IsOpen Ω
  zero_mem : (0 : R2) ∈ Ω
  smooth : C2Holder α g Ω
  g_zero : g 0 = 0
  dg_zero : fderiv ℝ g 0 = 0
  image : ∃ O, IsOpen O ∧ p ∈ O ∧ S ∩ O = (fun z => leftTr p (graphPt g z)) '' Ω

theorem exists_charChart {α : ℝ≥0} {S : Set R3} (hS : IsSurface α S) {p : R3}
    (hp : p ∈ charSet S) : ∃ Ω g, CharChart α S p Ω g := sorry

/-- (2.2) in a chart: `ν` and `H` of the translated graph are those of `planarV g`. -/
theorem hmc_in_chart {α : ℝ≥0} {S U : Set R3} {p : R3} {Ω : Set R2} {g : R2 → ℝ} {f : R3 → ℝ}
    (hc : CharChart α S p Ω g) (hf : IsDefiningFunction α S U f) {z : R2} (hz : z ∈ Ω)
    (hU : leftTr p (graphPt g z) ∈ U) (hV : planarV g z ≠ 0) :
    |hmc f (leftTr p (graphPt g z))| = |div2 (fun w => normalize2 (planarV g w)) z| := sorry

/-- Comparison of `μH[2]` with Lebesgue measure in a `C¹` chart (bi-Lipschitz; no area formula). -/
theorem hausdorff_chart_comparable {Ω K : Set R2} {ψ : R2 → R3} (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 1 ψ Ω) (himm : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z))
    (hinj : InjOn ψ Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ A ⊆ K, MeasurableSet A →
      (c : ℝ≥0∞) * volume A ≤ μH[2] (ψ '' A) ∧ μH[2] (ψ '' A) ≤ C * volume A := sorry

/-! ## M5. Normal form (§3) -/

def Q (r : ℝ) : Set R2 := Ioo (-r) r ×ˢ Ioo (-r) r

/-- Standing assumptions of §4–§7. -/
structure NormalForm (α : ℝ≥0) (r₀ : ℝ) (b : R2 → ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_le : α ≤ 1
  r_pos : 0 < r₀
  r_le : r₀ ≤ 1
  smooth : ContDiffOn ℝ 1 b (Q r₀)
  lip : ∃ L : ℝ, ∀ z ∈ Q r₀, ‖fderiv ℝ b z‖ ≤ L
  holder : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ b) (Q r₀)
  b_zero : b 0 = 0

def rot (a c : ℝ) (v : R2) : R2 := (a * v.1 + c * v.2, -c * v.1 + a * v.2)

/-- Lemma 3.1 -/
theorem exists_normalForm {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g : R2 → ℝ} {Ω₀ : Set R2}
    (hΩ₀ : IsOpen Ω₀) (h0 : (0 : R2) ∈ Ω₀) (hg : C2Holder α g Ω₀) (hdg : fderiv ℝ g 0 = 0) :
    ∃ a c : ℝ, a ^ 2 + c ^ 2 = 1 ∧ ∃ (Ω W : Set R2) (Φ Ψ : R2 → R2) (b : R2 → ℝ) (r₀ M : ℝ),
      Ω ⊆ Ω₀ ∧ (0 : R2) ∈ Ω ∧ IsC1Diffeo Ω W Φ Ψ ∧ Φ 0 = 0 ∧
      (∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∀ w ∈ W, ‖fderiv ℝ Ψ w‖ ≤ M) ∧
      Q r₀ ⊆ W ∧ NormalForm α r₀ b ∧ ∀ w ∈ W, rot a c (planarV g (Ψ w)) = (w.1, b w) := sorry

/-! ## M6. Pointwise bound and integration in `x` (§4) -/

def Vf (b : R2 → ℝ) (z : R2) : R2 := (z.1, b z)
def Nf (b : R2 → ℝ) (z : R2) : R2 := normalize2 (Vf b z)
def hf (b : R2 → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1 -/
theorem pointwise_bound {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q r₀, Vf b z ≠ 0 →
      ‖fderiv ℝ (Nf b) z‖ ≤ C * (|hf b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (hf b) z.2|)
        / (z.1 ^ 2 + hf b z.2 ^ 2) := sorry

/-- `log(1 + r²/τ²)`.  Lean gives `0` at `τ = 0`; only a null set of `y` is affected. -/
def logW (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

theorem null_simple_zeros {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hh : ContDiffOn ℝ 1 h I) :
    volume {y ∈ I | h y = 0 ∧ deriv h y ≠ 0} = 0 := sorry

/-- (4.3).  Use `∫⁻` throughout: a Bochner integral of a non-integrable function is `0`. -/
theorem integral_reduction {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Q r, ‖fderiv ℝ (Nf b) z‖ₑ ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (2 * Real.pi * r + 4 * r ^ (1 + (α : ℝ)) / α)
          + ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv (hf b) y| * logW r (hf b y))) := sorry

/-! ## M7. The logarithmic integral (§5) -/

/-- (5.2) -/
theorem logW_Lp {L p : ℝ} (hL : 0 < L) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r, 0 < r →
      ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (logW r τ ^ p)
        ≤ ENNReal.ofReal (c ^ p * r) := sorry

/-- Length of the image of a component `(a,b)` of `{h' ≠ 0}`.  The hypothesis follows from the
Hölder bound and `h' → 0` at one endpoint, also when the other endpoint is `±r₀`. -/
theorem image_length_le {h : ℝ → ℝ} {a b : ℝ} {α K : ℝ≥0} (hab : a < b)
    (hh : DifferentiableOn ℝ h (Ioo a b))
    (hd : ∀ y ∈ Ioo a b, |deriv h y| ≤ K * (b - a) ^ (α : ℝ)) :
    volume (h '' Ioo a b) ≤ ENNReal.ofReal (K * (b - a) ^ (1 + (α : ℝ))) := sorry

/-- Lemma 5.1 -/
theorem log_integral {α K : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr : 0 < r₀)
    (hr1 : r₀ ≤ 1) {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Ioo (-r₀) r₀))
    (hK : HolderOnWith K α (deriv h) (Ioo (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * logW r (h y))
        ≤ ENNReal.ofReal (C * r) := sorry

/-- (5.4), the main estimate. -/
theorem main_estimate {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Q r, ‖fderiv ℝ (Nf b) z‖ₑ ≤ ENNReal.ofReal (C * r) := sorry

/-! ## M8. Distributional derivative of `N` (§7, Proposition 7.1) -/

def Eset (b : R2 → ℝ) (r : ℝ) : Set ℝ := {y ∈ Ioo (-r) r | b (0, y) = 0}

/-- `N⁺(0,y)`; `N⁻ = -N⁺`. -/
def Nplus (b : R2 → ℝ) (y : ℝ) : R2 := normalize2 (1, fderiv ℝ b (0, y) ex)

theorem traces {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b) {y : ℝ}
    (hy : y ∈ Eset b r₀) :
    Tendsto (fun x => Nf b (x, y)) (𝓝[>] 0) (𝓝 (Nplus b y)) ∧
    Tendsto (fun x => Nf b (x, y)) (𝓝[<] 0) (𝓝 (-Nplus b y)) := sorry

/-- (7.1), `x`-derivative: absolutely continuous part plus jump `2 N⁺` on `{0} × E`. -/
theorem distrib_dx {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b)
    {φ : R2 → ℝ} (hφ : IsTest (Q r₀) φ) :
    ((∫ z, (Nf b z).1 * fderiv ℝ φ z ex) =
        -(∫ z, (fderiv ℝ (Nf b) z ex).1 * φ z)
        - ∫ y in Eset b r₀, 2 * (Nplus b y).1 * φ (0, y)) ∧
    ((∫ z, (Nf b z).2 * fderiv ℝ φ z ex) =
        -(∫ z, (fderiv ℝ (Nf b) z ex).2 * φ z)
        - ∫ y in Eset b r₀, 2 * (Nplus b y).2 * φ (0, y)) := sorry

/-- (7.1), `y`-derivative: no singular part. -/
theorem distrib_dy {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b)
    {φ : R2 → ℝ} (hφ : IsTest (Q r₀) φ) :
    ((∫ z, (Nf b z).1 * fderiv ℝ φ z ey) = -(∫ z, (fderiv ℝ (Nf b) z ey).1 * φ z)) ∧
    ((∫ z, (Nf b z).2 * fderiv ℝ φ z ey) = -(∫ z, (fderiv ℝ (Nf b) z ey).2 * φ z)) := sorry

theorem BVloc_N {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b) :
    BVloc (Q r₀) (fun z => (Nf b z).1) ∧ BVloc (Q r₀) (fun z => (Nf b z).2) := sorry

theorem W11loc_N_iff {α : ℝ≥0} {r₀ : ℝ} {b : R2 → ℝ} (H : NormalForm α r₀ b)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
    (W11loc (Q r) (fun z => (Nf b z).1) ∧ W11loc (Q r) (fun z => (Nf b z).2))
      ↔ volume (Eset b r) = 0 := sorry

/-! ## M9a. Back to the original coordinates (§6) -/

/-- Lemma 3.1 + (3.3) + (5.4): the estimate for the planar field itself. -/
theorem planar_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g : R2 → ℝ} {Ω₀ : Set R2}
    (hΩ₀ : IsOpen Ω₀) (h0 : (0 : R2) ∈ Ω₀) (hg : C2Holder α g Ω₀) (hdg : fderiv ℝ g 0 = 0) :
    ∃ C r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r < r₁ →
      ∫⁻ z in ball (0 : R2) r, ‖fderiv ℝ (fun w => normalize2 (planarV g w)) z‖ₑ
        ≤ ENNReal.ofReal (C * r) := sorry

/-- Quadratic area growth, used at non-characteristic points. -/
theorem area_growth {α : ℝ≥0} {S : Set R3} (hS : IsSurface α S) {σ : Measure R3}
    (hσ : IsSurfaceMeasure S σ) {p : R3} (hp : p ∈ S) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp → σ (S ∩ ball p r) ≤ ENNReal.ofReal (C * r ^ 2) :=
  sorry

/-! ## M9. Theorem 1.1 -/

/-- Theorem 1.1(a). -/
theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set R3} (hS : IsSurface α S)
    {σ : Measure R3} (hσ : IsSurfaceMeasure S σ) :
    σ (charSet S) = 0 ∧
    ∀ U f, IsDefiningFunction α S U f →
      AEMeasurable (hmc f) (σ.restrict U) ∧
      ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧ ball p rp ⊆ U ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ q in S ∩ ball p r, ‖hmc f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- Theorem 1.1(b). -/
theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set R3} {f : R3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefiningFunction α S U f) :
    BVlocOn S U (nuVec f) ∧ (W11locOn S U (nuVec f) ↔ μH[1] (charSet S ∩ U) = 0) := sorry

end HHMC
