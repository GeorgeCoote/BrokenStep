/-
Statement skeleton for Theorem 1.1 of
"Horizontal mean curvature and the horizontal normal near characteristic points
in the Heisenberg group".

Every `sorry` is a proof obligation.  The only `axiom`s are two standard
change-of-variables theorems (BV and W^{1,1}) that Mathlib lacks.
Section numbers refer to the paper.
-/
import Mathlib

noncomputable section

open MeasureTheory Set Metric Topology
open scoped NNReal ENNReal

namespace HeisenbergMC

/-! ## 0. Ambient objects (§1) -/

/-- `H` as a set, with the Euclidean norm (the balls `B(p,r)` are Euclidean). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate plane.  Its Mathlib norm is the sup norm, so balls are squares;
the Euclidean length is `nrm` below. -/
abbrev P2 := ℝ × ℝ

def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

/-- The horizontal plane `D_p`. -/
def hDist (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {X1 p, X2 p}

def Xf1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1 p)
def Xf2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2 p)
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (Xf1 f p ^ 2 + Xf2 f p ^ 2)

/-- Components of `ν`.  Junk value `0` at characteristic points (a null set). -/
def nu1 (f : E3 → ℝ) (p : E3) : ℝ := Xf1 f p / Wf f p
def nu2 (f : E3 → ℝ) (p : E3) : ℝ := Xf2 f p / Wf f p

/-- `ν` regarded as a map into `ℝ³`. -/
def nu (f : E3 → ℝ) (p : E3) : E3 := nu1 f p • X1 p + nu2 f p • X2 p

/-- The horizontal mean curvature (1.2).  Meaningful off the characteristic set. -/
def meanCurv (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (nu1 f) p (X1 p) + fderiv ℝ (nu2 f) p (X2 p)

/-! ## 1. Regularity, surfaces, characteristic set, surface measure -/

section Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `C^{2,α}` on an open set (Hölder condition local). -/
def IsC2α (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 f U ∧
    ∀ x ∈ U, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) (t ∩ U)

/-- `C^{1,α}` on an open set with one global Hölder constant (used on bounded sets). -/
def HolderC1 (α : ℝ≥0) (f : E → F) (s : Set E) : Prop :=
  DifferentiableOn ℝ f s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) s

end Holder

structure IsDefiningFunction (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  regular : IsC2α α f U
  mem_iff : ∀ p ∈ U, p ∈ S ↔ f p = 0
  fderiv_ne : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

/-- Embedded `C^{2,α}` surface without boundary. -/
def IsC2αSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

/-- `C(S)`: points where the tangent plane is horizontal.  Intrinsic in `S`. -/
def charSet (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ tangentConeAt ℝ S p = (hDist p : Set E3)}

/-- A `C²` local parametrisation of `S`. -/
structure IsChart (S : Set E3) (Ω : Set P2) (Ψ : P2 → E3) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 Ψ Ω
  injOn : InjOn Ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ Ψ z)
  mapsTo : MapsTo Ψ Ω S

/-- What we use about a Riemannian surface measure: carried by `S`, and in every
chart comparable with Lebesgue measure on compact sets.  Every smooth Riemannian
metric on `ℝ³` induces such a measure, so theorems quantified over this predicate
are at least as strong as the paper's. -/
structure IsSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop where
  compl_null : σ Sᶜ = 0
  comparable : ∀ Ω Ψ, IsChart S Ω Ψ → ∀ K ⊆ Ω, IsCompact K →
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ A ⊆ K, MeasurableSet A →
      (c : ℝ≥0∞) * volume A ≤ σ (Ψ '' A) ∧ σ (Ψ '' A) ≤ C * volume A

/-! ## 2. BV and W^{1,1} on planar open sets and on surfaces -/

def basisP (i : Fin 2) : P2 := ![(1, 0), (0, 1)] i

/-- Partial derivative in the plane. -/
def pd (i : Fin 2) (φ : P2 → ℝ) (z : P2) : ℝ := fderiv ℝ φ z (basisP i)

structure IsTestFn (Ω : Set P2) (φ : P2 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  subset : tsupport φ ⊆ Ω

/-- `u ∈ BV_loc(Ω)`: the distributional partials are measures of locally finite mass. -/
def MemBVloc (u : P2 → ℝ) (Ω : Set P2) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ i φ, IsTestFn Ω φ → tsupport φ ⊆ K →
      ∀ M : ℝ, (∀ z, |φ z| ≤ M) → |∫ z, u z * pd i φ z| ≤ C * M

def HasWeakPartial (i : Fin 2) (u g : P2 → ℝ) (Ω : Set P2) : Prop :=
  ∀ φ, IsTestFn Ω φ → ∫ z, u z * pd i φ z = -∫ z, g z * φ z

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def MemW11loc (u : P2 → ℝ) (Ω : Set P2) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∀ i, ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakPartial i u g Ω

def MemBVlocOn (S : Set E3) (F : E3 → E3) : Prop :=
  ∀ Ω Ψ, IsChart S Ω Ψ → ∀ j : Fin 3, MemBVloc (fun z => F (Ψ z) j) Ω

def MemW11locOn (S : Set E3) (F : E3 → E3) : Prop :=
  ∀ Ω Ψ, IsChart S Ω Ψ → ∀ j : Fin 3, MemW11loc (fun z => F (Ψ z) j) Ω

/-! ### Standard results not in Mathlib (the only axioms) -/

/-- Ambrosio–Fusco–Pallara, Theorem 3.16, localised. -/
axiom memBVloc_comp (Φ : OpenPartialHomeomorph P2 P2)
    (h₁ : ContDiffOn ℝ 1 Φ Φ.source) (h₂ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (u : P2 → ℝ) (hu : MemBVloc u Φ.target) : MemBVloc (u ∘ Φ) Φ.source

/-- Brezis, *Functional Analysis*, Proposition 9.6, localised. -/
axiom memW11loc_comp (Φ : OpenPartialHomeomorph P2 P2)
    (h₁ : ContDiffOn ℝ 1 Φ Φ.source) (h₂ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (u : P2 → ℝ) (hu : MemW11loc u Φ.target) : MemW11loc (u ∘ Φ) Φ.source

/-! ### Elementary facts about these spaces (to be proved) -/

theorem memBVloc_of_local (u : P2 → ℝ) (Ω : Set P2) (hΩ : IsOpen Ω)
    (h : ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ MemBVloc u V) :
    MemBVloc u Ω := by sorry

theorem memW11loc_of_local (u : P2 → ℝ) (Ω : Set P2) (hΩ : IsOpen Ω)
    (h : ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ MemW11loc u V) :
    MemW11loc u Ω := by sorry

theorem MemBVloc.C1_mul_add {u v a c : P2 → ℝ} {Ω : Set P2} (hΩ : IsOpen Ω)
    (hu : MemBVloc u Ω) (hv : MemBVloc v Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (hc : ContDiffOn ℝ 1 c Ω) :
    MemBVloc (fun z => a z * u z + c z * v z) Ω := by sorry

theorem MemW11loc.C1_mul_add {u v a c : P2 → ℝ} {Ω : Set P2} (hΩ : IsOpen Ω)
    (hu : MemW11loc u Ω) (hv : MemW11loc v Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (hc : ContDiffOn ℝ 1 c Ω) :
    MemW11loc (fun z => a z * u z + c z * v z) Ω := by sorry

/-! ## 3. Geometry: facts the paper uses without proof -/

theorem mem_charSet_iff {α S U f} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) :
    p ∈ charSet S ↔ Xf1 f p = 0 ∧ Xf2 f p = 0 := by sorry

/-- "ν and H depend on f only up to a common sign". -/
theorem nu_meanCurv_indep {α S U U' f f'}
    (hf : IsDefiningFunction α S U f) (hf' : IsDefiningFunction α S U' f')
    {p : E3} (hp : p ∈ S ∩ U ∩ U') :
    ∃ V ∈ 𝓝 p, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ q ∈ S ∩ V, q ∉ charSet S →
      nu f' q = ε • nu f q ∧ meanCurv f' q = ε * meanCurv f q := by sorry

theorem exists_chart {α S U f} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) :
    ∃ Ω Ψ, IsChart (S ∩ U) Ω Ψ ∧ p ∈ Ψ '' Ω := by sorry

theorem IsChart.transition {S Ω₁ Ω₂ Ψ₁ Ψ₂} {α : ℝ≥0} (hS : IsC2αSurface α S)
    (h₁ : IsChart S Ω₁ Ψ₁) (h₂ : IsChart S Ω₂ Ψ₂)
    {z : P2} (hz : z ∈ Ω₁) (hz₂ : Ψ₁ z ∈ Ψ₂ '' Ω₂) :
    ∃ τ : OpenPartialHomeomorph P2 P2, z ∈ τ.source ∧ τ.source ⊆ Ω₁ ∧
      τ.target ⊆ Ω₂ ∧ ContDiffOn ℝ 1 τ τ.source ∧ ContDiffOn ℝ 1 τ.symm τ.target ∧
      EqOn (Ψ₂ ∘ τ) Ψ₁ τ.source := by sorry

/-- Non-vacuity of `IsSurfaceMeasure`. -/
theorem isSurfaceMeasure_hausdorff {α S} (hS : IsC2αSurface α S) :
    IsSurfaceMeasure S ((μH[2] : Measure E3).restrict S) := by sorry

/-! ## 4. Reduction to a planar field (§2) -/

def leftTrans (q p : E3) : E3 :=
  !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

theorem leftTrans_defining {α S U f} (hf : IsDefiningFunction α S U f) (q : E3) :
    IsDefiningFunction α (leftTrans q ⁻¹' S) (leftTrans q ⁻¹' U) (f ∘ leftTrans q) := by
  sorry

theorem leftTrans_meanCurv {α S U f} (hf : IsDefiningFunction α S U f) (q p : E3)
    (hp : leftTrans q p ∈ U) (hW : Wf f (leftTrans q p) ≠ 0) :
    meanCurv (f ∘ leftTrans q) p = meanCurv f (leftTrans q p) ∧
      nu f (leftTrans q p) = fderiv ℝ (leftTrans q) p (nu (f ∘ leftTrans q) p) := by
  sorry

def gmap (g : P2 → ℝ) (z : P2) : E3 := !₂[z.1, z.2, g z]
def graphDef (g : P2 → ℝ) (p : E3) : ℝ := p 2 - g (p 0, p 1)

theorem exists_graph_at_char {α S U f} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) (hc : p ∈ charSet S) :
    ∃ (Ω : Set P2) (O : Set E3) (g : P2 → ℝ), IsOpen Ω ∧ (0 : P2) ∈ Ω ∧
      IsOpen O ∧ (0 : E3) ∈ O ∧ IsC2α α g Ω ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      leftTrans p ⁻¹' S ∩ O = gmap g '' Ω := by sorry

/-- Euclidean length in the plane. -/
def nrm (v : P2) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- The field (2.1). -/
def Vg (g : P2 → ℝ) (z : P2) : P2 := (-(pd 0 g z) - z.2 / 2, -(pd 1 g z) + z.1 / 2)

def unitF (V : P2 → P2) (z : P2) : P2 := ((V z).1 / nrm (V z), (V z).2 / nrm (V z))

/-- Frobenius norm `|DN|`. -/
def frob (N : P2 → P2) (z : P2) : ℝ :=
  Real.sqrt (pd 0 (fun w => (N w).1) z ^ 2 + pd 1 (fun w => (N w).1) z ^ 2
    + pd 0 (fun w => (N w).2) z ^ 2 + pd 1 (fun w => (N w).2) z ^ 2)

/-- `(N₁, N₂, (xN₂ - yN₁)/2)`. -/
def nuGraph (N : P2 → P2) (z : P2) : E3 :=
  !₂[(N z).1, (N z).2, (z.1 * (N z).2 - z.2 * (N z).1) / 2]

/-- (2.2). -/
theorem graph_nu_meanCurv {α : ℝ≥0} {g Ω} (hΩ : IsOpen Ω) (hg : IsC2α α g Ω)
    {z : P2} (hz : z ∈ Ω) (hV : Vg g z ≠ 0) :
    nu (graphDef g) (gmap g z) = nuGraph (unitF (Vg g)) z ∧
    meanCurv (graphDef g) (gmap g z) =
      pd 0 (fun w => (unitF (Vg g) w).1) z + pd 1 (fun w => (unitF (Vg g) w).2) z ∧
    |meanCurv (graphDef g) (gmap g z)| ≤ Real.sqrt 2 * frob (unitF (Vg g)) z := by
  sorry

/-- (2.3). -/
theorem curl_Vg {α : ℝ≥0} {g Ω} (hΩ : IsOpen Ω) (hg : IsC2α α g Ω)
    {z : P2} (hz : z ∈ Ω) :
    pd 0 (fun w => (Vg g w).2) z - pd 1 (fun w => (Vg g w).1) z = 1 := by sorry

/-! ### Glue needed to assemble Theorem 1.1 -/

theorem charSet_inter_open (S O : Set E3) (hO : IsOpen O) :
    charSet (S ∩ O) = charSet S ∩ O := by sorry

theorem charSet_leftTrans (S : Set E3) (q : E3) :
    charSet (leftTrans q ⁻¹' S) = leftTrans q ⁻¹' charSet S := by sorry

/-- The projection of `C(S)` is `{V = 0}`. -/
theorem charSet_graph {α : ℝ≥0} {g Ω} (hΩ : IsOpen Ω) (hg : IsC2α α g Ω) :
    charSet (gmap g '' Ω) = gmap g '' {z ∈ Ω | Vg g z = 0} := by sorry

/-- Euclidean balls about `p` lie over discs of comparable radius. -/
theorem ball_subset_graph {S O : Set E3} {p : E3} {g : P2 → ℝ} {Ω : Set P2}
    (hO : IsOpen O) (h0 : (0 : E3) ∈ O)
    (hgraph : leftTrans p ⁻¹' S ∩ O = gmap g '' Ω) :
    ∃ M > 0, ∃ r₁ > 0, ∀ r ∈ Ioo 0 r₁,
      S ∩ ball p r ⊆ (leftTrans p ∘ gmap g) '' {z ∈ Ω | nrm z < M * r} := by sorry

/-- From `σ` to Lebesgue measure in a chart.  With this, `σ` is never translated. -/
theorem lintegral_le_of_chart {S : Set E3} {σ : Measure E3} (hσ : IsSurfaceMeasure S σ)
    {Ω Ψ} (hΨ : IsChart S Ω Ψ) {K : Set P2} (hK : K ⊆ Ω) (hKc : IsCompact K) :
    ∃ C : ℝ≥0, ∀ A ⊆ K, MeasurableSet A → ∀ F : E3 → ℝ≥0∞, Measurable F →
      ∫⁻ q in Ψ '' A, F q ∂σ ≤ C * ∫⁻ z in A, F (Ψ z) := by sorry

/-! ## 5. Normal form (§3, Lemma 3.1) -/

def Q (r : ℝ) : Set P2 := Ioo (-r) r ×ˢ Ioo (-r) r

structure NormalForm (α : ℝ≥0) (V : P2 → P2) (Ω : Set P2) where
  R : P2 ≃L[ℝ] P2
  orth : ∀ v, nrm (R v) = nrm v
  Φ : OpenPartialHomeomorph P2 P2
  zero_mem : (0 : P2) ∈ Φ.source
  source_subset : Φ.source ⊆ Ω
  map_zero : Φ 0 = 0
  reg : HolderC1 α Φ Φ.source
  reg_symm : HolderC1 α Φ.symm Φ.target
  Λ : ℝ≥0
  lip : LipschitzOnWith Λ Φ Φ.source
  lip_symm : LipschitzOnWith Λ Φ.symm Φ.target
  b : P2 → ℝ
  r₀ : ℝ
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  square_subset : Q r₀ ⊆ Φ.target
  b_reg : HolderC1 α b (Q r₀)
  b_zero : b 0 = 0
  eq : ∀ w ∈ Φ.target, R (V (Φ.symm w)) = (w.1, b w)

theorem exists_normalForm {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g Ω}
    (hΩ : IsOpen Ω) (h0 : (0 : P2) ∈ Ω) (hg : IsC2α α g Ω) (hdg : fderiv ℝ g 0 = 0) :
    Nonempty (NormalForm α (Vg g) Ω) := by sorry

/-! ## 6. The pointwise bound and its integration (§4) -/

def Vb (b : P2 → ℝ) (z : P2) : P2 := (z.1, b z)
def Nb (b : P2 → ℝ) : P2 → P2 := unitF (Vb b)
def trace (b : P2 → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1. -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b r₀}
    (hr : 0 < r₀) (hr1 : r₀ ≤ 1) (hb : HolderC1 α b (Q r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q r₀, Vb b z ≠ 0 →
      frob (Nb b) z ≤ C *
        (|trace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (trace b) z.2|)
          / (z.1 ^ 2 + trace b z.2 ^ 2) := by sorry

theorem integral_h_term {h r : ℝ} (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := by sorry

theorem integral_log_term {h r : ℝ} (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by sorry

/-- The last integrand of (4.3).  Lean's `r^2/0 = 0` makes it vanish where `h = 0`;
this differs from the paper's convention only on a null set. -/
def logTerm (h : ℝ → ℝ) (r y : ℝ) : ℝ := |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2)

/-- (4.3).  Stated with `∫⁻` so that it cannot hold merely because of divergence. -/
theorem square_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b r₀}
    (hr : 0 < r₀) (hr1 : r₀ ≤ 1) (hb : HolderC1 α b (Q r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Q r, ENNReal.ofReal (frob (Nb b) z) ≤
        C * (ENNReal.ofReal (2 * Real.pi * r + 4 / α * r ^ (1 + (α : ℝ)))
          + ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm (trace b) r y)) := by sorry

/-! ## 7. The logarithmic integral (§5, Lemma 5.1) -/

/-- (5.2): scaling. -/
theorem lintegral_log_pow_scale {L r p : ℝ} (hL : 0 < L) (hr : 0 < r) (hp : 1 ≤ p) :
    ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2) ^ p)
      = ENNReal.ofReal r *
          ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p) := by sorry

/-- (5.2): finiteness. -/
theorem lintegral_log_pow_lt_top {L p : ℝ} (hL : 0 < L) (hp : 1 ≤ p) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p) < ∞ := by sorry

/-- The estimate on one interval of monotonicity having a critical endpoint. -/
theorem logTerm_interval {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {h r₀}
    (hr1 : r₀ ≤ 1) (hh : HolderC1 α h (Ioo (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 r₀, ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo (-r) r →
      (∀ y ∈ Ioo a b, deriv h y ≠ 0) →
      (∃ c ∈ ({a, b} : Set ℝ), c ∈ Ioo (-r₀) r₀ ∧ deriv h c = 0) →
      ∫⁻ y in Ioo a b, ENNReal.ofReal (logTerm h r y) ≤ C * ENNReal.ofReal (b - a) := by
  sorry

/-- Lemma 5.1. -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {h r₀}
    (hr : 0 < r₀) (hr1 : r₀ ≤ 1) (hh : HolderC1 α h (Ioo (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm h r y) ≤ C * ENNReal.ofReal r := by
  sorry

/-- (5.4), the main estimate. -/
theorem main_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b r₀}
    (hr : 0 < r₀) (hr1 : r₀ ≤ 1) (hb : HolderC1 α b (Q r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Q r, ENNReal.ofReal (frob (Nb b) z) ≤ C * ENNReal.ofReal r := by sorry

/-! ## 8. Transfer back to the graph (§3 end, (3.2)–(3.3)) -/

theorem graph_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g Ω}
    (hg : IsC2α α g Ω) (nf : NormalForm α (Vg g) Ω) :
    ∃ C : ℝ≥0, ∃ r₁ > 0, ∀ r ∈ Ioo 0 r₁,
      ∫⁻ z in {z | nrm z < r}, ENNReal.ofReal (frob (unitF (Vg g)) z)
        ≤ C * ENNReal.ofReal r := by sorry

theorem charSet_projection_null {α : ℝ≥0} {g Ω} (nf : NormalForm α (Vg g) Ω) :
    volume {z ∈ nf.Φ.source | Vg g z = 0} = 0 := by sorry

/-! ## 9. The distributional derivative of the normal (§7) -/

def Eset (b : P2 → ℝ) (r : ℝ) : Set ℝ := {y | y ∈ Ioo (-r) r ∧ b (0, y) = 0}

/-- `N⁺ - N⁻` on `{0} × E`, from (7.2). -/
def jump (b : P2 → ℝ) (y : ℝ) : P2 :=
  (2 / Real.sqrt (1 + pd 0 b (0, y) ^ 2),
   2 * pd 0 b (0, y) / Real.sqrt (1 + pd 0 b (0, y) ^ 2))

def comp2 (j : Fin 2) (v : P2) : ℝ := ![v.1, v.2] j

/-- Proposition 7.1, formula (7.1) tested against `φ`.  Proved directly by Fubini
and one-dimensional integration by parts. -/
theorem weak_derivative_formula {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b r₀}
    (hr : 0 < r₀) (hr1 : r₀ ≤ 1) (hb : HolderC1 α b (Q r₀)) (hb0 : b 0 = 0)
    (j : Fin 2) (φ : P2 → ℝ) (hφ : IsTestFn (Q r₀) φ) :
    (∫ z, comp2 j (Nb b z) * pd 0 φ z
        = -(∫ z in Q r₀, pd 0 (fun w => comp2 j (Nb b w)) z * φ z)
          - ∫ y in Eset b r₀, comp2 j (jump b y) * φ (0, y)) ∧
    (∫ z, comp2 j (Nb b z) * pd 1 φ z
        = -(∫ z in Q r₀, pd 1 (fun w => comp2 j (Nb b w)) z * φ z)) := by sorry

/-- Proposition 7.1, first assertion. -/
theorem Nb_memBVloc {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b r₀}
    (hr : 0 < r₀) (hr1 : r₀ ≤ 1) (hb : HolderC1 α b (Q r₀)) (hb0 : b 0 = 0)
    (j : Fin 2) : MemBVloc (fun z => comp2 j (Nb b z)) (Q r₀) := by sorry

/-- The normal is Sobolev on a square iff the zero set of the trace is null there. -/
theorem Nb_memW11loc_iff {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b r₀}
    (hr : 0 < r₀) (hr1 : r₀ ≤ 1) (hb : HolderC1 α b (Q r₀)) (hb0 : b 0 = 0)
    {r : ℝ} (hr' : r ∈ Ioc 0 r₀) :
    (∀ j : Fin 2, MemW11loc (fun z => comp2 j (Nb b z)) (Q r)) ↔
      volume (Eset b r) = 0 := by sorry

/-- Bi-Lipschitz parametrisation of `C(S)` near the origin. -/
theorem charSet_length_iff {α : ℝ≥0} {g Ω} (hg : IsC2α α g Ω)
    (nf : NormalForm α (Vg g) Ω) :
    ∃ r₁ > 0, r₁ ≤ nf.r₀ ∧ ∀ r ∈ Ioc 0 r₁,
      μH[1] ((fun v => gmap g (nf.Φ.symm (0, v))) '' Eset nf.b r) = 0 ↔
        volume (Eset nf.b r) = 0 := by sorry

/-! ## 10. Theorem 1.1 -/

variable {α : ℝ≥0} {S : Set E3}

theorem theorem_1_1_a_null (hα : 0 < α) (hα1 : α ≤ 1) (hS : IsC2αSurface α S)
    {σ : Measure E3} (hσ : IsSurfaceMeasure S σ) :
    σ (charSet S) = 0 := by sorry

theorem theorem_1_1_a_bound (hα : 0 < α) (hα1 : α ≤ 1) (hS : IsC2αSurface α S)
    {σ : Measure E3} (hσ : IsSurfaceMeasure S σ)
    {U f} (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ S ∩ U) :
    ∃ C : ℝ≥0, ∃ rp > 0, ∀ r ∈ Ioo 0 rp,
      ∫⁻ q in S ∩ ball p r, ‖meanCurv f q‖ₑ ∂σ ≤ C * ENNReal.ofReal r := by sorry

theorem theorem_1_1_a_L1loc (hα : 0 < α) (hα1 : α ≤ 1) (hS : IsC2αSurface α S)
    {σ : Measure E3} (hσ : IsSurfaceMeasure S σ)
    {U f} (hf : IsDefiningFunction α S U f) :
    LocallyIntegrableOn (meanCurv f) (S ∩ U) σ := by sorry

theorem theorem_1_1_b (hα : 0 < α) (hα1 : α ≤ 1) (hS : IsC2αSurface α S)
    {U f} (hf : IsDefiningFunction α S U f) :
    MemBVlocOn (S ∩ U) (nu f) ∧
      (MemW11locOn (S ∩ U) (nu f) ↔ μH[1] (charSet S ∩ U) = 0) := by sorry

/-! ## 11. Sanity check (Example 8.1): the definitions can tell BV from W^{1,1} -/

def g81 (z : P2) : ℝ := -(z.1 ^ 2) / 2 - z.1 * z.2 / 2

def S81 : Set E3 := {p | graphDef g81 p = 0}

theorem example_8_1 (hα1 : α ≤ 1) :
    IsDefiningFunction α S81 univ (graphDef g81) ∧
    (∀ p ∈ S81, p ∉ charSet S81 → meanCurv (graphDef g81) p = 0) ∧
    MemBVlocOn S81 (nu (graphDef g81)) ∧ ¬ MemW11locOn S81 (nu (graphDef g81)) := by
  sorry

end HeisenbergMC
