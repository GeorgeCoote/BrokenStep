import Mathlib

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section
namespace HeisenbergCurvature

/-! # 0. Ambient spaces, Hölder classes -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)          -- coordinates (x, y, t) = (p 0, p 1, p 2)

/-- standard basis vectors of the plane -/
def e (i : Fin 2) : E2 := EuclideanSpace.single i 1

/-- `C^{k,α}(U)` (uniform Hölder bound for the `k`-th derivative on `U`). -/
def ContDiffHolderOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) U

/-- `C^{k,α}_loc(U)`. -/
def ContDiffHolderLoc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ V ∈ 𝓝 x, ContDiffHolderOn k α f V

/-! # 1. Heisenberg group data -/

/-- `X₁ = ∂ₓ − (y/2)∂ₜ`, `X₂ = ∂_y + (x/2)∂ₜ` as `ℝ³`-valued vector fields. -/
def X₁vec (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X₂vec (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

def X₁ (u : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ u p (X₁vec p)
def X₂ (u : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ u p (X₂vec p)

/-- `W = ((X₁ f)² + (X₂ f)²)^{1/2}` -/
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X₁ f p ^ 2 + X₂ f p ^ 2)

/-- horizontal unit normal `ν = (X₁f X₁ + X₂f X₂)/W`, as a map into `ℝ³`
(junk value `0` where `W = 0`, a null set). -/
def hNormal (f : E3 → ℝ) (p : E3) : E3 :=
  (X₁ f p / W f p) • X₁vec p + (X₂ f p / W f p) • X₂vec p

/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def hMeanCurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X₁ (fun q => X₁ f q / W f q) p + X₂ (fun q => X₂ f q / W f q) p

/-- `f` is a `C^{2,α}` defining function for `S` on the open set `U`. -/
structure IsDefiningFunction (α : ℝ≥0) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffHolderLoc 2 α f U
  zeroSet : S ∩ U = {p ∈ U | f p = 0}
  nondeg : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

/-- Embedded surface without boundary of class `C^{2,α}`. -/
def IsEmbeddedSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

/-- characteristic set `C(S)` (`T_pS = D_p`), defined using some local defining function. -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f ∧ X₁ f p = 0 ∧ X₂ f p = 0}

/-! ## Riemannian surface measures (specified by their values in C¹ charts) -/

/-- a smooth Riemannian metric on `ℝ³` -/
structure RiemMetric where
  G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  smooth : ContDiff ℝ ⊤ G
  symm : ∀ p v w, G p v w = G p w v
  pos : ∀ p v, v ≠ 0 → 0 < G p v v

/-- area density `√(det (Gram matrix of ∂₀φ, ∂₁φ w.r.t. G))` -/
def areaDensity (g : RiemMetric) (φ : E2 → E3) (z : E2) : ℝ :=
  let a := fderiv ℝ φ z (e 0)
  let b := fderiv ℝ φ z (e 1)
  Real.sqrt (g.G (φ z) a a * g.G (φ z) b b - (g.G (φ z) a b) ^ 2)

/-- `σ` is *the* surface measure of `S` induced by `g`: it lives on `S` and in every
injective `C¹` immersed chart it is `areaDensity dz`. -/
structure IsSurfaceMeasure (g : RiemMetric) (S : Set E3) (σ : Measure E3) : Prop where
  null_compl : σ Sᶜ = 0
  chart : ∀ (Ω : Set E2) (φ : E2 → E3), IsOpen Ω → ContDiffOn ℝ 1 φ Ω → InjOn φ Ω →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)) → φ '' Ω ⊆ S →
    ∀ A ⊆ Ω, MeasurableSet A → σ (φ '' A) = ∫⁻ z in A, ENNReal.ofReal (areaDensity g φ z)

/-! ## Weak derivatives, BV, Sobolev on planar domains and on `S` -/

def IsTestFn (Ω : Set E2) (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g = ∂ᵢ u` weakly in `Ω`. -/
def HasWeakDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set E2) (u : E2 → F) (i : Fin 2) (g : E2 → F) : Prop :=
  ∀ φ, IsTestFn Ω φ →
    ∫ z in Ω, fderiv ℝ φ z (e i) • u z = - ∫ z in Ω, φ z • g z

def IsW11Loc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E2) (u : E2 → F) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ i, ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakDeriv Ω u i g

/-- `BV_loc(Ω; ℝ³)`: locally bounded variation (componentwise-in-`i` test with `C¹_c`, `|φ| ≤ 1`). -/
def IsBVLoc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E2) (u : E2 → F) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ (φ : E2 → ℝ) (i : Fin 2),
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ K → (∀ z, |φ z| ≤ 1) →
      ‖∫ z in Ω, fderiv ℝ φ z (e i) • u z‖ ≤ C

/-- `C²` charts of `S`. -/
structure IsC2Chart (S : Set E3) (Ω : Set E2) (φ : E2 → E3) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 φ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)
  embedding : Topology.IsEmbedding (fun z : Ω => φ z)
  relOpen : ∃ O : Set E3, IsOpen O ∧ O ∩ S = φ '' Ω

/-- `ν ∈ BV_loc(S ∩ U)`, `W^{1,1}_loc(S ∩ U)` through all `C²` charts. -/
def SurfBVLoc (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ Ω φ, IsC2Chart S Ω φ → φ '' Ω ⊆ U → IsBVLoc Ω (ν ∘ φ)
def SurfW11Loc (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ Ω φ, IsC2Chart S Ω φ → φ '' Ω ⊆ U → IsW11Loc Ω (ν ∘ φ)


/-! # THEOREM 1.1 -/

theorem theorem_1_1_a {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsEmbeddedSurface α S) (g : RiemMetric) {σ : Measure E3} (hσ : IsSurfaceMeasure g S σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∀ U f, p ∈ U → IsDefiningFunction α S U f →
      ∃ (C rp : ℝ), 0 < rp ∧ ∀ r ∈ Ioo 0 rp,
        ∫⁻ x in S ∩ ball p r, ENNReal.ofReal |hMeanCurv f x| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

theorem theorem_1_1_b {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsEmbeddedSurface α S) {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    SurfBVLoc S U (hNormal f) ∧
      (SurfW11Loc S U (hNormal f) ↔ μH[1] (charSet α S ∩ U) = 0) := by
  sorry

/-! # AXIOMS (standard results not in Mathlib, not proved in the paper) -/

/-- Invariance of `BV_loc` under `C¹` diffeomorphisms (Ambrosio–Fusco–Pallara, Thm 3.16). -/
axiom BVLoc_comp_diffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E2} {Ψ : E2 → E2} {u : E2 → F}
    (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω) (hinj : InjOn Ψ Ω)
    (hdf : ∀ z ∈ Ω, ∃ L : E2 ≃L[ℝ] E2, HasFDerivAt Ψ (L : E2 →L[ℝ] E2) z) :
    IsBVLoc (Ψ '' Ω) u → IsBVLoc Ω (u ∘ Ψ)

/-- Invariance of `W^{1,1}_loc` under `C¹` diffeomorphisms (chain rule for Sobolev maps). -/
axiom W11Loc_comp_diffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E2} {Ψ : E2 → E2} {u : E2 → F}
    (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω) (hinj : InjOn Ψ Ω)
    (hdf : ∀ z ∈ Ω, ∃ L : E2 ≃L[ℝ] E2, HasFDerivAt Ψ (L : E2 →L[ℝ] E2) z) :
    IsW11Loc (Ψ '' Ω) u → IsW11Loc Ω (u ∘ Ψ)

/-- (Only for the sanity check "the hypothesis `IsSurfaceMeasure` is not vacuous".)
Area formula for injective `C¹` immersions, in the form `μH[2](φ '' A) = ∫_A J_φ`. -/
axiom area_formula (Ω : Set E2) (φ : E2 → E3) (hΩ : IsOpen Ω) (h : ContDiffOn ℝ 1 φ Ω)
    (hinj : InjOn φ Ω) (himm : ∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)) (A : Set E2) (hA : A ⊆ Ω)
    (hm : MeasurableSet A) :
    μH[2] (φ '' A) = ∫⁻ z in A, ENNReal.ofReal
      (Real.sqrt ((fderiv ℝ φ z (e 0) ⬝ᵥ fderiv ℝ φ z (e 0)) * (fderiv ℝ φ z (e 1) ⬝ᵥ fderiv ℝ φ z (e 1))
        - (fderiv ℝ φ z (e 0) ⬝ᵥ fderiv ℝ φ z (e 1)) ^ 2))

/-! # 2. Geometric preliminaries (no translations needed, see remarks) -/

/-- tangent plane/characteristic set does not depend on the defining function -/
theorem charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) : p ∈ charSet α S ↔ X₁ f p = 0 ∧ X₂ f p = 0 := by
  sorry  -- two defining functions have proportional differentials on S (implicit function thm.)

/-- `f` and `f'` are defining functions: locally `f' = λ f`, `λ ≠ 0`, so `ν_{f'} = ± ν_f`,
`H_{f'} = ± H_f` with the same locally constant sign.  (The paper uses this silently.)
Proof of the `H`-identity: `H = ⟨τ, ∂_τ m⟩ / |m|` with `m = (X₁f, X₂f)`, `τ ⟂ m` — the term
involving `∇_Hλ` drops out because `τ f = ⟨τ, m⟩ = 0`. -/
theorem defining_function_change {α : ℝ≥0} {S U U' : Set E3} {f f' : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) (hf' : IsDefiningFunction α S U' f') {p : E3}
    (hp : p ∈ S ∩ U ∩ U') :
    ∃ V ∈ 𝓝 p, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ q ∈ S ∩ V,
      hNormal f' q = s • hNormal f q ∧ (q ∉ charSet α S → hMeanCurv f' q = s * hMeanCurv f q) := by
  sorry

/-- the planar field `V = (X₁f, X₂f)` for `f = t - g(x,y)`; formula (2.1) -/
def graphField (g : E2 → ℝ) (z : E2) : E2 :=
  !₂[-(fderiv ℝ g z (e 0)) - z 1 / 2, -(fderiv ℝ g z (e 1)) + z 0 / 2]

def defFn (g : E2 → ℝ) (p : E3) : ℝ := p 2 - g !₂[p 0, p 1]
def graphPt (g : E2 → ℝ) (z : E2) : E3 := !₂[z 0, z 1, g z]

/-- `N = V/|V|`. -/
def unitField (V : E2 → E2) (z : E2) : E2 := ‖V z‖⁻¹ • V z
/-- `∂ₓN₁ + ∂_yN₂` -/
def planarDiv (N : E2 → E2) (z : E2) : ℝ := fderiv ℝ N z (e 0) 0 + fderiv ℝ N z (e 1) 1

/-- (2.3): `∂ₓV₂ − ∂_yV₁ = 1` (symmetry of the second derivative of `g`). -/
theorem graphField_curl {g : E2 → ℝ} {z : E2} (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (graphField g) z (e 0) 1 - fderiv ℝ (graphField g) z (e 1) 0 = 1 := by
  sorry

/-- (2.2): `ν = N₁X₁ + N₂X₂`, `H = div N`, for the defining function `t − g`. -/
theorem hNormal_graph {g : E2 → ℝ} {z : E2} (hz : graphField g z ≠ 0) :
    hNormal (defFn g) (graphPt g z)
      = (unitField (graphField g) z 0) • X₁vec (graphPt g z)
        + (unitField (graphField g) z 1) • X₂vec (graphPt g z) := by
  sorry

theorem hMeanCurv_graph {g : E2 → ℝ} {z : E2} (hg : ContDiffAt ℝ 2 g z) (hz : graphField g z ≠ 0) :
    hMeanCurv (defFn g) (graphPt g z) = planarDiv (unitField (graphField g)) z := by
  sorry

theorem abs_planarDiv_le (N : E2 → E2) (z : E2) : |planarDiv N z| ≤ 2 * ‖fderiv ℝ N z‖ := by
  sorry

/-- Near a characteristic point the surface is a `C^{2,α}` graph over the `(x,y)`-plane
(`∂ₜ f ≠ 0` because `X₁f = X₂f = 0` and `∇f ≠ 0`), and `graphPt g z` is characteristic iff `V z = 0`. -/
theorem local_graph {α : ℝ≥0} {S : Set E3} (hS : IsEmbeddedSurface α S) {p : E3}
    (hp : p ∈ charSet α S) :
    ∃ (Ω₀ : Set E2) (g : E2 → ℝ) (O : Set E3), IsOpen Ω₀ ∧ IsOpen O ∧ p ∈ O ∧
      ContDiffHolderLoc 2 α g Ω₀ ∧ S ∩ O = graphPt g '' Ω₀ ∧ IsC2Chart S Ω₀ (graphPt g) ∧
      (∀ z ∈ Ω₀, graphPt g z ∈ charSet α S ↔ graphField g z = 0) := by
  sorry

/-! # 3. Normal form (Lemma 3.1) -/

def Q (r : ℝ) : Set E2 := {z | |z 0| < r ∧ |z 1| < r}
/-- `Ṽ = (u, b(u,v))` -/
def nfField (b : E2 → ℝ) (z : E2) : E2 := !₂[z 0, b z]
/-- trace `h(y) = b(0,y)` -/
def trace (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]
/-- `E = {y ∈ (-r,r) : h y = 0}` -/
def zeroSet (b : E2 → ℝ) (r : ℝ) : Set ℝ := {y ∈ Ioo (-r) r | trace b y = 0}

structure NormalFormHyp (α : ℝ≥0) (r₀ : ℝ) (b : E2 → ℝ) : Prop where
  pos : 0 < r₀
  le_one : r₀ ≤ 1
  holder : ContDiffHolderOn 1 α b (Q r₀)
  b0 : b 0 = 0

structure IsNormalForm (α : ℝ≥0) (V : E2 → E2) (z₀ : E2) (R : E2 ≃ₗᵢ[ℝ] E2)
    (Φ : PartialHomeomorph E2 E2) (b : E2 → ℝ) (r₀ M : ℝ) : Prop where
  hyp : NormalFormHyp α r₀ b
  src : z₀ ∈ Φ.source
  Φz : Φ z₀ = 0
  Φ_hold : ContDiffHolderOn 1 α Φ Φ.source
  Φinv_hold : ContDiffHolderOn 1 α Φ.symm Φ.target
  Φ_bdd : ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M
  Φinv_bdd : ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M
  Q_sub : Q r₀ ⊆ Φ.target
  eq : ∀ w ∈ Q r₀, R (V (Φ.symm w)) = nfField b w

/-- Lemma 3.1.  (Hyp.: `V ∈ C^{1,α}` near `z₀`, `V z₀ = 0`, `DV z₀ ≠ 0` — the last follows from (2.3).) -/
theorem exists_normal_form {α : ℝ≥0} (hα : 0 < α) {V : E2 → E2} {z₀ : E2}
    (hV : ∃ Ω₀ ∈ 𝓝 z₀, ContDiffHolderOn 1 α V Ω₀) (hV0 : V z₀ = 0) (hDV : fderiv ℝ V z₀ ≠ 0) :
    ∃ R Φ b r₀ M, IsNormalForm α V z₀ R Φ b r₀ M := by
  sorry

/-- the characteristic set in normal form: `{Ṽ = 0} = {0} × E` -/
theorem nfField_eq_zero_iff {b : E2 → ℝ} {z : E2} :
    nfField b z = 0 ↔ z 0 = 0 ∧ trace b (z 1) = 0 := by
  sorry

/-- `Φ⁻¹({0} × E)` lies in a `C¹` curve, hence is Lebesgue-null; so `{V = 0}` is null near `z₀`. -/
theorem zeroSet_V_null {α V z₀ R Φ b r₀ M} (h : IsNormalForm α V z₀ R Φ b r₀ M) :
    ∃ ρ > 0, volume ({z ∈ ball z₀ ρ | V z = 0}) = 0 := by
  sorry

/-- (3.2), (3.3): reduction of the estimate to the normal form. -/
theorem unitField_comp {α V z₀ R Φ b r₀ M} (h : IsNormalForm α V z₀ R Φ b r₀ M) :
    ∀ z ∈ Φ.symm '' Q r₀, V z ≠ 0 →
      unitField V z = R.symm (unitField (nfField b) (Φ z)) := by
  sorry

theorem integral_DN_comp_le {α V z₀ R Φ b r₀ M} (h : IsNormalForm α V z₀ R Φ b r₀ M) :
    ∃ (Λ C r₁ : ℝ), 0 < r₁ ∧ ∀ r ∈ Ioo 0 r₁,
      ∫⁻ z in ball z₀ r, ENNReal.ofReal ‖fderiv ℝ (unitField V) z‖
        ≤ ENNReal.ofReal C * ∫⁻ w in Q (Λ * r), ENNReal.ofReal ‖fderiv ℝ (unitField (nfField b)) w‖ := by
  sorry

/-! # 4. Pointwise bound (Lemma 4.1)  — pure real analysis -/

/-- (4.1).  `L`, `K` are the Lipschitz / Hölder constants hidden in `C`. -/
theorem pointwise_bound {α : ℝ≥0} {r₀ : ℝ} {b : E2 → ℝ} (hb : NormalFormHyp α r₀ b) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, nfField b z ≠ 0 →
      ‖fderiv ℝ (unitField (nfField b)) z‖ ≤
        C * (|trace b (z 1)| + |z 0| ^ ((1 : ℝ) + α) + |z 0| * |deriv (trace b) (z 1)|)
          / (z 0 ^ 2 + trace b (z 1) ^ 2) := by
  sorry

/-- (4.3): integration in `x` (`∫ |h|/(x²+h²) ≤ π`, `∫ |x|/(x²+h²) = log(1+r²/h²)`, `|x|^{1+α}/(x²+h²) ≤ |x|^{α-1}`). -/
theorem integral_DN_le_log {α : ℝ≥0} (hα : 0 < α) {r₀ : ℝ} {b : E2 → ℝ} (hb : NormalFormHyp α r₀ b) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Q r, ENNReal.ofReal ‖fderiv ℝ (unitField (nfField b)) z‖ ≤
        ENNReal.ofReal (C * (r + r ^ ((1 : ℝ) + α))) +
        ENNReal.ofReal C * ∫⁻ y in Ioo (-r) r,
          ENNReal.ofReal (|deriv (trace b) y| * Real.log (1 + r ^ 2 / (trace b y) ^ 2)) := by
  sorry

/-! # 5. The logarithmic integral (Lemma 5.1) — pure 1-D analysis -/

/-- Lemma 5.1.  Proof: decompose `{h' ≠ 0}` into countably many open intervals `I_j`
(`connectedComponentIn`, `Set.PairwiseDisjoint.countable_of_isOpen`), change variables `τ = h y`
(`lintegral_image_eq_lintegral_abs_deriv_mul`), Hölder (`ENNReal.lintegral_mul_le_Lp_mul_Lq`) with
`p = (1+α)/α` and `|h(I_j)| ≤ K |I_j|^{1+α}`, and `‖F_r‖_{L^p(-Lr,Lr)} = c_p r^{1/p}`. -/
theorem log_integral_bound {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) {h : ℝ → ℝ} {K : ℝ≥0}
    (hC1 : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) (hH : HolderOnWith K α (deriv h) (Icc (-r₀) r₀))
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2))
        ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- sub-lemma (5.2): scaling of the `L^p` norm of `log(1+r²/τ²)` -/
theorem logF_Lp {p : ℝ} (hp : 1 ≤ p) (L : ℝ) :
    ∃ c : ℝ, ∀ r > 0, ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2)) ^ p
      = ENNReal.ofReal (c ^ p * r) := by
  sorry

/-- (5.4) -/
theorem DN_integral_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} {b : E2 → ℝ}
    (hb : NormalFormHyp α r₀ b) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Q r, ENNReal.ofReal ‖fderiv ℝ (unitField (nfField b)) z‖ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! # 6. Proof of (a) -/

/-- local estimate for the planar field at a zero of `V = graphField g` -/
theorem planar_estimate {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {Ω₀ : Set E2} {g : E2 → ℝ}
    (hΩ : IsOpen Ω₀) (hg : ContDiffHolderLoc 2 α g Ω₀) {z₀ : E2} (hz₀ : z₀ ∈ Ω₀)
    (h0 : graphField g z₀ = 0) :
    ∃ (C r₁ : ℝ), 0 < r₁ ∧ volume {z ∈ ball z₀ r₁ | graphField g z = 0} = 0 ∧
      ∀ r ∈ Ioo 0 r₁, ∫⁻ z in ball z₀ r, ENNReal.ofReal ‖fderiv ℝ (unitField (graphField g)) z‖
        ≤ ENNReal.ofReal (C * r) := by
  sorry  -- exists_normal_form (with (2.3) giving DV ≠ 0), zeroSet_V_null, integral_DN_comp_le, DN_integral_le

/-- `σ(S ∩ B(p,r)) ≤ C r²` and `σ ≪ Lebesgue` in the graph chart (bounded density) -/
theorem surfaceMeasure_graph_bound {g' : RiemMetric} {S : Set E3} {σ : Measure E3}
    (hσ : IsSurfaceMeasure g' S σ) {Ω₀ : Set E2} {g : E2 → ℝ} (hΩ : IsOpen Ω₀)
    (hg : ContDiffOn ℝ 2 g Ω₀) (hSg : graphPt g '' Ω₀ ⊆ S) {z₀ : E2} (hz₀ : z₀ ∈ Ω₀) :
    ∃ (D r₁ : ℝ), 0 < r₁ ∧ ∀ A ⊆ ball z₀ r₁, MeasurableSet A →
      σ (graphPt g '' A) ≤ ENNReal.ofReal D * volume A := by
  sorry

/-- non-characteristic points: `H` is continuous near `p` -/
theorem hMeanCurv_continuousAt {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ S ∩ U) (hnc : p ∉ charSet α S) :
    ContinuousAt (hMeanCurv f) p := by
  sorry

/-- `σ(C(S)) = 0` -/
theorem charSet_null {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsEmbeddedSurface α S)
    {g' : RiemMetric} {σ : Measure E3} (hσ : IsSurfaceMeasure g' S σ) : σ (charSet α S) = 0 := by
  sorry

/-- Integrability form of (a): `H ∈ L¹_loc(S,σ)` (measurability from continuity off `C(S)`, `σ(C(S))=0`). -/
theorem hMeanCurv_locallyIntegrable {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsEmbeddedSurface α S) {g' : RiemMetric} {σ : Measure E3} (hσ : IsSurfaceMeasure g' S σ)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    ∀ p ∈ S ∩ U, ∃ V ∈ 𝓝 p, IntegrableOn (hMeanCurv f) (S ∩ V) σ := by
  sorry

/-! # 7. BV and Sobolev regularity in the normal form -/

def bx0 (b : E2 → ℝ) (y : ℝ) : ℝ := fderiv ℝ b !₂[0, y] (e 0)
/-- one-sided traces `N⁺ = −N⁻` on `E` (7.2) -/
def nPlus (b : E2 → ℝ) (y : ℝ) : E2 :=
  (Real.sqrt (1 + bx0 b y ^ 2))⁻¹ • (!₂[1, bx0 b y] : E2)

/-- Proposition 7.1 in distributional form: `[DN] = DN dx dy + (N⁺−N⁻) ⊗ e₁ ℋ¹⌞({0}×E)`.
**Proof by direct integration by parts** (Fubini + FTC on `(−r₀,0)`, `(0,r₀)` for `i = 0`, FTC in `y`
at fixed `x ≠ 0` for `i = 1`; uses `‖DN‖ ∈ L¹` from (5.4), and `N(x,y) → ±nPlus b y` as `x → 0±` for `y ∈ E`).
This avoids lower semicontinuity and the AFP structure theory of BV. -/
theorem normal_form_weak_deriv {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} {b : E2 → ℝ}
    (hb : NormalFormHyp α r₀ b) (φ : E2 → ℝ) (hφ : IsTestFn (Q r₀) φ) (i : Fin 2) :
    ∫ z in Q r₀, fderiv ℝ φ z (e i) • unitField (nfField b) z
      = -(∫ z in Q r₀, φ z • fderiv ℝ (unitField (nfField b)) z (e i))
        - (if i = 0 then ∫ y in zeroSet b r₀, φ !₂[0, y] • ((2 : ℝ) • nPlus b y) else 0) := by
  sorry

/-- `N ∈ BV_loc(Q r₀)` (total variation `≤ ∫ |DN| + 2 ℋ¹(E)`). -/
theorem unitField_BV {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} {b : E2 → ℝ}
    (hb : NormalFormHyp α r₀ b) : IsBVLoc (Q r₀) (fun z => (unitField (nfField b) z : E2) ) := by
  sorry

/-- Corollary 7.2: `N ∈ W^{1,1}(Q r)` iff `|E ∩ (−r,r)| = 0`.
(⇐) weak derivative = classical `DN ∈ L¹`.  (⇒) test with `φ_k(x,y) = χ(kx) ψ(y)` and let `k → ∞`:
`∫_E 2 nPlus ψ dy = 0` for all `ψ`, then `ae_eq_zero_of_integral_contDiff_smul_eq_zero` and `‖nPlus‖ = 1`. -/
theorem unitField_W11_iff {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} {b : E2 → ℝ}
    (hb : NormalFormHyp α r₀ b) {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
    IsW11Loc (Q r) (fun z => (unitField (nfField b) z : E2)) ↔ volume (zeroSet b r) = 0 := by
  sorry

/-! # 8. Proof of (b): auxiliary lemmas -/

/-- locality of `BV_loc` / `W^{1,1}_loc` (partition of unity) -/
theorem IsBVLoc.of_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E2} {u : E2 → F} (hΩ : IsOpen Ω)
    (h : ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, V ⊆ Ω ∧ IsBVLoc (interior V) u) : IsBVLoc Ω u := by sorry
theorem IsW11Loc.of_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E2} {u : E2 → F} (hΩ : IsOpen Ω)
    (h : ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, V ⊆ Ω ∧ IsW11Loc (interior V) u) : IsW11Loc Ω u := by sorry

/-- `C¹` maps are `BV_loc ∩ W^{1,1}_loc` (integration by parts: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) -/
theorem IsW11Loc.of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E2} {u : E2 → F} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    IsW11Loc Ω u := by sorry
theorem IsBVLoc.of_W11Loc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E2} {u : E2 → F} (h : IsW11Loc Ω u) : IsBVLoc Ω u := by sorry

/-- `ν_f` is `C¹` near non-characteristic points -/
theorem hNormal_contDiffAt {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) (hnc : p ∉ charSet α S) : ContDiffAt ℝ 1 (hNormal f) p := by sorry

/-- transition map: any `C²` chart `φ` through a characteristic point `p` is, near `p`, `graphPt g ∘ ψ`
with `ψ = π ∘ φ` a `C²` local diffeomorphism (`π(x,y,t) = (x,y)`, injective on `D_p = T_pS`). -/
theorem chart_transition {α : ℝ≥0} {S : Set E3} {Ω₀ : Set E2} {g : E2 → ℝ} {Ω : Set E2}
    {φ : E2 → E3} (hg : IsC2Chart S Ω₀ (graphPt g)) (hφ : IsC2Chart S Ω φ) {w : E2}
    (hw : w ∈ Ω) (hin : φ w ∈ graphPt g '' Ω₀) :
    ∃ V ∈ 𝓝 w, V ⊆ Ω ∧ ∃ ψ : E2 → E2, ContDiffOn ℝ 2 ψ V ∧ InjOn ψ V ∧ ψ '' V ⊆ Ω₀ ∧
      (∀ z ∈ V, ∃ L : E2 ≃L[ℝ] E2, HasFDerivAt ψ (L : E2 →L[ℝ] E2) z) ∧
      ∀ z ∈ V, φ z = graphPt g (ψ z) := by sorry

/-- `ℋ¹` of the characteristic set in a graph chart, via the bi-Lipschitz map `y ↦ (Φ⁻¹(0,y), g(Φ⁻¹(0,y)))`
and `hausdorffMeasure_real : μH[1] = volume`. -/
theorem hausdorff_charSet_iff {α : ℝ≥0} {Ω₀ : Set E2} {g : E2 → ℝ} (hg : ContDiffOn ℝ 2 g Ω₀)
    {z₀ : E2} {R Φ b r₀ M} (h : IsNormalForm α (graphField g) z₀ R Φ b r₀ M)
    (hsub : Φ.symm '' Q r₀ ⊆ Ω₀) {r : ℝ} (hr : r ∈ Ioc 0 r₀) :
    μH[1] (graphPt g '' {z ∈ Φ.symm '' Q r | graphField g z = 0}) = 0 ↔ volume (zeroSet b r) = 0 := by
  sorry

/-! # 9. Examples (sanity checks of the definitions) -/

/-- `S_h`: graph of `g(x,y) = −x²/2 − xy/2 − ∫₀^y h` -/
def exG (h : ℝ → ℝ) (z : E2) : ℝ := -(z 0) ^ 2 / 2 - z 0 * z 1 / 2 - ∫ s in (0 : ℝ)..(z 1), h s
def exSurface (h : ℝ → ℝ) : Set E3 := graphPt (exG h) '' univ

theorem exG_field {h : ℝ → ℝ} (hh : Continuous h) (z : E2) :
    graphField (exG h) z = !₂[z 0, z 0 + h (z 1)] := by sorry

theorem exSurface_isEmbedded {h : ℝ → ℝ} {α : ℝ≥0} (hh : ContDiffHolderOn 1 α h univ) :
    IsEmbeddedSurface α (exSurface h) := by sorry

theorem exSurface_charSet {h : ℝ → ℝ} {α : ℝ≥0} (hh : ContDiffHolderOn 1 α h univ) :
    charSet α (exSurface h) = {p ∈ exSurface h | p 0 = 0 ∧ h (p 1) = 0} := by sorry

end HeisenbergCurvature
