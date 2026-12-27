import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section
namespace HeisenbergCurv

/-! # 0. Ambient spaces -/
/-- `ℝ³ = H`, with the *Euclidean* norm (balls `B(p,r)`, Hausdorff measures `μH[k]`).
Coordinates `p 0, p 1, p 2 = x, y, t`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Plane of the `(x,y)` (or `(u,v)`) variables; `volume` is Lebesgue measure, Fubini is available.
NB: the Mathlib norm on `ℝ × ℝ` is the sup norm, so Euclidean length is defined by hand. -/
abbrev P2 := ℝ × ℝ
def elen (a : P2) : ℝ := Real.sqrt (a.1 ^ 2 + a.2 ^ 2)
/-- the open square `Q_r = (-r,r)²` -/
def Q (r : ℝ) : Set P2 := Ioo (-r) r ×ˢ Ioo (-r) r
/-- partial derivatives on the plane -/
def pdx (u : P2 → ℝ) (z : P2) : ℝ := fderiv ℝ u z (1, 0)
def pdy (u : P2 → ℝ) (z : P2) : ℝ := fderiv ℝ u z (0, 1)

/-! # 1. Heisenberg group data (formulas (1.1), (1.2) of the paper) -/
def X1vec (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2vec (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1vec p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2vec p)
/-- `W = ((X₁f)² + (X₂f)²)^{1/2}` -/
def hW (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal unit normal `ν`, as a vector of `ℝ³` -/
def hNormal (f : E3 → ℝ) (p : E3) : E3 :=
  (hW f p)⁻¹ • (X1 f p • X1vec p + X2 f p • X2vec p)
/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` -/
def hMeanCurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / hW f q) p + X2 (fun q => X2 f q / hW f q) p

/-! # 2. Surfaces of class `C^{2,α}`, defining functions, characteristic set -/
/-- `f ∈ C^{2,α}_{loc}(U)`: `C²`, with `D²f` Hölder of order `α` on compact subsets of `U`. -/
def IsC2Holder (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ K ⊆ U, IsCompact K →
    ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (fderiv ℝ f)) K
/-- `C^{1,α}_{loc}` on the plane -/
def IsC1Holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (V : P2 → F) (D : Set P2) : Prop :=
  ContDiffOn ℝ 1 V D ∧ ∀ K ⊆ D, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ V) K
/-- `C^{2,α}_{loc}` on the plane -/
def IsC2HolderP (α : ℝ≥0) (g : P2 → ℝ) (D : Set P2) : Prop :=
  ContDiffOn ℝ 2 g D ∧
    ∀ K ⊆ D, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (fderiv ℝ g)) K

/-- `f` is a defining function of `S` on the open set `U`. -/
structure IsDefFun (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  reg : IsC2Holder α f U
  zero : S ∩ U = {p | p ∈ U ∧ f p = 0}
  nondeg : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

/-- embedded surface without boundary, of class `C^{2,α}` -/
def IsC2HolderSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefFun α S U f

/-- `C(S) = {p ∈ S | T_pS = D_p} = {W = 0}`, written with a local defining function
(independence of the choice is Lemma `hW_zero_iff` below). -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ ∃ U f, p ∈ U ∧ IsDefFun α S U f ∧ hW f p = 0}

/-- The only property of `σ` used in the paper: locally bounded density w.r.t. area. -/
def LocallyDominated (σ : Measure E3) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ r > 0, ∃ C : ℝ≥0,
    σ.restrict (S ∩ ball p r) ≤ C • (μH[2] : Measure E3).restrict (S ∩ ball p r)

/-- Riemannian area density of a metric `G` on `S` w.r.t. Euclidean `H²`:
`√(det G · ⟨∇f, G⁻¹∇f⟩)/|∇f|` (scale invariant, hence independent of the choice of `f`). -/
def areaDensity (α : ℝ≥0) (S : Set E3) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (p : E3) : ℝ≥0∞ :=
  open Classical in
  if h : ∃ U f, p ∈ U ∧ IsDefFun α S U f then
    let f := h.choose_spec.choose
    let g : Fin 3 → ℝ := fun i => fderiv ℝ f p (EuclideanSpace.single i 1)
    ENNReal.ofReal (Real.sqrt ((G p).det * (g ⬝ᵥ ((G p)⁻¹ *ᵥ g))) / Real.sqrt (g ⬝ᵥ g))
  else 0
/-- surface measure `σ` induced by a Riemannian metric `G` -/
def riemSurfaceMeasure (α : ℝ≥0) (S : Set E3) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) : Measure E3 :=
  ((μH[2] : Measure E3).restrict S).withDensity (areaDensity α S G)

/-! # 3. Function spaces: BV and `W^{1,1}` on planar domains, and on `S` -/
def IsTest (Ω : Set P2) (φ : P2 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
/-- `|Du|(Ω) = sup { ∫_Ω u div ψ : ψ ∈ C_c^∞(Ω;ℝ²), |ψ| ≤ 1 }` -/
def variation (u : P2 → ℝ) (Ω : Set P2) : ℝ≥0∞ :=
  ⨆ (ψ₁ : P2 → ℝ) (ψ₂ : P2 → ℝ)
    (_ : IsTest Ω ψ₁ ∧ IsTest Ω ψ₂ ∧ ∀ z, ψ₁ z ^ 2 + ψ₂ z ^ 2 ≤ 1),
    ENNReal.ofReal (∫ z in Ω, u z * (pdx ψ₁ z + pdy ψ₂ z))
def IsBV (u : P2 → ℝ) (Ω : Set P2) : Prop := IntegrableOn u Ω ∧ variation u Ω < ∞
/-- `u ∈ W^{1,1}(Ω)`: `u ∈ L¹` with weak partial derivatives in `L¹`. -/
def IsW11 (u : P2 → ℝ) (Ω : Set P2) : Prop :=
  IntegrableOn u Ω ∧ ∃ gx gy : P2 → ℝ, IntegrableOn gx Ω ∧ IntegrableOn gy Ω ∧
    ∀ φ, IsTest Ω φ →
      (∫ z in Ω, u z * pdx φ z = -∫ z in Ω, gx z * φ z) ∧
      (∫ z in Ω, u z * pdy φ z = -∫ z in Ω, gy z * φ z)

/-- a `C²` local parametrisation (chart) of the embedded surface `S` -/
structure IsC2Chart (S : Set E3) (φ : P2 → E3) (Ω : Set P2) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 φ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)
  embedding : Topology.IsEmbedding (Ω.domRestrict φ)
  openInS : ∃ W, IsOpen W ∧ φ '' Ω = S ∩ W

/-- `P` (= `IsBV` or `IsW11`) holds for all components of `ν` in some `C²` chart near each
point of `S ∩ U`. -/
def LocalOnSurface (P : (P2 → ℝ) → Set P2 → Prop) (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ (φ : P2 → E3) (Ω Ω₀ : Set P2) (z₀ : P2),
    IsC2Chart S φ Ω ∧ IsOpen Ω₀ ∧ Ω₀ ⊆ Ω ∧ z₀ ∈ Ω₀ ∧ φ z₀ = p ∧ φ '' Ω ⊆ U ∧
    ∀ i : Fin 3, P (fun z => ν (φ z) i) Ω₀
abbrev LocBVOn := LocalOnSurface IsBV
abbrev LocW11On := LocalOnSurface IsW11

/-! # 4. THE MAIN THEOREM -/

/-! # 5. Intrinsic facts about defining functions (implicit in the paper; needed in Lean) -/
section DefFun
variable {α : ℝ≥0} {S U U' : Set E3} {f f' : E3 → ℝ} {p : E3}

/-- two defining functions have proportional differentials on `S` (implicit function theorem /
`tangentConeAt`). Not stated in the paper, used for "ν depends on f only up to sign". -/
lemma fderiv_proportional (hf : IsDefFun α S U f) (hf' : IsDefFun α S U' f')
    (hp : p ∈ S ∩ U ∩ U') : ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ f' p = c • fderiv ℝ f p := sorry

lemma hW_zero_iff (hf : IsDefFun α S U f) (hf' : IsDefFun α S U' f') (hp : p ∈ S ∩ U ∩ U') :
    hW f p = 0 ↔ hW f' p = 0 := sorry
lemma mem_charSet_iff (hf : IsDefFun α S U f) (hp : p ∈ S ∩ U) :
    p ∈ charSet α S ↔ hW f p = 0 := sorry
lemma isClosed_charSet_inter (hf : IsDefFun α S U f) : IsClosed {p | p ∈ S ∩ U ∧ hW f p = 0} := sorry

/-- ν changes by a locally constant sign (`λ` continuous and non-zero). Both sides are `0` on `C(S)` -/
lemma hNormal_eq_sign (hf : IsDefFun α S U f) (hf' : IsDefFun α S U' f') (hp : p ∈ S ∩ U ∩ U') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ V ∈ 𝓝 p, ∀ q ∈ S ∩ V, hNormal f q = ε • hNormal f' q := sorry

/-- `|H|` is independent of the defining function (extension-independence of `div_H` of a unit
field: the `ν`-component of the divergence vanishes since `|ν̃| = 1`; the other is tangential).
The paper writes "depend on `f` only up to a common sign" without proof. -/
lemma abs_hMeanCurv_indep (hf : IsDefFun α S U f) (hf' : IsDefFun α S U' f')
    (hp : p ∈ S ∩ U ∩ U') (hW : hW f p ≠ 0) : |hMeanCurv f p| = |hMeanCurv f' p| := sorry

lemma measurable_hMeanCurv (f : E3 → ℝ) : Measurable (hMeanCurv f) := sorry  -- `measurable_fderiv`
/-- noncharacteristic points: `ν`, `H` are `C¹`, `C⁰` nearby -/
lemma contDiffAt_hNormal (hf : IsDefFun α S U f) (hp : p ∈ U) (hW : hW f p ≠ 0) :
    ContDiffAt ℝ 1 (hNormal f) p := sorry
lemma continuousAt_hMeanCurv (hf : IsDefFun α S U f) (hp : p ∈ U) (hW : hW f p ≠ 0) :
    ContinuousAt (hMeanCurv f) p := sorry

/-- every point has a `C²` chart inside `U` (graph over a coordinate plane; implicit fn theorem) -/
lemma exists_C2chart (hf : IsDefFun α S U f) (hp : p ∈ S ∩ U) :
    ∃ (φ : P2 → E3) (Ω : Set P2) (z₀ : P2), IsC2Chart S φ Ω ∧ φ z₀ = p ∧ φ '' Ω ⊆ U := sorry
/-- if `p` is characteristic then `S` is locally a graph `t = g(x,y)` with `g ∈ C^{2,α}`
(`T_pS = D_p` projects isomorphically onto the `xy`-plane). The Hölder regularity of `D²g` follows
from the formulas `g_x = -f_x/f_t`, … and composition of Hölder with `C¹` maps. -/
def graphMap (g : P2 → ℝ) (z : P2) : E3 := !₂[z.1, z.2, g z]
lemma exists_graph_at_char (hf : IsDefFun α S U f) (hp : p ∈ S ∩ U) (hc : hW f p = 0) :
    ∃ (W : Set E3) (D : Set P2) (g : P2 → ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ IsOpen D ∧
      IsC2HolderP α g D ∧ (∀ q ∈ W, (q 0, q 1) ∈ D) ∧ S ∩ W = {q | q ∈ W ∧ q 2 = g (q 0, q 1)} :=
  sorry
end DefFun

/-! # 6. Section 2: the planar field `V` and `N = V/|V|` -/
section Planar
variable {α : ℝ≥0}
/-- `V = (X₁f, X₂f)` for `f = t - g(x,y)`, formula (2.1) -/
def Vfield (g : P2 → ℝ) (z : P2) : P2 := (-pdx g z - z.2 / 2, -pdy g z + z.1 / 2)
/-- `N = V/|V|` (junk value `0` where `V = 0`) -/
def Nfield (V : P2 → P2) (z : P2) : P2 := (elen (V z))⁻¹ • V z
/-- `|DN|` := |∂ₓN| + |∂ᵧN| (Euclidean lengths) -/
def dN (N : P2 → P2) (z : P2) : ℝ := elen (fderiv ℝ N z (1, 0)) + elen (fderiv ℝ N z (0, 1))

lemma Vfield_C1Holder {g : P2 → ℝ} {D : Set P2} (hD : IsOpen D) (hg : IsC2HolderP α g D) :
    IsC1Holder α (Vfield g) D := sorry
/-- (2.3): `∂ₓV₂ − ∂ᵧV₁ = 1` (symmetry of `D²g`, `ContDiffAt.isSymmSndFDerivAt`) -/
lemma Vfield_curl {g : P2 → ℝ} {D : Set P2} (hD : IsOpen D) (hg : ContDiffOn ℝ 2 g D) {z : P2}
    (hz : z ∈ D) : pdx (fun w => (Vfield g w).2) z - pdy (fun w => (Vfield g w).1) z = 1 := sorry

/-- characteristic set over the graph = zero set of `V` (formula (1.2) with `f = t - g`) -/
lemma hW_graph (g : P2 → ℝ) (z : P2) :
    hW (fun q : E3 => q 2 - g (q 0, q 1)) (graphMap g z) = elen (Vfield g z) := sorry
lemma hNormal_graph {g : P2 → ℝ} {D : Set P2} (hD : IsOpen D) (hg : ContDiffOn ℝ 2 g D) {z : P2}
    (hz : z ∈ D) :
    hNormal (fun q : E3 => q 2 - g (q 0, q 1)) (graphMap g z)
      = (Nfield (Vfield g) z).1 • X1vec (graphMap g z) + (Nfield (Vfield g) z).2 • X2vec (graphMap g z) :=
  sorry
/-- (2.2): `H = ∂ₓN₁ + ∂ᵧN₂` (the vector fields `X_i` act on `t`-independent functions as `∂ₓ, ∂ᵧ`) -/
lemma hMeanCurv_graph {g : P2 → ℝ} {D : Set P2} (hD : IsOpen D) (hg : ContDiffOn ℝ 2 g D) {z : P2}
    (hz : z ∈ D) (hV : Vfield g z ≠ 0) :
    hMeanCurv (fun q : E3 => q 2 - g (q 0, q 1)) (graphMap g z)
      = pdx (fun w => (Nfield (Vfield g) w).1) z + pdy (fun w => (Nfield (Vfield g) w).2) z := sorry
lemma abs_H_le_dN (N : P2 → P2) (z : P2) :
    |pdx (fun w => (N w).1) z + pdy (fun w => (N w).2) z| ≤ dN N z := sorry

/-! # 7. Section 3: normal form (Lemma 3.1) -/
/-- `Φ` is a `C^{1,α}` diffeo `Ω → Φ(Ω)` with bounded derivatives, `R ∈ O(2)`, and
`R V(Φ⁻¹(u,v)) = (u, b(u,v))`. `Φ z₀ = 0` (we translate in `v` instead of translating `H`
so no left translations are needed in Lean; see the plan). -/
structure NormalForm (α : ℝ≥0) (V : P2 → P2) (z₀ : P2) where
  Ω : Set P2
  R : P2 →L[ℝ] P2
  Φ : P2 → P2
  Ψ : P2 → P2                -- Φ⁻¹
  b : P2 → ℝ
  r₀ : ℝ
  M : ℝ
  hΩ : IsOpen Ω
  hz₀ : z₀ ∈ Ω
  hR : ∀ a, elen (R a) = elen a
  hΦ : IsC1Holder α Φ Ω
  hΨ : IsC1Holder α Ψ (Φ '' Ω)
  hΦopen : IsOpen (Φ '' Ω)
  hinv₁ : ∀ z ∈ Ω, Ψ (Φ z) = z
  hinv₂ : ∀ w ∈ Φ '' Ω, Φ (Ψ w) = w
  hbdd : ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M
  hbdd' : ∀ w ∈ Φ '' Ω, ‖fderiv ℝ Ψ w‖ ≤ M
  hΦz₀ : Φ z₀ = 0
  hr₀ : 0 < r₀ ∧ r₀ ≤ 1
  hQ : closure (Q r₀) ⊆ Φ '' Ω
  hb : IsC1Holder α b (Φ '' Ω)
  hform : ∀ w ∈ Φ '' Ω, R (V (Ψ w)) = (w.1, b w)

lemma exists_normal_form {V : P2 → P2} {D : Set P2} (hD : IsOpen D) (hV : IsC1Holder α V D)
    (hcurl : ∀ z ∈ D, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1)
    {z₀ : P2} (hz₀ : z₀ ∈ D) (hVz₀ : V z₀ = 0) : Nonempty (NormalForm α V z₀) := sorry
-- proof: DV(z₀) ≠ 0 by curl; choose R with R ∂ᵥV(z₀) = |·| e₁; Φ = (Z₁, y - y₀) or (Z₁, x - x₀);
-- `ContDiffAt.toOpenPartialHomeomorph`; Hölder regularity of Φ⁻¹: D(Φ⁻¹) = (DΦ)⁻¹ ∘ Φ⁻¹.

/-! # 8. Sections 4–5: the estimates in normal form -/
section NormalFormEstimates
/-- `Ñ = (x, b)/|(x,b)|` -/
def Nb (b : P2 → ℝ) (w : P2) : P2 := Nfield (fun w => (w.1, b w)) w
def hh (b : P2 → ℝ) (y : ℝ) : ℝ := b (0, y)
/-- hypotheses of Section 4, (`L` = bound for `∇b`, `K` Hölder constant) -/
structure NFHyp (α : ℝ≥0) (b : P2 → ℝ) (r₀ : ℝ) (L K : ℝ≥0) : Prop where
  pos : 0 < r₀
  le_one : r₀ ≤ 1
  c1 : ContDiffOn ℝ 1 b (Q r₀)
  grad : ∀ z ∈ Q r₀, ‖fderiv ℝ b z‖ ≤ L
  holx : HolderOnWith K α (pdx b) (Q r₀)
  holy : HolderOnWith K α (pdy b) (Q r₀)
  zero : b 0 = 0

/-- **Lemma 4.1** -/
lemma pointwise_bound {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, (z.1, b z) ≠ 0 →
      dN (Nb b) z ≤ C * ((|hh b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |pdy b (0, z.2)|) /
        (z.1 ^ 2 + hh b z.2 ^ 2)) := sorry

/-- the two `x`-integrals before (4.3) -/
lemma x_integral_arctan {h r : ℝ} (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := sorry
lemma x_integral_log {h r : ℝ} (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := sorry
lemma countable_simple_zeros {h : ℝ → ℝ} (hd : Differentiable ℝ h) :
    {y | h y = 0 ∧ deriv h y ≠ 0}.Countable := sorry

/-- **(4.3)** -/
lemma bound_4_3 {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Q r, ENNReal.ofReal (dN (Nb b) z) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + (α : ℝ)) +
          ∫ y in (-r)..r, |deriv (hh b) y| * Real.log (1 + r ^ 2 / hh b y ^ 2))) := sorry

/-- **Lemma 5.1** (the logarithmic integral) -/
def logInt (h : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2))

lemma Lp_scaling (r L : ℝ) (hr : 0 < r) (p : ℝ) (hp : 1 ≤ p) :
    ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2) ^ p)
      = ENNReal.ofReal r * ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p) := sorry
lemma log_pow_integrable (L p : ℝ) (hp : 1 ≤ p) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p) < ∞ := sorry
/-- substitution `τ = h(y)` on an interval where `h` is strictly monotone (5.3) -/
lemma subst_monotone {h : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (hd : ∀ y ∈ I, HasDerivWithinAt h (deriv h y) I y) (hinj : InjOn h I) (F : ℝ → ℝ≥0∞) :
    ∫⁻ y in I, ENNReal.ofReal |deriv h y| * F (h y) = ∫⁻ τ in h '' I, F τ :=
  sorry  -- `lintegral_image_eq_lintegral_abs_deriv_mul`
/-- length of `h(I)` when `h'` vanishes at an endpoint of `I` -/
lemma image_length_le {h : ℝ → ℝ} {K : ℝ≥0} {α : ℝ≥0} (hol : HolderOnWith K α (deriv h) (Icc (-1) 1))
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ Icc (-1) 1) (ha : deriv h a = 0 ∨ deriv h c = 0) :
    ∫⁻ y in Ioo a c, ENNReal.ofReal |deriv h y| ≤ K * ENNReal.ofReal (c - a) ^ (1 + (α : ℝ)) := sorry
/-- the open set `{h' ≠ 0}` is a countable disjoint union of open intervals -/
lemma open_eq_iUnion_intervals {O : Set ℝ} (hO : IsOpen O) :
    ∃ (a b : ℕ → ℝ), (∀ n, a n ≤ b n) ∧ Pairwise (Function.onFun Disjoint fun n => Ioo (a n) (b n)) ∧
      O = ⋃ n, Ioo (a n) (b n) := sorry

lemma log_integral_bound {h : ℝ → ℝ} {r₀ : ℝ} {K : ℝ≥0} {α : ℝ≥0} (hα : 0 < α)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ 1) (hc : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hol : HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ≥0, ∀ r, 0 < r → r ≤ r₀ → logInt h r ≤ C * ENNReal.ofReal r := sorry

/-- **(5.4)** -/
theorem main_estimate_normal_form {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K) :
    ∃ C : ℝ≥0, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Q r, ENNReal.ofReal (dN (Nb b) z) ≤ C * ENNReal.ofReal r := sorry
end NormalFormEstimates

/-! # 9. Section 6: back to the surface, part (a) -/
/-- `‖D(Rᵀ Ñ∘Φ)‖ ≤ M ‖DÑ‖∘Φ`, and change of variables (3.3). -/
lemma dN_comp_le (nf : NormalForm α V z₀) {z : P2} (hz : z ∈ nf.Ω) (hVz : V z ≠ 0) :
    ∃ C, dN (Nfield V) z ≤ C * dN (Nb nf.b) (nf.Φ z) := sorry
lemma lintegral_comp_diffeo (nf : NormalForm α V z₀) {A : Set P2} (hA : MeasurableSet A)
    (hAΩ : A ⊆ nf.Ω) (F : P2 → ℝ≥0∞) :
    ∫⁻ z in A, F (nf.Φ z) ≤ ENNReal.ofReal nf.M ^ 2 * ∫⁻ w in nf.Φ '' A, F w := sorry
    -- `lintegral_image_eq_lintegral_abs_det_fderiv_mul` applied to `Ψ`
lemma singular_set_null (nf : NormalForm α V z₀) :
    volume {z ∈ nf.Ω | V z = 0} = 0 := sorry -- ⊆ `Ψ '' ({0} × ℝ)`, `addHaar_image_eq_zero_of_differentiableOn…`

/-- The planar content of part (a): the main estimate near `z₀`. -/
theorem planar_curvature_bound {V : P2 → P2} {D : Set P2} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hD : IsOpen D) (hV : IsC1Holder α V D)
    (hcurl : ∀ z ∈ D, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1)
    {z₀ : P2} (hz₀ : z₀ ∈ D) (hVz₀ : V z₀ = 0) :
    ∃ (D' : Set P2) (C : ℝ≥0) (rp : ℝ), IsOpen D' ∧ z₀ ∈ D' ∧ D' ⊆ D ∧ 0 < rp ∧
      volume {z ∈ D' | V z = 0} = 0 ∧
      ∀ r, 0 < r → r < rp →
        ∫⁻ z in {z | elen (z - z₀) < r}, ENNReal.ofReal (dN (Nfield V) z) ≤ C * ENNReal.ofReal r :=
  sorry

/-- Lipschitz graph map: `H²` on the graph is dominated by Lebesgue measure on the base
(`LipschitzOnWith.hausdorffMeasure_image_le` + `hausdorffMeasure_prod_real`). No area formula. -/
lemma graph_measure_le {g : P2 → ℝ} {A : Set P2} {M : ℝ≥0} (hA : MeasurableSet A)
    (hg : LipschitzOnWith M g A) :
    (μH[2] : Measure E3).restrict (graphMap g '' A) ≤
      (1 + M) ^ 2 • Measure.map (graphMap g) (volume.restrict A) := sorry
lemma graph_hausdorff1_null_iff {g : P2 → ℝ} {A B : Set P2} {M : ℝ≥0}
    (hg : LipschitzOnWith M g A) (hB : B ⊆ A) :
    μH[1] (graphMap g '' B) = 0 ↔ μH[1] B = 0 := sorry

/-- Proof of Theorem 1.1(a), assembled: reduces to `planar_curvature_bound` via
`exists_graph_at_char`, `abs_hMeanCurv_indep`, `hMeanCurv_graph`, `abs_H_le_dN`, `graph_measure_le`;
`σ(C(S)) = 0` from `singular_set_null` + Lindelöf. -/
theorem theorem_1_1_a (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (S : Set E3)
    (hS : IsC2HolderSurface α S) (σ : Measure E3) (hσ : LocallyDominated σ S) :
    σ (charSet α S) = 0 ∧
     ∀ U f, IsDefFun α S U f → ∀ p ∈ S ∩ U,
       (∃ r > 0, IntegrableOn (hMeanCurv f) (S ∩ ball p r) σ) ∧
       ∃ C : ℝ≥0, ∃ rp > 0, ∀ r, 0 < r → r < rp →
         ∫⁻ x in S ∩ ball p r, ‖hMeanCurv f x‖ₑ ∂σ ≤ C * ENNReal.ofReal r := sorry

end Planar

/-! # 10. Section 7: BV and `W^{1,1}` for the normal -/
section BVSection
variable {α : ℝ≥0}
/-- `N_ε = V/(x²+b²+ε²)^{1/2}` -/
def Neps (b : P2 → ℝ) (ε : ℝ) (z : P2) : P2 :=
  ((z.1 ^ 2 + b z ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2))⁻¹ • (z.1, b z)

/-- **Corrected** version of the bound used in Prop. 7.1. The paper claims `|DN_ε| ≤ |DN|`, which is
false (Example 8.1: `N_ε' = ε²(1,1)/(2x²+ε²)^{3/2} ≠ 0 = N'`). Exact formula:
`∂ₓN_ε = [(b - x bₓ)(b,-x) + ε²(1,bₓ)]/D^{3/2}`, `∂ᵧN_ε = [x b_y(-b,x) + ε² b_y (0,1)]/D^{3/2}`,
`D = x²+b²+ε²`. Hence an extra term, whose integral is bounded uniformly in `ε`. -/
lemma Neps_deriv_bound {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K) {ε : ℝ}
    (hε : 0 < ε) {z : P2} (hz : z ∈ Q r₀) (hV : (z.1, b z) ≠ 0) :
    dN (Neps b ε) z ≤ dN (Nb b) z + (2 + 2 * L) * (ε ^ 2 / (z.1 ^ 2 + b z ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) :=
  sorry
lemma Neps_extra_integral {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K) :
    ∃ C : ℝ≥0, ∀ ε, 0 < ε → ε ≤ 1 →
      ∫⁻ z in Q r₀, ENNReal.ofReal (ε ^ 2 / (z.1 ^ 2 + b z ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) ≤ C :=
  sorry
  -- `x²+b² ≥ c(x²+h²)`, then `∫ ε²/(x²+ε²)^{3/2} dx = 2` for each `y`.
lemma Neps_contDiff {b : P2 → ℝ} {r₀ : ℝ} (hb : ContDiffOn ℝ 1 b (Q r₀)) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (Neps b ε) (Q r₀) := sorry
lemma Neps_tendsto {b : P2 → ℝ} {z : P2} (hV : (z.1, b z) ≠ 0) :
    Tendsto (fun ε => Neps b ε z) (𝓝[>] 0) (𝓝 (Nb b z)) := sorry

/-- general BV criterion by `L¹`-lower semicontinuity of the variation (elementary, from the definition) -/
lemma isBV_of_approx {Ω : Set P2} (hΩ : MeasurableSet Ω) (hfin : volume Ω < ∞)
    {u : P2 → ℝ} {un : ℕ → P2 → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hconv : ∀ᵐ z ∂(volume.restrict Ω), Tendsto (fun n => un n z) atTop (𝓝 (u z)))
    (M : ℝ) (hM : ∀ n z, |un n z| ≤ M) (hC1 : ∀ n, ContDiffOn ℝ 1 (un n) Ω) (hΩo : IsOpen Ω)
    (C : ℝ≥0) (hvar : ∀ n, ∫⁻ z in Ω, ENNReal.ofReal (elen (pdx (un n) z, pdy (un n) z)) ≤ C) :
    IsBV u Ω := sorry
-- ingredients: `variation_le_lintegral_of_C1` (integration by parts,
-- `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`) and dominated convergence.

/-- Prop. 7.1, first half: `Ñ ∈ BV(Q_{r₀})` -/
theorem Nb_isBV {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K) :
    IsBV (fun z => (Nb b z).1) (Q r₀) ∧ IsBV (fun z => (Nb b z).2) (Q r₀) := sorry

/-- the zero set `E = {h = 0}` of the trace -/
def Eset (b : P2 → ℝ) : Set ℝ := {y | hh b y = 0}

/-- one-sided limits (7.2): for `y ∈ E`, `Ñ(x,y) → ±(1,bₓ(0,y))/√(1+bₓ²)` as `x → 0±` -/
lemma Nb_tendsto_pm {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K) {y : ℝ}
    (hy : y ∈ Eset b) (hy' : |y| < r₀) :
    Tendsto (fun x => Nb b (x, y)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt (1 + pdx b (0, y) ^ 2))⁻¹ • (1, pdx b (0, y)))) ∧
    Tendsto (fun x => Nb b (x, y)) (𝓝[<] 0)
      (𝓝 (-(Real.sqrt (1 + pdx b (0, y) ^ 2))⁻¹ • (1, pdx b (0, y)))) := sorry

/-- (⇐) of the `W^{1,1}` criterion: if `|E ∩ (-r₀,r₀)| = 0` then `Ñ ∈ W^{1,1}(Q_{r₀})`, with weak
derivative the classical one. Proof by Fubini + 1-D integration by parts: for `y ∉ E`, `x ↦ Ñ(x,y)`
is `C¹` on `ℝ`; for `x ≠ 0`, `y ↦ Ñ(x,y)` is `C¹`; `DÑ ∈ L¹` by (5.4). -/
theorem Nb_isW11_of_null {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K)
    (hE : volume (Eset b ∩ Ioo (-r₀) r₀) = 0) :
    IsW11 (fun z => (Nb b z).1) (Q r₀) ∧ IsW11 (fun z => (Nb b z).2) (Q r₀) := sorry

/-- (⇒): if the first component is in `W^{1,1}(Q_r)` then `|E ∩ (-r,r)| = 0`. Proof: test with
`φ = δ⁻¹… ψ(x/δ) χ(y)`, let `δ → 0`: LHS → `-ψ(0) ∫_E χ (N⁺-N⁻)₁ dy`, RHS → 0, and
`(N⁺-N⁻)₁ = 2/√(1+bₓ²) ≥ 2/√(1+L²) > 0`. -/
theorem null_of_Nb_isW11 {b : P2 → ℝ} {r₀ : ℝ} {L K : ℝ≥0} (H : NFHyp α b r₀ L K)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ r₀) (hW : IsW11 (fun z => (Nb b z).1) (Q r)) :
    volume (Eset b ∩ Ioo (-r) r) = 0 := sorry

/- (7.1), the structure formula `[DÑ] = DÑ dxdy + (N⁺-N⁻)⊗e₁ H¹⌞({0}×E)`: **not needed**; the
two statements above are all that Theorem 1.1(b) uses, and they avoid BV trace theory. -/

/-! ## Standard results quoted as axioms -/
/-- **Axiom (Sobolev spaces are invariant under `C¹` diffeomorphisms with bounded derivatives)**;
Ziemer, *Weakly differentiable functions*, Thm 2.2.2 (proof: Meyers–Serrin + chain rule).
Not in Mathlib; not proved in the paper. -/
axiom isW11_comp_diffeo {Ω Ω' : Set P2} {Ψ Ψ' : P2 → P2} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hmap : MapsTo Ψ Ω Ω') (hmap' : MapsTo Ψ' Ω' Ω)
    (h₁ : ∀ z ∈ Ω, Ψ' (Ψ z) = z) (h₂ : ∀ w ∈ Ω', Ψ (Ψ' w) = w)
    (hΨ : ContDiffOn ℝ 1 Ψ Ω) (hΨ' : ContDiffOn ℝ 1 Ψ' Ω')
    (M : ℝ) (hM : ∀ z ∈ Ω, ‖fderiv ℝ Ψ z‖ ≤ M) (hM' : ∀ w ∈ Ω', ‖fderiv ℝ Ψ' w‖ ≤ M)
    (hb : Bornology.IsBounded Ω) {u : P2 → ℝ} (hu : IsW11 u Ω') : IsW11 (u ∘ Ψ) Ω

lemma isW11_mul_C1 {Ω : Set P2} {u c : P2 → ℝ} (hu : IsW11 u Ω) (hc : ContDiff ℝ 1 c) 
    (hbd : ∃ M, ∀ z ∈ Ω, |c z| ≤ M ∧ ‖fderiv ℝ c z‖ ≤ M) : IsW11 (c * u) Ω := sorry
lemma isW11_of_C1 {Ω : Set P2} (hΩ : IsOpen Ω) {u : P2 → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hint : IntegrableOn u Ω) (hint' : IntegrableOn (fun z => elen (pdx u z, pdy u z)) Ω) : IsW11 u Ω := sorry
lemma isBV_of_C1 {Ω : Set P2} (hΩ : IsOpen Ω) {u : P2 → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hint : IntegrableOn u Ω) (hint' : IntegrableOn (fun z => elen (pdx u z, pdy u z)) Ω) : IsBV u Ω := sorry
/-- chart independence of `LocW11On` (transition map `π ∘ φ'` is a `C²` diffeo + axiom) -/
lemma locW11_graph_chart {S U : Set E3} {ν : E3 → E3} {g : P2 → ℝ} {D : Set P2}
    {Ω₀ : Set P2} (hD : IsOpen D) (hg : IsC2HolderP α g D) (hΩ₀ : Ω₀ ⊆ D) (hΩ₀o : IsOpen Ω₀)
    {z₀ : P2} (hz₀ : z₀ ∈ Ω₀) (hSg : ∃ W, IsOpen W ∧ S ∩ W = graphMap g '' D)
    (h : LocW11On S U ν) (hp : graphMap g z₀ ∈ S ∩ U) :
    ∃ Ω₁ : Set P2, IsOpen Ω₁ ∧ z₀ ∈ Ω₁ ∧ Ω₁ ⊆ D ∧ ∀ i : Fin 3, IsW11 (fun z => ν (graphMap g z) i) Ω₁ := sorry

/-- The planar content of part (b) -/
theorem planar_BV_W11 {V : P2 → P2} {D : Set P2} (hα : 0 < α) (hα₁ : α ≤ 1) (hD : IsOpen D)
    (hV : IsC1Holder α V D)
    (hcurl : ∀ z ∈ D, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1)
    {z₀ : P2} (hz₀ : z₀ ∈ D) (hVz₀ : V z₀ = 0) :
    ∃ D' : Set P2, IsOpen D' ∧ z₀ ∈ D' ∧ D' ⊆ D ∧ Bornology.IsBounded D' ∧
      IsBV (fun z => (Nfield V z).1) D' ∧ IsBV (fun z => (Nfield V z).2) D' ∧
      ((∃ D'' : Set P2, IsOpen D'' ∧ z₀ ∈ D'' ∧ D'' ⊆ D ∧
          IsW11 (fun z => (Nfield V z).1) D'' ∧ IsW11 (fun z => (Nfield V z).2) D'')
        ↔ ∃ D'' : Set P2, IsOpen D'' ∧ z₀ ∈ D'' ∧ μH[1] {z ∈ D'' | V z = 0} = 0) := sorry

theorem theorem_1_1_b (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (S : Set E3)
    (hS : IsC2HolderSurface α S) :
    ∀ U f, IsDefFun α S U f →
       LocBVOn S U (hNormal f) ∧
       (LocW11On S U (hNormal f) ↔ μH[1] (charSet α S ∩ U) = 0) := sorry
end BVSection

/-- **Theorem 1.1** -/
theorem theorem_1_1 (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (S : Set E3)
    (hS : IsC2HolderSurface α S) (σ : Measure E3) (hσ : LocallyDominated σ S) :
    (σ (charSet α S) = 0 ∧
     ∀ U f, IsDefFun α S U f → ∀ p ∈ S ∩ U,
       (∃ r > 0, IntegrableOn (hMeanCurv f) (S ∩ ball p r) σ) ∧
       ∃ C : ℝ≥0, ∃ rp > 0, ∀ r, 0 < r → r < rp →
         ∫⁻ x in S ∩ ball p r, ‖hMeanCurv f x‖ₑ ∂σ ≤ C * ENNReal.ofReal r) ∧
    (∀ U f, IsDefFun α S U f →
       LocBVOn S U (hNormal f) ∧
       (LocW11On S U (hNormal f) ↔ μH[1] (charSet α S ∩ U) = 0)) :=
  ⟨theorem_1_1_a α hα₀ hα₁ S hS σ hσ, theorem_1_1_b α hα₀ hα₁ S hS⟩

/-- Sanity check, Example 8.1: `b = x` (`h = 0`) satisfies `NFHyp`-type hypotheses, `E = ℝ`. -/
example : Eset (fun z : P2 => z.1) = univ := by ext y; simp [Eset, hh]

end HeisenbergCurv
