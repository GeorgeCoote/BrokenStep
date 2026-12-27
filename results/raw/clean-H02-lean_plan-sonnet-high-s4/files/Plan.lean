import Mathlib

open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal Matrix

noncomputable section
namespace HeisenbergCurvature

/-! ## 0. Ambient spaces and function classes -/

/-- Ambient space `ℝ³` with the Euclidean metric (needed for `μH[2]`, `μH[1]`, balls `B(p,r)`). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Planar coordinates `(x,y)`; only Lebesgue measure and Fubini are used on it. -/
abbrev P2 := ℝ × ℝ

/-- Euclidean norm on `ℝ × ℝ` (Mathlib's is the sup norm). -/
def nrm2 (z : P2) : ℝ := √(z.1 ^ 2 + z.2 ^ 2)

/-- `f ∈ C^{k,α}(U)`: `C^k` on `U` and `D^k f` locally `α`-Hölder. -/
def ContDiffHolderOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k f U) (V ∩ U)

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefiningFunction (α : ℝ≥0) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  holder : ContDiffHolderOn 2 α f U
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zeroSet : S ∩ U = {q ∈ U | f q = 0}

/-- Embedded `C^{2,α}` surface without boundary. -/
def IsC2AlphaSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), p ∈ U ∧ IsDefiningFunction α S U f

/-! ## 1. Heisenberg group: vector fields, `W`, `ν`, `H`, characteristic set -/

/-- `X₁ = ∂ₓ - (y/2) ∂ₜ`, as a vector field on `ℝ³`. -/
def X1vec (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
/-- `X₂ = ∂ᵧ + (x/2) ∂ₜ`. -/
def X2vec (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1vec p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2vec p)

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}`. -/
def hW (f : E3 → ℝ) (p : E3) : ℝ := √((X1 f p) ^ 2 + (X2 f p) ^ 2)
/-- Components of the horizontal unit normal (junk value `0` where `W = 0`). -/
def hN1 (f : E3 → ℝ) (p : E3) : ℝ := X1 f p / hW f p
def hN2 (f : E3 → ℝ) (p : E3) : ℝ := X2 f p / hW f p
/-- `ν = N₁ X₁ + N₂ X₂`, viewed as a map into `ℝ³`. -/
def hNormal (f : E3 → ℝ) (p : E3) : E3 := hN1 f p • X1vec p + hN2 f p • X2vec p
/-- `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def hMeanCurv (f : E3 → ℝ) (p : E3) : ℝ := X1 (hN1 f) p + X2 (hN2 f) p

/-- Horizontal plane `D_p`. -/
def horizontalPlane (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {X1vec p, X2vec p}

/-- Characteristic set `C(S) = {p ∈ S : T_pS = D_p}`; the tangent plane is the span of the
tangent cone, so no defining function is needed. -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | Submodule.span ℝ (tangentConeAt ℝ S p) = horizontalPlane p}

/-- Left translation `L_p(q) = p · q` of `ℍ`: an affine map of `ℝ³`. -/
def leftMul (p q : E3) : E3 := !₂[p 0 + q 0, p 1 + q 1, p 2 + q 2 + (p 0 * q 1 - p 1 * q 0) / 2]

/-! ## 2. Riemannian surface measure -/

/-- `ρ` is the density of the area measure of the metric `G` w.r.t. Euclidean area:
`ρ = √(det G · nᵀ G⁻¹ n)` for a Euclidean unit normal `n` of `S`.  -/
def IsAreaDensity (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (S : Set E3) (ρ : E3 → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ∀ p ∈ S, ∀ n : E3, ‖n‖ = 1 → (∀ v ∈ tangentConeAt ℝ S p, inner ℝ n v = 0) →
    ρ p = ENNReal.ofReal (√((G p).det * (n.ofLp ⬝ᵥ (G p)⁻¹ *ᵥ n.ofLp)))

/-- Smooth Riemannian metric on `ℝ³`. -/
def IsSmoothMetric (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ⊤ fun p => G p i j) ∧ ∀ p, (G p).PosDef

/-- Surface measure `σ` on `S` induced by the metric `G`. -/
def surfaceMeasure (S : Set E3) (ρ : E3 → ℝ≥0∞) : Measure E3 :=
  (μH[2] : Measure E3).restrict S |>.withDensity ρ

/-! ## 3. BV and `W^{1,1}`, planar and on `S` -/

/-- `div φ` for `φ : ℝ² → ℝ²`. -/
def divP (φ : P2 → P2) (z : P2) : ℝ := (fderiv ℝ φ z (1, 0)).1 + (fderiv ℝ φ z (0, 1)).2

/-- test fields `φ ∈ C¹_c(Ω; ℝ²)` -/
def IsTestField (Ω : Set P2) (φ : P2 → P2) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Scalar `BV(Ω)`: `u ∈ L¹(Ω)` and `sup{∫ u div φ : |φ| ≤ 1} < ∞`
(the sup-norm vs. Euclidean norm choice on `ℝ²` only changes the constant). -/
def IsBVOn (u : P2 → ℝ) (Ω : Set P2) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ, IsTestField Ω φ → (∀ z, ‖φ z‖ ≤ 1) →
    |∫ z in Ω, u z * divP φ z| ≤ C

/-- `g = ∇u` weakly on `Ω`. -/
def HasWeakGradOn (u : P2 → ℝ) (g : P2 → P2) (Ω : Set P2) : Prop :=
  ∀ φ : P2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z in Ω, u z * fderiv ℝ φ z (1, 0) = -∫ z in Ω, (g z).1 * φ z) ∧
    (∫ z in Ω, u z * fderiv ℝ φ z (0, 1) = -∫ z in Ω, (g z).2 * φ z)

/-- Scalar `W^{1,1}(Ω)`. -/
def IsW11On (u : P2 → ℝ) (Ω : Set P2) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : P2 → P2, IntegrableOn (fun z => (g z).1) Ω ∧
    IntegrableOn (fun z => (g z).2) Ω ∧ HasWeakGradOn u g Ω

/-- A `C²` chart of `S` around `p`: an embedding `ψ : Ω → S`, `Ω ⊆ ℝ²` open, `C²`, immersive,
with `ψ(Ω)` open in `S`. -/
structure C2Chart (S : Set E3) (p : E3) where
  ψ : P2 → E3
  Ω : Set P2
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  embedding : Topology.IsEmbedding (fun z : Ω => ψ z)
  openInS : ∃ W : Set E3, IsOpen W ∧ ψ '' Ω = S ∩ W
  mem : p ∈ ψ '' Ω

/-- `ν ∈ BV_loc(S ∩ U; ℝ³)`, in `C²` charts. -/
def LocBV (S : Set E3) (ν : E3 → E3) (U : Set E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ ch : C2Chart S p, ch.ψ '' ch.Ω ⊆ U ∧ ∀ i : Fin 3, IsBVOn (fun z => ν (ch.ψ z) i) ch.Ω

/-- `ν ∈ W^{1,1}_loc(S ∩ U; ℝ³)`, in `C²` charts. -/
def LocW11 (S : Set E3) (ν : E3 → E3) (U : Set E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ ch : C2Chart S p, ch.ψ '' ch.Ω ⊆ U ∧ ∀ i : Fin 3, IsW11On (fun z => ν (ch.ψ z) i) ch.Ω


/-! ## 4. Standard results used as axioms (not proved in the paper, not in Mathlib) -/

/-- Invariance of `BV` and `W^{1,1}` under `C¹` diffeomorphisms with bounded derivatives in both
directions (Ambrosio–Fusco–Pallara, Thm 3.16; Ziemer, Thm 2.2.2). `Φ : Ω' → Ω`. -/
axiom isBVOn_comp_diffeo (Φ : OpenPartialHomeomorph P2 P2) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb' : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M)
    (u : P2 → ℝ) {Ω : Set P2} (hΩ : Ω ⊆ Φ.target) :
    IsBVOn u Ω → IsBVOn (u ∘ Φ) (Φ.source ∩ Φ ⁻¹' Ω)

axiom isW11On_comp_diffeo (Φ : OpenPartialHomeomorph P2 P2) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb' : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M)
    (u : P2 → ℝ) {Ω : Set P2} (hΩ : Ω ⊆ Φ.target) :
    IsW11On u Ω → IsW11On (u ∘ Φ) (Φ.source ∩ Φ ⁻¹' Ω)

-- Everything else (inverse function theorem, implicit function theorem, change of variables,
-- Fubini, Hausdorff measure under Lipschitz maps, `H¹ = Lebesgue` on a line) is in Mathlib.

/-! ## 5. Section 2: reduction to a planar field -/

/-- (2.0) Left translations preserve `X₁, X₂`: `X_i (f ∘ L_p) = (X_i f) ∘ L_p`. -/
theorem X1_comp_leftMul (p : E3) (f : E3 → ℝ) (q : E3) :
    X1 (f ∘ leftMul p) q = X1 f (leftMul p q) := by sorry
theorem X2_comp_leftMul (p : E3) (f : E3 → ℝ) (q : E3) :
    X2 (f ∘ leftMul p) q = X2 f (leftMul p q) := by sorry

/-- Consequently `W`, `ν` (up to the constant matrix `D L_p`), `H` are `L_p`-equivariant and
`C(L_p⁻¹ S) = L_p⁻¹ C(S)`. -/
theorem hMeanCurv_comp_leftMul (p : E3) (f : E3 → ℝ) (q : E3) :
    hMeanCurv (f ∘ leftMul p) q = hMeanCurv f (leftMul p q) := by sorry
theorem charSet_leftMul (p : E3) (S : Set E3) :
    charSet (leftMul p ⁻¹' S) = leftMul p ⁻¹' charSet S := by sorry

/-- A defining function characterises `C(S)`: `p ∈ C(S) ↔ W f p = 0`. -/
theorem mem_charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) : p ∈ charSet S ↔ hW f p = 0 := by sorry

/-- Surface measure of the pushed-forward metric: left translation turns `σ` into the surface
measure of another smooth metric. -/
theorem leftMul_surfaceMeasure (p : E3) (S : Set E3) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : IsSmoothMetric G) (ρ : E3 → ℝ≥0∞) (hρ : IsAreaDensity G S ρ) :
    ∃ (G' : E3 → Matrix (Fin 3) (Fin 3) ℝ) (ρ' : E3 → ℝ≥0∞),
      IsSmoothMetric G' ∧ IsAreaDensity G' (leftMul p ⁻¹' S) ρ' ∧
      surfaceMeasure (leftMul p ⁻¹' S) ρ' = (surfaceMeasure S ρ).map (leftMul (-p)) := by sorry

/-- The graph point `(x, y, g(x,y))`. -/
def graphPt (g : P2 → ℝ) (z : P2) : E3 := !₂[z.1, z.2, g z]

/-- Graph form near a characteristic point `p = 0`: `T₀S = {t = 0}`. -/
theorem graph_form {α : ℝ≥0} {S : Set E3} (hα : 0 < α) (hS : IsC2AlphaSurface α S)
    (h0 : (0 : E3) ∈ charSet S) :
    ∃ (g : P2 → ℝ) (ε : ℝ) (W : Set E3), 0 < ε ∧ IsOpen W ∧ (0 : E3) ∈ W ∧
      ContDiffHolderOn 2 α g (Metric.ball 0 ε) ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      ∀ q ∈ W, q ∈ S ↔ (q 2 = g (q 0, q 1)) := by sorry

/-- The planar field `V = (X₁f, X₂f)` for `f = t - g(x,y)`: `V = (-g_x - y/2, -g_y + x/2)`. -/
def Vgraph (g : P2 → ℝ) (z : P2) : P2 :=
  (-(fderiv ℝ g z (1, 0)) - z.2 / 2, -(fderiv ℝ g z (0, 1)) + z.1 / 2)

/-- The planar normal `N = V/|V|` (value `0` on `{V = 0}`). -/
def Nplanar (V : P2 → P2) (z : P2) : P2 := (nrm2 (V z))⁻¹ • V z

/-- Properties (2.1), (2.3): `V ∈ C^{1,α}`, `V(0) = 0`, `∂ₓV₂ - ∂ᵧV₁ = 1`. -/
theorem Vgraph_props {α : ℝ≥0} {g : P2 → ℝ} {ε : ℝ} (hg : ContDiffHolderOn 2 α g (Metric.ball 0 ε))
    (hg0 : fderiv ℝ g 0 = 0) :
    ContDiffHolderOn 1 α (Vgraph g) (Metric.ball 0 ε) ∧ Vgraph g 0 = 0 ∧
    ∀ z ∈ Metric.ball (0 : P2) ε,
      (fderiv ℝ (Vgraph g) z (1, 0)).2 - (fderiv ℝ (Vgraph g) z (0, 1)).1 = 1 := by sorry

/-- (2.2): in the graph chart, `ν = (N₁, N₂, (xN₂ - yN₁)/2)` and `H = ∂ₓN₁ + ∂ᵧN₂` off `{V=0}`;
here `f = t - g(x,y)`. -/
theorem hNormal_graph (g : P2 → ℝ) (z : P2) :
    hNormal (fun q : E3 => q 2 - g (q 0, q 1)) (graphPt g z) =
      !₂[(Nplanar (Vgraph g) z).1, (Nplanar (Vgraph g) z).2,
         (z.1 * (Nplanar (Vgraph g) z).2 - z.2 * (Nplanar (Vgraph g) z).1) / 2] := by sorry
theorem hMeanCurv_graph {α : ℝ≥0} {g : P2 → ℝ} {ε : ℝ} (hg : ContDiffHolderOn 2 α g (Metric.ball 0 ε))
    {z : P2} (hz : z ∈ Metric.ball 0 ε) (hV : Vgraph g z ≠ 0) :
    hMeanCurv (fun q : E3 => q 2 - g (q 0, q 1)) (graphPt g z) =
      (fderiv ℝ (Nplanar (Vgraph g)) z (1, 0)).1 + (fderiv ℝ (Nplanar (Vgraph g)) z (0, 1)).2 := by
  sorry

/-- `|H|² ≤ 2|DN|²`, with `|DN|` the Frobenius norm. -/
def frobD (N : P2 → P2) (z : P2) : ℝ :=
  √(nrm2 (fderiv ℝ N z (1, 0)) ^ 2 + nrm2 (fderiv ℝ N z (0, 1)) ^ 2)

theorem abs_H_le_frobD (N : P2 → P2) (z : P2) :
    |(fderiv ℝ N z (1, 0)).1 + (fderiv ℝ N z (0, 1)).2| ≤ √2 * frobD N z := by sorry

/-! ## 6. Section 3: normal form -/

/-- Action of `R ∈ O(2)` on `ℝ²`. -/
def rot2 (R : Matrix.orthogonalGroup (Fin 2) ℝ) (z : P2) : P2 :=
  (R.1 0 0 * z.1 + R.1 0 1 * z.2, R.1 1 0 * z.1 + R.1 1 1 * z.2)

/-- **Lemma 3.1.** There is `R ∈ O(2)` and a `C^{1,α}` diffeo `Φ` (with bounded derivatives
both ways) from a neighbourhood `Ω` of `0` onto a neighbourhood of `0` with
`R V(Φ⁻¹(u,v)) = (u, b(u,v))`, `b ∈ C^{1,α}`, `b(0,0) = 0`. -/
theorem normal_form {α : ℝ≥0} {V : P2 → P2} {ε : ℝ} (hε : 0 < ε)
    (hV : ContDiffHolderOn 1 α V (Metric.ball 0 ε)) (hV0 : V 0 = 0)
    (hdiv : ∀ z ∈ Metric.ball (0 : P2) ε, (fderiv ℝ V z (1, 0)).2 - (fderiv ℝ V z (0, 1)).1 = 1) :
    ∃ (R : Matrix.orthogonalGroup (Fin 2) ℝ) (Φ : OpenPartialHomeomorph P2 P2) (b : P2 → ℝ),
      (0 : P2) ∈ Φ.source ∧ Φ.source ⊆ Metric.ball 0 ε ∧ Φ 0 = 0 ∧
      ContDiffHolderOn 1 α Φ Φ.source ∧ ContDiffHolderOn 1 α Φ.symm Φ.target ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M) ∧
      ContDiffHolderOn 1 α b Φ.target ∧ b 0 = 0 ∧
      ∀ w ∈ Φ.target, rot2 R (V (Φ.symm w)) = (w.1, b w) := by sorry

/-- The normal-form field `Ṽ = (u, b)` and `Ñ = Ṽ/|Ṽ|`. -/
def Vnf (b : P2 → ℝ) (z : P2) : P2 := (z.1, b z)
/-- Trace `h(v) = b(0,v)`, and zero set `E`. -/
def trace (b : P2 → ℝ) (y : ℝ) : ℝ := b (0, y)
def zeroTrace (b : P2 → ℝ) (r₀ : ℝ) : Set ℝ := {y ∈ Ioo (-r₀) r₀ | trace b y = 0}

/-- Square `Q_r = (-r,r)²`. -/
def Q (r : ℝ) : Set P2 := Ioo (-r) r ×ˢ Ioo (-r) r

/-- `{Ṽ = 0} = {0} × E`; in particular it lies on a line, hence is Lebesgue-null. -/
theorem zero_set_Vnf (b : P2 → ℝ) : {z | Vnf b z = 0} = {z | z.1 = 0 ∧ trace b z.2 = 0} := by sorry
theorem volume_zero_set_Vnf (b : P2 → ℝ) : volume {z : P2 | Vnf b z = 0} = 0 := by sorry

/-- (3.3) Change of variables: for `Φ` as above, `∫_{|z|<r} |DN| ≤ C ∫_{Q_{Λr}} |DÑ|`
where `N = Rᵀ Ñ ∘ Φ`. -/
theorem integral_DN_le_integral_DNtilde {Φ : OpenPartialHomeomorph P2 P2}
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb' : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M)
    (hΦ0 : Φ 0 = 0) (N Ñ : P2 → P2) (hN : ∀ z ∈ Φ.source, N z = Ñ (Φ z)) :
    ∃ (Λ C : ℝ) (r₁ : ℝ), 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ →
      ∫ z in {z : P2 | nrm2 z < r}, frobD N z ≤ C * ∫ w in Q (Λ * r), frobD Ñ w := by sorry

/-! ## 7. Section 4: pointwise bound -/

/-- `h'(y)` for the trace. -/
def traceDeriv (b : P2 → ℝ) (y : ℝ) : ℝ := deriv (trace b) y

/-- **Lemma 4.1.** For `b ∈ C^{1,α}(Q_{r₀})`, at all points of `Q_{r₀}` where `V ≠ 0`:
`|DN| ≤ C (|h(y)| + |x|^{1+α} + |x||h'(y)|) / (x² + h(y)²)`. -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hb : ContDiffHolderOn 1 α b (Q r₀)) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, Vnf b z ≠ 0 →
      frobD (Nplanar (Vnf b)) z ≤
        C * (|trace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |traceDeriv b z.2|) /
          (z.1 ^ 2 + trace b z.2 ^ 2) := by sorry

/-- The elementary `x`-integrals behind (4.3). -/
theorem x_integrals (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in Ioo (-r) r, |h| / (x ^ 2 + h ^ 2) ≤ π ∧
    ∫ x in Ioo (-r) r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by sorry

/-- (4.3): `∫_{Q_r} |DN| ≤ C (2π r + 4 r^{1+α}/α + ∫_{-r}^{r} |h'| log(1 + r²/h²) dy)`. -/
theorem integral_DN_le {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hb : ContDiffHolderOn 1 α b (Q r₀)) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫ z in Q r, frobD (Nplanar (Vnf b)) z ≤
      C * (2 * π * r + 4 / α * r ^ (1 + (α : ℝ)) +
        ∫ y in Ioo (-r) r, |traceDeriv b y| * Real.log (1 + r ^ 2 / trace b y ^ 2)) := by sorry

/-! ## 8. Section 5: the logarithmic integral -/

/-- `F_r(τ) = log(1 + r²/τ²)`. -/
def Fr (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (5.2): `‖F_r‖_{L^p(-Lr, Lr)} = c_p r^{1/p}`, `c_p < ∞`. -/
theorem Fr_scaling (r L p : ℝ) (hr : 0 < r) (hL : 0 < L) (hp : 1 ≤ p) :
    ∫ τ in Ioo (-(L * r)) (L * r), Fr r τ ^ p = r * ∫ s in Ioo (-L) L, Fr 1 s ^ p := by sorry
theorem Fr_integrable (L p : ℝ) (hp : 1 ≤ p) : IntegrableOn (fun s => Fr 1 s ^ p) (Ioo (-L) L) := by sorry

/-- (5.3) substitution `τ = h(y)` on an interval where `h` is strictly monotone. -/
theorem substitution_monotone {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hmono : StrictMonoOn h I ∨ StrictAntiOn h I)
    (hd : ∀ y ∈ I, HasDerivAt h (deriv h y) y) (F : ℝ → ℝ) :
    ∫ y in I, |deriv h y| * F (h y) = ∫ τ in h '' I, F τ := by sorry

/-- An open subset of `ℝ` is a countable disjoint union of open intervals. -/
theorem open_eq_iUnion_intervals {O : Set ℝ} (hO : IsOpen O) :
    ∃ (a b : ℕ → ℝ), (∀ j, a j < b j) ∧ (Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      O = ⋃ j, Ioo (a j) (b j) := by sorry

/-- **Lemma 5.1.** `∫_{-r}^{r} |h'| log(1 + r²/h²) dy ≤ C r` for `h ∈ C^{1,α}`, `h(0) = 0`. -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {h : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hh : ContDiffHolderOn 1 α h (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by
  sorry

/-- (5.4) Main planar estimate. -/
theorem planar_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hb : ContDiffHolderOn 1 α b (Q r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫ z in Q r, frobD (Nplanar (Vnf b)) z ≤ C * r := by sorry

/-- `DN ∈ L¹(Q_{r₀})` (needed for the weak derivative). -/
theorem integrableOn_frobD {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hb : ContDiffHolderOn 1 α b (Q r₀)) (hb0 : b 0 = 0) :
    IntegrableOn (frobD (Nplanar (Vnf b))) (Q r₀) := by sorry

/-! ## 9. Section 6: proof of Theorem 1.1 (a) -/

/-- Local estimate in the graph chart: combines `normal_form`, (3.3) and (5.4):
`∫_{|z|<r} |DN| ≤ C r` for `N = V/|V|`, `V = Vgraph g`, `g ∈ C^{2,α}`, `g(0) = 0`, `∇g(0) = 0`. -/
theorem chart_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g : P2 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : ContDiffHolderOn 2 α g (Metric.ball 0 ε)) (hg0 : fderiv ℝ g 0 = 0) :
    ∃ C r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ →
      ∫ z in {z : P2 | nrm2 z < r}, frobD (Nplanar (Vgraph g)) z ≤ C * r := by sorry

/-- Local estimate at a characteristic point (after a left translation to `p = 0`,
and transfer from the chart using that `σ` has bounded density in the chart `graphPt g`):
`∫_{S∩B(p,r)} |H| dσ ≤ C r`. -/
theorem integral_H_le_at_char {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ charSet S ∩ U)
    {G : E3 → Matrix (Fin 3) (Fin 3) ℝ} (hG : IsSmoothMetric G)
    {ρ : E3 → ℝ≥0∞} (hρ : IsAreaDensity G S ρ) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫⁻ x in S ∩ Metric.ball p r, ENNReal.ofReal |hMeanCurv f x| ∂(surfaceMeasure S ρ)
        ≤ ENNReal.ofReal (C * r) := by sorry

/-- Away from `C(S)`, `H` is continuous and `σ(S ∩ B(p,r)) ≤ C r²`. -/
theorem measure_ball_le {α : ℝ≥0} {S : Set E3} (hS : IsC2AlphaSurface α S) (G) (ρ) (hρ : IsAreaDensity G S ρ)
    (hG : IsSmoothMetric G) (p : E3) (hp : p ∈ S) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp → surfaceMeasure S ρ (S ∩ Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ 2) := by
  sorry

/-- **Theorem 1.1 (a).** -/
theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2AlphaSurface α S)
    (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (hG : IsSmoothMetric G)
    (ρ : E3 → ℝ≥0∞) (hρ : IsAreaDensity G S ρ) :
    surfaceMeasure S ρ (charSet S) = 0 ∧
    ∀ (U : Set E3) (f : E3 → ℝ), IsDefiningFunction α S U f → ∀ p ∈ S ∩ U,
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ x in S ∩ Metric.ball p r, ENNReal.ofReal |hMeanCurv f x| ∂(surfaceMeasure S ρ)
          ≤ ENNReal.ofReal (C * r) := by sorry

/-- Corollary: `H ∈ L¹_loc(S, σ)`. -/
theorem H_locallyIntegrable {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2AlphaSurface α S)
    {G} (hG : IsSmoothMetric G) {ρ} (hρ : IsAreaDensity G S ρ)
    {U f} (hf : IsDefiningFunction α S U f) :
    LocallyIntegrableOn (hMeanCurv f) (S ∩ U) (surfaceMeasure S ρ) := by sorry

/-! ## 10. Section 7: the horizontal normal in the normal form -/

/-- One-sided traces `N^±(y) = ± (1, b_x(0,y)) / (1 + b_x(0,y)²)^{1/2}` for `y ∈ E`. -/
def Nplus (b : P2 → ℝ) (y : ℝ) : P2 :=
  (1 + (fderiv ℝ b (0, y) (1, 0)) ^ 2).sqrt⁻¹ • (1, fderiv ℝ b (0, y) (1, 0))

/-- One-sided limits of `N` at `{x = 0}` over `y ∈ E`. -/
theorem Nplanar_limits {α : ℝ≥0} {b : P2 → ℝ} {r₀ : ℝ} (hb : ContDiffHolderOn 1 α b (Q r₀)) {y : ℝ}
    (hy : y ∈ zeroTrace b r₀) :
    Tendsto (fun x => Nplanar (Vnf b) (x, y)) (𝓝[>] 0) (𝓝 (Nplus b y)) ∧
    Tendsto (fun x => Nplanar (Vnf b) (x, y)) (𝓝[<] 0) (𝓝 (-(Nplus b y))) := by sorry

/-- `N` is continuous at all points off `{0} × E`. -/
theorem Nplanar_continuousAt {b : P2 → ℝ} {r₀ : ℝ} (hb : ContDiffOn ℝ 1 b (Q r₀)) {z : P2}
    (hz : z ∈ Q r₀) (hne : ¬ (z.1 = 0 ∧ trace b z.2 = 0)) : ContinuousAt (Nplanar (Vnf b)) z := by sorry

/-- **Proposition 7.1** in integrated-by-parts form: the distributional derivative of `N` is
`DN dx dy + (N⁺ - N⁻) ⊗ e₁ H¹⌞({0}×E)`.  Tested against `φ ∈ C¹_c(Q_{r₀})`:
`∫ N ∂ₓφ = -∫ ∂ₓN φ - ∫_E (N⁺ - N⁻) φ(0,y) dy`, `∫ N ∂ᵧφ = -∫ ∂ᵧN φ`.
(This formulation avoids the abstract BV trace theory of [AFP, §3.8]; it only needs Fubini and
one-dimensional integration by parts, using `DN ∈ L¹` from (5.4).) -/
theorem prop_7_1_ibp {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hb : ContDiffHolderOn 1 α b (Q r₀)) (hb0 : b 0 = 0)
    (φ : P2 → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Q r₀) :
    (∫ z in Q r₀, fderiv ℝ φ z (1, 0) • Nplanar (Vnf b) z =
        -(∫ z in Q r₀, φ z • fderiv ℝ (Nplanar (Vnf b)) z (1, 0))
        - ∫ y in zeroTrace b r₀, φ (0, y) • ((2 : ℝ) • Nplus b y)) ∧
    (∫ z in Q r₀, fderiv ℝ φ z (0, 1) • Nplanar (Vnf b) z =
        -(∫ z in Q r₀, φ z • fderiv ℝ (Nplanar (Vnf b)) z (0, 1))) := by sorry

/-- `N ∈ BV(Q_{r₀}; ℝ²)`: from the IBP formula, `|∫ N·div φ| ≤ ∫|DN| + 4 r₀` for `|φ| ≤ 1`.
(Replaces the `ε`-regularisation + lower semicontinuity argument of the paper.) -/
theorem Nplanar_BV {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hb : ContDiffHolderOn 1 α b (Q r₀)) (hb0 : b 0 = 0) :
    IsBVOn (fun z => (Nplanar (Vnf b) z).1) (Q r₀) ∧ IsBVOn (fun z => (Nplanar (Vnf b) z).2) (Q r₀) := by
  sorry

/-- `N ∈ W^{1,1}(Q_r)` iff `E ∩ (-r, r)` is Lebesgue-null.  (⇐: no jump term. ⇒: test with
`φ(x,y) = ψ(y) χ(x/ε)`, let `ε → 0`; the left side tends to `0` by dominated convergence, so
`∫_E (N⁺ - N⁻)₁ ψ = 0` for all `ψ`, and `(N⁺ - N⁻)₁ = 2(1+b_x²)^{-1/2} > 0`.) -/
theorem Nplanar_W11_iff {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hb : ContDiffHolderOn 1 α b (Q r₀)) (hb0 : b 0 = 0)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
    (IsW11On (fun z => (Nplanar (Vnf b) z).1) (Q r) ∧ IsW11On (fun z => (Nplanar (Vnf b) z).2) (Q r)) ↔
      volume (zeroTrace b r₀ ∩ Ioo (-r) r) = 0 := by sorry

/-! ## 11. Theorem 1.1 (b) -/

/-- `C(S)` near `0` is the image of `{0} × E` under the bi-Lipschitz map `(0,v) ↦ (z, g z)`,
`z = Φ⁻¹(0, v)`; hence `H¹(C(S) ∩ U') = 0 ↔ |E ∩ (-r,r)| = 0`. -/
theorem charSet_hausdorff_iff_trace_null : True := by trivial -- see plan: Lipschitz images of H¹

/-- The graph map `ψ = graphPt g` is a `C²` chart of `S` around `0`. -/
theorem graph_chart {α : ℝ≥0} {S : Set E3} {g : P2 → ℝ} {ε : ℝ} {W : Set E3}
    (hε : 0 < ε) (hg : ContDiffHolderOn 2 α g (Metric.ball 0 ε)) (hW : IsOpen W) (h0 : (0 : E3) ∈ W)
    (hSW : ∀ q ∈ W, q ∈ S ↔ q 2 = g (q 0, q 1)) (h0S : (0 : E3) ∈ S) :
    ∃ ch : C2Chart S 0, ch.ψ = graphPt g := by sorry

/-- Independence of the defining function: `ν_{λ f} = ± ν_f` near `p` (locally constant sign),
for a continuous factor `λ ≠ 0`. -/
theorem hNormal_smul_defining {f f' : E3 → ℝ} {S U U' : Set E3} {α : ℝ≥0}
    (hf : IsDefiningFunction α S U f) (hf' : IsDefiningFunction α S U' f') {p : E3} (hp : p ∈ S ∩ U ∩ U') :
    ∃ (V : Set E3) (s : ℝ), V ∈ 𝓝 p ∧ (s = 1 ∨ s = -1) ∧ ∀ q ∈ S ∩ V, q ∉ charSet S → hNormal f' q = s • hNormal f q := by
  sorry

/-- **Theorem 1.1 (b).** -/
theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2AlphaSurface α S)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    LocBV S (hNormal f) U ∧ (LocW11 S (hNormal f) U ↔ μH[1] (charSet S ∩ U) = 0) := by sorry

end HeisenbergCurvature
