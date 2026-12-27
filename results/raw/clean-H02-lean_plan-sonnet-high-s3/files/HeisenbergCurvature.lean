import Mathlib

/-!
# Horizontal mean curvature near characteristic points in the Heisenberg group

Formalisation skeleton for Theorem 1.1 of the paper
"Horizontal mean curvature and the horizontal normal near characteristic points
in the Heisenberg group".

Every `sorry` is a statement to be proved; every `axiom` is a *standard* fact that is not in
Mathlib and is not proved in the paper (all of them about BV / Sobolev functions).
The file compiles (with warnings about `sorry`).

Section map (paper section in brackets):
  0. basic notation, Hölder classes
  1. Heisenberg group, ν, H, characteristic set, surface measure         [§1, §2]
  2. planar calculus, BV and W^{1,1}, standard axioms
  3. reduction to a planar field                                         [§2]
  4. normal form                                                         [§3]
  5. pointwise bound                                                     [§4]
  6. logarithmic integral                                                [§5]
  7. main integral estimate                                              [§4–5]
  8. proof of 1.1 (a)                                                    [§6]
  9. BV structure of N, proof of 1.1 (b)                                 [§7]
 10. examples                                                            [§8]
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff

noncomputable section
namespace HeisenbergCurv

/-! ## 0. Notation and Hölder classes -/

/-- `f` is of class `C^{k,α}` on `U`: `C^k`, and the `k`-th derivative is Hölder-`α`
on every compact subset (the paper's `C^{k,α}` means this local notion). -/
def IsCkα {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) K

/-- The plane `ℝ²`, with coordinates `(x, y)`; we use `ℝ × ℝ` so that Fubini applies directly.
Euclidean norms are written out by hand (`nrm2`), as the product norm is the sup norm. -/
abbrev Pl := ℝ × ℝ

def nrm2 (v : Pl) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- The open square `Q_r = (-r, r)²`. -/
def Q (r : ℝ) : Set Pl := Ioo (-r) r ×ˢ Ioo (-r) r

/-- The open Euclidean disc `{|z| < r}`. -/
def disc (r : ℝ) : Set Pl := {z | nrm2 z < r}

/-- Partial derivatives, Jacobian (Frobenius) norm and divergence of planar maps. -/
def pdx (F : Pl → ℝ) (z : Pl) : ℝ := fderiv ℝ F z (1, 0)
def pdy (F : Pl → ℝ) (z : Pl) : ℝ := fderiv ℝ F z (0, 1)

/-- `|DN|` (Frobenius norm). -/
def jacNorm (N : Pl → Pl) (z : Pl) : ℝ :=
  Real.sqrt (pdx (fun w => (N w).1) z ^ 2 + pdy (fun w => (N w).1) z ^ 2 +
             pdx (fun w => (N w).2) z ^ 2 + pdy (fun w => (N w).2) z ^ 2)

/-- `div N = ∂x N₁ + ∂y N₂`. -/
def divPl (N : Pl → Pl) (z : Pl) : ℝ :=
  pdx (fun w => (N w).1) z + pdy (fun w => (N w).2) z

/-- `N = V / |V|` (value `0` where `V = 0`, a null set in all applications). -/
def unitField (V : Pl → Pl) : Pl → Pl := fun z => (nrm2 (V z))⁻¹ • V z

/-- A linear map of the plane is orthogonal for the Euclidean norm. -/
def IsOrth2 (R : Pl →L[ℝ] Pl) : Prop := ∀ v, nrm2 (R v) = nrm2 v

/-! ## 1. The Heisenberg group, ν, H, characteristic set, surface measure -/

/-- `ℝ³` with its Euclidean structure (balls `B(p,r)`, Hausdorff measure `ℋ¹`). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vector fields `X₁ = ∂x - (y/2)∂t`, `X₂ = ∂y + (x/2)∂t`, as vectors at `p`. -/
def vX1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def vX2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (vX1 p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (vX2 p)

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}`. -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal unit normal `ν = (X₁f X₁ + X₂f X₂)/W`, as a vector of `ℝ³`
(value `0` on `{W = 0}` by the convention `0⁻¹ = 0`). -/
def hnormal (f : E3 → ℝ) (p : E3) : E3 := (Wf f p)⁻¹ • (X1 f p • vX1 p + X2 f p • vX2 p)

/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / Wf f q) p + X2 (fun q => X2 f q / Wf f q) p

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
def IsDefiningFunction (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop :=
  IsOpen U ∧ IsCkα 2 α f U ∧ (∀ q ∈ S ∩ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- `S` is an embedded `C^{2,α}` surface without boundary (locally a regular zero set). -/
def IsC2αSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

/-- The horizontal plane `D_p = span{X₁(p), X₂(p)}`. -/
def horizPlane (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {vX1 p, vX2 p}

/-- Characteristic set: `T_pS = D_p` (tangent plane = tangent cone). -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | tangentConeAt ℝ S p = (horizPlane p : Set E3)}

/-- A smooth Riemannian metric on `ℝ³`. -/
structure SmoothMetric where
  g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  smooth : ContDiff ℝ ∞ g
  symm : ∀ p v w, g p v w = g p w v
  posdef : ∀ p v, v ≠ 0 → 0 < g p v v

/-- Riemannian area density `√det(Dγᵀ g Dγ)` of a parametrisation `γ : ℝ² → ℝ³`. -/
def areaDensity (G : SmoothMetric) (γ : Pl → E3) (z : Pl) : ℝ :=
  Real.sqrt (G.g (γ z) (fderiv ℝ γ z (1, 0)) (fderiv ℝ γ z (1, 0)) *
             G.g (γ z) (fderiv ℝ γ z (0, 1)) (fderiv ℝ γ z (0, 1)) -
             (G.g (γ z) (fderiv ℝ γ z (1, 0)) (fderiv ℝ γ z (0, 1))) ^ 2)

/-- `σ` is the surface measure induced on `S` by `G`: it lives on `S` and is given by the
area formula in every `C¹` parametrisation (this determines `σ` since `S` is second countable). -/
def IsSurfaceMeasure (G : SmoothMetric) (S : Set E3) (σ : Measure E3) : Prop :=
  σ Sᶜ = 0 ∧
  ∀ (Ω : Set Pl) (γ : Pl → E3), IsOpen Ω → ContDiffOn ℝ 1 γ Ω → InjOn γ Ω → γ '' Ω ⊆ S →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ γ z)) →
    ∀ A ⊆ Ω, MeasurableSet A → σ (γ '' A) = ∫⁻ z in A, ENNReal.ofReal (areaDensity G γ z)

/-! ## 2. BV and `W^{1,1}` in the plane, and the standard facts used -/

/-- Test field: `C¹`, compactly supported in `Ω`, `|φ| ≤ 1`. -/
def IsTestField (Ω : Set Pl) (φ : Pl → Pl) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ z, nrm2 (φ z) ≤ 1

/-- `u ∈ BV(Ω)` (scalar): `u ∈ L¹(Ω)` and `sup_φ ∫ u div φ < ∞`. -/
def IsBV (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ, IsTestField Ω φ → |∫ z in Ω, u z * divPl φ z| ≤ C

/-- `g` is the weak gradient of `u` on `Ω`. -/
def HasWeakGrad (Ω : Set Pl) (u : Pl → ℝ) (g : Pl → Pl) : Prop :=
  ∀ φ : Pl → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z in Ω, u z * pdx φ z = -∫ z in Ω, (g z).1 * φ z) ∧
    (∫ z in Ω, u z * pdy φ z = -∫ z in Ω, (g z).2 * φ z)

/-- `u ∈ W^{1,1}(Ω)`. -/
def IsW11 (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g, IntegrableOn g Ω ∧ HasWeakGrad Ω u g

/-- Local versions (`BV_loc`, `W^{1,1}_loc`), defined pointwise. -/
def IsBVloc (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ IsBV V u
def IsW11loc (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ IsW11 V u

/-- Vector-valued versions (componentwise). -/
def IsBVvec (Ω : Set Pl) (N : Pl → Pl) : Prop :=
  IsBV Ω (fun z => (N z).1) ∧ IsBV Ω (fun z => (N z).2)
def IsW11vec (Ω : Set Pl) (N : Pl → Pl) : Prop :=
  IsW11 Ω (fun z => (N z).1) ∧ IsW11 Ω (fun z => (N z).2)

/-- `Φ` is a `C¹` diffeomorphism between open sets. -/
def IsC1Diffeo (Φ : OpenPartialHomeomorph Pl Pl) : Prop :=
  ContDiffOn ℝ 1 Φ Φ.source ∧ ContDiffOn ℝ 1 Φ.symm Φ.target

/-! Standard facts about BV / Sobolev functions (Ambrosio–Fusco–Pallara Thm 3.16; Ziemer §2.2),
not in Mathlib and not proved in the paper. -/

/-- Invariance of `BV_loc` under `C¹` diffeomorphisms. -/
axiom isBVloc_comp {Φ : OpenPartialHomeomorph Pl Pl} (hΦ : IsC1Diffeo Φ) {u : Pl → ℝ}
    (hu : IsBVloc Φ.target u) : IsBVloc Φ.source (u ∘ Φ)

/-- Invariance of `W^{1,1}_loc` under `C¹` diffeomorphisms. -/
axiom isW11loc_comp {Φ : OpenPartialHomeomorph Pl Pl} (hΦ : IsC1Diffeo Φ) {u : Pl → ℝ}
    (hu : IsW11loc Φ.target u) : IsW11loc Φ.source (u ∘ Φ)

/-- Multiplication by a `C¹` function preserves `BV_loc` and `W^{1,1}_loc`
(elementary: Leibniz rule; could be proved instead of axiomatised). -/
axiom isBVloc_mul {Ω : Set Pl} {u ψ : Pl → ℝ} (hψ : ContDiff ℝ 1 ψ) (hu : IsBVloc Ω u) :
    IsBVloc Ω (fun z => ψ z * u z)
axiom isW11loc_mul {Ω : Set Pl} {u ψ : Pl → ℝ} (hψ : ContDiff ℝ 1 ψ) (hu : IsW11loc Ω u) :
    IsW11loc Ω (fun z => ψ z * u z)
axiom isBVloc_add {Ω : Set Pl} {u v : Pl → ℝ} (hu : IsBVloc Ω u) (hv : IsBVloc Ω v) :
    IsBVloc Ω (u + v)
axiom isW11loc_add {Ω : Set Pl} {u v : Pl → ℝ} (hu : IsW11loc Ω u) (hv : IsW11loc Ω v) :
    IsW11loc Ω (u + v)

/-- `C¹` functions on an open set are in `W^{1,1}_loc` (and hence `BV_loc`) there. -/
theorem isW11loc_of_contDiffOn {Ω : Set Pl} (hΩ : IsOpen Ω) {u : Pl → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) : IsW11loc Ω u := by
  -- local boundedness of u, Du; integration by parts
  -- `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`
  sorry

theorem isBVloc_of_isW11loc {Ω : Set Pl} {u : Pl → ℝ} (h : IsW11loc Ω u) : IsBVloc Ω u := by
  sorry

/-! ### Function spaces on a surface, through `C²` charts -/

/-- A `C²` chart of the surface piece `M ⊆ ℝ³` around `p`. -/
def IsChart (M : Set E3) (p : E3) (Ω : Set Pl) (γ : Pl → E3) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 γ Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ γ z)) ∧
  Topology.IsEmbedding (fun z : Ω => γ z) ∧ p ∈ γ '' Ω ∧ ∃ O, IsOpen O ∧ γ '' Ω = M ∩ O

/-- `u : M → ℝ³` is `BV_loc` / `W^{1,1}_loc` on the surface piece `M`, via local `C²` charts. -/
def IsBVlocOn (M : Set E3) (u : E3 → E3) : Prop :=
  ∀ p ∈ M, ∃ Ω γ, IsChart M p Ω γ ∧ ∀ i, IsBVloc Ω (fun z => u (γ z) i)
def IsW11locOn (M : Set E3) (u : E3 → E3) : Prop :=
  ∀ p ∈ M, ∃ Ω γ, IsChart M p Ω γ ∧ ∀ i, IsW11loc Ω (fun z => u (γ z) i)

/-- Chart independence (follows from the two axioms above, since chart changes are `C²`). -/
theorem isBVlocOn_iff_forall_chart {M : Set E3} {u : E3 → E3} :
    IsBVlocOn M u ↔ ∀ p ∈ M, ∀ Ω γ, IsChart M p Ω γ → ∀ i, IsBVloc Ω (fun z => u (γ z) i) := by
  sorry
theorem isW11locOn_iff_forall_chart {M : Set E3} {u : E3 → E3} :
    IsW11locOn M u ↔ ∀ p ∈ M, ∀ Ω γ, IsChart M p Ω γ → ∀ i, IsW11loc Ω (fun z => u (γ z) i) := by
  sorry

/-! ## 3. Left translations and reduction to a planar field  (paper §2) -/

/-- Left translation of the Heisenberg group, `(x,y,t)·(x',y',t') = (x+x', y+y', t+t'+(xy'-yx')/2)`;
an affine map of `ℝ³`. -/
def leftTr (a : E3) : E3 → E3 :=
  fun p => !₂[a 0 + p 0, a 1 + p 1, a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2]

theorem leftTr_isAffine (a : E3) : ∃ T : E3 ≃ᵃ[ℝ] E3, ⇑T = leftTr a := sorry

theorem X1_comp_leftTr (a : E3) (f : E3 → ℝ) (p : E3) :
    X1 (f ∘ leftTr a) p = X1 f (leftTr a p) := sorry
theorem X2_comp_leftTr (a : E3) (f : E3 → ℝ) (p : E3) :
    X2 (f ∘ leftTr a) p = X2 f (leftTr a p) := sorry

/-- `H` is invariant, `ν` changes by a constant invertible matrix (`d L_a`), `C(S)` is invariant. -/
theorem hmc_comp_leftTr (a : E3) (f : E3 → ℝ) (p : E3) :
    hmc (f ∘ leftTr a) p = hmc f (leftTr a p) := sorry
theorem hnormal_comp_leftTr (a : E3) :
    ∃ M : E3 ≃L[ℝ] E3, ∀ f p, hnormal (f ∘ leftTr a) p = M (hnormal f (leftTr a p)) := sorry
theorem charSet_image_leftTr (a : E3) (S : Set E3) :
    charSet (leftTr a ⁻¹' S) = leftTr a ⁻¹' charSet S := sorry

/-- The characteristic set is the common zero set of `X₁f, X₂f` for any defining function
(Implicit function theorem; `tangentConeAt` of a regular zero set is the kernel of `df`). -/
theorem mem_charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f)
    {p : E3} (hp : p ∈ S ∩ U) : p ∈ charSet S ↔ Wf f p = 0 := sorry

/-- Two defining functions give the same `ν` and `|H|` on `S ∖ C(S)` up to a sign.
(The paper states this in §1 without proof; it needs a separate lemma: `f' = λ f`
with `λ ∈ C^{1}` non-vanishing by Hadamard, and the normal derivative of the unit field `ν`
is orthogonal to `ν`.) -/
theorem defining_function_change {α : ℝ≥0} {S U U' : Set E3} {f f' : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) (hf' : IsDefiningFunction α S U' f')
    {p : E3} (hp : p ∈ S ∩ U ∩ U') (hnc : p ∉ charSet S) :
    (hnormal f' =ᶠ[𝓝[S] p] hnormal f ∨ hnormal f' =ᶠ[𝓝[S] p] fun q => -hnormal f q) ∧
    |hmc f' p| = |hmc f p| := sorry

/-- Graph defining function `f = t - g(x,y)`; `g : ℝ² → ℝ`. -/
def fgraph (g : Pl → ℝ) : E3 → ℝ := fun p => p 2 - g (p 0, p 1)

/-- The planar field `V = (X₁f, X₂f) = (-g_x - y/2, -g_y + x/2)`  (2.1). -/
def Vg (g : Pl → ℝ) : Pl → Pl :=
  fun z => (-(pdx g z) - z.2 / 2, -(pdy g z) + z.1 / 2)

theorem X1_fgraph (g : Pl → ℝ) (p : E3) : X1 (fgraph g) p = (Vg g (p 0, p 1)).1 := sorry
theorem X2_fgraph (g : Pl → ℝ) (p : E3) : X2 (fgraph g) p = (Vg g (p 0, p 1)).2 := sorry

/-- (2.2): `ν = N₁X₁ + N₂X₂`, and `H = div N`, for `N = V/|V|`. -/
theorem hnormal_fgraph (g : Pl → ℝ) (p : E3) :
    hnormal (fgraph g) p =
      (unitField (Vg g) (p 0, p 1)).1 • vX1 p + (unitField (Vg g) (p 0, p 1)).2 • vX2 p := sorry
theorem hmc_fgraph {g : Pl → ℝ} {Ω : Set Pl} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {z : Pl} (hz : z ∈ Ω) (hV : Vg g z ≠ 0) (p : E3) (hp : (p 0, p 1) = z) :
    hmc (fgraph g) p = divPl (unitField (Vg g)) z := sorry

/-- `|div N| ≤ √2 |DN|`, i.e. `|H|² ≤ 2|DN|²`. -/
theorem abs_divPl_le (N : Pl → Pl) (z : Pl) : |divPl N z| ≤ Real.sqrt 2 * jacNorm N z := sorry

/-- (2.3): `∂x V₂ - ∂y V₁ = 1`, i.e. `[X₁, X₂] f = 1`. -/
theorem Vg_curl {g : Pl → ℝ} {Ω : Set Pl} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {z : Pl} (hz : z ∈ Ω) :
    pdx (fun w => (Vg g w).2) z - pdy (fun w => (Vg g w).1) z = 1 := sorry

/-- The graph chart `γ(x,y) = (x, y, g(x,y))`. -/
def graphMap (g : Pl → ℝ) : Pl → E3 := fun z => !₂[z.1, z.2, g z]

/-- In graph coordinates the surface measure has a continuous positive density w.r.t. Lebesgue
measure; in particular it does not charge the image of null sets, and `σ(γ(A)) ≤ C |A|`. -/
theorem sigma_graph_density (G : SmoothMetric) {S : Set E3} {σ : Measure E3}
    (hσ : IsSurfaceMeasure G S σ) {g : Pl → ℝ} {Ω : Set Pl} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 2 g Ω) (hS : graphMap g '' Ω ⊆ S) {K : Set Pl} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ A ⊆ K, MeasurableSet A → σ (graphMap g '' A) ≤ C * volume A := sorry

/-- `σ(S ∩ B(p,r)) ≤ C r²` for small `r` (graph over a coordinate plane, density bounded). -/
theorem sigma_ball_le {α : ℝ≥0} (G : SmoothMetric) {S : Set E3} (hS : IsC2αSurface α S)
    {σ : Measure E3} (hσ : IsSurfaceMeasure G S σ) (p : E3) (hp : p ∈ S) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ → σ (S ∩ Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ 2) :=
  sorry

/-! ## 4. Normal form (paper §3, Lemma 3.1) -/

/-- Lemma 3.1.  `V` of class `C^{1,α}` with `V(0)=0` and `∂x V₂ - ∂y V₁ = 1`.
There are an orthogonal `R` and a `C^{1,α}` diffeomorphism `Φ` of neighbourhoods of `0`
(with bounded derivatives in both directions) such that `R V ∘ Φ⁻¹ = (u, b(u,v))`. -/
theorem normal_form {α : ℝ≥0} (hα : 0 < α) {Ω₀ : Set Pl} (hΩ₀ : IsOpen Ω₀) (h0 : (0 : Pl) ∈ Ω₀)
    {V : Pl → Pl} (hV : IsCkα 1 α V Ω₀) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1) :
    ∃ (R : Pl →L[ℝ] Pl) (Φ : OpenPartialHomeomorph Pl Pl) (b : Pl → ℝ) (M : ℝ),
      IsOrth2 R ∧ (0 : Pl) ∈ Φ.source ∧ Φ.source ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      IsCkα 1 α Φ Φ.source ∧ IsCkα 1 α Φ.symm Φ.target ∧
      (∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M) ∧
      IsCkα 1 α b Φ.target ∧ b 0 = 0 ∧
      ∀ w ∈ Φ.target, R (V (Φ.symm w)) = (w.1, b w) := sorry

/-- The trace `h(y) = b(0,y)` and its zero set `E`  (3.4). -/
def trace (b : Pl → ℝ) (y : ℝ) : ℝ := b (0, y)
def zeroTrace (b : Pl → ℝ) : Set ℝ := {y | b (0, y) = 0}

/-! ## 5. Pointwise bound (paper §4, Lemma 4.1) -/

/-- Hypotheses of §4: `b ∈ C^{1,α}` near `closure (Q r₀)`, `|∇b| ≤ L`, Hölder constant `K` of `Db`
on `Q r₀`, `b(0,0)=0`. -/
structure NormalFormHyp (α : ℝ≥0) (L K : ℝ≥0) (b : Pl → ℝ) (r₀ : ℝ) : Prop where
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  c1 : ∃ U, IsOpen U ∧ closure (Q r₀) ⊆ U ∧ ContDiffOn ℝ 1 b U
  grad : ∀ z ∈ Q r₀, ‖fderiv ℝ b z‖ ≤ L
  holder : HolderOnWith K α (fun z => fderiv ℝ b z) (Q r₀)
  b0 : b 0 = 0

/-- `V = (x, b(x,y))` -/
def Vnf (b : Pl → ℝ) : Pl → Pl := fun z => (z.1, b z)

/-- Lemma 4.1: `|DN| ≤ C (|h| + |x|^{1+α} + |x||h'|)/(x² + h²)` where `V ≠ 0`. -/
theorem pointwise_bound (α L K : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, ∀ (b : Pl → ℝ) (r₀ : ℝ), NormalFormHyp α L K b r₀ →
      ∀ z ∈ Q r₀, Vnf b z ≠ 0 →
        jacNorm (unitField (Vnf b)) z ≤
          C * (|trace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (trace b) z.2|) /
            (z.1 ^ 2 + trace b z.2 ^ 2) := sorry

/-- The exact formulas (4.2) for the two partial derivatives. -/
theorem partials_unitField {b : Pl → ℝ} {z : Pl} (hb : DifferentiableAt ℝ b z) (hV : Vnf b z ≠ 0) :
    nrm2 (fderiv ℝ (unitField (Vnf b)) z (1, 0)) = |b z - z.1 * pdx b z| / (z.1 ^ 2 + b z ^ 2) ∧
    nrm2 (fderiv ℝ (unitField (Vnf b)) z (0, 1)) = |z.1 * pdy b z| / (z.1 ^ 2 + b z ^ 2) := sorry

/-- Integrating (4.1) first in `x`: estimate (4.3). -/
theorem integral_DN_le_trace (α L K : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, ∀ (b : Pl → ℝ) (r₀ : ℝ), NormalFormHyp α L K b r₀ → ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Q r, ENNReal.ofReal (jacNorm (unitField (Vnf b)) z) ≤
        ENNReal.ofReal (C * (r + ∫ y in Ioo (-r) r,
          |deriv (trace b) y| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := sorry

/-! ## 6. The logarithmic integral (paper §5, Lemma 5.1) -/

/-- Lemma 5.1. Constant depends only on `L, K, α` (indeed on `h`, `α`). The integrand is
junk (`0`) at zeros of `h`, which is harmless: where `h' ≠ 0` these are isolated and where
`h' = 0` the paper declares the integrand `0`. -/
theorem log_integral_bound (α L K : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, ∀ (h : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 →
      ContDiffOn ℝ 1 h (Ioo (-r₀) r₀) → (∀ y ∈ Ioo (-r₀) r₀, |deriv h y| ≤ L) →
      HolderOnWith K α (deriv h) (Ioo (-r₀) r₀) → h 0 = 0 →
      ∀ r, 0 < r → r ≤ r₀ →
        ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry

/-- (5.2) `‖F_r‖_{L^p(-Lr, Lr)} = c_p r^{1/p}` for `F_r(τ) = log(1 + r²/τ²)`. -/
theorem Fr_Lp_norm (p L : ℝ) (hp : 1 ≤ p) (hL : 0 < L) :
    ∃ c : ℝ, ∀ r > 0, (∫ τ in Ioo (-L * r) (L * r), Real.log (1 + r ^ 2 / τ ^ 2) ^ p) =
      c ^ p * r := sorry

/-- (5.3) substitution `τ = h(y)` on an interval where `h` is strictly monotone `C¹`. -/
theorem change_of_variable_interval {h : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (hd : ∀ y ∈ I, HasDerivWithinAt h (deriv h y) I y) (hinj : InjOn h I) (F : ℝ → ℝ) :
    ∫ y in I, |deriv h y| * F (h y) = ∫ τ in h '' I, F τ := sorry

/-- Decomposition of `(-r,r) ∖ {h' = 0}` into countably many open intervals on each of which
`h` is strictly monotone, and `|h(I_j)| ≤ K |I_j|^{1+α}` (an endpoint is a zero of `h'`) —
this is the combinatorial heart of the proof of Lemma 5.1. -/
theorem image_length_le {α K : ℝ≥0} {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContDiffOn ℝ 1 h (Icc a b)) (hH : HolderOnWith K α (deriv h) (Icc a b))
    (hend : deriv h a = 0 ∨ deriv h b = 0) :
    volume (h '' Ioo a b) ≤ ENNReal.ofReal (K * (b - a) ^ (1 + (α : ℝ))) := sorry

/-! ## 7. Main integral estimate in the normal form (5.4) -/

theorem main_estimate_normal_form (α L K : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, ∀ (b : Pl → ℝ) (r₀ : ℝ), NormalFormHyp α L K b r₀ → ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Q r, ENNReal.ofReal (jacNorm (unitField (Vnf b)) z) ≤ ENNReal.ofReal (C * r) := sorry

/-- Planar form of the estimate (with `Φ`): for `V` as in §2, `∫_{|z|<r} |DN| ≤ C r`,
using (3.2), (3.3), and the fact that `{V = 0}` is contained in a `C¹` curve (Lebesgue null). -/
theorem planar_integral_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {Ω₀ : Set Pl}
    (hΩ₀ : IsOpen Ω₀) (h0 : (0 : Pl) ∈ Ω₀) {V : Pl → Pl} (hV : IsCkα 1 α V Ω₀) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1) :
    (∃ Ω', IsOpen Ω' ∧ (0 : Pl) ∈ Ω' ∧ Ω' ⊆ Ω₀ ∧ volume {z | z ∈ Ω' ∧ V z = 0} = 0) ∧
    ∃ C r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ →
      ∫⁻ z in disc r, ENNReal.ofReal (jacNorm (unitField V) z) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 8. Theorem 1.1 (a) -/

/-- Case `p = 0 ∈ C(S)` and `f = t - g` (after left translation): the estimate in the plane
gives the curvature estimate on the graph. -/
theorem curvature_estimate_graph {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (G : SmoothMetric)
    {σ : Measure E3} {g : Pl → ℝ} {Ω₀ : Set Pl} (hΩ₀ : IsOpen Ω₀) (h0 : (0 : Pl) ∈ Ω₀)
    (hg : IsCkα 2 α g Ω₀) (hg0 : g 0 = 0) (hdg : fderiv ℝ g 0 = 0)
    (hσ : IsSurfaceMeasure G (graphMap g '' Ω₀) σ) :
    σ (charSet (graphMap g '' Ω₀)) = 0 ∧
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in (graphMap g '' Ω₀ ∩ Metric.ball (0 : E3) r) \ charSet (graphMap g '' Ω₀),
        ‖hmc (fgraph g) q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- **Theorem 1.1 (a).**  `σ(C(S)) = 0` and `∫_{S ∩ B(p,r)} |H| dσ ≤ C r` for small `r`,
for every `p ∈ S` and every defining function `f` near `p`. In particular `H ∈ L¹_loc(S, σ)`. -/
theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2αSurface α S)
    (G : SmoothMetric) {σ : Measure E3} (hσ : IsSurfaceMeasure G S σ) :
    σ (charSet S) = 0 ∧
    ∀ (p : E3), p ∈ S → ∀ (U : Set E3) (f : E3 → ℝ), p ∈ U → IsDefiningFunction α S U f →
      ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r, 0 < r → r < r_p →
        ∫⁻ q in (S ∩ Metric.ball p r) \ charSet S, ‖hmc f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by
  /- Proof plan.
  1. `σ(C(S)) = 0`: cover `C(S)` by countably many neighbourhoods (second countability);
     near `p ∈ C(S)` apply `leftTr`, `mem_charSet_iff`, graph chart; `C(S)` projects into
     `{V = 0}`, null by `planar_integral_estimate`; conclude by `sigma_graph_density`
     (here we need pushforward of `σ` under the affine `leftTr a` is the surface measure of the
     pulled-back smooth metric).
  2. `p ∉ C(S)`: `hmc f` is continuous near `p`, bounded by `M`; `sigma_ball_le` gives `M C r²`.
  3. `p ∈ C(S)`: translate (`hmc_comp_leftTr`, `X*_comp_leftTr`), `defining_function_change`
     to pass to `f = t - g`, then `curvature_estimate_graph`; ball goes to ball of radius `Cr`.
  -/
  sorry

/-- Corollary: `H ∈ L¹_loc`. -/
theorem hmc_locallyIntegrable {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2αSurface α S) (G : SmoothMetric) {σ : Measure E3} (hσ : IsSurfaceMeasure G S σ)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    ∀ p ∈ S ∩ U, ∃ r > 0, ∫⁻ q in (S ∩ Metric.ball p r) \ charSet S, ‖hmc f q‖ₑ ∂σ < (⊤ : ℝ≥0∞) := sorry

/-! ## 9. Theorem 1.1 (b)  (paper §7) -/

/-- The jump `N⁺ - N⁻` across `{x = 0}` at height `y`: `2(1, b_x(0,y))/√(1+b_x(0,y)²)` if
`y ∈ E`, `0` otherwise (7.2). -/
def jumpN (b : Pl → ℝ) (y : ℝ) : Pl :=
  if b (0, y) = 0 then
    (2 / Real.sqrt (1 + pdx b (0, y) ^ 2)) • ((1 : ℝ), pdx b (0, y))
  else 0

/-- One-sided limits (traces) of `N` on `{x = 0}` at `y ∈ E` (7.2); at `y ∉ E`, `N` is continuous. -/
theorem unitField_traces {b : Pl → ℝ} (hb : ContDiff ℝ 1 b) {y : ℝ} (hy : b (0, y) = 0) :
    Tendsto (fun x : ℝ => unitField (Vnf b) (x, y)) (𝓝[>] 0)
      (𝓝 ((1 / Real.sqrt (1 + pdx b (0, y) ^ 2)) • ((1 : ℝ), pdx b (0, y)))) ∧
    Tendsto (fun x : ℝ => unitField (Vnf b) (x, y)) (𝓝[<] 0)
      (𝓝 ((-1 / Real.sqrt (1 + pdx b (0, y) ^ 2)) • ((1 : ℝ), pdx b (0, y)))) := sorry

/-- Distributional derivative of `N` in the normal form (7.1), as an integration-by-parts
identity: the derivative is `DN dx dy + (N⁺ - N⁻) ⊗ e₁ ℋ¹⌞({0}×E)`.
(This is proved directly by Fubini + the fundamental theorem of calculus on each side of `x = 0`
for fixed `y`, using `|DN| ∈ L¹` from §7; it replaces the appeal to the BV trace theorem and
to the approximation `N_ε` of the paper.) -/
theorem weak_derivative_formula {α : ℝ≥0} {L K : ℝ≥0} {b : Pl → ℝ} {r₀ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hb : NormalFormHyp α L K b r₀)
    (φ : Pl → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Q r₀)
    (ℓ : Pl →L[ℝ] ℝ) :
    (∫ z in Q r₀, ℓ (unitField (Vnf b) z) * pdx φ z =
       -(∫ z in Q r₀, ℓ (fderiv ℝ (unitField (Vnf b)) z (1, 0)) * φ z)
       - ∫ y in Ioo (-r₀) r₀, ℓ (jumpN b y) * φ (0, y)) ∧
    (∫ z in Q r₀, ℓ (unitField (Vnf b) z) * pdy φ z =
       -(∫ z in Q r₀, ℓ (fderiv ℝ (unitField (Vnf b)) z (0, 1)) * φ z)) := sorry

/-- Proposition 7.1: `N ∈ BV(Q_{r₀})`. -/
theorem N_isBV {α : ℝ≥0} {L K : ℝ≥0} {b : Pl → ℝ} {r₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : NormalFormHyp α L K b r₀) : IsBVvec (Q r₀) (unitField (Vnf b)) := sorry

/-- Proposition 7.1, second part: on any open `Ω ⊆ Q r₀`, `N ∈ W^{1,1}(Ω)` iff the trace set
`E = {h = 0}` meets `Ω ∩ {x = 0}` in a null set (since `|N⁺ - N⁻| = 2` on `E`).
(⇒ by testing against `φ(x,y) = ψ(x/δ) χ(y)` and letting `δ → 0`.) -/
theorem N_isW11_iff {α : ℝ≥0} {L K : ℝ≥0} {b : Pl → ℝ} {r₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : NormalFormHyp α L K b r₀) {Ω : Set Pl} (hΩ : IsOpen Ω) (hΩQ : Ω ⊆ Q r₀) :
    IsW11vec Ω (unitField (Vnf b)) ↔ volume {y | (0, y) ∈ Ω ∧ b (0, y) = 0} = 0 := sorry

/-- Planar statement near a characteristic point, in the original coordinates:
`N = V/|V| = Rᵀ Ñ ∘ Φ` (3.2) is `BV` near `0`, and `W^{1,1}` on an open `Ω''` iff `ℋ¹({V=0} ∩ Ω'') = 0`.
(Uses `normal_form`, `N_isBV`, `N_isW11_iff`, `isBVloc_comp`, `isW11loc_comp`, and that
`{V=0} ∩ Ω'' = Φ⁻¹({0}×E ∩ Φ(Ω''))` is a bi-Lipschitz image of a subset of a line;
`hausdorffMeasure_real`, `LipschitzOnWith.hausdorffMeasure_image_le`.) -/
theorem planar_BV_W11 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {Ω₀ : Set Pl} (hΩ₀ : IsOpen Ω₀)
    (h0 : (0 : Pl) ∈ Ω₀) {V : Pl → Pl} (hV : IsCkα 1 α V Ω₀) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1) :
    ∃ Ω', IsOpen Ω' ∧ (0 : Pl) ∈ Ω' ∧ Ω' ⊆ Ω₀ ∧ IsBVvec Ω' (unitField V) ∧
      ∀ Ω'', IsOpen Ω'' → Ω'' ⊆ Ω' →
        (IsW11vec Ω'' (unitField V) ↔ MeasureTheory.Measure.hausdorffMeasure 1 {z | z ∈ Ω'' ∧ V z = 0} = 0) :=
  sorry

/-- Graph case of (b): in the chart `γ = graphMap g`,
`ν∘γ = (N₁, N₂, (x N₂ - y N₁)/2)`; hence `BV` / `W^{1,1}` for `ν∘γ` and for `N` are equivalent
(`isBVloc_mul`, `isBVloc_add`, `isW11loc_mul`, `isW11loc_add`, and the converse by projecting). -/
theorem normal_graph_equiv {g : Pl → ℝ} (z : Pl) :
    hnormal (fgraph g) (graphMap g z) =
      !₂[(unitField (Vg g) z).1, (unitField (Vg g) z).2,
         (z.1 * (unitField (Vg g) z).2 - z.2 * (unitField (Vg g) z).1) / 2] := sorry

/-- Local structure of `ν` at a characteristic point, in the translated graph picture. -/
theorem local_structure_graph {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g : Pl → ℝ} {Ω₀ : Set Pl}
    (hΩ₀ : IsOpen Ω₀) (h0 : (0 : Pl) ∈ Ω₀) (hg : IsCkα 2 α g Ω₀) (hg0 : g 0 = 0)
    (hdg : fderiv ℝ g 0 = 0) :
    ∃ Ω', IsOpen Ω' ∧ (0 : Pl) ∈ Ω' ∧ Ω' ⊆ Ω₀ ∧
      (∀ i, IsBVloc Ω' (fun z => hnormal (fgraph g) (graphMap g z) i)) ∧
      ∀ Ω'', IsOpen Ω'' → Ω'' ⊆ Ω' →
        ((∀ i, IsW11loc Ω'' (fun z => hnormal (fgraph g) (graphMap g z) i)) ↔
          MeasureTheory.Measure.hausdorffMeasure 1 (graphMap g '' {z | z ∈ Ω'' ∧ Vg g z = 0}) = 0) :=
  sorry

/-- Non-characteristic points: `ν` is `C¹` near `p`, hence `W^{1,1}_loc` in any `C²` chart. -/
theorem nu_isW11locOn_of_noncharacteristic {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) {p : E3} (hp : p ∈ S ∩ U) (hnc : p ∉ charSet S) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ IsW11locOn (S ∩ O) (hnormal f) := sorry

/-- **Theorem 1.1 (b).** -/
theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefiningFunction α S U f) :
    IsBVlocOn (S ∩ U) (hnormal f) ∧
    (IsW11locOn (S ∩ U) (hnormal f) ↔
      MeasureTheory.Measure.hausdorffMeasure 1 (charSet S ∩ U) = 0) := by
  /- Proof plan.
  Both sides are local, by `isBVlocOn_iff_forall_chart` / `isW11locOn_iff_forall_chart`
  (and Lindelöf for the covering by countably many neighbourhoods `U_p` on which
  `ℋ¹(C(S) ∩ U_p) = 0`).
  * `p ∉ C(S)`: `nu_isW11locOn_of_noncharacteristic`, `isBVloc_of_isW11loc`.
  * `p ∈ C(S)`: replace `f` by `f ∘ leftTr a` with `p ↦ 0` (`hnormal_comp_leftTr`: constant
    invertible matrix, charts are composed with the affine map), by `defining_function_change`
    (ν changes by a locally constant sign) take `f = t - g` (`g ∈ C^{2,α}`, `g(0)=0`, `∇g(0)=0`
    by the implicit function theorem and `mem_charSet_iff`), and apply `local_structure_graph`
    with the graph chart; `graphMap` is bi-Lipschitz so it preserves `ℋ¹`-null sets.
  -/
  sorry

/-! ## 10. Examples (paper §8) -/

/-- `g_h(x,y) = -x²/2 - xy/2 - ∫₀^y h`, the surface `S_h`. -/
def gEx (h : ℝ → ℝ) : Pl → ℝ := fun z => -z.1 ^ 2 / 2 - z.1 * z.2 / 2 - ∫ s in (0 : ℝ)..z.2, h s

theorem Vg_gEx {h : ℝ → ℝ} (hh : Continuous h) (z : Pl) :
    Vg (gEx h) z = (z.1, z.1 + h z.2) := sorry

/-- Example 8.1 (`h = 0`): `N = sgn(x) 2^{-1/2}(1,1)`, `div N = 0` off `{x = 0}`. -/
theorem example_8_1 (z : Pl) (hz : z.1 ≠ 0) :
    divPl (unitField (Vg (gEx 0))) z = 0 := sorry

/-- Example 8.2: for `E ⊆ [0,1]` compact with empty interior and positive length, and `h ≥ 0`
smooth with zero set exactly `E` (`exists_contDiff_zero_iff_one_iff_of_isClosed`),
`S_h` has `H ∈ L¹_loc`, `ν ∈ BV_loc`, but `ν ∉ W^{1,1}_loc`. -/
theorem example_8_2 {E : Set ℝ} (hE : IsCompact E) (hint : interior E = ∅) (hpos : 0 < volume E)
    (h : ℝ → ℝ) (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) (hh0 : ∀ y, 0 ≤ h y) (hz : {y | h y = 0} = E) :
    ∀ (S : Set E3), S = graphMap (gEx h) '' univ →
      IsBVlocOn S (hnormal (fgraph (gEx h))) ∧ ¬ IsW11locOn S (hnormal (fgraph (gEx h))) := sorry

end HeisenbergCurv
