import Mathlib

/-!
# Formalisation skeleton for Theorem 1.1

Source: `paper.pdf` ("Horizontal mean curvature and the horizontal normal near
characteristic points in the Heisenberg group").

Status of this file
* Definitions are complete Lean definitions of the objects in the paper.
* `axiom`s are used ONLY for standard results from the literature that Mathlib
  lacks (section 2). None of them is a result proved in the paper.
* Every `theorem`/`lemma` in sections 3–8 is a *statement* whose proof is
  `sorry`; the intended proof is described in the doc-comment above it.
  See `PLAN.md` for the proof plan, dependency order and the status of each item.

Conventions
* Heisenberg coordinates are `(x, y, t) : ℝ × ℝ × ℝ`; planar points are `ℝ × ℝ`.
  `ℝ × ℝ × ℝ` carries the sup metric, so Euclidean balls are written out
  explicitly (`eucBall`). Null sets are unaffected, since the two norms are
  bi-Lipschitz; for the final version switch to `EuclideanSpace ℝ (Fin 3)`.
* Lean's `x / 0 = 0` convention is used for `W = 0` and for `r²/h² = 0` when
  `h = 0`; this only changes values on null sets (see PLAN.md).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HMC

/-! ## §0. Coordinates and elementary notation -/

/-- Planar points `(x,y)` or `(u,v)`. -/
abbrev P2 := ℝ × ℝ

/-- Heisenberg points `(x,y,t)`. -/
abbrev H3 := ℝ × ℝ × ℝ

/-- Euclidean distance on `H3`. -/
def eucDist (p q : H3) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

/-- Euclidean open ball `B(p, r)` in `H3 ≅ ℝ³`. -/
def eucBall (p : H3) (r : ℝ) : Set H3 := {q | eucDist p q < r}

/-- Open square `Q_r = (-r, r)²` in the plane. -/
def Qbox (r : ℝ) : Set P2 := {q | |q.1| < r ∧ |q.2| < r}

/-- Heisenberg left translation `p ↦ q·p` (group law `(x,y,t)(x',y',t') = (x+x', y+y', t+t'+(xy'-yx')/2)`). -/
def lt (q p : H3) : H3 :=
  (q.1 + p.1, q.2.1 + p.2.1, q.2.2 + p.2.2 + (q.1 * p.2.1 - q.2.1 * p.1) / 2)

/-! ## §1. Hölder classes and Heisenberg calculus -/

/-- `f ∈ C^{k,α}(U)`: `f` is `C^k` on the open set `U` and its `k`-th derivative
is α-Hölder continuous on `U`. -/
def IsCkAlpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∃ K : ℝ, ∀ p ∈ U, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ k f p - iteratedFDeriv ℝ k f q‖ ≤ K * ‖p - q‖ ^ α

/-- Horizontal fields (paper (1.1)): `X₁ = ∂x − (y/2)∂t`, `X₂ = ∂y + (x/2)∂t`. -/
def X1 (f : H3 → ℝ) (p : H3) : ℝ :=
  fderiv ℝ f p (1, 0, 0) - (p.2.1 / 2) * fderiv ℝ f p (0, 0, 1)

def X2 (f : H3 → ℝ) (p : H3) : ℝ :=
  fderiv ℝ f p (0, 1, 0) + (p.1 / 2) * fderiv ℝ f p (0, 0, 1)

/-- Local defining function for `S` on the open set `U` (paper §1). -/
structure IsDefFun (α : ℝ) (S U : Set H3) (f : H3 → ℝ) : Prop where
  isOpen : IsOpen U
  regular : IsCkAlpha 2 α U f
  zero_set : S ∩ U = {p | p ∈ U ∧ f p = 0}
  grad_ne : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

/-- `S` is an embedded C^{2,α} surface without boundary: every point of `S`
has a neighbourhood on which `S` is the zero set of a defining function. -/
def IsEmbeddedSurface (α : ℝ) (S : Set H3) : Prop :=
  ∀ p ∈ S, ∃ (U : Set H3) (f : H3 → ℝ), p ∈ U ∧ IsDefFun α S U f

/-- Characteristic set `C(S) = {p ∈ S : T_pS = D_p}`.
Since `T_pS = ker df_p` and `D_p = span{X₁,X₂}`, this is equivalent to
`X₁f(p) = X₂f(p) = 0` for any local defining function `f` (Lemma `charSet_iff_X`). -/
def charSet (α : ℝ) (S : Set H3) : Set H3 :=
  {p | p ∈ S ∧ ∃ (U : Set H3) (f : H3 → ℝ),
      p ∈ U ∧ IsDefFun α S U f ∧ X1 f p = 0 ∧ X2 f p = 0}

/-- `W = |(X₁f, X₂f)|` (paper (1.2)). -/
def W (f : H3 → ℝ) (p : H3) : ℝ :=
  Real.sqrt ((X1 f p) ^ 2 + (X2 f p) ^ 2)

/-- Horizontal unit normal `ν = N₁X₁ + N₂X₂`, written in the coordinates `(x,y,t)`:
`ν = (N₁, N₂, (x N₂ - y N₁)/2)` (as in the proof of Theorem 1.1(b)). -/
def nuVec (f : H3 → ℝ) (p : H3) : H3 :=
  let N1 := X1 f p / W f p
  let N2 := X2 f p / W f p
  (N1, N2, (p.1 * N2 - p.2.1 * N1) / 2)

/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` (paper (1.2)). -/
def hMeanCurv (f : H3 → ℝ) (p : H3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-! ## §1b. Riemannian surface measure via graph charts -/

/-- A smooth Riemannian metric on `ℝ³`: smooth, symmetric (implicit in `PosDef`),
positive definite matrix field. -/
structure RiemMetric where
  mat : H3 → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun p => mat p i j)
  posDef : ∀ p, (mat p).PosDef

/-- Bilinear form `M(v,w) = vᵀ M w`. -/
def ip (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * M i j * w j

/-- Graph map `(x,y) ↦ (x,y,g(x,y))`. -/
def graphMap (g : P2 → ℝ) (q : P2) : H3 := (q.1, q.2, g q)

/-- Riemannian area density of the graph chart `φ = graphMap g` with respect to `dx dy`:
`sqrt(det(Dφᵀ G Dφ))`. -/
def areaDensity (G : RiemMetric) (g : P2 → ℝ) (q : P2) : ℝ :=
  let e1 : Fin 3 → ℝ := ![1, 0, fderiv ℝ g q (1, 0)]
  let e2 : Fin 3 → ℝ := ![0, 1, fderiv ℝ g q (0, 1)]
  let M := G.mat (graphMap g q)
  Real.sqrt (ip M e1 e1 * ip M e2 e2 - (ip M e1 e2) ^ 2)

/-- `(g, Ω)` is a graph chart of `S` over the region `U`: `S ∩ U` is exactly the graph
of `g` over `Ω`. -/
def IsGraphChart (α : ℝ) (S U : Set H3) (g : P2 → ℝ) (Ω : Set P2) : Prop :=
  IsOpen Ω ∧ IsCkAlpha 2 α Ω g ∧ graphMap g '' Ω ⊆ S ∩ U ∧
    ∀ z ∈ S ∩ U, (z.1, z.2.1) ∈ Ω → z ∈ graphMap g '' Ω

/-- `∫_A F dσ` computed in the graph chart `(g, Ω)`: `σ` has density `areaDensity` w.r.t. `dx dy`.
(Chart independence is the area formula; it is standard and not needed for the statements.) -/
def graphIntegral (G : RiemMetric) (g : P2 → ℝ) (Ω : Set P2) (F : H3 → ℝ) (A : Set H3) : ℝ :=
  ∫ q in {q | q ∈ Ω ∧ graphMap g q ∈ A}, F (graphMap g q) * areaDensity G g q

/-! ## §1c. Planar BV, W^{1,1} and vector-valued versions -/

/-- Divergence of a planar vector field `φ = (φ₁, φ₂)`. -/
def divF (φ : P2 → P2) (q : P2) : ℝ :=
  fderiv ℝ (fun z => (φ z).1) q (1, 0) + fderiv ℝ (fun z => (φ z).2) q (0, 1)

/-- Admissible test fields for the BV inequality: `C¹`, compact support in `Ω`, `|φ| ≤ 1`
(sup-norm bound; equivalent to the Euclidean one up to constants). -/
def IsTestField (Ω : Set P2) (φ : P2 → P2) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    ∀ q, |(φ q).1| ≤ 1 ∧ |(φ q).2| ≤ 1

/-- `u ∈ BV(Ω)`: `u ∈ L¹(Ω)` and the distributional gradient has finite total variation. -/
def IsBVOn (Ω : Set P2) (u : P2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧
    ∃ C : ℝ, ∀ φ : P2 → P2, IsTestField Ω φ → |∫ q in Ω, u q * divF φ q| ≤ C

/-- `u ∈ BV_loc(Ω)`. -/
def IsBVLoc (Ω : Set P2) (u : P2 → ℝ) : Prop :=
  ∀ Ω' : Set P2, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsBVOn Ω' u

/-- `u ∈ W^{1,1}_loc(Ω)`: `u ∈ L¹_loc` and its weak gradient is in `L¹_loc`. -/
def IsW11Loc (Ω : Set P2) (u : P2 → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∃ g : P2 → P2, LocallyIntegrableOn (fun q => (g q).1) Ω ∧
      LocallyIntegrableOn (fun q => (g q).2) Ω ∧
      ∀ φ : P2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ q, u q * fderiv ℝ φ q (1, 0) = -∫ q, (g q).1 * φ q) ∧
        (∫ q, u q * fderiv ℝ φ q (0, 1) = -∫ q, (g q).2 * φ q)

/-- Componentwise BV_loc for `H3`-valued maps (components `x`, `y`, `t`). -/
def IsBVLocVec (Ω : Set P2) (u : P2 → H3) : Prop :=
  IsBVLoc Ω (fun q => (u q).1) ∧ IsBVLoc Ω (fun q => (u q).2.1) ∧
    IsBVLoc Ω (fun q => (u q).2.2)

/-- Componentwise W^{1,1}_loc for `H3`-valued maps. -/
def IsW11LocVec (Ω : Set P2) (u : P2 → H3) : Prop :=
  IsW11Loc Ω (fun q => (u q).1) ∧ IsW11Loc Ω (fun q => (u q).2.1) ∧
    IsW11Loc Ω (fun q => (u q).2.2)

/-! ## §1d. Planar normal-form objects (paper §2–4) -/

/-- Normalisation `v ↦ v/|v|` on `ℝ²` (Euclidean norm). -/
def normalize2 (v : P2) : P2 :=
  (v.1 / Real.sqrt (v.1 ^ 2 + v.2 ^ 2), v.2 / Real.sqrt (v.1 ^ 2 + v.2 ^ 2))

/-- The planar field `V = (∂x g,…)` of paper (2.1) for a graph `t = g(x,y)`:
`V(x,y) = (-g_x - y/2, -g_y + x/2)`. -/
def Vgraph (g : P2 → ℝ) (q : P2) : P2 :=
  (-(fderiv ℝ g q (1, 0)) - q.2 / 2, -(fderiv ℝ g q (0, 1)) + q.1 / 2)

/-- Normal-form field `V(x,y) = (x, b(x,y))` (paper §3–4). -/
def Vnf (b : P2 → ℝ) (q : P2) : P2 := (q.1, b q)

/-- `N = V/|V|` in normal form. -/
def Nnf (b : P2 → ℝ) (q : P2) : P2 := normalize2 (Vnf b q)

/-- Trace `h(y) = b(0,y)`. -/
def hTr (b : P2 → ℝ) : ℝ → ℝ := fun y => b (0, y)

/-- Frobenius norm of a planar linear map (the `|DN|` of the paper). -/
def frob (L : P2 →L[ℝ] P2) : ℝ :=
  Real.sqrt ((L (1, 0)).1 ^ 2 + (L (1, 0)).2 ^ 2 + (L (0, 1)).1 ^ 2 + (L (0, 1)).2 ^ 2)

/-! ## §2. Standard results from the literature (axioms)

These are textbook theorems that Mathlib does not (yet) contain. None is proved in
the paper. Each is used exactly where indicated in PLAN.md.
-/

/-- **AX1 (Hölder implicit function theorem).** If `f ∈ C^{2,α}` near `p`, `f(p)=0` and
`∂_t f(p) ≠ 0`, then `{f = 0}` is locally the graph `t = g(x,y)` with `g ∈ C^{2,α}`.
Mathlib has the C^k implicit function theorem; the Hölder upgrade is standard
(e.g. via the C^{k} IFT and Schauder-type estimates; see Gilbarg–Trudinger, Ch. 17 for
the Hölder framework). Used in: Lemma `graph_chart_exists`. -/
axiom ax_implicit_C2alpha {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {U : Set H3} {f : H3 → ℝ}
    (hf : IsCkAlpha 2 α U f) {p : H3} (hp : p ∈ U) (hf0 : f p = 0)
    (ht : fderiv ℝ f p (0, 0, 1) ≠ 0) :
    ∃ (δ : ℝ) (Ω : Set P2) (g : P2 → ℝ), 0 < δ ∧ IsOpen Ω ∧ (p.1, p.2.1) ∈ Ω ∧
      IsCkAlpha 2 α Ω g ∧ (∀ q ∈ Ω, |g q - p.2.2| < δ) ∧
      ∀ z : H3, (z.1, z.2.1) ∈ Ω → |z.2.2 - p.2.2| < δ →
        (z ∈ U ∧ (f z = 0 ↔ z.2.2 = g (z.1, z.2.1)))

/-- **AX2 (Hölder inverse function theorem).** If `Φ ∈ C^{1,α}` near `z` and `DΦ(z)` is
invertible, then `Φ` is a `C^{1,α}`-diffeomorphism from a neighbourhood `V` of `z` onto an
open set `W`, with `C^{1,α}` inverse. Mathlib gives the C¹ statement
(`HasStrictFDerivAt.to_localInverse`); the Hölder regularity of the inverse is standard.
Used in: Lemma `normal_form`. -/
axiom ax_holder_inverse {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {Ω : Set P2} (hΩ : IsOpen Ω)
    {Φ : P2 → P2} (hΦ : IsCkAlpha 1 α Ω (fun q => (Φ q).1) ∧ IsCkAlpha 1 α Ω (fun q => (Φ q).2))
    {z : P2} (hz : z ∈ Ω) (hinv : IsUnit (fderiv ℝ Φ z)) :
    ∃ (V W : Set P2) (Ψ : P2 → P2), IsOpen V ∧ IsOpen W ∧ z ∈ V ∧ V ⊆ Ω ∧ Φ z ∈ W ∧
      Set.InjOn Φ V ∧ Φ '' V = W ∧ Set.LeftInvOn Ψ Φ V ∧ Set.RightInvOn Ψ Φ V ∧
      IsCkAlpha 1 α W (fun w => (Ψ w).1) ∧ IsCkAlpha 1 α W (fun w => (Ψ w).2)

/-- **AX3 (gluing formula for BV across a line; AFP §3.8).** Let `u` be `C¹` with
integrable gradient on each open half of the square `Q_r` (split by `{x = 0}`), with
one-sided traces `up`, `down` on `{x=0}`. Then `u ∈ BV(Q_r)` and its distributional
derivative has no Cantor part, its absolutely continuous part is the pointwise gradient
and its jump part is `(up − down)⊗e₁ ℋ¹⌞{x=0}`.  In the identity below this is the
statement `∫ u div φ = −∫ ∇u·φ − ∫ (up−down) φ₁(0,y) dy` for all admissible test fields.
Used in: Proposition `BV_and_jump`. -/
axiom ax_bv_gluing {r : ℝ} (hr : 0 < r) (u : P2 → ℝ) (up down : ℝ → ℝ)
    (hU : IntegrableOn u (Qbox r))
    (hPlus : ContDiffOn ℝ 1 u (Qbox r ∩ {q | 0 < q.1}))
    (hMinus : ContDiffOn ℝ 1 u (Qbox r ∩ {q | q.1 < 0}))
    (hGradPlus : IntegrableOn (fun q => ‖fderiv ℝ u q‖) (Qbox r ∩ {q | 0 < q.1}))
    (hGradMinus : IntegrableOn (fun q => ‖fderiv ℝ u q‖) (Qbox r ∩ {q | q.1 < 0}))
    (hTrP : ∀ᵐ y ∂(volume.restrict (Ioo (-r) r)),
      Tendsto (fun x => u (x, y)) (𝓝[>] 0) (𝓝 (up y)))
    (hTrM : ∀ᵐ y ∂(volume.restrict (Ioo (-r) r)),
      Tendsto (fun x => u (x, y)) (𝓝[<] 0) (𝓝 (down y)))
    (hJ : IntervalIntegrable (fun y => up y - down y) volume (-r) r) :
    ∀ φ : P2 → P2, IsTestField (Qbox r) φ →
      ∫ q in Qbox r, u q * divF φ q =
        -(∫ q in Qbox r, (fderiv ℝ u q (1, 0) * (φ q).1 + fderiv ℝ u q (0, 1) * (φ q).2))
          - ∫ y in (-r)..r, (up y - down y) * (φ (0, y)).1

/-! ## §2b. Elementary lemmas that are provable in Lean (statements only) -/

/-- Left invariance of `X₁, X₂` (paper §2, "left translations preserve X₁, X₂"). Proof: chain
rule for the affine map `p ↦ lt q p`, whose derivative is `(1,0,-y_q/2)`-type; check on basis. -/
theorem X1_left_invariant (q p : H3) (f : H3 → ℝ) (hf : DifferentiableAt ℝ f (lt q p)) :
    X1 (fun z => f (lt q z)) p = X1 f (lt q p) := by
  sorry

theorem X2_left_invariant (q p : H3) (f : H3 → ℝ) (hf : DifferentiableAt ℝ f (lt q p)) :
    X2 (fun z => f (lt q z)) p = X2 f (lt q p) := by
  sorry

/-- `[X₁,X₂] = ∂_t` (paper (1.1)). Proof: symmetry of second derivatives
(`ContDiffAt.isSymmSndFDerivAt`). -/
theorem lie_bracket_eq_dt (f : H3 → ℝ) (p : H3) (hf : ContDiffAt ℝ 2 f p) :
    X1 (fun z => X2 f z) p - X2 (fun z => X1 f z) p = fderiv ℝ f p (0, 0, 1) := by
  sorry

/-- Characteristic points, intrinsic form: `p ∈ C(S)` iff `X₁f(p) = X₂f(p) = 0` for any
local defining function `f` at `p`. Proof: `ker df_p = T_pS` and `D_p = span{X₁,X₂}`. -/
theorem charSet_iff_X (α : ℝ) (S : Set H3) (p : H3) (U : Set H3) (f : H3 → ℝ)
    (hf : IsDefFun α S U f) (hp : p ∈ S ∩ U) :
    p ∈ charSet α S ↔ X1 f p = 0 ∧ X2 f p = 0 := by
  sorry

/-- Lemma 2.1 (paper (2.1)): for the defining function `f = t − g` of a graph,
`X₁f = −g_x − y/2`, `X₂f = −g_y + x/2`, i.e. `(X₁f, X₂f) = V`. -/
theorem graph_X_eq_V (α : ℝ) (Ω : Set P2) (g : P2 → ℝ) (hg : IsCkAlpha 2 α Ω g)
    (z : H3) (hz : (z.1, z.2.1) ∈ Ω) :
    X1 (fun w => w.2.2 - g (w.1, w.2.1)) z = (Vgraph g (z.1, z.2.1)).1 ∧
      X2 (fun w => w.2.2 - g (w.1, w.2.1)) z = (Vgraph g (z.1, z.2.1)).2 := by
  sorry

/-- Lemma 2.2 (paper (2.3)): `∂_x V₂ − ∂_y V₁ = 1`. Proof: symmetry of second derivatives. -/
theorem curl_V_eq_one (α : ℝ) (Ω : Set P2) (hΩ : IsOpen Ω) (g : P2 → ℝ)
    (hg : IsCkAlpha 2 α Ω g) (q : P2) (hq : q ∈ Ω) :
    fderiv ℝ (fun w => (Vgraph g w).2) q (1, 0) -
      fderiv ℝ (fun w => (Vgraph g w).1) q (0, 1) = 1 := by
  sorry

/-- Lemma 2.3: the horizontal mean curvature of a graph is the planar divergence of
`N = V/|V|` (paper (2.2)): `H = ∂_x N₁ + ∂_y N₂` wherever `V ≠ 0`. -/
theorem H_eq_div_N (α : ℝ) (Ω : Set P2) (g : P2 → ℝ) (hg : IsCkAlpha 2 α Ω g)
    (q : P2) (hq : q ∈ Ω) (hV : Vgraph g q ≠ 0) :
    hMeanCurv (fun w => w.2.2 - g (w.1, w.2.1)) (graphMap g q) =
      fderiv ℝ (fun w => (normalize2 (Vgraph g w)).1) q (1, 0) +
      fderiv ℝ (fun w => (normalize2 (Vgraph g w)).2) q (0, 1) := by
  sorry

/-- Lemma 2.4 (paper (2.2), inequality): `|H| ≤ √2 |DN|`. Elementary (Cauchy–Schwarz). -/
theorem H_le_frob (α : ℝ) (Ω : Set P2) (g : P2 → ℝ) (hg : IsCkAlpha 2 α Ω g)
    (q : P2) (hq : q ∈ Ω) (hV : Vgraph g q ≠ 0) :
    |hMeanCurv (fun w => w.2.2 - g (w.1, w.2.1)) (graphMap g q)| ≤
      Real.sqrt 2 * frob (fderiv ℝ (fun w => normalize2 (Vgraph g w)) q) := by
  sorry

/-- Characteristic set in a graph chart is the zero set of `V` (paper §2). -/
theorem charSet_graph_iff (α : ℝ) (S U : Set H3) (g : P2 → ℝ) (Ω : Set P2)
    (hchart : IsGraphChart α S U g Ω) (q : P2) (hq : q ∈ Ω) :
    graphMap g q ∈ charSet α S ↔ Vgraph g q = 0 := by
  sorry

/-! ## §3. Normal form (paper Lemma 3.1) -/

/-- Orthogonality of a linear map `R : ℝ² → ℝ²` (preserves the Euclidean norm). -/
def IsOrthoP2 (R : P2 →ₗ[ℝ] P2) : Prop :=
  ∀ v : P2, (R v).1 ^ 2 + (R v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2

/-- **Lemma 3.1 (normal form).** Let `V = (V₁,V₂)` be `C^{1,α}` near `0`, `V(0) = 0`,
with `∂_xV₂ − ∂_yV₁ = 1`. Then there are an open neighbourhood `Ω` of `0`, an orthogonal
`R`, and a `C^{1,α}` diffeomorphism `Φ` of `Ω` onto an open set with inverse `Ψ`, and a
`C^{1,α}` function `b` with `b(0) = 0`, such that `R·V(Ψ w) = (w₁, b(w))` on `Φ(Ω)`.
Proof plan: pick `R` rotating a non-zero column of `DV(0)` to `|c| e₁`; put
`Φ(x,y) = (Z₁(x,y), y)` (or `(Z₁, x)`); apply AX2 at `0` for the local inverse. -/
theorem normal_form {α : ℝ} (hα : 0 < α ∧ α ≤ 1) (V : P2 → P2) (Ω₀ : Set P2)
    (hΩ₀ : IsOpen Ω₀) (hV0 : (0 : P2) ∈ Ω₀) (hVC : IsCkAlpha 1 α Ω₀ (fun q => (V q).1) ∧
      IsCkAlpha 1 α Ω₀ (fun q => (V q).2))
    (hVz : V (0, 0) = 0)
    (hcurl : ∀ q ∈ Ω₀, fderiv ℝ (fun w => (V w).2) q (1, 0) -
      fderiv ℝ (fun w => (V w).1) q (0, 1) = 1) :
    ∃ (Ω : Set P2) (R : P2 →ₗ[ℝ] P2) (Φ Ψ : P2 → P2) (b : P2 → ℝ),
      IsOpen Ω ∧ (0 : P2) ∈ Ω ∧ Ω ⊆ Ω₀ ∧ IsOrthoP2 R ∧ Φ (0, 0) = 0 ∧
      IsOpen (Φ '' Ω) ∧ Set.InjOn Φ Ω ∧ Set.LeftInvOn Ψ Φ Ω ∧ Set.RightInvOn Ψ Φ Ω ∧
      IsCkAlpha 1 α Ω (fun q => (Φ q).1) ∧ IsCkAlpha 1 α Ω (fun q => (Φ q).2) ∧
      IsCkAlpha 1 α (Φ '' Ω) (fun w => (Ψ w).1) ∧ IsCkAlpha 1 α (Φ '' Ω) (fun w => (Ψ w).2) ∧
      IsCkAlpha 1 α (Φ '' Ω) b ∧ b (0, 0) = 0 ∧
      ∀ w ∈ Φ '' Ω, R (V (Ψ w)) = (w.1, b w) := by
  sorry

/-- Consequence of Lemma 3.1 (paper §3, last paragraph): the zero set of `V` is
`Φ⁻¹({0} × E)` with `E = {h = 0}`, `h(v) = b(0,v)`. -/
theorem zero_set_normal_form (V : P2 → P2) (Ω : Set P2) (Φ Ψ : P2 → P2) (b : P2 → ℝ)
    (R : P2 →ₗ[ℝ] P2) (hR : IsOrthoP2 R) (w : P2) (hw : w ∈ Φ '' Ω)
    (hnf : R (V (Ψ w)) = (w.1, b w)) :
    V (Ψ w) = 0 ↔ w.1 = 0 ∧ b w = 0 := by
  sorry

/-! ## §4. Pointwise bound (paper Lemma 4.1 and the x-integrals) -/

/-- **Lemma 4.1.** For `b ∈ C^{1,α}(Q₂)` (with `Q₂` as a convenient larger box), there is
`C` such that at every point `q ∈ Q_{r₀}` with `V(q) ≠ 0`:
`|DN| ≤ C (|h(y)| + |x|^{1+α} + |x||h'(y)|) / (x² + h(y)²)`. -/
theorem pointwise_bound {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (b : P2 → ℝ) (hb : IsCkAlpha 1 α (Qbox 2) b) :
    ∃ C : ℝ, ∀ q ∈ Qbox r0, Vnf b q ≠ 0 →
      frob (fderiv ℝ (Nnf b) q) ≤
        C * (|hTr b q.2| + |q.1| ^ (1 + α) + |q.1| * |deriv (hTr b) q.2|) /
          (q.1 ^ 2 + (hTr b q.2) ^ 2) := by
  sorry

/-- Lemma 4.2(i): `∫_{-r}^{r} |h|/(x²+h²) dx ≤ π` for every real `h`. -/
theorem x_integral_bound (h r : ℝ) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := by
  sorry

/-- Lemma 4.2(ii): for `h ≠ 0`, `∫_{-r}^{r} |x|/(x²+h²) dx = log(1 + r²/h²)`. -/
theorem x_integral_log (h r : ℝ) (hh : h ≠ 0) (hr : 0 ≤ r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by
  sorry

/-- Lemma 4.2(iii): `∫_{-r}^{r} |x|^{1+α}/(x²+h²) dx ≤ 2 r^α/α`. -/
theorem x_integral_power (α h r : ℝ) (hα : 0 < α) (hr : 0 ≤ r) :
    ∫ x in (-r)..r, |x| ^ (1 + α) / (x ^ 2 + h ^ 2) ≤ 2 * r ^ α / α := by
  sorry

/-- Proposition 4.3 (paper (4.3)): integrating Lemma 4.1 over `Q_r` in `x` first. -/
theorem integrated_bound {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (b : P2 → ℝ) (hb : IsCkAlpha 1 α (Qbox 2) b) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫ q in Qbox r, frob (fderiv ℝ (Nnf b) q) ≤
        C * (2 * Real.pi * r + r ^ (1 + α) +
          ∫ y in (-r)..r, |deriv (hTr b) y| * Real.log (1 + r ^ 2 / (hTr b y) ^ 2)) := by
  sorry

/-! ## §5. The logarithmic integral (paper §5) -/

/-- Lemma 5.0 (paper (5.2)): scaling of `L^p` norms of `F_r(τ) = log(1 + r²/τ²)`. -/
theorem Fr_scaling (p : ℝ) (hp : 1 ≤ p) (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    ∫ τ in (-(L * r))..(L * r), (Real.log (1 + r ^ 2 / τ ^ 2)) ^ p =
      r * ∫ s in (-L)..L, (Real.log (1 + 1 / s ^ 2)) ^ p := by
  sorry

/-- **Lemma 5.1 (the logarithmic integral).** For `h ∈ C^{1,α}` near `[-r₀, r₀]`, `h(0)=0`:
`∫_{-r}^{r} |h'(y)| log(1 + r²/h(y)²) dy ≤ C r` for `0 < r ≤ r₀`. -/
theorem log_integral {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (h : ℝ → ℝ) (hh : IsCkAlpha 1 α (Ioo (-2) 2) h) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      IntervalIntegrable (fun y => |deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2))
          volume (-r) r ∧
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2) ≤ C * r := by
  sorry

/-- Proposition 5.2 (paper (5.4)): `∫_{Q_r} |DN| ≤ C r`. Consequence of Prop 4.3 and Lemma 5.1. -/
theorem DN_L1_bound {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (b : P2 → ℝ) (hb : IsCkAlpha 1 α (Qbox 2) b) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      IntegrableOn (fun q => frob (fderiv ℝ (Nnf b) q)) (Qbox r) ∧
      ∫ q in Qbox r, frob (fderiv ℝ (Nnf b) q) ≤ C * r := by
  sorry

/-! ## §6. Theorem 1.1(a): integrability of the mean curvature -/

/-- Lemma 6.1 (paper §6, (3.3)): transfer of the disc integral to the normal form.
`N = normalize2 ∘ V` in original coordinates, `Ñ = Nnf b` in normal coordinates.
Proof: `DN = Rᵀ (DÑ∘Φ) DΦ` (chain rule), `|det DΦ⁻¹|` bounded, and `Φ(disc r) ⊆ Q_{Λr}`. -/
theorem disc_transfer {α : ℝ} (hα : 0 < α ∧ α ≤ 1) (V : P2 → P2) (Ω : Set P2)
    (R : P2 →ₗ[ℝ] P2) (hR : IsOrthoP2 R) (Φ Ψ : P2 → P2) (b : P2 → ℝ) (Λ r0 : ℝ)
    (hΛ : 0 < Λ) (hΩ : IsOpen Ω) (hnf : ∀ w ∈ Φ '' Ω, R (V (Ψ w)) = (w.1, b w))
    (hb : IsCkAlpha 1 α (Qbox 2) b) (hdisc : ∀ r, 0 < r → Λ * r ≤ r0 →
      {q : P2 | q.1 ^ 2 + q.2 ^ 2 < r ^ 2} ⊆ Ω ∧
        Φ '' {q : P2 | q.1 ^ 2 + q.2 ^ 2 < r ^ 2} ⊆ Qbox (Λ * r)) :
    ∃ C : ℝ, ∀ r, 0 < r → Λ * r ≤ r0 →
      ∫ q in {q : P2 | q.1 ^ 2 + q.2 ^ 2 < r ^ 2},
          frob (fderiv ℝ (fun z => normalize2 (V z)) q) ≤
        C * ∫ w in Qbox (Λ * r), frob (fderiv ℝ (Nnf b) w) := by
  sorry

/-- Null-projection statement (paper §6): in a graph chart, `{q ∈ Ω : graphMap g q ∈ C(S)}`
is Lebesgue-null. Proof: it lies in `Φ⁻¹({0}×E)`, a subset of a `C¹` curve. -/
theorem charSet_null_in_chart (α : ℝ) (S U : Set H3) (g : P2 → ℝ) (Ω : Set P2)
    (hchart : IsGraphChart α S U g Ω) :
    volume {q : P2 | q ∈ Ω ∧ graphMap g q ∈ charSet α S} = 0 := by
  sorry

/-- **Theorem 1.1(a).** (a1) `σ(C(S)) = 0` (in every graph chart). (a2) For `p ∈ S` there
are a defining function `f` near `p`, a chart `(g, Ω)`, `C`, `r_p > 0` such that for
`0 < r < r_p`: `S ∩ B(p,r)` lies in the chart, `|H|` is `σ`-integrable there, and
`∫_{S∩B(p,r)} |H| dσ ≤ C r`. -/
theorem thm_1_1_a {α : ℝ} (hα : 0 < α ∧ α ≤ 1) (S : Set H3) (hS : IsEmbeddedSurface α S)
    (G : RiemMetric) :
    (∀ (U : Set H3) (g : P2 → ℝ) (Ω : Set P2), IsGraphChart α S U g Ω →
        graphIntegral G g Ω (fun _ => 1) (charSet α S) = 0) ∧
    (∀ p ∈ S, ∃ (U : Set H3) (f : H3 → ℝ), p ∈ U ∧ IsDefFun α S U f ∧
      ∃ (C rp : ℝ), 0 < rp ∧ ∃ (g : P2 → ℝ) (Ω : Set P2), IsGraphChart α S U g Ω ∧
        p ∈ graphMap g '' Ω ∧ ∀ r : ℝ, 0 < r → r < rp →
          S ∩ eucBall p r ⊆ graphMap g '' Ω ∧
          IntegrableOn (fun q => |hMeanCurv f (graphMap g q)| * areaDensity G g q)
            {q | q ∈ Ω ∧ graphMap g q ∈ eucBall p r} ∧
          graphIntegral G g Ω (fun q => |hMeanCurv f q|) (eucBall p r) ≤ C * r) := by
  sorry

/-! ## §7. Theorem 1.1(b): the horizontal normal -/

/-- Lemma 7.1 (paper §7, traces): for `h(y) = 0`, the one-sided limits of `N` at `(0,y)`
are `N^± = ±(1, b_x(0,y))/√(1+b_x(0,y)²)`; for `h(y) ≠ 0`, `N` is continuous at `(0,y)`. -/
theorem N_traces {α : ℝ} (hα : 0 < α ∧ α ≤ 1) (b : P2 → ℝ) (hb : IsCkAlpha 1 α (Qbox 2) b)
    (y : ℝ) (hy : y ∈ Ioo (-2 : ℝ) 2) :
    (hTr b y ≠ 0 → ContinuousAt (Nnf b) (0, y)) ∧
    (hTr b y = 0 →
      Tendsto (fun x => Nnf b (x, y)) (𝓝[>] 0)
        (𝓝 (1 / Real.sqrt (1 + fderiv ℝ b (0, y) (1, 0) ^ 2),
            fderiv ℝ b (0, y) (1, 0) / Real.sqrt (1 + fderiv ℝ b (0, y) (1, 0) ^ 2))) ∧
      Tendsto (fun x => Nnf b (x, y)) (𝓝[<] 0)
        (𝓝 (-1 / Real.sqrt (1 + fderiv ℝ b (0, y) (1, 0) ^ 2),
            -fderiv ℝ b (0, y) (1, 0) / Real.sqrt (1 + fderiv ℝ b (0, y) (1, 0) ^ 2)))) := by
  sorry

/-- Proposition 7.2 (paper Prop. 7.1): `N ∈ BV(Q_r)` and its distributional derivative is
`DN dx dy + (N⁺−N⁻)⊗e₁ ℋ¹⌞({0}×E)`. Proof: apply AX3 on the two open halves; the
one-sided traces are Lemma 7.1; `N` is continuous off `{0}×E`, so the jump vanishes there. -/
theorem BV_and_jump {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (b : P2 → ℝ) (hb : IsCkAlpha 1 α (Qbox 2) b) (r : ℝ) (hr : 0 < r) (hr' : r ≤ r0) :
    IsBVOn (Qbox r) (fun q => (Nnf b q).1) ∧ IsBVOn (Qbox r) (fun q => (Nnf b q).2) := by
  sorry

/-- Lemma 7.3 (paper §7, "W^{1,1} iff E null" — the step the paper leaves implicit):
`N ∈ W^{1,1}(Q_r)` iff `|{y ∈ (-r,r) : h(y) = 0}| = 0`.
Proof: (⇐) the jump term vanishes, so `DN ∈ L¹`. (⇒) test with `φ(x,y) = ψ(y) χ_ε(x)`, `ε→0`:
the `DN`-term and the `W^{1,1}`-term tend to 0, leaving `∫_E 2/√(1+b_x²) ψ = 0` for all `ψ`. -/
theorem N_W11_iff {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (b : P2 → ℝ) (hb : IsCkAlpha 1 α (Qbox 2) b) (r : ℝ) (hr : 0 < r) (hr' : r ≤ r0) :
    IsW11Loc (Qbox r) (fun q => (Nnf b q).1) ∧ IsW11Loc (Qbox r) (fun q => (Nnf b q).2) ↔
      volume {y : ℝ | y ∈ Ioo (-r) r ∧ hTr b y = 0} = 0 := by
  sorry

/-- Lemma 7.4 (paper §7, end of proof of (b)): the zero set `E_r = {y ∈ (-r,r) : h(y)=0}`
is Lebesgue-null iff the corresponding piece `Γ_r` of the characteristic set has `ℋ¹ = 0`.
Here `Γ_r = graphMap g (Ψ({0}×E_r))`. Proof: `y ↦ graphMap g (Ψ(0,y))` and
`q ↦ (Φ q).2` are Lipschitz on the relevant sets; apply
`LipschitzOnWith.hausdorffMeasure_image_le` in both directions, and `ℋ¹ = Lebesgue` on `ℝ`. -/
theorem E_null_iff_H1 (α : ℝ) (S U : Set H3) (g : P2 → ℝ) (Ω : Set P2)
    (hchart : IsGraphChart α S U g Ω) (b : P2 → ℝ) (Φ Ψ : P2 → P2) (r : ℝ) (hr : 0 < r)
    (K1 K2 : NNReal)
    (hLip1 : LipschitzOnWith K1 (fun y => graphMap g (Ψ (0, y))) (Ioo (-r) r))
    (hLip2 : LipschitzOnWith K2 (fun q => (Φ q).2) (Ψ '' Qbox r)) (hsub : Ψ '' Qbox r ⊆ Ω) :
    volume {y : ℝ | y ∈ Ioo (-r) r ∧ hTr b y = 0} = 0 ↔
      μH[1] (graphMap g '' (Ψ '' {w : P2 | w ∈ Qbox r ∧ w.1 = 0 ∧ b w = 0})) = 0 := by
  sorry

/-- **Theorem 1.1(b).** Let `f` be a defining function for `S` on `U`, `ν = nuVec f`.
(b1) `ν` is locally `BV` near every point of `S ∩ U` (in graph charts).
(b2) `ν` is locally `W^{1,1}` near every point of `S ∩ U` iff `ℋ¹(C(S) ∩ U) = 0`. -/
theorem thm_1_1_b {α : ℝ} (hα : 0 < α ∧ α ≤ 1) (S U : Set H3) (f : H3 → ℝ)
    (hS : IsEmbeddedSurface α S) (hf : IsDefFun α S U f) :
    (∀ p ∈ S ∩ U, ∃ (g : P2 → ℝ) (Ω : Set P2), IsGraphChart α S U g Ω ∧
        p ∈ graphMap g '' Ω ∧ IsBVLocVec Ω (fun q => nuVec f (graphMap g q))) ∧
    ((∀ p ∈ S ∩ U, ∃ (g : P2 → ℝ) (Ω : Set P2), IsGraphChart α S U g Ω ∧
        p ∈ graphMap g '' Ω ∧ IsW11LocVec Ω (fun q => nuVec f (graphMap g q))) ↔
      μH[1] (charSet α S ∩ U) = 0) := by
  sorry

/-! ## §8. Examples (paper §8) -/

/-- Example 8.1/8.2 setup: for `h` continuous, the surface `S_h` is the graph of
`g(x,y) = -x²/2 - xy/2 - ∫_0^y h`, and its horizontal gradient is `V = (x, x + h(y))`. -/
theorem V_of_Sh (h : ℝ → ℝ) (hh : Continuous h) (x y : ℝ) :
    Vgraph (fun q => -q.1 ^ 2 / 2 - q.1 * q.2 / 2 - ∫ s in (0 : ℝ)..q.2, h s) (x, y) =
      (x, x + h y) := by
  sorry

end HMC
