import Mathlib

/-!
# Horizontal mean curvature near characteristic points in the Heisenberg group

Lean skeleton for Theorem 1.1 of the paper in `paper.pdf`.

* Definitions are complete (they must typecheck and have the intended meaning).
* Statements of the key intermediate results are given. Their proofs are `sorry`,
  each one is a proof obligation listed in `PLAN.md`.
* `axiom` is used only for standard results from the literature that are absent from
  Mathlib (see the section "Standard results").  Nothing proved in the paper is an axiom.

Conventions: planar points are `ℝ × ℝ` (coordinates `z.1 = x`, `z.2 = y`), ambient points
are `R3 := EuclideanSpace ℝ (Fin 3)` (coordinates `p 0 = x`, `p 1 = y`, `p 2 = t`) with the
Euclidean metric, so `Metric.ball` is the Euclidean ball B(p, r).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace HorizontalCurvature

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector `e_i` of `ℝ³`. -/
def e3 (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- The point `(a, b, c)` of `ℝ³`. -/
def toR3 (a b c : ℝ) : R3 := a • e3 0 + b • e3 1 + c • e3 2

/-! ## 1. Hölder classes (Mathlib has no `C^{k,α}` on open sets) -/

/-- `G` is α-Hölder on `U` locally: every point of `U` has a neighbourhood on which the
Hölder estimate holds with some constant. -/
def LocalHolderOn {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (G : E → F) (U : Set E) (α : ℝ) : Prop :=
  ∀ x ∈ U, ∃ ε > 0, ∃ C : ℝ, ∀ y ∈ U ∩ Metric.ball x ε, ∀ z ∈ U ∩ Metric.ball x ε,
    dist (G y) (G z) ≤ C * dist y z ^ α

/-- `f ∈ C^{k,α}(U)` : `C^k` on `U` with locally α-Hölder k-th derivative. -/
def IsCkAlpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (U : Set E) (α : ℝ) : Prop :=
  ContDiffOn ℝ k f U ∧ LocalHolderOn (fun y => iteratedFDeriv ℝ k f y) U α

/-! ## 2. Heisenberg geometry -/

/-- Horizontal fields `X₁ = ∂x − (y/2) ∂t`, `X₂ = ∂y + (x/2) ∂t` (as vectors at `p`). -/
def X1vec (p : R3) : R3 := e3 0 - (p 1 / 2) • e3 2
def X2vec (p : R3) : R3 := e3 1 + (p 0 / 2) • e3 2

/-- The derivative `X F (p) = dF_p(X(p))` of a function along a vector field `X`. -/
def Xop (X : R3 → R3) (F : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ F p (X p)

def X1 (F : R3 → ℝ) (p : R3) : ℝ := Xop X1vec F p
def X2 (F : R3 → ℝ) (p : R3) : ℝ := Xop X2vec F p

/-- Horizontal gradient length `W = (X₁f)² + (X₂f)²)^{1/2}`. -/
def W (f : R3 → ℝ) (p : R3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal unit normal `ν = ((X₁f) X₁ + (X₂f) X₂) / W`  (paper, (1.2)). -/
def horizNormal (f : R3 → ℝ) (p : R3) : R3 :=
  (X1 f p / W f p) • X1vec p + (X2 f p / W f p) • X2vec p

/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`  (paper, (1.2)). -/
def horizMeanCurv (f : R3 → ℝ) (p : R3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- The Heisenberg left translation `q · p` (group law `(x,y,t)(x',y',t') =
(x+x', y+y', t+t'+(xy'−yx')/2)`). -/
def leftMul (q p : R3) : R3 :=
  toR3 (q 0 + p 0) (q 1 + p 1) (q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2)

/-! ## 3. Surfaces -/

/-- `f` is a local defining function for `S` on the open set `U` (paper, Section 1):
`f ∈ C^{2,α}(U)`, `∇f ≠ 0` on `U`, and `S ∩ U = {f = 0}`. -/
structure IsLocalDefiningFn (S U : Set R3) (α : ℝ) (f : R3 → ℝ) : Prop where
  isOpen : IsOpen U
  regularity : IsCkAlpha 2 f U α
  gradient_ne_zero : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero_set : S ∩ U = {q ∈ U | f q = 0}

/-- `S` is an embedded `C^{2,α}` surface without boundary: near each of its points it is
the regular zero set of a `C^{2,α}` function. -/
def IsEmbeddedC2AlphaSurface (S : Set R3) (α : ℝ) : Prop :=
  ∀ p ∈ S, ∃ (U : Set R3) (f : R3 → ℝ), p ∈ U ∧ IsLocalDefiningFn S U α f

/-- The characteristic set `C(S) = {p ∈ S : T_pS = D_p}`.  Since `D_p` is spanned by
`X₁(p), X₂(p)` and `T_pS = ker dF_p`, this is equivalent to `X₁f(p) = X₂f(p) = 0`
for any local defining function `f`. -/
def charSet (S : Set R3) (α : ℝ) : Set R3 :=
  {p | p ∈ S ∧ ∀ (U : Set R3) (f : R3 → ℝ), p ∈ U → IsLocalDefiningFn S U α f →
      X1 f p = 0 ∧ X2 f p = 0}

/-- Local graph chart `z ↦ (z₁, z₂, g(z))` over the planar point `z`. -/
def graphChart (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : R3 := toR3 z.1 z.2 (g z)

/-- `σ` is a surface measure on `S` induced by a smooth Riemannian metric on `ℝ³`.
Modelled abstractly: `σ` is carried by `S`, and near each point of `S` it is, in a local
graph chart, a continuous positive density `ω` times planar Lebesgue measure.
(This is the defining property of the induced Riemannian area measure.) -/
def IsRiemannianSurfaceMeasure (S : Set R3) (σ : Measure R3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ p ∈ S, ∃ (V : Set (ℝ × ℝ)) (g ω : ℝ × ℝ → ℝ),
    IsOpen V ∧ p ∈ graphChart g '' V ∧ graphChart g '' V ⊆ S ∧
    ContinuousOn ω V ∧ (∀ z ∈ V, 0 < ω z) ∧
    ∀ A ⊆ V, MeasurableSet A →
      σ (graphChart g '' A) = ∫⁻ z in A, ENNReal.ofReal (ω z)

/-- `|H|` is the absolute horizontal mean curvature of `S` (well defined off `C(S)`,
where it is independent of the local defining function up to sign). -/
def IsAbsMeanCurvature (S : Set R3) (α : ℝ) (Habs : R3 → ℝ) : Prop :=
  ∀ (U : Set R3) (f : R3 → ℝ), IsLocalDefiningFn S U α f →
    ∀ q ∈ U ∩ S, W f q ≠ 0 → Habs q = |horizMeanCurv f q|

/-! ## 4. Planar BV and Sobolev classes (Mathlib has neither on open sets) -/

/-- The basis vectors `e₁ = (1,0)`, `e₂ = (0,1)` of the plane. -/
def planeBasis : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- Scalar `BV_loc(U)`: `F ∈ L¹_loc(U)` and the distributional derivatives `∂_j F` are
Radon measures on `U`. -/
def IsBVloc (F : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ K ⊆ U, IsCompact K → IntegrableOn F K) ∧
  ∃ μ : Fin 2 → Measure (ℝ × ℝ),
    (∀ j, ∀ K ⊆ U, IsCompact K → μ j K < ⊤) ∧
    ∀ j (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ⊤ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ z, F z * fderiv ℝ ψ z (planeBasis j) = - ∫ z, ψ z ∂(μ j)

/-- Scalar `W^{1,1}_loc(U)`: the distributional derivatives are locally integrable. -/
def IsW11loc (F : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ G : ℝ × ℝ → Fin 2 → ℝ,
    (∀ K ⊆ U, IsCompact K → ∀ j, IntegrableOn (fun z => G z j) K) ∧
    ∀ j (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ⊤ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ z, F z * fderiv ℝ ψ z (planeBasis j) = - ∫ z, ψ z * G z j

/-- Vector-valued `BV_loc` / `W^{1,1}_loc` (componentwise). -/
def IsBVlocVec (F : ℝ × ℝ → R3) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ i : Fin 3, IsBVloc (fun z => F z i) U

def IsW11locVec (F : ℝ × ℝ → R3) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ i : Fin 3, IsW11loc (fun z => F z i) U

/-- Planar-valued `BV_loc` (componentwise). -/
def IsBVlocPlane (F : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsBVloc (fun z => (F z).1) U ∧ IsBVloc (fun z => (F z).2) U

/-! ## 5. Standard results from the literature (axioms; not in Mathlib) -/

/-- Implicit function theorem for `C^{2,α}` functions: near a point where `∂_t f ≠ 0`,
the zero set of `f` is a `C^{2,α}` graph over the `(x,y)`-plane.  (Mathlib has the
`C^k` implicit function theorem; the Hölder refinement is standard.) -/
axiom ax_implicit_graph {α : ℝ} {f : R3 → ℝ} {U : Set R3} {p : R3}
    (hf : IsCkAlpha 2 f U α) (hp : p ∈ U) (hdt : fderiv ℝ f p (e3 2) ≠ 0) :
    ∃ (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (W' : Set R3), IsOpen W' ∧ p ∈ W' ∧
      IsCkAlpha 2 g V α ∧ W' ∩ {q | f q = 0} = W' ∩ graphChart g '' V

/-- `C^{1,α}` inverse function theorem.  (Derivable from Mathlib's
`HasStrictFDerivAt.localInverse` plus the elementary fact that the derivative of the
inverse is a Hölder-continuous expression of the derivative of the map.) -/
axiom ax_C1alpha_inverse {Φ : ℝ × ℝ → ℝ × ℝ} {α : ℝ} {U : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΦ : IsCkAlpha 1 Φ U α)
    (hD : IsUnit (fderiv ℝ Φ z₀)) :
    ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧ z₀ ∈ Ω ∧ Ω ⊆ U ∧ ∃ Ψ : ℝ × ℝ → ℝ × ℝ,
      Set.LeftInvOn Ψ Φ Ω ∧ IsOpen (Φ '' Ω) ∧ IsCkAlpha 1 Ψ (Φ '' Ω) α

/-- Chain rule for BV under `C¹` diffeomorphisms with bounded derivatives (Ambrosio–Fusco–
Pallara, Thm 3.16).  `Φ : U → V` is a bi-Lipschitz `C¹` map with inverse `Ψ`. -/
axiom ax_BV_chain_rule {Φ Ψ : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)} {F : ℝ × ℝ → R3}
    (hΦ : ContDiffOn ℝ 1 Φ U) (hΨ : ContDiffOn ℝ 1 Ψ V) (hMaps : MapsTo Φ U V)
    (hInv : Set.LeftInvOn Ψ Φ U) (hBdd : ∃ M : ℝ, ∀ z ∈ U,
      ‖fderiv ℝ Φ z‖ ≤ M ∧ ‖fderiv ℝ Ψ (Φ z)‖ ≤ M)
    (hF : IsBVlocVec F V) :
    IsBVlocVec (F ∘ Φ) U

/-! ## 6. Section 2: reduction to a planar field -/

/-- The graph defining function `f(q) = t − g(x,y)`. -/
def graphDefFn (g : ℝ × ℝ → ℝ) (q : R3) : ℝ := q 2 - g (q 0, q 1)

/-- Left translations preserve the horizontal frame: `dL_q(X_i(p)) = X_i(q·p)`. -/
lemma left_invariance_X1 (q p : R3) :
    fderiv ℝ (leftMul q) p (X1vec p) = X1vec (leftMul q p) := by
  sorry

lemma left_invariance_X2 (q p : R3) :
    fderiv ℝ (leftMul q) p (X2vec p) = X2vec (leftMul q p) := by
  sorry

/-- Paper (2.1): for the graph defining function, `V = (X₁f, X₂f)` is given explicitly. -/
lemma horizontal_gradient_graph {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (q : R3) :
    X1 (graphDefFn g) q = -(deriv (fun s => g (s, q 1)) (q 0)) - q 1 / 2 ∧
    X2 (graphDefFn g) q = -(deriv (fun s => g (q 0, s)) (q 1)) + q 0 / 2 := by
  sorry

/-- The planar field `V = (X₁f, X₂f)` for `f = t − g(x,y)`  (paper (2.1)):
`V(x,y) = (−∂x g − y/2, −∂y g + x/2)`. -/
def planarV (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(deriv (fun s => g (s, z.2)) z.1) - z.2 / 2, -(deriv (fun s => g (z.1, s)) z.2) + z.1 / 2)

/-- Unit planar field `N = V/|V|` (Euclidean norm of `V`). -/
def planarN (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((planarV g z).1 / Real.sqrt ((planarV g z).1 ^ 2 + (planarV g z).2 ^ 2),
   (planarV g z).2 / Real.sqrt ((planarV g z).1 ^ 2 + (planarV g z).2 ^ 2))

/-- Paper (2.3): `∂x V₂ − ∂y V₁ = 1`, i.e. `[X₁,X₂]f = 1`. -/
lemma commutator_identity {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) :
    deriv (fun s => (planarV g (s, z.2)).2) z.1 -
      deriv (fun s => (planarV g (z.1, s)).1) z.2 = 1 := by
  sorry

/-- Paper (2.2): `ν = N₁X₁ + N₂X₂` on the graph `t = g(x,y)`, with `N = planarN g`. -/
lemma horizNormal_graph {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (q : R3)
    (hW : W (graphDefFn g) q ≠ 0) :
    horizNormal (graphDefFn g) q =
      (planarN g (q 0, q 1)).1 • X1vec q + (planarN g (q 0, q 1)).2 • X2vec q := by
  sorry

/-- Paper (2.2): `H = ∂xN₁ + ∂yN₂`, hence `|H| ≤ 2|DN|` where `|DN|` is the operator norm
of the derivative of the planar field `N` (sup-norm on `ℝ×ℝ`). -/
lemma horizMeanCurv_graph {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (q : R3)
    (hW : W (graphDefFn g) q ≠ 0) :
    horizMeanCurv (graphDefFn g) q =
      deriv (fun s => (planarN g (s, q 1)).1) (q 0) +
        deriv (fun s => (planarN g (q 0, s)).2) (q 1) ∧
    |horizMeanCurv (graphDefFn g) q| ≤ 2 * ‖fderiv ℝ (planarN g) (q 0, q 1)‖ := by
  sorry

/-! ## 7. Section 3: normal form -/

/-- Rotation `R ∈ O(2)` (planar). -/
def rot (c s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (c * z.1 - s * z.2, s * z.1 + c * z.2)

/-- Paper Lemma 3.1 (normal form).  Given a planar field `V` of class `C^{1,α}` on a
neighbourhood `U` of `0`, with `V(0)=0` and `∂xV₂ − ∂yV₁ = 1`, there are a neighbourhood
`Ω` of `0`, a rotation `R = rot c s`, a `C^{1,α}` map `Φ` on `Ω` with a left inverse `Ψ`
on `Ω`, such that `R V(Ψ(w)) = (w₁, b(w))` for `w ∈ Φ(Ω)`, with `b(0)=0`.
(`Φ` is a local `C^{1,α}` diffeomorphism; `Φ(Ω)` is open.) -/
lemma normal_form {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hz0 : (0 : ℝ × ℝ) ∈ U) (V : ℝ × ℝ → ℝ × ℝ) (hV : IsCkAlpha 1 V U α)
    (hV0 : V 0 = 0)
    (hcomm : ∀ z ∈ U, deriv (fun s => (V (s, z.2)).2) z.1 -
      deriv (fun s => (V (z.1, s)).1) z.2 = 1) :
    ∃ (Ω : Set (ℝ × ℝ)) (c s : ℝ) (Φ Ψ : ℝ × ℝ → ℝ × ℝ) (b : ℝ × ℝ → ℝ),
      IsOpen Ω ∧ (0 : ℝ × ℝ) ∈ Ω ∧ Ω ⊆ U ∧ c ^ 2 + s ^ 2 = 1 ∧ Φ 0 = 0 ∧ b 0 = 0 ∧
      IsCkAlpha 1 Φ Ω α ∧ Set.LeftInvOn Ψ Φ Ω ∧ IsCkAlpha 1 Ψ (Φ '' Ω) α ∧
      IsCkAlpha 1 b (Φ '' Ω) α ∧
      ∀ w ∈ Φ '' Ω, rot c s (V (Ψ w)) = (w.1, b w) := by
  sorry

/-! ## 8. Section 4: pointwise bound -/

/-- The unit field `N = (x,b)/|(x,b)|` in normal form. -/
def normalField (b : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / Real.sqrt (z.1 ^ 2 + b z ^ 2), b z / Real.sqrt (z.1 ^ 2 + b z ^ 2))

/-- `h(y) = b(0,y)`. -/
def traceH (b : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Paper Lemma 4.1: pointwise bound on `|DN|` where `V ≠ 0`. -/
lemma pointwise_bound {b : ℝ × ℝ → ℝ} {α r₀ L K : ℝ} (hα : 0 < α ∧ α ≤ 1) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (hb : IsCkAlpha 1 b (Metric.ball (0 : ℝ × ℝ) r₀) α) (hb0 : b 0 = 0)
    (hL : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r₀, ‖fderiv ℝ b z‖ ≤ L)
    (hK : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r₀, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) r₀,
      dist (fderiv ℝ b z) (fderiv ℝ b w) ≤ K * dist z w ^ α) :
    ∃ C : ℝ, ∀ z : ℝ × ℝ, z ∈ Metric.ball (0 : ℝ × ℝ) r₀ → (z.1, b z) ≠ 0 →
      ‖fderiv ℝ (normalField b) z‖ ≤
        C * (|traceH b z.2| + |z.1| ^ (1 + α) + |z.1| * |deriv (traceH b) z.2|) /
          (z.1 ^ 2 + traceH b z.2 ^ 2) := by
  sorry

/-! ## 9. Section 5: the logarithmic integral -/

/-- Paper Lemma 5.1, **with the Hölder hypothesis on `h'` made explicit**.  The paper's
proof of this lemma has a gap (the intervals `J_j = h(I_j)` need not be disjoint, so the
Cauchy–Schwarz step is not justified). The statement is still expected to be true; the
repaired proof uses `|h'(y)| ≤ K|y − e|^α` at the endpoints `e` of each monotone piece.  See
PLAN.md, item 5.1. -/
lemma log_integral_bound {h : ℝ → ℝ} {α r₀ K : ℝ} (hα : 0 < α ∧ α ≤ 1) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) (hh0 : h 0 = 0)
    (hHölder : ∀ y ∈ Icc (-r₀) r₀, ∀ w ∈ Icc (-r₀) r₀,
      |deriv h y - deriv h w| ≤ K * |y - w| ^ α) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      IntervalIntegrable (fun y => |deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2))
        volume (-r) r ∧
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2) ≤ C * r := by
  sorry

/-- Paper (5.4): `∫_{Q_r} |DN| ≤ C r` in normal form. -/
lemma DN_integral_bound {b : ℝ × ℝ → ℝ} {α r₀ L K : ℝ} (hα : 0 < α ∧ α ≤ 1)
    (hb : IsCkAlpha 1 b (Metric.ball (0 : ℝ × ℝ) r₀) α) (hb0 : b 0 = 0)
    (hL : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r₀, ‖fderiv ℝ b z‖ ≤ L)
    (hK : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r₀, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) r₀,
      dist (fderiv ℝ b z) (fderiv ℝ b w) ≤ K * dist z w ^ α) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ z in {z : ℝ × ℝ | |z.1| < r ∧ |z.2| < r},
        ‖fderiv ℝ (normalField b) z‖ ≤ C * r := by
  sorry

/-! ## 10. Section 7: the horizontal normal -/

/-- Paper Proposition 7.1: `N ∈ BV`, with distributional derivative
`D₁N = ∂xN dxdy + (N⁺ − N⁻) ⊗ e₁ 𝓗¹⌞({0}×E)`, `D₂N = ∂yN dxdy`. -/
structure NormalJump (b : ℝ × ℝ → ℝ) (r₀ : ℝ) where
  E : Set ℝ
  E_def : E = {y | y ∈ Ioo (-r₀) r₀ ∧ traceH b y = 0}
  Nplus : ℝ → ℝ × ℝ
  Nminus : ℝ → ℝ × ℝ
  Nplus_def : ∀ y, Nplus y =
      (1 / Real.sqrt (1 + deriv (fun x => b (x, y)) 0 ^ 2),
       deriv (fun x => b (x, y)) 0 / Real.sqrt (1 + deriv (fun x => b (x, y)) 0 ^ 2))
  Nminus_def : ∀ y, Nminus y = -Nplus y

lemma prop_7_1 {b : ℝ × ℝ → ℝ} {α r₀ L K : ℝ} (hα : 0 < α ∧ α ≤ 1) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (hb : IsCkAlpha 1 b (Metric.ball (0 : ℝ × ℝ) r₀) α) (hb0 : b 0 = 0)
    (hL : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r₀, ‖fderiv ℝ b z‖ ≤ L)
    (hK : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r₀, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) r₀,
      dist (fderiv ℝ b z) (fderiv ℝ b w) ≤ K * dist z w ^ α) :
    ∃ J : NormalJump b r₀,
      IsBVlocPlane (normalField b) (Metric.ball (0 : ℝ × ℝ) r₀) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : ℝ × ℝ) r₀ →
        ∫ z, (normalField b z).1 * deriv (fun s => φ (s, z.2)) z.1 =
          - ∫ z, deriv (fun s => (normalField b (s, z.2)).1) z.1 * φ z
            - ∫ y in J.E, (J.Nplus y - J.Nminus y).1 * φ (0, y) := by
  sorry

/-! ## 11. Main theorem -/

/-- **Theorem 1.1(a)**: `σ(C(S)) = 0`, and `|H| ∈ L¹_loc(S,σ)` with a linear bound on
`∫_{S∩B(p,r)} |H| dσ`. -/
theorem part_a {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {S : Set R3} (hS : IsEmbeddedC2AlphaSurface S α)
    {σ : Measure R3} (hσ : IsRiemannianSurfaceMeasure S σ)
    {Habs : R3 → ℝ} (hH : IsAbsMeanCurvature S α Habs) :
    σ (charSet S α) = 0 ∧
    ∀ p ∈ S, ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r : ℝ, 0 < r → r < r_p →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal (Habs q) ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- **Theorem 1.1(b)**: for a local defining function `f ∈ C^{2,α}(U)`, the horizontal
normal is `BV_loc` in graph charts, and it is `W^{1,1}_loc` iff `𝓗¹(C(S) ∩ U) = 0`. -/
theorem part_b {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {S U : Set R3} {f : R3 → ℝ}
    (hf : IsLocalDefiningFn S U α f) :
    (∀ p ∈ S ∩ U, ∃ (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ), IsOpen V ∧
        p ∈ graphChart g '' V ∧
        IsBVlocVec (fun z => horizNormal f (graphChart g z)) V) ∧
    ((∀ p ∈ S ∩ U, ∃ (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ), IsOpen V ∧
        p ∈ graphChart g '' V ∧
        IsW11locVec (fun z => horizNormal f (graphChart g z)) V) ↔
      μH[1] (charSet S α ∩ U) = 0) := by
  sorry

end HorizontalCurvature
