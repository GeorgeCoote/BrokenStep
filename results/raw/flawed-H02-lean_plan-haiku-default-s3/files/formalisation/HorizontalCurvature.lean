import Mathlib

/-!
# Formalisation skeleton: horizontal mean curvature near characteristic points

Paper: "Horizontal mean curvature and the horizontal normal near characteristic points
in the Heisenberg group" (Theorem 1.1, section numbers below refer to the paper).

Conventions
* `sorry` marks a statement whose proof is planned but not yet written (see PLAN.md).
* `axiom` marks a standard result from the literature that Mathlib does not contain.
  No result proved in the paper is stated as an axiom.
* Integrals of nonnegative functions are Lebesgue integrals `∫⁻` (ENNReal) so that
  non-integrability cannot silently turn a bound into `0`.
* The Frobenius norm of a 2×2 matrix is written `frob`.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal ContDiff Topology

namespace HeisenbergCurvature

noncomputable section

/-! ## 0. Ambient spaces, coordinates, planar helpers -/

/-- Heisenberg space R^3 with Euclidean structure; coordinates `p 0 = x`, `p 1 = y`, `p 2 = t`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The (x, y)-plane with Euclidean structure. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

def e3 (i : Fin 3) : E3 := EuclideanSpace.single i 1
def e2 (i : Fin 2) : E2 := EuclideanSpace.single i 1

/-- The planar point (x, y). -/
def pt (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

/-- Open square Q_r = (-r, r)^2 (paper, Introduction). -/
def Qbox (r : ℝ) : Set E2 := {z | |z 0| < r ∧ |z 1| < r}

/-- Frobenius norm of a linear map of the plane (paper, Introduction). -/
def frob (A : E2 →L[ℝ] E2) : ℝ := Real.sqrt (‖A (e2 0)‖ ^ 2 + ‖A (e2 1)‖ ^ 2)

/-- Divergence of a planar vector field. -/
def divE2 (φ : E2 → E2) (z : E2) : ℝ := fderiv ℝ φ z (e2 0) 0 + fderiv ℝ φ z (e2 1) 1

/-! ## 1. The Heisenberg structure (paper, Section 1) -/

/-- X1 = ∂x − (y/2)∂t, equation (1.1). -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (e3 0) - (p 1 / 2) * fderiv ℝ f p (e3 2)

/-- X2 = ∂y + (x/2)∂t, equation (1.1). -/
def X2 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (e3 1) + (p 0 / 2) * fderiv ℝ f p (e3 2)

/-- X1 and X2 as vectors of R^3 (used to write the unit normal ν as a vector). -/
def X1vec (p : E3) : E3 := e3 0 - (p 1 / 2) • e3 2
def X2vec (p : E3) : E3 := e3 1 + (p 0 / 2) • e3 2

/-- Left translation by q: (x,y,t)·(x',y',t') = (x+x', y+y', t+t'+(xy'−yx')/2).
It is affine in p, and it preserves X1, X2 (lemma `X_leftInvariant` below). -/
def lmul (q p : E3) : E3 :=
  WithLp.toLp 2 ![q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- Left translations preserve X1 and X2 (paper, Section 2, first paragraph). -/
theorem X_leftInvariant (q : E3) (f : E3 → ℝ) (p : E3) :
    X1 (fun p' => f (lmul q p')) p = X1 f (lmul q p) ∧
    X2 (fun p' => f (lmul q p')) p = X2 f (lmul q p) := by
  sorry

/-! ## 2. Hölder classes -/

/-- f ∈ C^{1,α}(U) for a function into a normed space. -/
def IsC1Alpha {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E2) (α : NNReal) (f : E2 → F) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∃ K : NNReal, HolderOnWith K α (fun z => fderiv ℝ f z) U

/-- f ∈ C^{2,α}(U) on E3 (second derivative α-Hölder). -/
def IsC2Alpha (U : Set E3) (α : NNReal) (f : E3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : NNReal, HolderOnWith K α (fun p => iteratedFDerivWithin ℝ 2 f U p) U

/-! ## 3. Surfaces, characteristic set, ν, H, W (paper, Section 1) -/

/-- `f` is a local defining function for `S` at `p`: a C^{2,α} function on an open
neighbourhood `U` of `p` with `S ∩ U = {f = 0}` and nowhere-vanishing gradient. -/
def DefFunAt (α : NNReal) (S : Set E3) (f : E3 → ℝ) (p : E3) : Prop :=
  ∃ U : Set E3, IsOpen U ∧ p ∈ U ∧ IsC2Alpha U α f ∧
    S ∩ U = {q ∈ U | f q = 0} ∧ ∀ q ∈ U, fderiv ℝ f q ≠ 0

/-- S is an embedded C^{2,α} surface (given by local defining functions). -/
def IsC2AlphaSurface (α : NNReal) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ f : E3 → ℝ, DefFunAt α S f p

/-- p is characteristic for the defining function f: T_pS = D_p, i.e. X1 f(p) = X2 f(p) = 0.
(T_pS = ker df_p contains D_p iff both X_i f(p) vanish.) -/
def IsCharAt (f : E3 → ℝ) (p : E3) : Prop := X1 f p = 0 ∧ X2 f p = 0

/-- The characteristic set C(S). Independence of the choice of f is a consequence of
`Hmc_indep`-type reasoning (∇f ∥ ∇g on S); see PLAN.md. -/
def charSet (α : NNReal) (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ ∃ f : E3 → ℝ, DefFunAt α S f p ∧ IsCharAt f p}

/-- W = (X1 f ^2 + X2 f ^2)^{1/2}. -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal unit normal ν = (X1 f / W) X1 + (X2 f / W) X2, as a vector in R^3. -/
def nu (f : E3 → ℝ) (p : E3) : E3 :=
  (X1 f p / Wf f p) • X1vec p + (X2 f p / Wf f p) • X2vec p

/-- Horizontal mean curvature H = X1(X1 f / W) + X2(X2 f / W), equation (1.2).
Meaningful on S \ C(S) (at characteristic points Lean's division convention gives junk;
C(S) is σ-null by Theorem 1.1(a), so this is harmless). -/
def Hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / Wf f q) p + X2 (fun q => X2 f q / Wf f q) p

/-- Independence of H from the defining function on S \ C(S): if g = λ f near p with λ C¹
and nonvanishing, then H_g = sign(λ) H_f on S \ C(S). Paper does not prove this; it is
needed for Theorem 1.1 to be a statement about S rather than about f. Planned proof:
first-order expansion in f, using ∇_H f ∥ ν and div_H(f·B) = ∇_H f · B = 0 on S. -/
theorem Hmc_indep {α : NNReal} {S : Set E3} {f g : E3 → ℝ} {p : E3} {U : Set E3}
    (hU : IsOpen U) (hpU : p ∈ U) (hf : IsC2Alpha U α f) (hg : IsC2Alpha U α g)
    {lam : E3 → ℝ} (hlam : ContDiffOn ℝ 1 lam U) (hlam0 : ∀ q ∈ U, lam q ≠ 0)
    (hgf : ∀ q ∈ U, g q = lam q * f q) (hfp : f p = 0) (hWp : Wf f p ≠ 0) :
    Hmc g p = Real.sign (lam p) * Hmc f p := by
  sorry

/-- Local defining functions for the same surface differ by a nonvanishing C¹ factor near
each point of S (Hadamard's lemma in flow-box coordinates of f). Standard; the proof is
short but is not in Mathlib. -/
axiom defining_functions_ratio {α : NNReal} {S : Set E3} {f g : E3 → ℝ} {p : E3}
    (hf : DefFunAt α S f p) (hg : DefFunAt α S g p) :
    ∃ (U : Set E3) (lam : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 lam U ∧
      (∀ q ∈ U, lam q ≠ 0) ∧ ∀ q ∈ U, g q = lam q * f q

/-! ## 4. Riemannian area and planar BV / W^{1,1} -/

/-- `IsRiemannianArea S σ`: σ is the surface measure on S induced by a smooth Riemannian
metric on R^3. Opaque: the Riemannian metric is not formalised here; only the two facts
below are used. -/
opaque IsRiemannianArea (S : Set E3) (σ : Measure E3) : Prop

/-- Standard: for p ∈ S and a C² surface, σ(S ∩ B(p,r)) ≤ C r² for small r. -/
axiom riemArea_ball_bound {S : Set E3} {σ : Measure E3} (hσ : IsRiemannianArea S σ) (p : E3) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ → σ (S ∩ ball p r) ≤ ENNReal.ofReal (C * r ^ 2)

/-- Bounded variation on an open planar set (distributional definition with C¹_c test fields). -/
def IsBVOn (U : Set E2) (u : E2 → ℝ) : Prop :=
  LocallyIntegrableOn u U ∧ ∃ M : ℝ, ∀ φ : E2 → E2, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ U → (∀ z, ‖φ z‖ ≤ 1) → |∫ z, u z * divE2 φ z| ≤ M

/-- Local BV on an open planar set. -/
def IsBVloc (U : Set E2) (u : E2 → ℝ) : Prop :=
  ∀ z ∈ U, ∃ V : Set E2, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ IsBVOn V u

/-- Local W^{1,1} on an open planar set (weak derivatives in L¹_loc). -/
def IsW11loc (U : Set E2) (u : E2 → ℝ) : Prop :=
  ∀ z ∈ U, ∃ V : Set E2, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ LocallyIntegrableOn u V ∧
    ∃ g : E2 → E2, (∀ i : Fin 2, LocallyIntegrableOn (fun w => g w i) V) ∧
      ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        ∀ i : Fin 2, ∫ w, u w * fderiv ℝ φ w (e2 i) = -∫ w, g w i * φ w

/-- A C² local parametrisation of S near p by a planar open set. -/
structure LocalChart (S : Set E3) (p : E3) where
  φ : E2 → E3
  Ω : Set E2
  W : Set E3
  Ω_open : IsOpen Ω
  W_open : IsOpen W
  p_mem : p ∈ W
  contDiff : ContDiffOn ℝ 2 φ Ω
  injOn : InjOn φ Ω
  image_eq : φ '' Ω = S ∩ W
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)

/-- Area formula consequence (standard): for a C² chart φ of S, a set A ⊆ S ∩ W is σ-null
as soon as its preimage φ⁻¹(A) ⊆ Ω is Lebesgue-null. This is the correct form of the
"graph over a null set is null" step in Section 6; the naive statement with the projection
to the (x,y)-plane is false where S is vertical. -/
axiom riemArea_chart_null {S : Set E3} {σ : Measure E3} (hσ : IsRiemannianArea S σ) {p : E3}
    (Ch : LocalChart S p) {A : Set E3} (hA : A ⊆ S ∩ Ch.W)
    (hpre : volume {z | z ∈ Ch.Ω ∧ Ch.φ z ∈ A} = 0) : σ A = 0

/-- BV of a map S ∩ U → R^3 in local C² coordinates. -/
def IsBVOnSurface (S U : Set E3) (F : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ Ch : LocalChart S p, Ch.W ⊆ U ∧
    ∀ i : Fin 3, IsBVloc Ch.Ω (fun z => F (Ch.φ z) i)

/-- W^{1,1} of a map S ∩ U → R^3 in local C² coordinates. -/
def IsW11OnSurface (S U : Set E3) (F : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ Ch : LocalChart S p, Ch.W ⊆ U ∧
    ∀ i : Fin 3, IsW11loc Ch.Ω (fun z => F (Ch.φ z) i)

/-! ## 5. Section 2: reduction to a planar field -/

/-- With f = t − g(x,y) and V = (X1 f, X2 f) = (−g_x − y/2, −g_y + x/2), the curl identity
∂x V2 − ∂y V1 = 1 holds (equation (2.3)). Requires g ∈ C² (symmetry of second derivatives). -/
theorem curl_V (U : Set E2) (g : E2 → ℝ) (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U)
    (V : E2 → E2) (hV : ∀ z, V z = pt (-(fderiv ℝ g z (e2 0)) - z 1 / 2)
                                     (-(fderiv ℝ g z (e2 1)) + z 0 / 2)) :
    ∀ z ∈ U, fderiv ℝ (fun w => V w 1) z (e2 0) - fderiv ℝ (fun w => V w 0) z (e2 1) = 1 := by
  sorry

/-- Equation (2.2): |H|² ≤ 2|DN|², in the form needed: for the planar field N, H = tr DN
(to be proved from X_i for f = t − g, with ∂_t-independence), and (tr A)² ≤ 2 frob(A)².
Here the trace is written in coordinates. -/
theorem H_sq_le (A : E2 →L[ℝ] E2) :
    (A (e2 0) 0 + A (e2 1) 1) ^ 2 ≤ 2 * (frob A) ^ 2 := by
  have hfrob : frob A ^ 2 = ‖A (e2 0)‖ ^ 2 + ‖A (e2 1)‖ ^ 2 := by
    unfold frob
    rw [Real.sq_sqrt (by positivity)]
  have h0 : (A (e2 0) 0) ^ 2 ≤ ‖A (e2 0)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (A (e2 0) 1)]
  have h1 : (A (e2 1) 1) ^ 2 ≤ ‖A (e2 1)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (A (e2 1) 0)]
  rw [hfrob]
  nlinarith [sq_nonneg (A (e2 0) 0 - A (e2 1) 1)]

/-! ## 6. Section 3: normal form -/

/-- Lemma 3.1 (normal form). Given a C^{1,α} planar field V with V(0)=0 and curl V = 1
near 0, there are an open Ω ∋ 0, a linear isometry R, a C^{1,α} diffeomorphism Φ : Ω → Ω'
with inverse Ψ, and a C^{1,α} function b on Ω' with b(0)=0 such that
  R (V (Ψ u)) = (u0, b u)  for u ∈ Ω'.
The proof is the inverse function theorem applied to Φ(x,y) = (Z1(x,y), y) (or (…, x)).
Mathlib has `ContDiffAt.to_localInverse`; the C^{1,α} (Hölder-derivative) refinement is
to be proved. -/
theorem normal_form {α : NNReal} {U : Set E2} (hU : IsOpen U) (hU0 : (0 : E2) ∈ U)
    {V : E2 → E2} (hV : IsC1Alpha U α V) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ U, fderiv ℝ (fun w => V w 1) z (e2 0) - fderiv ℝ (fun w => V w 0) z (e2 1) = 1) :
    ∃ (Ω Ω' : Set E2) (R : E2 →ₗᵢ[ℝ] E2) (Φ Ψ : E2 → E2) (b : E2 → ℝ),
      IsOpen Ω ∧ IsOpen Ω' ∧ (0 : E2) ∈ Ω ∧ Ω ⊆ U ∧ MapsTo Φ Ω Ω' ∧ InvOn Ψ Φ Ω Ω' ∧
      IsC1Alpha Ω α Φ ∧ IsC1Alpha Ω' α Ψ ∧ IsC1Alpha Ω' α b ∧ b 0 = 0 ∧
      (∀ u ∈ Ω', R (V (Ψ u)) = pt (u 0) (b u)) := by
  sorry

/-! ## 7. Section 4: pointwise bound on DN -/

/-- The planar vector V(z) = (z0, b z). -/
def Vfield (b : E2 → ℝ) (z : E2) : E2 := pt (z 0) (b z)

/-- The planar normal N = V/|V|. -/
def Nfield (b : E2 → ℝ) (z : E2) : E2 := (‖Vfield b z‖⁻¹) • Vfield b z

/-- The trace h(y) = b(0, y). -/
def hTr (b : E2 → ℝ) (y : ℝ) : ℝ := b (pt 0 y)

/-- Elementary inequality used in Lemma 4.1:
if |b − h| ≤ L|x| then x² + h² ≤ (2 + 2L²)(x² + b²). -/
theorem denominator_bound (x b h L : ℝ) (hL : 0 ≤ L) (hbh : |b - h| ≤ L * |x|) :
    x ^ 2 + h ^ 2 ≤ (2 + 2 * L ^ 2) * (x ^ 2 + b ^ 2) := by
  have h1 : |b - h| ^ 2 ≤ (L * |x|) ^ 2 := by
    apply pow_le_pow_left₀ (abs_nonneg _) hbh
  have h2 : (b - h) ^ 2 ≤ L ^ 2 * x ^ 2 := by
    have := h1
    rw [sq_abs, mul_pow, sq_abs] at this
    exact this
  have h3 : h ^ 2 ≤ 2 * b ^ 2 + 2 * (b - h) ^ 2 := by nlinarith [sq_nonneg (2 * b - h)]
  nlinarith [h2, h3, sq_nonneg x, mul_nonneg (sq_nonneg L) (sq_nonneg b)]

/-- Lemma 4.1: pointwise bound |DN| ≤ C(|h| + |x|^{1+α} + |x||h'|)/(x² + h²) on Q_{r0}
where V ≠ 0. Constants depend on α, L, K only. -/
theorem pointwise_bound {α : NNReal} {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1) {b : E2 → ℝ}
    (hb : ContDiffOn ℝ 1 b (Qbox r0)) {K L : NNReal}
    (hK : HolderOnWith K α (fun z => fderiv ℝ b z) (Qbox r0))
    (hL : ∀ z ∈ Qbox r0, ‖fderiv ℝ b z‖ ≤ L) :
    ∃ C : ℝ, ∀ z ∈ Qbox r0, Vfield b z ≠ 0 →
      frob (fderiv ℝ (Nfield b) z) ≤
        C * (|hTr b (z 1)| + |z 0| ^ (1 + (α : ℝ)) + |z 0| * |deriv (hTr b) (z 1)|)
          / (z 0 ^ 2 + hTr b (z 1) ^ 2) := by
  sorry

/-- The x-integrals behind (4.3): for h ≠ 0 and 0 < r,
∫_{-r}^{r} |h|/(x²+h²) dx ≤ π,  ∫_{-r}^{r} |x|/(x²+h²) dx = log(1 + r²/h²). -/
theorem x_integrals (h r : ℝ) (hh : h ≠ 0) (hr : 0 < r) :
    (∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2)) ≤ Real.pi ∧
    (∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2)) = Real.log (1 + r ^ 2 / h ^ 2) := by
  sorry

/-- (4.3): integrated bound on Q_r in terms of the logarithmic integral of Section 5. -/
theorem normal_form_integral_bound {α : NNReal} {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    {b : E2 → ℝ} (hb : ContDiffOn ℝ 1 b (Qbox r0)) {K L : NNReal}
    (hK : HolderOnWith K α (fun z => fderiv ℝ b z) (Qbox r0))
    (hL : ∀ z ∈ Qbox r0, ‖fderiv ℝ b z‖ ≤ L) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in Qbox r, ENNReal.ofReal (frob (fderiv ℝ (Nfield b) z)) ≤
        ENNReal.ofReal (C * r) + ENNReal.ofReal C * ENNReal.ofReal (r ^ (1 + (α : ℝ)))
          + ENNReal.ofReal C * ∫⁻ y in Ioo (-r) r,
              ENNReal.ofReal (|deriv (hTr b) y| * Real.log (1 + r ^ 2 / (hTr b y) ^ 2)) := by
  sorry

/-! ## 8. Section 5: the logarithmic integral -/

/-- Lemma 5.1. For h ∈ C^{1,α}([−r0, r0]) with h(0) = 0,
∫_{-r}^{r} |h'(y)| log(1 + r²/h(y)²) dy ≤ C r for 0 < r ≤ r0.
Convention: where h(y) = 0 and h'(y) ≠ 0 the integrand is +∞ in the paper and
`Real.log (1 + r²/0) = 0` in Lean; this set is countable, hence Lebesgue-null.
Proof gap found while checking: the claim "every component I_j of {h' ≠ 0} has an endpoint
in Z = {h' = 0}" fails for the (at most two) components touching ±r; these contribute at
most ‖F_r‖_{L¹} = c_1 r each, which repairs the argument. -/
theorem log_integral_le {α : NNReal} {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1) {h : ℝ → ℝ}
    {K : NNReal} (hh : ContDiffOn ℝ 1 h (Icc (-r0) r0))
    (hhK : HolderOnWith K α (deriv h) (Icc (-r0) r0)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2))
        ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- (5.4): ∫_{Q_r} |DN| ≤ C r in normal form. -/
theorem normal_form_DN_integral {α : NNReal} {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    {b : E2 → ℝ} (hb : ContDiffOn ℝ 1 b (Qbox r0)) {K L : NNReal} (hb0 : b 0 = 0)
    (hK : HolderOnWith K α (fun z => fderiv ℝ b z) (Qbox r0))
    (hL : ∀ z ∈ Qbox r0, ‖fderiv ℝ b z‖ ≤ L) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in Qbox r, ENNReal.ofReal (frob (fderiv ℝ (Nfield b) z)) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 9. Section 6: proof of Theorem 1.1(a) -/

/-- Lemma 6.1 (projection of C(S) in normal form is contained in a line, hence Lebesgue-null). -/
theorem zero_set_of_V_null {α : NNReal} {U : Set E2} (hU : IsOpen U) {V : E2 → E2}
    (hV : IsC1Alpha U α V) (hcurl : ∀ z ∈ U,
      fderiv ℝ (fun w => V w 1) z (e2 0) - fderiv ℝ (fun w => V w 0) z (e2 1) = 1) :
    volume {z ∈ U | V z = 0} = 0 := by
  sorry

/-- Theorem 1.1(a): σ(C(S)) = 0, and for every p ∈ S and every local defining function f at p
there are C, r_p > 0 with ∫_{S ∩ B(p,r)} |H| dσ ≤ C r for 0 < r < r_p. -/
theorem theorem_1_1a {α : NNReal} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2AlphaSurface α S) {σ : Measure E3} (hσ : IsRiemannianArea S σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∀ f : E3 → ℝ, DefFunAt α S f p →
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ x in S ∩ ball p r, ENNReal.ofReal |Hmc f x| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 10. Section 7: the horizontal normal -/

/-- ε-regularised normal N_ε = V/(|V|² + ε²)^{1/2} used in the proof of Proposition 7.1. -/
def NfieldEps (b : E2 → ℝ) (ε : ℝ) (z : E2) : E2 :=
  (Real.sqrt (‖Vfield b z‖ ^ 2 + ε ^ 2))⁻¹ • Vfield b z

/-- Uniform BV-type bound for the regularisation (corrected step; see PLAN.md).
The paper claims |DN_ε| ≤ |DN| pointwise, which is false (the ε² terms in the numerators
do not vanish, e.g. at x = 0 one has ∂_y N = 0 but ∂_y N_ε ≠ 0). The uniform bound still
holds: the extra terms are bounded in L¹ by C r0 (x-integral of ε²/(x²+ε²)^{3/2} is 2) or
are controlled by Lemma 5.1 after using the monotonicity of log in the denominator. -/
theorem regularised_bound {α : NNReal} {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    {b : E2 → ℝ} (hb : ContDiffOn ℝ 1 b (Qbox r0)) {K L : NNReal}
    (hK : HolderOnWith K α (fun z => fderiv ℝ b z) (Qbox r0))
    (hL : ∀ z ∈ Qbox r0, ‖fderiv ℝ b z‖ ≤ L) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ z in Qbox r0, ENNReal.ofReal (frob (fderiv ℝ (NfieldEps b ε) z)) ≤ ENNReal.ofReal C := by
  sorry

/-- The zero set E = {y : h(y) = 0} of the trace (3.4). -/
def Eset (b : E2 → ℝ) (r0 : ℝ) : Set ℝ := {y | |y| < r0 ∧ hTr b y = 0}

/-- Traces N^± (7.2): N^±(y) = ±(1, b_x(0,y)) / (1 + b_x(0,y)²)^{1/2}. -/
def jumpPlus (b : E2 → ℝ) (y : ℝ) : E2 :=
  (Real.sqrt (1 + fderiv ℝ b (pt 0 y) (e2 0) ^ 2))⁻¹ • pt 1 (fderiv ℝ b (pt 0 y) (e2 0))

/-- Proposition 7.1: N ∈ BV(Q_{r0}; R²), and its distributional derivative is
DN dx dy + (N⁺ − N⁻) ⊗ e1 H¹ ⌞ ({0} × E). Stated as an integration-by-parts identity. -/
theorem distr_derivative_normal_form {α : NNReal} {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    {b : E2 → ℝ} (hb : ContDiffOn ℝ 1 b (Qbox r0)) {K L : NNReal} (hb0 : b 0 = 0)
    (hK : HolderOnWith K α (fun z => fderiv ℝ b z) (Qbox r0))
    (hL : ∀ z ∈ Qbox r0, ‖fderiv ℝ b z‖ ≤ L) :
    (∀ i : Fin 2, IsBVOn (Qbox r0) (fun z => Nfield b z i)) ∧
    ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Qbox r0 →
      ∀ i j : Fin 2,
        ∫ z, Nfield b z i * fderiv ℝ φ z (e2 j)
          = -(∫ z in Qbox r0, fderiv ℝ (Nfield b) z (e2 j) i * φ z)
            - (if j = 0 then
                ∫ z in {z : E2 | z 0 = 0 ∧ z 1 ∈ Eset b r0},
                  (2 * jumpPlus b (z 1) i) * φ z ∂(Measure.hausdorffMeasure 1)
               else 0) := by
  sorry

/-- Proposition 7.2 (used in 1.1(b)): N ∈ W^{1,1}_loc(Q_{r0}) iff the zero set E is
Lebesgue-null. Uses that N⁺ − N⁻ ≠ 0 on E (|N⁺ − N⁻| = 2). -/
theorem W11_iff_zero_set {α : NNReal} {r0 : ℝ} (hr0 : 0 < r0 ∧ r0 ≤ 1)
    {b : E2 → ℝ} (hb : ContDiffOn ℝ 1 b (Qbox r0)) {K L : NNReal} (hb0 : b 0 = 0)
    (hK : HolderOnWith K α (fun z => fderiv ℝ b z) (Qbox r0))
    (hL : ∀ z ∈ Qbox r0, ‖fderiv ℝ b z‖ ≤ L) :
    (∀ i : Fin 2, IsW11loc (Qbox r0) (fun z => Nfield b z i)) ↔
      volume {y : ℝ | |y| < r0 ∧ hTr b y = 0} = 0 := by
  sorry

/-! ## 11. Section 7: proof of Theorem 1.1(b) -/

/-- Theorem 1.1(b): for a local defining function f on U, ν ∈ BV_loc(S ∩ U; R³), and
ν ∈ W^{1,1}_loc(S ∩ U; R³) iff H¹(C(S) ∩ U) = 0. -/
theorem theorem_1_1b {α : NNReal} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2AlphaSurface α S) (U : Set E3) (hU : IsOpen U) (f : E3 → ℝ)
    (hf : IsC2Alpha U α f) (hfS : S ∩ U = {q ∈ U | f q = 0})
    (hgrad : ∀ q ∈ U, fderiv ℝ f q ≠ 0) :
    IsBVOnSurface S U (nu f) ∧
      (IsW11OnSurface S U (nu f) ↔ Measure.hausdorffMeasure 1 (charSet α S ∩ U) = 0) := by
  sorry

/-! ## 12. Literature inputs (axioms) -/

/-- Jump formula across a line for bounded planar functions (Ambrosio–Fusco–Pallara,
*Functions of Bounded Variation and Free Discontinuity Problems*, Section 3.8; cited in the
paper as [1, Section 3.8]). Specialised form: u is bounded, C¹ on Q \ Γ with Γ = {0} × Y
relatively closed, ∇u ∈ L¹(Q \ Γ), and u has one-sided limits u^± on Γ. Then the
distributional derivative of u in Q is the L¹ part plus (u⁺ − u⁻) ⊗ e1 H¹⌞Γ.
Stated as the integration-by-parts identity tested against C¹_c fields. -/
axiom bv_jump_formula {r0 : ℝ} {Y : Set ℝ} (hY : IsClosed (Y ∩ Ioo (-r0) r0))
    {u : E2 → E2} {up um : ℝ → E2}
    (hC1 : ContDiffOn ℝ 1 u (Qbox r0 \ {z | z 0 = 0 ∧ z 1 ∈ Y}))
    (hbdd : ∀ z ∈ Qbox r0, ‖u z‖ ≤ 1)
    (hint : IntegrableOn (fun z => frob (fderiv ℝ u z)) (Qbox r0 \ {z | z 0 = 0 ∧ z 1 ∈ Y}))
    (hup : ∀ y ∈ Y, Tendsto (fun x => u (pt x y)) (𝓝[>] 0) (𝓝 (up y)))
    (hum : ∀ y ∈ Y, Tendsto (fun x => u (pt x y)) (𝓝[<] 0) (𝓝 (um y)))
    (φ : E2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Qbox r0) (i j : Fin 2) :
    ∫ z, u z i * fderiv ℝ φ z (e2 j)
      = -(∫ z in Qbox r0 \ {z | z 0 = 0 ∧ z 1 ∈ Y}, fderiv ℝ u z (e2 j) i * φ z)
        - (if j = 0 then
            ∫ z in {z : E2 | z 0 = 0 ∧ z 1 ∈ Y}, (up (z 1) - um (z 1)) i * φ z
              ∂(Measure.hausdorffMeasure 1)
           else 0)

/-- Composition with a C¹ diffeomorphism with bounded derivatives (bi-Lipschitz) preserves
BV and W^{1,1} on the relevant open sets. Used to transfer N between the (x,y) and (u,v)
coordinates (paper, proof of Theorem 1.1(b)). -/
axiom bv_w11_compose_bilipschitz {Ω Ω' : Set E2} {Φ Ψ : E2 → E2} (hΦ : MapsTo Φ Ω Ω')
    (hΨ : InvOn Ψ Φ Ω Ω') (hΦC1 : ContDiffOn ℝ 1 Φ Ω) (hΨC1 : ContDiffOn ℝ 1 Ψ Ω')
    (u : E2 → ℝ) :
    (IsBVloc Ω' u ↔ IsBVloc Ω (fun z => u (Φ z))) ∧
    (IsW11loc Ω' u ↔ IsW11loc Ω (fun z => u (Φ z)))

end

end HeisenbergCurvature
