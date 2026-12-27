import Mathlib

/-!
# Skeleton: horizontal mean curvature near characteristic points (Theorem 1.1)

Statements only. Every proof is `sorry`. The file is meant to type-check; it
is the target specification for the formalisation (see `Plan.md`).

Conventions
* Points of ℝ³ are `Pt := Fin 3 → ℝ`, with coordinates `p 0 = x`, `p 1 = y`, `p 2 = t`.
  The Euclidean ball uses the explicit Euclidean distance `eDist`.
* Planar points are `Pl := ℝ × ℝ`. Boxes are `Qbox r = {q | |q.1| < r ∧ |q.2| < r}`.
* Surface measure is abstract, with the local comparability hypothesis
  `IsSurfaceMeasure`, which is what a smooth Riemannian metric gives.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real

noncomputable section

namespace HeisenbergCurv

/-! ## 0. Basic objects -/

/-- Points of ℝ³ = H, coordinates (x, y, t). -/
abbrev Pt := Fin 3 → ℝ

/-- Planar points. -/
abbrev Pl := ℝ × ℝ

/-- Left-invariant horizontal frame (1.1): X1 = ∂x − (y/2)∂t, X2 = ∂y + (x/2)∂t. -/
def hv1 (p : Pt) : Pt := ![1, 0, -(p 1) / 2]
def hv2 (p : Pt) : Pt := ![0, 1, (p 0) / 2]

/-- Horizontal derivatives X1 f, X2 f (as functions of the point). -/
def X1 (f : Pt → ℝ) (p : Pt) : ℝ := fderiv ℝ f p (hv1 p)
def X2 (f : Pt → ℝ) (p : Pt) : ℝ := fderiv ℝ f p (hv2 p)

/-- Euclidean distance on ℝ³ (explicit, avoids the sup-norm metric of `Pt`). -/
def eDist (p q : Pt) : ℝ := Real.sqrt (∑ i : Fin 3, (p i - q i) ^ 2)

/-- Euclidean ball B(p, r). -/
def eBall (p : Pt) (r : ℝ) : Set Pt := {q | eDist p q < r}

/-- Planar box Q_r = (−r, r)². -/
def Qbox (r : ℝ) : Set Pl := {q | |q.1| < r ∧ |q.2| < r}

/-- Partial derivatives of a planar function. -/
def pX (F : Pl → ℝ) (q : Pl) : ℝ := deriv (fun s => F (s, q.2)) q.1
def pY (F : Pl → ℝ) (q : Pl) : ℝ := deriv (fun s => F (q.1, s)) q.2

/-! ## 1. Surfaces, horizontal normal, horizontal mean curvature -/

/-- Local defining function data for a C^{2,α} surface on an open set `U`
    (paper, Section 1: "f ∈ C^{2,α}(U) a defining function for S"). -/
structure C2alphaDefining (α : ℝ≥0) (S U : Set Pt) (f : Pt → ℝ) : Prop where
  isOpen_U : IsOpen U
  contDiffOn : ContDiffOn ℝ 2 f U
  holder_hess : ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (fderiv ℝ f)) U
  zero_set : S ∩ U = {q | q ∈ U ∧ f q = 0}
  regular : ∀ q ∈ S ∩ U, fderiv ℝ f q ≠ 0

/-- Embedded C^{2,α} surface without boundary: locally a regular zero set. -/
def IsC2alphaSurface (α : ℝ≥0) (S : Set Pt) : Prop :=
  ∀ p ∈ S, ∃ U : Set Pt, ∃ f : Pt → ℝ, p ∈ U ∧ C2alphaDefining α S U f

/-- `f` is a C¹ local defining function for `S` at `p`. Used for tangency. -/
def IsLocalDefining (S : Set Pt) (f : Pt → ℝ) (p : Pt) : Prop :=
  ContDiffAt ℝ 1 f p ∧ fderiv ℝ f p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, (q ∈ S ↔ f q = 0)

/-- Characteristic set C(S) = {p ∈ S : T_pS = D_p}. Since T_pS = ker df_p, this
    is equivalent to X1 f p = X2 f p = 0 for every local defining f. -/
def charSet (S : Set Pt) : Set Pt :=
  {p | p ∈ S ∧ ∀ f, IsLocalDefining S f p → X1 f p = 0 ∧ X2 f p = 0}

/-- W = ((X1 f)² + (X2 f)²)^{1/2}. -/
def Wt (f : Pt → ℝ) (p : Pt) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal unit normal, coefficients w.r.t. (X1, X2): ν = N1 X1 + N2 X2. -/
def nu1 (f : Pt → ℝ) (p : Pt) : ℝ := X1 f p / Wt f p
def nu2 (f : Pt → ℝ) (p : Pt) : ℝ := X2 f p / Wt f p

/-- ν as a vector of ℝ³ (1.2). -/
def nuVec (f : Pt → ℝ) (p : Pt) : Pt := nu1 f p • hv1 p + nu2 f p • hv2 p

/-- Horizontal mean curvature H = X1(X1 f / W) + X2(X2 f / W) (1.2). -/
def Hmc (f : Pt → ℝ) (p : Pt) : ℝ := X1 (nu1 f) p + X2 (nu2 f) p

/-- The surface measure σ is locally comparable to the Hausdorff measure H² of the
    Euclidean metric. This is what a smooth Riemannian metric gives: the constants
    depend on the metric bounds. -/
def IsSurfaceMeasure (S : Set Pt) (σ : Measure Pt) : Prop :=
  ∀ p ∈ S, ∃ r > 0, ∃ c C : ℝ≥0, 0 < c ∧
    ∀ A ⊆ S ∩ eBall p r, MeasurableSet A →
      (c : ℝ≥0∞) * Measure.hausdorffMeasure 2 A ≤ σ A ∧
      σ A ≤ (C : ℝ≥0∞) * Measure.hausdorffMeasure 2 A

/-! ## 2. Graph reduction and the planar field V -/

/-- Graph parametrisation (x,y) ↦ (x, y, g(x,y)). -/
def graphPt (g : Pl → ℝ) (z : Pl) : Pt := ![z.1, z.2, g z]

/-- The planar field V = (X1 f, X2 f) for f = t − g(x,y) (2.1). -/
def Vfield (g : Pl → ℝ) (q : Pl) : Pl :=
  (-(fderiv ℝ g q (1, 0)) - q.2 / 2, -(fderiv ℝ g q (0, 1)) + q.1 / 2)

/-- Lemma 2.1: horizontal derivative of f = t − g(x,y). -/
lemma horiz_of_graph (g : Pl → ℝ) (hg : ContDiff ℝ 1 g) (p : Pt) :
    X1 (fun q => q 2 - g (q 0, q 1)) p = -(fderiv ℝ g (p 0, p 1) (1, 0)) - p 1 / 2 := by
  sorry

/-- Lemma 2.2 (2.3): ∂x V2 − ∂y V1 = 1, i.e. [X1, X2] f = 1. -/
lemma curl_V (g : Pl → ℝ) (hg : ContDiff ℝ 2 g) (q : Pl) :
    pX (fun z => (Vfield g z).2) q - pY (fun z => (Vfield g z).1) q = 1 := by
  sorry

/-! ## 3. Normal form (Lemma 3.1) -/

/-- Lemma 3.1 (normal form). Given g ∈ C^{2,α} with g(0)=0, ∇g(0)=0, there are
    an orthogonal R, a neighbourhood Ω of 0, and a C^{1,α} diffeomorphism Φ of Ω onto
    a neighbourhood of 0 with bounded Jacobian, together with b such that
    R V(Φ⁻¹(u,v)) = (u, b(u,v)).
    Proof plan: Mathlib's C¹ inverse function theorem
    (`HasStrictFDerivAt.localInverse`) plus a Hölder estimate for DΦ⁻¹. -/
theorem normal_form (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Pl → ℝ)
    (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0) (hg1 : fderiv ℝ g 0 = 0) :
    ∃ R : Pl →ₗ[ℝ] Pl, (∀ w : Pl, (R w).1 ^ 2 + (R w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2) ∧
    ∃ Ω : Set Pl, IsOpen Ω ∧ (0 : Pl) ∈ Ω ∧
    ∃ Φ : Pl → Pl, ContDiffOn ℝ 1 Φ Ω ∧ Φ 0 = 0 ∧ InjOn Φ Ω ∧
      (∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ Φ) Ω) ∧
      (∃ Ψ : Pl → Pl, ∀ q ∈ Ω, Ψ (Φ q) = q) ∧
      (∃ c > 0, ∀ q ∈ Ω, c ≤ |LinearMap.det (fderiv ℝ Φ q).toLinearMap|) ∧
    ∃ b : Pl → ℝ, b 0 = 0 ∧ ContDiffOn ℝ 1 b (Φ '' Ω) ∧
      (∀ q ∈ Ω, R (Vfield g q) = ((Φ q).1, b (Φ q))) := by
  sorry

/-- Section 3, end: in the normal form, V vanishes iff (u,v) ∈ {0} × E with
    E = {v : h(v) = 0}, h(v) = b(0,v). Equivalently C(S) near 0 is Φ⁻¹({0} × E). -/
lemma zero_set_normal (g : Pl → ℝ) (R : Pl →ₗ[ℝ] Pl) (Ω : Set Pl) (Φ : Pl → Pl)
    (b : Pl → ℝ) (hR : ∀ w : Pl, (R w).1 ^ 2 + (R w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2)
    (hnf : ∀ q ∈ Ω, R (Vfield g q) = ((Φ q).1, b (Φ q))) (q : Pl) (hq : q ∈ Ω) :
    Vfield g q = (0, 0) ↔ (Φ q).1 = 0 ∧ b (0, (Φ q).2) = 0 := by
  sorry

/-! ## 4. Pointwise bound (Lemma 4.1) -/

/-- Normalised planar field N = (x, b)/|(x, b)| in the normal form. -/
def Nn (b : Pl → ℝ) (q : Pl) : Pl :=
  let n := Real.sqrt (q.1 ^ 2 + b q ^ 2)
  (q.1 / n, b q / n)

/-- |DN| as used in the paper: sum of absolute values of the four partials. -/
def DNabs (b : Pl → ℝ) (q : Pl) : ℝ :=
  |pX (fun z => (Nn b z).1) q| + |pX (fun z => (Nn b z).2) q|
  + |pY (fun z => (Nn b z).1) q| + |pY (fun z => (Nn b z).2) q|

/-- Lemma 4.1. Hypotheses: |∇b| ≤ L on Q_{r0}, b_x and b_y are α-Hölder there,
    with h(y) = b(0,y). Conclusion: pointwise bound (4.1) off {V = 0}. -/
theorem pointwise_bound (b : Pl → ℝ) (r0 L K α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : ∀ q ∈ Qbox r0, |pX b q| ≤ L ∧ |pY b q| ≤ L)
    (hHx : ∀ z ∈ Qbox r0, ∀ z' ∈ Qbox r0, |pX b z - pX b z'| ≤ K * dist z z' ^ α)
    (hHy : ∀ z ∈ Qbox r0, ∀ z' ∈ Qbox r0, |pY b z - pY b z'| ≤ K * dist z z' ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Qbox r0, (q.1, b q) ≠ (0, 0) →
      DNabs b q ≤ C * (|b (0, q.2)| + |q.1| ^ (1 + α) + |q.1| * |deriv (fun y => b (0, y)) q.2|)
                    / (q.1 ^ 2 + b (0, q.2) ^ 2) := by
  sorry

/-! ## 4 (cont.). Integrated bound (4.3) -/

/-- (4.3): integrate the pointwise bound over Q_r, first in x, then Fubini. -/
theorem integrated_bound (b : Pl → ℝ) (r0 L K α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : ∀ q ∈ Qbox r0, |pX b q| ≤ L ∧ |pY b q| ≤ L)
    (hHx : ∀ z ∈ Qbox r0, ∀ z' ∈ Qbox r0, |pX b z - pX b z'| ≤ K * dist z z' ^ α)
    (hHy : ∀ z ∈ Qbox r0, ∀ z' ∈ Qbox r0, |pY b z - pY b z'| ≤ K * dist z z' ^ α)
    (r : ℝ) (hr0 : 0 < r) (hrr0 : r ≤ r0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫⁻ q in Qbox r, ENNReal.ofReal (DNabs b q) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + α) / α))
          + ENNReal.ofReal C * ∫⁻ y in Ioo (-r) r,
              ENNReal.ofReal (|deriv (fun y => b (0, y)) y|
                * Real.log (1 + r ^ 2 / (b (0, y)) ^ 2)) := by
  sorry

/-! ## 5. The logarithmic integral (Lemma 5.1) -/

/-- Lemma 5.1. For h ∈ C^{1,α}, h(0) = 0, there is C with
    ∫_{−r}^{r} |h'| log(1 + r²/h²) dy ≤ C r for 0 < r ≤ r0.
    (Junk values: log(1 + r²/0²) = 0 in Lean. The set {h = 0, h' ≠ 0} is countable,
    so the integrand agrees a.e. with the paper's.) -/
theorem log_integral_bound (h : ℝ → ℝ) (r0 K α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc (-r0) r0))
    (hK : ∀ x ∈ Icc (-r0) r0, ∀ y ∈ Icc (-r0) r0, |deriv h x - deriv h y| ≤ K * |x - y| ^ α)
    (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
      ∫⁻ y in Ioo (-r) r,
        ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2)) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- (5.2): the scaling identity for the L^p norm of F_r(τ) = log(1 + r²/τ²). -/
lemma scaling_Lp (L p : ℝ) (hp : 1 ≤ p) (hL : 0 < L) (r : ℝ) (hr : 0 < r) :
    ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2)) ^ p
      = ENNReal.ofReal r * ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + s⁻¹ ^ 2)) ^ p := by
  sorry

/-! ## 6. Part (a): integrability of H -/

/-- Corollary of 4.3 and 5.1 in the normal form: ∫_{Q_r} |DN| ≤ C r (5.4). -/
theorem normal_form_estimate (b : Pl → ℝ) (r0 L K α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : ∀ q ∈ Qbox r0, |pX b q| ≤ L ∧ |pY b q| ≤ L)
    (hHx : ∀ z ∈ Qbox r0, ∀ z' ∈ Qbox r0, |pX b z - pX b z'| ≤ K * dist z z' ^ α)
    (hHy : ∀ z ∈ Qbox r0, ∀ z' ∈ Qbox r0, |pY b z - pY b z'| ≤ K * dist z z' ^ α)
    (hb : ContDiffOn ℝ 1 b (Qbox r0)) (hb0 : b (0, 0) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ q in Qbox r, ENNReal.ofReal (DNabs b q) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- Theorem 1.1(a). For every p ∈ S, σ(C(S)) = 0, and ∫_{S∩B(p,r)} |H| dσ ≤ C r for
    small r. The defining function f is fixed near p. -/
theorem part_a (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set Pt)
    (hS : IsC2alphaSurface α S) (σ : Measure Pt) (hσ : IsSurfaceMeasure S σ) :
    σ (charSet S) = 0 ∧
    ∀ p ∈ S, ∃ U : Set Pt, ∃ f : Pt → ℝ, p ∈ U ∧ C2alphaDefining α S U f ∧
      ∃ C r : ℝ, 0 < r ∧ 0 ≤ C ∧ eBall p r ⊆ U ∧
        ∀ r', 0 < r' → r' < r →
          ∫⁻ q in S ∩ eBall p r', ENNReal.ofReal |Hmc f q| ∂σ ≤ ENNReal.ofReal (C * r') := by
  sorry

/-! ## 7. Part (b): BV and W^{1,1} of the horizontal normal -/

/-- Scalar BV on an open U ⊂ ℝ²: total variation ∫ u div φ bounded over |φ| ≤ 1. -/
def IsBVScalarOn (U : Set Pl) (u : Pl → ℝ) : Prop :=
  ∃ M : ℝ, ∀ φ : Pl → Pl, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∀ z, (φ z).1 ^ 2 + (φ z).2 ^ 2 ≤ 1) →
    |∫ z, u z * (pX (fun w => (φ w).1) z + pY (fun w => (φ w).2) z)| ≤ M

/-- BV of a ℝ³-valued map: componentwise. -/
def IsBVOn (U : Set Pl) (u : Pl → Pt) : Prop :=
  ∀ k : Fin 3, IsBVScalarOn U (fun z => u z k)

/-- W^{1,1}: L¹ weak partial derivatives, tested with C_c^∞ functions. -/
def IsW11On (U : Set Pl) (u : Pl → Pt) : Prop :=
  ∀ k : Fin 3, ∃ g1 g2 : Pl → ℝ, IntegrableOn g1 U ∧ IntegrableOn g2 U ∧
    ∀ φ : Pl → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, u z k * pX φ z = -∫ z, g1 z * φ z) ∧ (∫ z, u z k * pY φ z = -∫ z, g2 z * φ z)

/-- The two one-sided traces N^± of N along x = 0 over E (7.2). -/
def Nplus (b : Pl → ℝ) (y : ℝ) : Pl :=
  let d := Real.sqrt (1 + (pX b (0, y)) ^ 2)
  (1 / d, pX b (0, y) / d)

/-- Proposition 7.1 (jump formula, weak form), proved by Fubini and 1D integration by
    parts, not by citing AFP §3.8. For a test field φ ∈ C_c¹(Q_{r0}):
    ∫ N ∂_x φ = −∫ ∂_x N φ − ∫_E (N⁺ − N⁻)(y) φ(0,y) dy, and
    ∫ N ∂_y φ = −∫ ∂_y N φ (no jump in y). -/
theorem jump_formula (b : Pl → ℝ) (r0 : ℝ) (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (L : ℝ)
    (hb : ContDiffOn ℝ 1 b (Qbox r0)) (hb0 : b (0, 0) = 0)
    (hL : ∀ q ∈ Qbox r0, |pX b q| ≤ L ∧ |pY b q| ≤ L)
    (φ : Pl → ℝ) (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ Qbox r0) :
    (∫ q, (Nn b q).1 * pX φ q
        = -∫ q, pX (fun z => (Nn b z).1) q * φ q
          - ∫ y in {y | y ∈ Ioo (-r0) r0 ∧ b (0, y) = 0},
              (2 * (Nplus b y).1) * φ (0, y)) ∧
    (∫ q, (Nn b q).2 * pX φ q
        = -∫ q, pX (fun z => (Nn b z).2) q * φ q
          - ∫ y in {y | y ∈ Ioo (-r0) r0 ∧ b (0, y) = 0},
              (2 * (Nplus b y).2) * φ (0, y)) ∧
    (∫ q, (Nn b q).1 * pY φ q = -∫ q, pY (fun z => (Nn b z).1) q * φ q) ∧
    (∫ q, (Nn b q).2 * pY φ q = -∫ q, pY (fun z => (Nn b z).2) q * φ q) := by
  sorry

/-- Theorem 1.1(b), in graph form. Near 0, S = {t = g(x,y)} with g ∈ C^{2,α}, g(0)=0,
    ∇g(0)=0 (left translation and graph reduction give the general case).
    The normal is ν∘graph = (N1, N2, (xN2 − yN1)/2). -/
theorem part_b_graph (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (g : Pl → ℝ)
    (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0) (hg1 : fderiv ℝ g 0 = 0)
    (S : Set Pt) (hS : S = {p | p 2 = g (p 0, p 1)}) (U : Set Pl) (hU : U ∈ 𝓝 (0 : Pl)) :
    IsBVOn U (fun z => nuVec (fun q => q 2 - g (q 0, q 1)) (graphPt g z)) ∧
    (IsW11On U (fun z => nuVec (fun q => q 2 - g (q 0, q 1)) (graphPt g z)) ↔
      Measure.hausdorffMeasure 1 (charSet S ∩ {p | (p 0, p 1) ∈ U}) = 0) := by
  sorry

/-- Heisenberg group law (x,y,t)·(x',y',t') = (x+x', y+y', t+t'+½(xy'−yx')).
    Its left translations preserve X1, X2 (checked by hand). -/
def leftTrans (q p : Pt) : Pt :=
  ![q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- Inverse in the Heisenberg group: (x,y,t)⁻¹ = (−x,−y,−t). -/
def leftInv (p : Pt) : Pt := ![-p 0, -p 1, -p 2]

/-- Theorem 1.1(b), general form. Each characteristic point p ∈ C(S) ∩ U has a
    neighbourhood Z of 0 in the planar chart such that, after left translation by p⁻¹,
    S is a C^{2,α} graph over Z. The normal ν, pulled back by the chart z ↦ p·(z, g z),
    is BV on Z, and is W^{1,1} on Z iff H¹(C(S) ∩ chart(Z)) = 0.
    Non-characteristic points are handled separately: ν is C¹ there. -/
theorem part_b (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S U : Set Pt)
    (f : Pt → ℝ) (hf : C2alphaDefining α S U f) :
    ∀ p ∈ charSet S ∩ U, ∃ (g : Pl → ℝ) (Z : Set Pl),
      ContDiff ℝ 2 g ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧ Z ∈ 𝓝 (0 : Pl) ∧
      (∀ z ∈ Z, (leftTrans p (graphPt g z)) ∈ S) ∧
      IsBVOn Z (fun z => nuVec f (leftTrans p (graphPt g z))) ∧
      (IsW11On Z (fun z => nuVec f (leftTrans p (graphPt g z))) ↔
        Measure.hausdorffMeasure 1
          (charSet S ∩ (fun z => leftTrans p (graphPt g z)) '' Z) = 0) := by
  sorry

/-- Non-characteristic points: ν is C¹ on S∖C(S) near p, so BV and W^{1,1} are trivial. -/
theorem nu_smooth_off_charSet (α : ℝ≥0) (S U : Set Pt) (f : Pt → ℝ)
    (hf : C2alphaDefining α S U f) (p : Pt) (hp : p ∈ S ∩ U) (hpc : p ∉ charSet S) :
    ∃ W ∈ 𝓝 p, ContDiffOn ℝ 1 (nuVec f) W := by
  sorry

/-! ## 8. Examples (optional; need Whitney-type smooth functions with prescribed zero set) -/

/-- Example 8.1. For h = 0, V = (x, x) and N = sgn(x)(1,1)/√2. -/
lemma example_8_1 (x y : ℝ) (hx : x ≠ 0) :
    Vfield (fun q => -q.1 ^ 2 / 2 - q.1 * q.2 / 2) (x, y) = (x, x) := by
  sorry

end HeisenbergCurv
