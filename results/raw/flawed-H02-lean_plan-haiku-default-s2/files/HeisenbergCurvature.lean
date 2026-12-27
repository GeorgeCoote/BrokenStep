import Mathlib

/-!
# Lean skeleton for Theorem 1.1 (horizontal mean curvature near characteristic points)

Source: `paper.pdf` (Heisenberg group, horizontal mean curvature, C^{2,α} surfaces).

Conventions
* Points of R^3 are triples `(x, y, t) : ℝ × ℝ × ℝ` (`Pt`); planar points are `ℝ × ℝ` (`Pl`).
* Mathlib's product norm is the sup norm, so Euclidean norms are written out (`eu2`, `eu3`).
* `theorem ... := by sorry`  : a statement from the paper that is still to be proved.
* `axiom`                     : a standard result from the literature that Mathlib lacks
                                (listed in §B; each carries a reference).
* Nothing proved in the paper is an axiom.
* Lebesgue measure on `Pl` is `volume`; on `Pt` the surface measure is an abstract `σ`.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace HeisenbergCurv

noncomputable section

abbrev Pt := ℝ × ℝ × ℝ
abbrev Pl := ℝ × ℝ

/-! ## §A. Definitions -/

section Defs

/-- Euclidean norm on R^3 (coordinates `(x, y, t)`). -/
def eu3 (p : Pt) : ℝ := Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)

/-- Euclidean norm on R^2. -/
def eu2 (v : Pl) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- Euclidean open ball B(p, r) in R^3. -/
def eBall (p : Pt) (r : ℝ) : Set Pt := {q | eu3 (q - p) < r}

/-- Partial derivatives on R^3 (coordinates x, y, t). -/
def dX (f : Pt → ℝ) (p : Pt) : ℝ := deriv (fun s : ℝ => f (s, p.2.1, p.2.2)) p.1
def dY (f : Pt → ℝ) (p : Pt) : ℝ := deriv (fun s : ℝ => f (p.1, s, p.2.2)) p.2.1
def dT (f : Pt → ℝ) (p : Pt) : ℝ := deriv (fun s : ℝ => f (p.1, p.2.1, s)) p.2.2

/-- Heisenberg fields (1.1): X1 = ∂x − (y/2)∂t, X2 = ∂y + (x/2)∂t. -/
def X1 (f : Pt → ℝ) (p : Pt) : ℝ := dX f p - (p.2.1 / 2) * dT f p
def X2 (f : Pt → ℝ) (p : Pt) : ℝ := dY f p + (p.1 / 2) * dT f p

/-- Partial derivatives on R^2. -/
def px (F : Pl → ℝ) (p : Pl) : ℝ := deriv (fun s : ℝ => F (s, p.2)) p.1
def py (F : Pl → ℝ) (p : Pl) : ℝ := deriv (fun s : ℝ => F (p.1, s)) p.2

/-- Hölder class C^{1,α}(U) (for `k = 1`) and C^{2,α}(U) (for `k = 2`), generic in the
domain/codomain. Defined via a uniform Hölder bound on the k-th derivative over U. -/
def IsC1AlphaOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (α : ℝ) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∃ K : ℝ, ∀ p ∈ U, ∀ q ∈ U,
    ‖fderivWithin ℝ f U p - fderivWithin ℝ f U q‖ ≤ K * dist p q ^ α

def IsC2AlphaOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (α : ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ, ∀ p ∈ U, ∀ q ∈ U,
    ‖iteratedFDerivWithin ℝ 2 f U p - iteratedFDerivWithin ℝ 2 f U q‖ ≤ K * dist p q ^ α

/-- An embedded C^{2,α} surface without boundary, given by regular local defining functions. -/
def IsEmbeddedC2AlphaSurface (S : Set Pt) (α : ℝ) : Prop :=
  ∀ p ∈ S, ∃ (U : Set Pt) (f : Pt → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2AlphaOn U f α ∧
    S ∩ U = {q | q ∈ U ∧ f q = 0} ∧ ∀ q ∈ S ∩ U, fderiv ℝ f q ≠ 0

/-- W = |∇_H f| (1.2). -/
def Wf (f : Pt → ℝ) (p : Pt) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal unit normal (1.2), written in the coordinate basis (∂x, ∂y, ∂t):
ν = a X1 + b X2 = (a, b, (−y a + x b)/2). -/
def nuVec (f : Pt → ℝ) (p : Pt) : Pt :=
  (X1 f p / Wf f p, X2 f p / Wf f p,
   (-(p.2.1) * (X1 f p / Wf f p) + p.1 * (X2 f p / Wf f p)) / 2)

/-- Horizontal mean curvature (1.2): H = X1(X1 f / W) + X2(X2 f / W). -/
def Hmc (f : Pt → ℝ) (p : Pt) : ℝ :=
  X1 (fun q => X1 f q / Wf f q) p + X2 (fun q => X2 f q / Wf f q) p

/-- p is characteristic: T_pS = D_p = ker dt, where S is locally {f = 0}. -/
def IsCharPt (S : Set Pt) (p : Pt) : Prop :=
  p ∈ S ∧ ∃ (U : Set Pt) (f : Pt → ℝ), IsOpen U ∧ p ∈ U ∧ DifferentiableAt ℝ f p ∧
    S ∩ U = {q | q ∈ U ∧ f q = 0} ∧ (∀ q ∈ S ∩ U, fderiv ℝ f q ≠ 0) ∧
    ∀ v : Pt, fderiv ℝ f p v = 0 ↔ v.2.2 = 0

/-- The closed set C(S) of characteristic points. -/
def charSet (S : Set Pt) : Set Pt := {p | IsCharPt S p}

/-- Abstract Riemannian surface measure σ, through the only property the proof uses:
in a neighbourhood U of each p ∈ S, σ(A) ≤ C · Leb(π(A)) for A ⊆ S ∩ U, where π(x,y,t)=(x,y).
(True for the area measure of any smooth Riemannian metric, using a graph chart.) -/
def HasBoundedProjDensity (σ : Measure Pt) (S : Set Pt) : Prop :=
  ∀ p ∈ S, ∃ (U : Set Pt), IsOpen U ∧ p ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ A : Set Pt, MeasurableSet A → A ⊆ S ∩ U →
      σ A ≤ ENNReal.ofReal C * volume ((fun q : Pt => (q.1, q.2.1)) '' A)

/-- Planar fields and the Heisenberg graph reduction (§2). -/
def Vfield (g : Pl → ℝ) (p : Pl) : Pl := (-(px g p) - p.2 / 2, -(py g p) + p.1 / 2)

/-- Planar normalised field N = V / |V| (§2, §4), with V = (x, b(x,y)). -/
def Vb (b : Pl → ℝ) (p : Pl) : Pl := (p.1, b p)
def Nb (b : Pl → ℝ) (p : Pl) : Pl :=
  ((Vb b p).1 / eu2 (Vb b p), (Vb b p).2 / eu2 (Vb b p))

/-- Frobenius norm of the derivative of a planar field N : R^2 → R^2. -/
def frobDN (N : Pl → Pl) (p : Pl) : ℝ :=
  Real.sqrt ((px (fun q => (N q).1) p) ^ 2 + (py (fun q => (N q).1) p) ^ 2 +
    (px (fun q => (N q).2) p) ^ 2 + (py (fun q => (N q).2) p) ^ 2)

/-- Planar divergence-type field of the Gauss–Green pairing: H = ∂x N1 + ∂y N2 (§2). -/
def divPl (N : Pl → Pl) (p : Pl) : ℝ := px (fun q => (N q).1) p + py (fun q => (N q).2) p

/-- The open square Q_r = (−r, r)^2. -/
def Qbox (r : ℝ) : Set Pl := Ioo (-r) r ×ˢ Ioo (-r) r

/-- The characteristic trace set E = {y ∈ (−r0, r0) : h(y) = 0}, h(y) = b(0, y). -/
def Eset (b : Pl → ℝ) (r0 : ℝ) : Set ℝ := {y | y ∈ Ioo (-r0) r0 ∧ b (0, y) = 0}

/-- Jump N⁺ − N⁻ of the normalised field across {x = 0} at (0, y), y ∈ E (7.2). -/
def jumpN (b : Pl → ℝ) (y : ℝ) : Pl :=
  (2 / Real.sqrt (1 + px b (0, y) ^ 2), 2 * px b (0, y) / Real.sqrt (1 + px b (0, y) ^ 2))

/-- Scalar BV on an open Ω ⊆ R^2 (AFP Def. 3.1): u ∈ L¹ and sup over φ ∈ C¹_c(Ω; R^2),
|φ| ≤ 1, of ∫ u · div φ is finite. -/
def IsBVScalar (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ φ : Pl → Pl, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (∀ p, eu2 (φ p) ≤ 1) →
      |∫ p, u p * divPl φ p| ≤ M

/-- Scalar W^{1,1} on Ω: distributional gradient is an L¹ function g = (g1, g2). -/
def IsW11Scalar (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : Pl → Pl, IntegrableOn (fun p => (g p).1) Ω ∧
    IntegrableOn (fun p => (g p).2) Ω ∧
    ∀ φ : Pl → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ p, u p * px φ p = -∫ p, (g p).1 * φ p ∧ ∫ p, u p * py φ p = -∫ p, (g p).2 * φ p

end Defs

/-! ## §B. Standard results from the literature (axioms, not proved in the paper) -/

section Literature

/-- Local C^{1,α} inverse function theorem (Hölder version of the inverse function theorem;
e.g. Gilbarg–Trudinger Thm 17.? / Ambrosio–Fusco–Pallara App.). Mathlib has the C^1 version. -/
axiom c1alpha_local_inverse (F : Pl → Pl) (α : ℝ) (U : Set Pl) (hU : IsOpen U) (p : Pl)
    (hp : p ∈ U) (hF : IsC1AlphaOn U F α)
    (hdet : LinearMap.det (fderiv ℝ F p).toLinearMap ≠ 0) :
    ∃ Ω : Set Pl, IsOpen Ω ∧ p ∈ Ω ∧ Ω ⊆ U ∧ Set.InjOn F Ω ∧ IsOpen (F '' Ω) ∧
      IsC1AlphaOn (F '' Ω) (Function.invFunOn F Ω) α

/-- Integration by parts across a vertical segment for planar BV functions
(AFP Thm 3.77, Prop 3.92(d), Cor 3.80): if u ∈ BV(Ω) is C¹ off {0} × E with E bounded,
and the one-sided limits u^± (y) exist on E, then Du has no Cantor part (H¹(E) < ∞ and
L²(E) = 0), no absolutely continuous part on the segment, and jump part
(u⁺ − u⁻) ⊗ e1 H¹ ⌞ ({0} × E). Stated in weak form for a test function φ. -/
axiom bv_jump_by_parts (u : Pl → ℝ) (r0 : ℝ) (hr0 : 0 < r0) (E : Set ℝ) (hE : E ⊆ Ioo (-r0) r0)
    (hEcl : ∀ s : ℝ, 0 < s → s < r0 → IsClosed (E ∩ Icc (-s) s))
    (hu : IsBVScalar (Qbox r0) u)
    (up um : ℝ → ℝ)
    (htr : ∀ y ∈ E, Tendsto (fun x => u (x, y)) (𝓝[>] 0) (𝓝 (up y)) ∧
                     Tendsto (fun x => u (x, y)) (𝓝[<] 0) (𝓝 (um y)))
    (hC1 : ∀ p ∈ Qbox r0, (p.1 ≠ 0 ∨ p.2 ∉ E) → DifferentiableAt ℝ u p)
    (φ : Pl → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Qbox r0) :
    ∫ p in Qbox r0, u p * px φ p =
        -(∫ p in Qbox r0, px u p * φ p) - ∫ y in E, φ (0, y) * (up y - um y)
    ∧ ∫ p in Qbox r0, u p * py φ p = -(∫ p in Qbox r0, py u p * φ p)

end Literature

/-! ## §C. Statements of the paper's results -/

section Results

/-! ### §2 Reduction to a planar field -/

/-- (2.1): for f = t − g(x,y), X1 f = −g_x − y/2 and X2 f = −g_y + x/2. -/
theorem lem_2_1 (g : Pl → ℝ) (p : Pl) :
    X1 (fun q => q.2.2 - g (q.1, q.2.1)) (p.1, p.2, 0) =
        -(px g p) - p.2 / 2 ∧
    X2 (fun q => q.2.2 - g (q.1, q.2.1)) (p.1, p.2, 0) =
        -(py g p) + p.1 / 2 := by
  sorry

/-- (2.3): for g ∈ C^{2,α}, ∂x V2 − ∂y V1 = 1. -/
theorem lem_2_3 (g : Pl → ℝ) (α : ℝ) (Ω : Set Pl) (hΩ : IsOpen Ω) (hg : IsC2AlphaOn Ω g α)
    (p : Pl) (hp : p ∈ Ω) :
    px (fun q => (Vfield g q).2) p - py (fun q => (Vfield g q).1) p = 1 := by
  sorry

/-- (2.2): H = ∂x N1 + ∂y N2 and |H|² ≤ 2|DN|² for N = V/|V|, where V ≠ 0. -/
theorem lem_2_2 (N : Pl → Pl) (p : Pl) (hN : DifferentiableAt ℝ N p) :
    divPl N p ^ 2 ≤ 2 * frobDN N p ^ 2 := by
  sorry

/-! ### §3 Normal form -/

/-- Lemma 3.1 (normal form). Given a planar C^{1,α} field V with V(0)=0 and ∂xV2−∂yV1=1,
there are R ∈ O(2), an open Ω ∋ 0 and a C^{1,α}-diffeomorphism Φ of Ω onto a neighbourhood
of 0 with Φ(0)=0 and a C^{1,α} function b with b(0,0)=0 such that
R V(Φ⁻¹(u,v)) = (u, b(u,v)) on Φ(Ω). -/
theorem lem_3_1 (V : Pl → Pl) (α : ℝ) (hα : 0 < α ∧ α ≤ 1) (U : Set Pl) (hU : IsOpen U)
    (hV : IsC1AlphaOn U V α) (h0 : (0 : Pl) ∈ U) (hV0 : V 0 = 0)
    (hcurl : ∀ p ∈ U, px (fun q => (V q).2) p - py (fun q => (V q).1) p = 1) :
    ∃ R : Pl →ₗ[ℝ] Pl, (∀ v, eu2 (R v) = eu2 v) ∧
    ∃ Ω : Set Pl, IsOpen Ω ∧ (0 : Pl) ∈ Ω ∧ ∃ Φ : Pl → Pl, IsC1AlphaOn Ω Φ α ∧
    Φ 0 = 0 ∧ Set.InjOn Φ Ω ∧ IsOpen (Φ '' Ω) ∧
    ∃ b : Pl → ℝ, IsC1AlphaOn (Φ '' Ω) b α ∧ b 0 = 0 ∧
      ∀ z ∈ Φ '' Ω, R (V (Function.invFunOn Φ Ω z)) = (z.1, b z) := by
  sorry

/-! ### §4 Pointwise bound -/

/-- Lemma 4.1 (pointwise bound in the normal form). Constants depend only on L, K, α. -/
theorem lem_4_1 (b : Pl → ℝ) (α r0 L K : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hb : IsC1AlphaOn (Qbox r0) b α) (hb0 : b (0, 0) = 0)
    (hL : ∀ p ∈ Qbox r0, |px b p| ≤ L ∧ |py b p| ≤ L)
    (hK : ∀ p ∈ Qbox r0, ∀ q ∈ Qbox r0,
        |px b p - px b q| ≤ K * dist p q ^ α ∧ |py b p - py b q| ≤ K * dist p q ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Qbox r0, Vb b p ≠ 0 →
      frobDN (Nb b) p ≤
        C * (|b (0, p.2)| + |p.1| ^ (1 + α) + |p.1| * |deriv (fun s => b (0, s)) p.2|) /
          (p.1 ^ 2 + (b (0, p.2)) ^ 2) := by
  sorry

/-- Elementary x-integrals (proof of (4.3)). -/
theorem int_x_bound (h r : ℝ) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := by
  sorry

theorem int_x_log (h r : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by
  sorry

/-- Proposition (4.3): integrate the pointwise bound over Q_r, first in x. -/
theorem prop_4_3 (b : Pl → ℝ) (α r0 L K : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hb : IsC1AlphaOn (Qbox r0) b α) (hb0 : b (0, 0) = 0)
    (hL : ∀ p ∈ Qbox r0, |px b p| ≤ L ∧ |py b p| ≤ L)
    (hK : ∀ p ∈ Qbox r0, ∀ q ∈ Qbox r0,
        |px b p - px b q| ≤ K * dist p q ^ α ∧ |py b p - py b q| ≤ K * dist p q ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ p in Qbox r, ENNReal.ofReal (frobDN (Nb b) p) ≤
        ENNReal.ofReal (C * (2 * Real.pi * r + 4 * r ^ (1 + α) / α) +
          C * ∫ y in (-r)..r, |deriv (fun s => b (0, s)) y| *
            Real.log (1 + r ^ 2 / (b (0, y)) ^ 2)) := by
  sorry

/-! ### §5 Logarithmic integral -/

/-- Scaling identity (5.2): ‖F_r‖_{L^p(−Lr, Lr)} = c_p r^{1/p}. -/
theorem lem_5_2 (p L r : ℝ) (hp : 1 ≤ p) (hL : 0 < L) (hr : 0 < r) :
    ∫ τ in (-(L * r))..(L * r), (Real.log (1 + r ^ 2 / τ ^ 2)) ^ p =
      r * ∫ s in (-L)..L, (Real.log (1 + s⁻¹ ^ 2)) ^ p := by
  sorry

/-- Lemma 5.1: the logarithmic integral is O(r). -/
theorem lem_5_1 (h : ℝ → ℝ) (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hh : IsC1AlphaOn (Icc (-r0) r0) h α) (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2) ≤ C * r := by
  sorry

/-- (5.4): ∫_{Q_r} |DN| ≤ C r in the normal form. -/
theorem lem_5_4 (b : Pl → ℝ) (α r0 L K : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hb : IsC1AlphaOn (Qbox r0) b α) (hb0 : b (0, 0) = 0)
    (hL : ∀ p ∈ Qbox r0, |px b p| ≤ L ∧ |py b p| ≤ L)
    (hK : ∀ p ∈ Qbox r0, ∀ q ∈ Qbox r0,
        |px b p - px b q| ≤ K * dist p q ^ α ∧ |py b p - py b q| ≤ K * dist p q ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ p in Qbox r, ENNReal.ofReal (frobDN (Nb b) p) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ### §6 Integrability of the curvature: Theorem 1.1(a) -/

/-- Theorem 1.1(a). For any defining function f of S on a neighbourhood U of p
(with ball B(p, r_p) ⊆ U), σ(C(S)) = 0 and ∫_{S ∩ B(p,r)} |H| dσ ≤ C r for r < r_p. -/
theorem thm_1_1_a (S : Set Pt) (α : ℝ) (hα : 0 < α ∧ α ≤ 1)
    (hS : IsEmbeddedC2AlphaSurface S α) (σ : Measure Pt) (hσ : HasBoundedProjDensity σ S) :
    σ (charSet S) = 0 ∧
    ∀ p ∈ S, ∀ (U : Set Pt) (f : Pt → ℝ), IsOpen U → p ∈ U → IsC2AlphaOn U f α →
      S ∩ U = {q | q ∈ U ∧ f q = 0} → (∀ q ∈ S ∩ U, fderiv ℝ f q ≠ 0) →
      ∃ C r_p : ℝ, 0 ≤ C ∧ 0 < r_p ∧ eBall p r_p ⊆ U ∧
        ∀ r, 0 < r → r < r_p →
          ∫⁻ q in S ∩ eBall p r, ENNReal.ofReal |Hmc f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ### §7 The horizontal normal: Theorem 1.1(b) -/

/-- Proposition 7.1: N ∈ BV(Q_{r0}) and its distributional derivative is
DN·L² + (N⁺−N⁻) ⊗ e1 H¹⌞({0}×E), with N^± given by (7.2). -/
theorem prop_7_1 (b : Pl → ℝ) (α r0 L K : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hb : IsC1AlphaOn (Qbox r0) b α) (hb0 : b (0, 0) = 0)
    (hL : ∀ p ∈ Qbox r0, |px b p| ≤ L ∧ |py b p| ≤ L)
    (hK : ∀ p ∈ Qbox r0, ∀ q ∈ Qbox r0,
        |px b p - px b q| ≤ K * dist p q ^ α ∧ |py b p - py b q| ≤ K * dist p q ^ α) :
    IsBVScalar (Qbox r0) (fun p => (Nb b p).1) ∧ IsBVScalar (Qbox r0) (fun p => (Nb b p).2) ∧
    ∀ φ : Pl → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Qbox r0 →
      ∫ p in Qbox r0, (Nb b p).1 * px φ p =
          -(∫ p in Qbox r0, px (fun q => (Nb b q).1) p * φ p) -
            ∫ y in Eset b r0, φ (0, y) * (jumpN b y).1 ∧
      ∫ p in Qbox r0, (Nb b p).2 * px φ p =
          -(∫ p in Qbox r0, px (fun q => (Nb b q).2) p * φ p) -
            ∫ y in Eset b r0, φ (0, y) * (jumpN b y).2 ∧
      ∫ p in Qbox r0, (Nb b p).1 * py φ p = -(∫ p in Qbox r0, py (fun q => (Nb b q).1) p * φ p) ∧
      ∫ p in Qbox r0, (Nb b p).2 * py φ p = -(∫ p in Qbox r0, py (fun q => (Nb b q).2) p * φ p) := by
  sorry

/-- Corrected (ε-regularised) estimate used to prove BV in Prop 7.1. NOTE: the paper's
inequality |∂x N_ε| ≤ |∂x N| is false (e.g. b = x gives |∂x N_ε| = ε²/(ε²+2x²)^{3/2} > 0 = |∂x N|);
the correct form carries an extra term whose integral over Q is bounded uniformly in ε. -/
theorem lem_7_1_eps (b : Pl → ℝ) (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hb : IsC1AlphaOn (Qbox r0) b α) (hb0 : b (0, 0) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ p in Qbox r0, Real.sqrt (px (fun q => (Nb b q).1) p ^ 2 +
          py (fun q => (Nb b q).1) p ^ 2 +
          px (fun q => (Nb b q).2) p ^ 2 + py (fun q => (Nb b q).2) p ^ 2) ≤ C := by
  sorry

/-- Theorem 1.1(b) in the normal form (planar part of ν): N ∈ W^{1,1} iff |E| = 0.
Via ν = (N1, N2, (xN2 − yN1)/2) and the bi-Lipschitz map (0,v) ↦ (z, g(z)), this gives
H¹(C(S) ∩ U) = 0 ⇔ |E| = 0 (H¹ replaced by 1-dim Lebesgue measure of the parameter set). -/
theorem thm_1_1_b_normal_form (b : Pl → ℝ) (α r0 L K : ℝ) (hα : 0 < α ∧ α ≤ 1)
    (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hb : IsC1AlphaOn (Qbox r0) b α) (hb0 : b (0, 0) = 0)
    (hL : ∀ p ∈ Qbox r0, |px b p| ≤ L ∧ |py b p| ≤ L)
    (hK : ∀ p ∈ Qbox r0, ∀ q ∈ Qbox r0,
        |px b p - px b q| ≤ K * dist p q ^ α ∧ |py b p - py b q| ≤ K * dist p q ^ α) :
    IsW11Scalar (Qbox r0) (fun p => (Nb b p).1) ∧ IsW11Scalar (Qbox r0) (fun p => (Nb b p).2)
      ↔ volume (Eset b r0) = 0 := by
  sorry

/-! ### §8 Examples -/

/-- Example 8.1: for h ≡ 0 the normal field is N = sgn(x) (1,1)/√2 off x = 0. -/
theorem example_8_1 (x : ℝ) (hx : x ≠ 0) :
    Nb (fun p => p.1) (x, 0) = (Real.sign x / Real.sqrt 2, Real.sign x / Real.sqrt 2) := by
  sorry

end Results

end

end HeisenbergCurv
