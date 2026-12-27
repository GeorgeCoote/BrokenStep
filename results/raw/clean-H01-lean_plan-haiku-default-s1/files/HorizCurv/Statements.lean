import Mathlib

/-!
# Horizontal mean curvature near characteristic points in the Heisenberg group

Lean 4 / Mathlib **statement skeleton** for Theorem 1.1 of the paper (`paper.pdf`).

* Every `sorry` is a proof obligation (the formalisation plan is in `PLAN.md`).
* Results from the literature that are not in Mathlib are stated as `axiom`s in §0.
* Everything proved in the paper (Lemmas 2.x, 3.x, 4.1, 5.1, Prop. 7.1, Thm. 1.1) is a
  `theorem` with `sorry`, never an axiom.

Conventions
* Planar points are `ℝ × ℝ`; Heisenberg points are `ℝ × ℝ × ℝ` with coordinates `(x, y, t)`,
  so `p.1 = x`, `p.2.1 = y`, `p.2.2 = t`.
* The paper's (1.1) reads `X₁ = ∂x − y²∂t`, `X₂ = ∂y + x²∂t`; this is a typo. With those
  fields `[X₁,X₂] ≠ ∂t`. We use `X₁ = ∂x − (y/2)∂t`, `X₂ = ∂y + (x/2)∂t`, which is the
  convention used in (2.1) and (2.3).
* Norms on `ℝ × ℝ` and `ℝ × ℝ × ℝ` are sup-norms. Euclidean balls are written out explicitly.
  Since all constants in the paper are unaffected by equivalent norms, this is harmless.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace HorizCurv

/-! ## 1. Basic objects -/

abbrev Pl := ℝ × ℝ
abbrev H3 := ℝ × ℝ × ℝ

/-- Planar square `Q_r = (-r, r)²`. -/
def sq (r : ℝ) : Set Pl := Ioo (-r) r ×ˢ Ioo (-r) r

/-- Planar Euclidean disc `{|z| < r}`. -/
def dball (z : Pl) (r : ℝ) : Set Pl :=
  {w | Real.sqrt ((w.1 - z.1) ^ 2 + (w.2 - z.2) ^ 2) < r}

/-- Euclidean ball `B(p, r)` in `H³ = ℝ³`. -/
def eballH (p : H3) (r : ℝ) : Set H3 :=
  {q | Real.sqrt ((q.1 - p.1) ^ 2 + (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2) < r}

/-- Partial derivatives of a scalar planar function. -/
def pX (F : Pl → ℝ) (z : Pl) : ℝ := fderiv ℝ F z (1, 0)
def pY (F : Pl → ℝ) (z : Pl) : ℝ := fderiv ℝ F z (0, 1)

/-- Hölder `C^{1,α}` on an open set `U`: `C¹` with `α`-Hölder derivative on `U`. -/
def IsC1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (α : ℝ≥0) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∃ C : ℝ≥0, HolderOnWith C α (fun z => fderivWithin ℝ f U z) U

/-- Hölder `C^{2,α}` on an open set `U`. -/
def IsC2Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (α : ℝ≥0) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ C : ℝ≥0, HolderOnWith C α (fun z => iteratedFDerivWithin ℝ 2 f U z) U

/-- Horizontal vector fields `X₁ = ∂x − (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` acting on functions. -/
def X1 (f : H3 → ℝ) (p : H3) : ℝ := fderiv ℝ f p (1, 0, -p.2.1 / 2)
def X2 (f : H3 → ℝ) (p : H3) : ℝ := fderiv ℝ f p (0, 1, p.1 / 2)

/-- Heisenberg group law. Left translations are `mulH p`, and `mulH p` has inverse `mulH (invH p)`. -/
def mulH (p q : H3) : H3 :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + (p.1 * q.2.1 - p.2.1 * q.1) / 2)

def invH (p : H3) : H3 := (-p.1, -p.2.1, -p.2.2)

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}`. -/
def Wfun (f : H3 → ℝ) (p : H3) : ℝ := Real.sqrt ((X1 f p) ^ 2 + (X2 f p) ^ 2)

/-- Horizontal coefficients `(ν₁, ν₂)` of the unit normal `ν = ν₁X₁ + ν₂X₂`, eq. (1.2). -/
def nuCoeff (f : H3 → ℝ) (p : H3) : ℝ × ℝ :=
  (X1 f p / Wfun f p, X2 f p / Wfun f p)

/-- The unit normal `ν` written in Euclidean coordinates `ℝ³`:
`ν = ν₁X₁ + ν₂X₂ = (ν₁, ν₂, (x ν₂ − y ν₁)/2)`. -/
def nuEuclid (f : H3 → ℝ) (p : H3) : Fin 3 → ℝ :=
  ![(nuCoeff f p).1, (nuCoeff f p).2, (p.1 * (nuCoeff f p).2 - p.2.1 * (nuCoeff f p).1) / 2]

/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`, eq. (1.2). -/
def HMC (f : H3 → ℝ) (p : H3) : ℝ :=
  X1 (fun q => X1 f q / Wfun f q) p + X2 (fun q => X2 f q / Wfun f q) p

/-- `f` is a local defining function for `S` on the open set `U` (of class `C^{2,α}`,
with nowhere-vanishing Euclidean gradient, and zero set equal to `S ∩ U`). -/
def IsLocalDefining (S : Set H3) (U : Set H3) (f : H3 → ℝ) (α : ℝ≥0) : Prop :=
  IsOpen U ∧ IsC2Alpha U f α ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧
    S ∩ U = {q | q ∈ U ∧ f q = 0}

/-- `S` is an embedded `C^{2,α}` surface without boundary: near each point it is a regular
zero set of a `C^{2,α}` function. -/
def IsEmbeddedC2AlphaSurface (S : Set H3) (α : ℝ≥0) : Prop :=
  ∀ p ∈ S, ∃ (U : Set H3) (f : H3 → ℝ), p ∈ U ∧ IsLocalDefining S U f α

/-- `p` is characteristic: `T_pS = D_p`, i.e. the horizontal gradient of a local defining
function vanishes at `p`. (Independent of the choice of `f`; see PLAN.md.) -/
def IsCharPt (S : Set H3) (α : ℝ≥0) (p : H3) : Prop :=
  p ∈ S ∧ ∃ (U : Set H3) (f : H3 → ℝ), p ∈ U ∧ IsLocalDefining S U f α ∧
    X1 f p = 0 ∧ X2 f p = 0

/-- `C(S)`, the characteristic set. -/
def charSet (S : Set H3) (α : ℝ≥0) : Set H3 := {p | IsCharPt S α p}

/-- `σ` is the surface measure of `S` induced by a smooth Riemannian metric on `ℝ³`.
Locally this is `ρ · H²⌞S` with `ρ` continuous and positive. We use the Hausdorff measure of the
sup-metric on `H3`. Its restriction to compact sets agrees with the Euclidean one up to
bounded factors, so the statements are unaffected. -/
def IsRiemannSurfMeasure (S : Set H3) (σ : Measure H3) : Prop :=
  ∃ ρ : H3 → ℝ, Continuous ρ ∧ (∀ p, 0 < ρ p) ∧
    σ = ((Measure.hausdorffMeasure 2 : Measure H3).restrict S).withDensity
          (fun p => ENNReal.ofReal (ρ p))

/-! ### 1b. Planar BV and W^{1,1} (used for the planar chart and the normal) -/

/-- Total variation of `u : ℝ² → ℝ` on `V`: sup of `∫ u · div ψ` over `C¹_c` fields `ψ`
with `|ψ| ≤ 1` and `supp ψ ⊆ V`. -/
def TV (V : Set Pl) (u : Pl → ℝ) : ℝ≥0∞ :=
  ⨆ (ψ : Pl → Pl) (_ : ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧
      ∀ z, ‖ψ z‖ ≤ 1),
    ENNReal.ofReal |∫ z, u z * (pX (fun w => (ψ w).1) z + pY (fun w => (ψ w).2) z)|

/-- `u ∈ BV_loc(W)`: integrable, with finite total variation on a disc around each point. -/
def IsLocBVPlanar (W : Set Pl) (u : Pl → ℝ) : Prop :=
  ∀ z ∈ W, ∃ r > 0, IntegrableOn u (dball z r) ∧ TV (dball z r) u < ⊤

/-- `u ∈ W^{1,1}_loc(W)`: weak partials are locally integrable. -/
def IsW11LocPlanar (W : Set Pl) (u : Pl → ℝ) : Prop :=
  ∀ z ∈ W, ∃ r > 0, IntegrableOn u (dball z r) ∧
    ∃ g : Pl → Pl, IntegrableOn (fun w => (g w).1) (dball z r) ∧
      IntegrableOn (fun w => (g w).2) (dball z r) ∧
      ∀ ψ : Pl → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ dball z r →
        ∫ w, u w * pX ψ w = -∫ w, (g w).1 * ψ w ∧
        ∫ w, u w * pY ψ w = -∫ w, (g w).2 * ψ w

/-- A `C²` parametrisation `χ : W → H³` of a piece of `S` containing `p`. -/
def IsC2ParamAt (S : Set H3) (U : Set H3) (χ : Pl → H3) (W : Set Pl) (p : H3) : Prop :=
  IsOpen W ∧ ContDiffOn ℝ 2 χ W ∧ Set.InjOn χ W ∧ χ '' W ⊆ S ∩ U ∧ p ∈ χ '' W ∧
    ∃ N : Set H3, IsOpen N ∧ p ∈ N ∧ S ∩ N ⊆ χ '' W

/-- Surface BV/W^{1,1}: pulled back through `C²` charts (Thm 1.1(b) convention). -/
def IsLocBVSurface (S U : Set H3) (u : H3 → Fin 3 → ℝ) : Prop :=
  ∀ p ∈ S ∩ U, ∃ (χ : Pl → H3) (W : Set Pl), IsC2ParamAt S U χ W p ∧
    ∀ i : Fin 3, IsLocBVPlanar W (fun z => u (χ z) i)

def IsW11LocSurface (S U : Set H3) (u : H3 → Fin 3 → ℝ) : Prop :=
  ∀ p ∈ S ∩ U, ∃ (χ : Pl → H3) (W : Set Pl), IsC2ParamAt S U χ W p ∧
    ∀ i : Fin 3, IsW11LocPlanar W (fun z => u (χ z) i)

/-! ## 0. Standard results from the literature (NOT in Mathlib; stated as axioms) -/

/-- C^{1,α} inverse function theorem: a C^{1,α} map with invertible derivative at `a` is a
C^{1,α} diffeomorphism near `a`, with bounded derivatives on a smaller neighbourhood. -/
axiom holder_inverse_function_theorem
    (F : Pl → Pl) (U : Set Pl) (a : Pl) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (hU : IsOpen U) (ha : a ∈ U) (hF : IsC1Alpha U F α) (hdet : fderiv ℝ F a ≠ 0) :
    ∃ Ω : Set Pl, IsOpen Ω ∧ a ∈ Ω ∧ Ω ⊆ U ∧ Set.InjOn F Ω ∧ IsOpen (F '' Ω) ∧
      ∃ G : Pl → Pl, IsC1Alpha (F '' Ω) G α ∧ ∀ z ∈ Ω, G (F z) = z

/-- Graph representation (Hölder implicit function theorem): at a characteristic point `p`, where
`T_pS` is horizontal, `S` is near `p` a graph `{t = g(x,y)}` with `g ∈ C^{2,α}` on an open
planar set `W ∋ (x_p, y_p)`. -/
axiom holder_graph_representation
    (S : Set H3) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (hS : IsEmbeddedC2AlphaSurface S α)
    (p : H3) (hp : IsCharPt S α p) :
    ∃ (U : Set H3) (W : Set Pl) (g : Pl → ℝ), p ∈ U ∧ IsOpen U ∧ IsOpen W ∧
      (p.1, p.2.1) ∈ W ∧ (∀ q ∈ U, (q.1, q.2.1) ∈ W) ∧ IsC2Alpha W g α ∧
      S ∩ U = {q | q ∈ U ∧ q.2.2 = g (q.1, q.2.1)} ∧ g (p.1, p.2.1) = p.2.2

/-- BV and W^{1,1} are invariant under composition with `C^{1,α}` diffeomorphisms with bounded
derivatives (Ambrosio–Fusco–Pallara, Thm 3.16 and standard Sobolev chain rule). -/
axiom bv_w11_invariant_under_diffeo
    (Ω : Set Pl) (Φ : Pl → Pl) (G : Pl → Pl) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (hΦ : IsC1Alpha Ω Φ α) (hG : IsC1Alpha (Φ '' Ω) G α) (hinv : ∀ z ∈ Ω, G (Φ z) = z)
    (u : Pl → ℝ) :
    (IsLocBVPlanar (Φ '' Ω) u ↔ IsLocBVPlanar Ω (fun z => u (Φ z))) ∧
    (IsW11LocPlanar (Φ '' Ω) u ↔ IsW11LocPlanar Ω (fun z => u (Φ z)))

/-! ## 2. Reduction to a planar field (§2) -/

/-- Planar field `V` of the paper's eq. (2.1), for a graph `t = g(x,y)`. -/
def planarV (g : Pl → ℝ) (z : Pl) : Pl :=
  (-(pX g z) - z.2 / 2, -(pY g z) + z.1 / 2)

/-- Lemma 2.1: for `f = t − g`, `X₁f` and `X₂f` are the components of `V`, independent of `t`. -/
theorem lemma_2_1_defining_function (g : Pl → ℝ) (hg : Differentiable ℝ g) (q : H3) :
    X1 (fun p => p.2.2 - g (p.1, p.2.1)) q = (planarV g (q.1, q.2.1)).1 ∧
    X2 (fun p => p.2.2 - g (p.1, p.2.1)) q = (planarV g (q.1, q.2.1)).2 := by
  sorry

/-- Lemma 2.1 (curl identity (2.3)): `∂x V₂ − ∂y V₁ = 1`, for `g ∈ C²`. -/
theorem lemma_2_1_curl (g : Pl → ℝ) (hg : ContDiff ℝ 2 g) (z : Pl) :
    pX (fun w => (planarV g w).2) z - pY (fun w => (planarV g w).1) z = 1 := by
  sorry

/-- Planar normal `N = V/|V|` for a graph `t = g(x,y)`. -/
def Nplanar (g : Pl → ℝ) (z : Pl) : Pl :=
  ((planarV g z).1 / Real.sqrt ((planarV g z).1 ^ 2 + (planarV g z).2 ^ 2),
   (planarV g z).2 / Real.sqrt ((planarV g z).1 ^ 2 + (planarV g z).2 ^ 2))

/-- Lemma 2.2: `H = ∂ₓN₁ + ∂ᵧN₂` for `f = t − g` (on the open set where `V ≠ 0`),
hence `|H| ≤ 2|DN|`. -/
theorem lemma_2_2_divergence (g : Pl → ℝ) (hg : ContDiff ℝ 2 g) (W : Set Pl) (hW : IsOpen W)
    (hVne : ∀ z ∈ W, planarV g z ≠ 0) (q : H3) (hq : (q.1, q.2.1) ∈ W) :
    HMC (fun p => p.2.2 - g (p.1, p.2.1)) q =
      pX (fun w => (Nplanar g w).1) (q.1, q.2.1) + pY (fun w => (Nplanar g w).2) (q.1, q.2.1) := by
  sorry

/-! ## 3. Normal form (§3) -/

/-- `O(2)` in coordinates `R = [[a, b],[c, d]]`. -/
def IsO2 (a b c d : ℝ) : Prop := a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0

/-- Lemma 3.1 (normal form). Given `V ∈ C^{1,α}` near `0` with `V(0) = 0` and the curl identity
`∂ₓV₂ − ∂ᵧV₁ = 1`, there are `R ∈ O(2)`, a `C^{1,α}` diffeomorphism `Φ` with `Φ(0)=0`,
and `b ∈ C^{1,α}` with `b(0)=0` and `R V(z) = (Φ z₁, b(Φ z))` on `Ω`. -/
theorem lemma_3_1_normal_form (V : Pl → Pl) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (U : Set Pl) (hU : IsOpen U) (h0 : (0 : Pl) ∈ U)
    (hV : IsC1Alpha U V α) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ U, pX (fun w => (V w).2) z - pY (fun w => (V w).1) z = 1) :
    ∃ a b c d : ℝ, IsO2 a b c d ∧
      ∃ (Ω : Set Pl) (Φ : Pl → Pl) (β : Pl → ℝ),
        IsOpen Ω ∧ (0 : Pl) ∈ Ω ∧ Ω ⊆ U ∧ Set.InjOn Φ Ω ∧ IsC1Alpha Ω Φ α ∧
        Φ 0 = 0 ∧ IsC1Alpha (Φ '' Ω) β α ∧ β 0 = 0 ∧
        (∀ z ∈ Ω, (a * (V z).1 + b * (V z).2, c * (V z).1 + d * (V z).2) =
                   ((Φ z).1, β (Φ z))) := by
  sorry

/-- Lemma 3.2: in the normal form, `V = 0` exactly on `Φ⁻¹({0} × E)`, `E = {β(0,·) = 0}`, a subset of
a `C¹` curve. Hence the zero set of `V` in `Ω` (the projection of `C(S)`) is Lebesgue-null. -/
theorem lemma_3_2_char_projection_null (V : Pl → Pl) (a b c d : ℝ) (hR : IsO2 a b c d)
    (α : ℝ≥0) (Ω : Set Pl) (Φ : Pl → Pl) (β : Pl → ℝ) (hΩ : IsOpen Ω) (hΦ : IsC1Alpha Ω Φ α)
    (hinj : Set.InjOn Φ Ω)
    (hnf : ∀ z ∈ Ω, (a * (V z).1 + b * (V z).2, c * (V z).1 + d * (V z).2) =
                    ((Φ z).1, β (Φ z))) :
    MeasureTheory.volume {z : Pl | z ∈ Ω ∧ V z = 0} = 0 := by
  sorry

/-! ## 4. Pointwise bound (§4) -/

/-- Normal-form normal `N = (x, b)/|(x, b)|` and `V = (x, b)`. -/
def Vn (b : Pl → ℝ) (z : Pl) : Pl := (z.1, b z)
def Nn (b : Pl → ℝ) (z : Pl) : Pl :=
  (z.1 / Real.sqrt (z.1 ^ 2 + (b z) ^ 2), b z / Real.sqrt (z.1 ^ 2 + (b z) ^ 2))

/-- The trace `h(y) = b(0,y)`. -/
def hfun (b : Pl → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1 (pointwise bound (4.1)). Constants: `L` bounds `|∇b|`, `K` is a Hölder constant for
`b_x, b_y` on `Q_{r₀}`. Note the paper's `x² + b²` in the denominator is comparable to
`x² + h²` with constants depending on `L`. -/
theorem lemma_4_1_pointwise_bound (b : Pl → ℝ) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (r0 : ℝ) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hb : IsC1Alpha (sq r0) b α) (hb0 : b (0, 0) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ sq r0, Vn b z ≠ 0 →
      ‖fderiv ℝ (Nn b) z‖ ≤
        C * (|hfun b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (hfun b) z.2|) /
          (z.1 ^ 2 + (hfun b z.2) ^ 2) := by
  sorry

/-- Integrated form (4.3): `∫_{Q_r} |DN|` bounded by `C r` plus the log integral. -/
theorem prop_4_2_integrated_bound (b : Pl → ℝ) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (r0 : ℝ) (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha (sq r0) b α) (hb0 : b (0, 0) = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫⁻ z in sq r, ENNReal.ofReal ‖fderiv ℝ (Nn b) z‖ ≤
        ENNReal.ofReal (C * (r + r ^ (1 + (α : ℝ)) +
          ∫ y in (-r)..r, |deriv (hfun b) y| * Real.log (1 + r ^ 2 / (hfun b y) ^ 2))) := by
  sorry

/-! ## 5. Logarithmic integral (§5) -/

/-- Lemma 5.1: the key one-variable estimate. The paper's convention `log(1 + r²/0²) = ∞` differs
from Lean's `x/0 = 0` only on the set `{h = 0}`, which is null when `h' ≠ 0`, and the integrand is
`0` where `h' = 0`; so the two integrals agree. -/
theorem lemma_5_1_log_integral (h : ℝ → ℝ) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (r0 : ℝ) (hr0 : 0 < r0 ∧ r0 ≤ 1)
    (hh : IsC1Alpha (Icc (-r0) r0) h α) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2) ≤ C * r := by
  sorry

/-- Corollary (5.4): `∫_{Q_r} |DN| ≤ C r` in normal-form coordinates. -/
theorem cor_5_4_DN_L1 (b : Pl → ℝ) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (r0 : ℝ) (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha (sq r0) b α) (hb0 : b (0, 0) = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r0,
      ∫⁻ z in sq r, ENNReal.ofReal ‖fderiv ℝ (Nn b) z‖ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 6. Integrability of the curvature: Theorem 1.1(a) -/

/-- Lemma 6.0: left translations preserve `H` (and `ν` up to the constant matrix `A_p`). -/
theorem lemma_6_0_left_invariance (f : H3 → ℝ) (hf : ContDiff ℝ 2 f) (p q : H3) :
    HMC (fun r => f (mulH p r)) q = HMC f (mulH p q) := by
  sorry

/-- Theorem 1.1(a). Let `S` be an embedded `C^{2,α}` surface, `σ` its Riemannian surface measure.
(i) `σ(C(S)) = 0`.
(ii) For each `p ∈ S` and each local defining function `f` on an open `U ∋ p`, there are
`C, r_p > 0` with `∫_{S∩B(p,r)} |H| dσ ≤ C r` for `0 < r < r_p`. -/
theorem thm_1_1_a (S : Set H3) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (hS : IsEmbeddedC2AlphaSurface S α) (σ : Measure H3) (hσ : IsRiemannSurfMeasure S σ) :
    σ (charSet S α) = 0 ∧
    ∀ p ∈ S, ∀ (U : Set H3) (f : H3 → ℝ), p ∈ U → IsLocalDefining S U f α →
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp → eballH p r ⊆ U →
        ∫⁻ q in S ∩ eballH p r, ENNReal.ofReal |HMC f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 7. The horizontal normal: Theorem 1.1(b) -/

/-- Proposition 7.1 (planar BV structure of `N` in normal form). The distributional
derivative is the classical one plus the jump `(N⁺ − N⁻) ⊗ e₁ ℋ¹⌞({0} × E)`. -/
def Nplus (b : Pl → ℝ) (y : ℝ) : Pl :=
  (1 / Real.sqrt (1 + pX b (0, y) ^ 2), pX b (0, y) / Real.sqrt (1 + pX b (0, y) ^ 2))
def Nminus (b : Pl → ℝ) (y : ℝ) : Pl := (-(Nplus b y).1, -(Nplus b y).2)

theorem prop_7_1_jump_structure (b : Pl → ℝ) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (r0 : ℝ) (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha (sq r0) b α) (hb0 : b (0, 0) = 0)
    (E : Set ℝ) (hE : E = {y | y ∈ Ioo (-r0) r0 ∧ b (0, y) = 0}) :
    ∀ ψ : Pl → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ sq r0 →
      -- x-derivatives of both components carry the jump across `{0} × E`
      (∫ z in sq r0, (Nn b z).1 * pX ψ z =
          -∫ z in sq r0, pX (fun w => (Nn b w).1) z * ψ z
          - ∫ y in E, ((Nplus b y).1 - (Nminus b y).1) * ψ (0, y)) ∧
      (∫ z in sq r0, (Nn b z).2 * pX ψ z =
          -∫ z in sq r0, pX (fun w => (Nn b w).2) z * ψ z
          - ∫ y in E, ((Nplus b y).2 - (Nminus b y).2) * ψ (0, y)) ∧
      -- y-derivatives carry no jump
      (∫ z in sq r0, (Nn b z).1 * pY ψ z =
          -∫ z in sq r0, pY (fun w => (Nn b w).1) z * ψ z) ∧
      (∫ z in sq r0, (Nn b z).2 * pY ψ z =
          -∫ z in sq r0, pY (fun w => (Nn b w).2) z * ψ z) := by
  sorry

/-- Lemma 7.2: the planar field `Ñ` is `W^{1,1}` near `0` iff `E` is Lebesgue-null near `0`
(the jump is `|N⁺ − N⁻| = 2` on `E`). -/
theorem lemma_7_2_W11_iff_null (b : Pl → ℝ) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (r0 : ℝ) (hr0 : 0 < r0 ∧ r0 ≤ 1) (hb : IsC1Alpha (sq r0) b α) (hb0 : b (0, 0) = 0) :
    (∃ r > 0, IsW11LocPlanar (sq r) (fun z => (Nn b z).1) ∧
              IsW11LocPlanar (sq r) (fun z => (Nn b z).2)) ↔
    ∃ r > 0, MeasureTheory.volume {y | y ∈ Ioo (-r) r ∧ b (0, y) = 0} = 0 := by
  sorry

/-- Theorem 1.1(b). Let `f ∈ C^{2,α}(U)` be a local defining function for `S`. Then
`ν ∈ BV_loc(S∩U)`, and `ν ∈ W^{1,1}_loc(S∩U)` iff `ℋ¹(C(S) ∩ U) = 0`. -/
theorem thm_1_1_b (S U : Set H3) (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1)
    (hS : IsEmbeddedC2AlphaSurface S α) (f : H3 → ℝ) (hf : IsLocalDefining S U f α) :
    IsLocBVSurface S U (nuEuclid f) ∧
    (IsW11LocSurface S U (nuEuclid f) ↔
      (Measure.hausdorffMeasure 1 : Measure H3) (charSet S α ∩ U) = 0) := by
  sorry

end HorizCurv
