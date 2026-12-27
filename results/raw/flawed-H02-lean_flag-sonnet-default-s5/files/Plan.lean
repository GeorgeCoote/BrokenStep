import Mathlib
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace HeisenbergCurv

/-! ## 1. Heisenberg group, horizontal normal, horizontal mean curvature -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def X1v (p : E3) : E3 := EuclideanSpace.single 0 1 + (-(p 1) / 2) • EuclideanSpace.single 2 1
def X2v (p : E3) : E3 := EuclideanSpace.single 1 1 + ((p 0) / 2) • EuclideanSpace.single 2 1
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1v p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2v p)
def Wt (f : E3 → ℝ) (p : E3) : ℝ := √((X1 f p) ^ 2 + (X2 f p) ^ 2)
/-- horizontal unit normal, as a vector of `ℝ³` -/
def hNormal (f : E3 → ℝ) (p : E3) : E3 :=
  (X1 f p / Wt f p) • X1v p + (X2 f p / Wt f p) • X2v p
/-- horizontal mean curvature (1.2) -/
def hMeanCurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / Wt f q) p + X2 (fun q => X2 f q / Wt f q) p

/-- `f ∈ C^{2,α}(U)` -/
def IsC2Holder (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 f) U

/-- `f` is a `C^{2,α}` local defining function of `S` on the open set `U`. -/
structure IsDefining (α : ℝ≥0) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  open_U : IsOpen U
  regular : IsC2Holder α f U
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zero : S ∩ U = {p ∈ U | f p = 0}

/-- embedded surface without boundary of class `C^{2,α}` -/
def IsC2HolderSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

/-- characteristic set: `T_pS = D_p`, i.e. `W f p = 0` -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefining α S U f ∧ Wt f p = 0}

/-! ## 2. Planar normal form -/
/-- `N = V/|V|` for `V = (x, b(x,y))` -/
def Nf (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ × ℝ :=
  (x / √(x ^ 2 + b x y ^ 2), b x y / √(x ^ 2 + b x y ^ 2))
def Nε (b : ℝ → ℝ → ℝ) (ε x y : ℝ) : ℝ × ℝ :=
  (x / √(x ^ 2 + b x y ^ 2 + ε ^ 2), b x y / √(x ^ 2 + b x y ^ 2 + ε ^ 2))
/-- Frobenius norm of the classical derivative of `N` -/
def DNnorm (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  √((deriv (fun s => (Nf b s y).1) x) ^ 2 + (deriv (fun s => (Nf b s y).2) x) ^ 2 +
    (deriv (fun s => (Nf b x s).1) y) ^ 2 + (deriv (fun s => (Nf b x s).2) y) ^ 2)
def trace (b : ℝ → ℝ → ℝ) (y : ℝ) : ℝ := b 0 y
def zeroSet (b : ℝ → ℝ → ℝ) : Set ℝ := {y | b 0 y = 0}

/-- one-sided traces (7.2) -/
def Nplus (b : ℝ → ℝ → ℝ) (y : ℝ) : ℝ × ℝ :=
  (1 / √(1 + (deriv (fun s => b s y) 0) ^ 2), deriv (fun s => b s y) 0 / √(1 + (deriv (fun s => b s y) 0) ^ 2))
def Nminus (b : ℝ → ℝ → ℝ) (y : ℝ) : ℝ × ℝ := -(Nplus b y)

/-! ## 3. BV / W^{1,1} on planar open sets, via test functions -/
def dx (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ φ z (1, 0)
def dy (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ φ z (0, 1)
def IsTest (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
/-- `u ∈ BV(Ω)` (scalar): `sup { ∫ u div φ : |φ| ≤ 1 } < ∞` -/
def IsBV (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ₁ φ₂, IsTest Ω φ₁ → IsTest Ω φ₂ →
    (∀ z, φ₁ z ^ 2 + φ₂ z ^ 2 ≤ 1) → ∫ z in Ω, u z * (dx φ₁ z + dy φ₂ z) ≤ C
/-- `u ∈ W^{1,1}(Ω)` -/
def IsW11 (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g₁ g₂ : ℝ × ℝ → ℝ, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧
    ∀ φ, IsTest Ω φ → (∫ z in Ω, u z * dx φ z = -∫ z in Ω, g₁ z * φ z) ∧
                        (∫ z in Ω, u z * dy φ z = -∫ z in Ω, g₂ z * φ z)

/-! ## 4. Key analytic results (planar) -/
section planar
variable {b : ℝ → ℝ → ℝ} {r₀ : ℝ} {α : ℝ≥0}

/-- hypotheses of §4: `b ∈ C^{1,α}(Q_{r₀})`, `b(0,0)=0` -/
structure NormalFormHyp (b : ℝ → ℝ → ℝ) (r₀ : ℝ) (α : ℝ≥0) : Prop where
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  α_pos : 0 < α
  α_le : α ≤ 1
  c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => b z.1 z.2) (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)
  holder_x : ∃ K : ℝ≥0, HolderOnWith K α (fun z : ℝ × ℝ => deriv (fun s => b s z.2) z.1)
      (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)
  holder_y : ∃ K : ℝ≥0, HolderOnWith K α (fun z : ℝ × ℝ => deriv (fun s => b z.1 s) z.2)
      (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)
  b00 : b 0 0 = 0

/-- Lemma 4.1 -/
theorem lemma_4_1 (hb : NormalFormHyp b r₀ α) :
    ∃ C : ℝ, ∀ x y, |x| ≤ r₀ → |y| ≤ r₀ → (x ≠ 0 ∨ b 0 y ≠ 0) →
      DNnorm b x y ≤ C * (|b 0 y| + |x| ^ (1 + (α:ℝ)) + |x| * |deriv (b 0) y|) / (x ^ 2 + b 0 y ^ 2) := by
  sorry

/-- Lemma 5.1 -/
theorem lemma_5_1 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {h : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by
  sorry

/-- (5.4) -/
theorem integral_DN_le (hb : NormalFormHyp b r₀ α) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ z in Ioo (-r) r ×ˢ Ioo (-r) r, DNnorm b z.1 z.2 ≤ C * r := by
  sorry

/-- Proposition 7.1: `N ∈ BV(Q_{r₀})` with the jump formula (7.1) in weak form (component `i`,
direction `x`: jump term; direction `y`: no jump term). -/
theorem prop_7_1_BV (hb : NormalFormHyp b r₀ α) :
    IsBV (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀) (fun z => (Nf b z.1 z.2).1) ∧
    IsBV (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀) (fun z => (Nf b z.1 z.2).2) := by
  sorry

theorem prop_7_1_jump (hb : NormalFormHyp b r₀ α) (φ : ℝ × ℝ → ℝ)
    (hφ : IsTest (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀) φ) :
    (∫ z in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, (Nf b z.1 z.2).2 * dx φ z)
      = -(∫ z in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀,
            deriv (fun s => (Nf b s z.2).2) z.1 * φ z)
        - ∫ y in Ioo (-r₀) r₀ ∩ zeroSet b, ((Nplus b y).2 - (Nminus b y).2) * φ (0, y) := by
  sorry

/-- `N ∈ W^{1,1}` iff the zero set of the trace is Lebesgue-null -/
theorem N_W11_iff (hb : NormalFormHyp b r₀ α) (r : ℝ) (hr : 0 < r) (hr' : r ≤ r₀) :
    (IsW11 (Ioo (-r) r ×ˢ Ioo (-r) r) (fun z => (Nf b z.1 z.2).1) ∧
     IsW11 (Ioo (-r) r ×ˢ Ioo (-r) r) (fun z => (Nf b z.1 z.2).2)) ↔
    volume (zeroSet b ∩ Ioo (-r) r) = 0 := by
  sorry
end planar

/-! ## 5. Reduction of the surface to the planar normal form (Sections 2–3) -/

/-- Section 2: after left translation, `S` is a graph `t = g(x,y)` with `V = (-g_x - y/2, -g_y + x/2)`. -/
def Vfield (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(fderiv ℝ g z (1, 0)) - z.2 / 2, -(fderiv ℝ g z (0, 1)) + z.1 / 2)

/-- (2.3) -/
theorem curl_V {g : ℝ × ℝ → ℝ} {α : ℝ≥0} (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) :
    fderiv ℝ (fun w => (Vfield g w).2) z (1, 0) - fderiv ℝ (fun w => (Vfield g w).1) z (0, 1) = 1 := by
  sorry

/-- left translation by `p` (group law of `H`) -/
def leftTrans (p q : E3) : E3 :=
  !₂[p 0 + q 0, p 1 + q 1, p 2 + q 2 + (p 0 * q 1 - p 1 * q 0) / 2]

/-- Lemma 3.1 (normal form): `R V(Φ⁻¹(u,v)) = (u, b(u,v))`, `Φ` a `C^{1,α}` diffeo with bounded
derivatives.  Here `V` is `C^{1,α}`, `V 0 = 0`, `DV 0 ≠ 0`. -/
theorem lemma_3_1 {V : ℝ × ℝ → ℝ × ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hV : ContDiff ℝ 1 V) (hVH : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ V) univ)
    (hV0 : V 0 = 0) (hDV : fderiv ℝ V 0 ≠ 0) :
    ∃ (Ω : Set (ℝ × ℝ)) (R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ × ℝ)
      (Ψ : ℝ × ℝ → ℝ × ℝ) (b : ℝ → ℝ → ℝ),
      IsOpen Ω ∧ (0 : ℝ × ℝ) ∈ Ω ∧ Φ 0 = 0 ∧ ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Ψ ∧
      (∀ z ∈ Ω, Ψ (Φ z) = z) ∧ IsOpen (Φ '' Ω) ∧
      (∃ c, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ c ∧ ‖fderiv ℝ Ψ (Φ z)‖ ≤ c) ∧
      (∀ w : ℝ × ℝ, ‖R w‖ = ‖w‖) ∧
      (∀ w ∈ Φ '' Ω, R (V (Ψ w)) = (w.1, b w.1 w.2)) ∧ b 0 0 = 0 := by
  sorry

/-- Euclidean surface measure bound (provable from `MeasureTheory.hausdorffMeasure_image_le` / Lipschitz
graph map): `σ(graph g ∩ B) ≤ C · Leb(proj)`. -/
theorem graph_measure_le {g : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)} {L : ℝ≥0}
    (hg : LipschitzOnWith L g A) :
    μH[2] ((fun z : ℝ × ℝ => (!₂[z.1, z.2, g z] : E3)) '' A) ≤ (L + 1) ^ 2 * 4 * volume A := by
  sorry

/-! ## 6. Main theorem -/

/-- `σ` : surface measure of a smooth Riemannian metric; all we use is that it is locally dominated by
Euclidean `ℋ²` on `S` (true for any continuous metric). -/
def IsRiemSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  ∀ p ∈ S, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, σ.restrict (S ∩ U) ≤ C • (μH[2]).restrict (S ∩ U)

/-- local `C²` coordinates on `S` (for the spaces `BV_loc(S)`, `W^{1,1}_loc(S)`) -/
def IsBVlocOn (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ (ψ : ℝ × ℝ → E3) (Ω : Set (ℝ × ℝ)), IsOpen Ω → ContDiffOn ℝ 2 ψ Ω → Set.InjOn ψ Ω →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)) → ψ '' Ω ⊆ S → IsOpen (ψ '' Ω) → -- chart of S
    ∀ i : Fin 3, IsBV Ω (fun z => ν (ψ z) i)
def IsW11locOn (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ (ψ : ℝ × ℝ → E3) (Ω : Set (ℝ × ℝ)), IsOpen Ω → ContDiffOn ℝ 2 ψ Ω → Set.InjOn ψ Ω →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)) → ψ '' Ω ⊆ S → IsOpen (ψ '' Ω) →
    ∀ i : Fin 3, IsW11 Ω (fun z => ν (ψ z) i)  -- (local version: apply on relatively compact subcharts)

/-- Theorem 1.1(a). -/
theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2HolderSurface α S) {σ : Measure E3} (hσ : IsRiemSurfaceMeasure S σ)
    {f : E3 → ℝ} {U : Set E3} (hf : IsDefining α S U f) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |hMeanCurv f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- Theorem 1.1(b). -/
theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2HolderSurface α S) {f : E3 → ℝ} {U : Set E3} (hf : IsDefining α S U f) :
    IsBVlocOn (S ∩ U) (hNormal f) ∧
    (IsW11locOn (S ∩ U) (hNormal f) ↔ μH[1] (charSet α S ∩ U) = 0) := by
  sorry

end HeisenbergCurv
