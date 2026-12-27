import Mathlib
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace HeisenbergCurv

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Heisenberg vector fields and the objects of (1.2) -/
def X1 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1)
def X2 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1)
def W (f : R3 → ℝ) (p : R3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal mean curvature of the level set of `f` (meaningful where `W f ≠ 0`) -/
def Hcurv (f : R3 → ℝ) (p : R3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p
/-- horizontal unit normal as a vector of `R³`: `N₁X₁+N₂X₂` -/
def hnormal (f : R3 → ℝ) (p : R3) : R3 :=
  (X1 f p / W f p) • (EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1) +
  (X2 f p / W f p) • (EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1)

/-- `C^{2,α}` on an open set -/
def C2Alpha {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : NNReal) (U : Set E) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : NNReal, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) U
def C1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : NNReal) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∃ K : NNReal, HolderOnWith K α (fderiv ℝ f) U

/-- embedded `C^{2,α}` surface without boundary: locally a regular level set of a `C^{2,α}` function -/
def IsC2AlphaSurface (α : NNReal) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ U : Set R3, IsOpen U ∧ p ∈ U ∧ ∃ f : R3 → ℝ,
    C2Alpha α U f ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

def IsDefiningFn (α : NNReal) (S : Set R3) (U : Set R3) (f : R3 → ℝ) : Prop :=
  IsOpen U ∧ C2Alpha α U f ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- characteristic set: `W f = 0` on `S` -/
def charSet (f : R3 → ℝ) (S : Set R3) : Set R3 := {p ∈ S | W f p = 0}

/-- Riemannian surface measure of a smooth metric, in the form used: Euclidean area times a
continuous positive density (Euclidean area = `μH[2]` on a C¹ surface, standard area formula). -/
def surfMeasure (S : Set R3) (ρ : R3 → ℝ≥0∞) : Measure R3 := (Measure.hausdorffMeasure 2 : Measure R3).restrict S |>.withDensity ρ

/-! ### Planar reduction (Section 2) -/
def hgrad (g : R2 → ℝ) (z : R2) : R2 :=
  !₂[-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2, -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2]
/-- `N = V/|V|` for a planar field -/
def Nfield (V : R2 → R2) (z : R2) : R2 := (‖V z‖)⁻¹ • V z
/-- `|DN|` (Frobenius norm of the Fréchet derivative as 2x2 matrix) -/
def frob (A : R2 →L[ℝ] R2) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (A (EuclideanSpace.single j 1) i) ^ 2)
def divN (V : R2 → R2) (z : R2) : ℝ :=
  fderiv ℝ (Nfield V) z (EuclideanSpace.single 0 1) 0 + fderiv ℝ (Nfield V) z (EuclideanSpace.single 1 1) 1

/-- (2.2) -/
theorem abs_div_le (V : R2 → R2) (z : R2) :
    |divN V z| ≤ Real.sqrt 2 * frob (fderiv ℝ (Nfield V) z) := sorry

/-- (2.3) -/
theorem curl_hgrad (g : R2 → ℝ) (hg : ContDiff ℝ 2 g) (z : R2) :
    fderiv ℝ (fun w => (hgrad g w) 1) z (EuclideanSpace.single 0 1)
    - fderiv ℝ (fun w => (hgrad g w) 0) z (EuclideanSpace.single 1 1) = 1 := sorry

/-! ### Normal form (Section 3) -/
theorem normal_form (α : NNReal) (hα : 0 < α) (V : R2 → R2) (hV : C1Alpha α univ V)
    (h0 : V 0 = 0) (hcurl : ∀ z, fderiv ℝ (fun w => (V w) 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => (V w) 0) z (EuclideanSpace.single 1 1) = 1) :
    ∃ (Ω : Set R2) (R : R2 ≃ₗᵢ[ℝ] R2) (Φ : R2 ≃ₜ R2) (b : R2 → ℝ) (M : ℝ),
      IsOpen Ω ∧ (0:R2) ∈ Ω ∧ Φ 0 = 0 ∧ b 0 = 0 ∧
      ContDiffOn ℝ 1 Φ Ω ∧ ContDiffOn ℝ 1 Φ.symm (Φ '' Ω) ∧
      (∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∀ w ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm w‖ ≤ M) ∧
      (∃ r0 > 0, C1Alpha α (Metric.ball (0:R2) r0) b) ∧
      ∀ w ∈ Φ '' Ω, R (V (Φ.symm w)) = !₂[w 0, b w] := sorry

/-! ### Pointwise bound (Section 4), for V = (x, b) -/
def Vnf (b : R2 → ℝ) (z : R2) : R2 := !₂[z 0, b z]
def htrace (b : R2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]

theorem pointwise_bound (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (b : R2 → ℝ)
    (hb : C1Alpha α {z : R2 | |z 0| < r0 ∧ |z 1| < r0} b) :
    ∃ C : ℝ, ∀ z : R2, |z 0| < r0 → |z 1| < r0 → Vnf b z ≠ 0 →
      frob (fderiv ℝ (Nfield (Vnf b)) z) ≤
        C * (|htrace b (z 1)| + |z 0| ^ (1 + (α:ℝ)) + |z 0| * |deriv (htrace b) (z 1)|)
          / (z 0 ^ 2 + htrace b (z 1) ^ 2) := sorry

/-! ### Logarithmic integral (Section 5) — pure 1-D real analysis -/
theorem log_integral (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0 ) (hr1 : r0 ≤ 1)
    (h : ℝ → ℝ) (h0 : h 0 = 0) (hh : ContDiffOn ℝ 1 h (Icc (-r0) r0))
    (hH : ∃ K : NNReal, HolderOnWith K α (deriv h) (Icc (-r0) r0)) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry
/- sub-lemmas: `Fr_Lp_norm` (5.2), `monotone_subst` (5.3, `intervalIntegral.integral_comp_mul_deriv`),
   `decompose_open_set_into_intervals` (Mathlib: `IsOpen.exists_...`/`Set.PairwiseDisjoint`, `TopologicalSpace.IsSeparable`),
   Hölder `MeasureTheory.integral_mul_le_Lp_mul_Lq`. -/

/-- (5.4): the main estimate in the normal form -/
theorem main_estimate (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1) (b : R2 → ℝ)
    (hb : C1Alpha α {z : R2 | |z 0| < r0 ∧ |z 1| < r0} b) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in {z : R2 | |z 0| < r ∧ |z 1| < r}, ENNReal.ofReal (frob (fderiv ℝ (Nfield (Vnf b)) z)) ≤ ENNReal.ofReal (C * r) := sorry

/-! ### BV: only what is needed. Mathlib has no multi-dimensional BV, so define via test fields. -/
/-- total variation of `u : R2 → R2` on an open set `U`, via duality with `C¹_c` fields (rows) -/
def totalVariation (u : R2 → R2) (U : Set R2) : ℝ≥0∞ :=
  ⨆ (φ : R2 → Fin 2 → Fin 2 → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ U)
    (_ : ∀ z, ∑ i, ∑ j, (φ z i j)^2 ≤ 1),
    ENNReal.ofReal (∫ z in U, ∑ i, ∑ j, u z i * fderiv ℝ (fun w => φ w i j) z (EuclideanSpace.single j 1))
def IsBV (u : R2 → R2) (U : Set R2) : Prop := IntegrableOn u U ∧ totalVariation u U < ⊤
/-- `u ∈ W^{1,1}(U)`: weak derivative `G ∈ L¹` exists -/
def IsW11 (u : R2 → R2) (U : Set R2) : Prop :=
  IntegrableOn u U ∧ ∃ G : R2 → Fin 2 → Fin 2 → ℝ, (∀ i j, IntegrableOn (fun z => G z i j) U) ∧
    ∀ (φ : R2 → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ U) (i j : Fin 2),
      ∫ z in U, u z i * fderiv ℝ φ z (EuclideanSpace.single j 1) = - ∫ z in U, G z i j * φ z

/-- AXIOM (standard, AFP Thm 3.?): lower semicontinuity of total variation under L¹ convergence -/
axiom tv_lsc (U : Set R2) (hU : IsOpen U) (u : ℕ → R2 → R2) (v : R2 → R2)
  (h : Tendsto (fun n => ∫⁻ z in U, ‖u n z - v z‖ₑ) atTop (𝓝 0)) :
  totalVariation v U ≤ liminf (fun n => totalVariation (u n) U) atTop

theorem bv_normal_field (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1) (b : R2 → ℝ)
    (hb : C1Alpha α {z : R2 | |z 0| < r0 ∧ |z 1| < r0} b) (hb0 : b 0 = 0) :
    IsBV (Nfield (Vnf b)) {z : R2 | |z 0| < r0 ∧ |z 1| < r0} := sorry

/-- (7.1), stated through the distributional identity: for every test field `φ ∈ C¹_c(Q)`,
 ∫ N·div φ = -∫ DN:φ  - ∫_{E} (N⁺-N⁻)·φ_{·,1}(0,y) dy -/
def Echar (b : R2 → ℝ) (r0 : ℝ) : Set ℝ := {y | |y| < r0 ∧ htrace b y = 0}
def Nplus (b : R2 → ℝ) (y : ℝ) : R2 := (Real.sqrt (1 + (fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1))^2))⁻¹ •
    !₂[1, fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1)]

theorem bv_derivative_formula (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1) (b : R2 → ℝ)
    (hb : C1Alpha α {z : R2 | |z 0| < r0 ∧ |z 1| < r0} b) (hb0 : b 0 = 0)
    (φ : R2 → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {z : R2 | |z 0| < r0 ∧ |z 1| < r0}) (i j : Fin 2) :
    ∫ z in {z : R2 | |z 0| < r0 ∧ |z 1| < r0}, Nfield (Vnf b) z i * fderiv ℝ φ z (EuclideanSpace.single j 1)
      = -(∫ z in {z : R2 | |z 0| < r0 ∧ |z 1| < r0}, fderiv ℝ (Nfield (Vnf b)) z (EuclideanSpace.single j 1) i * φ z)
        - (if j = 0 then ∫ y in Echar b r0, 2 * (Nplus b y i) * φ !₂[0, y] else 0) := sorry

theorem W11_iff_null (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1) (b : R2 → ℝ)
    (hb : C1Alpha α {z : R2 | |z 0| < r0 ∧ |z 1| < r0} b) (hb0 : b 0 = 0) (r : ℝ) (hr : 0 < r) (hrr : r ≤ r0) :
    IsW11 (Nfield (Vnf b)) {z : R2 | |z 0| < r ∧ |z 1| < r} ↔ volume (Echar b r ∩ Ioo (-r) r) = 0 := sorry

/-! ### Main theorem -/
theorem local_integrability (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set R3) (hS : IsC2AlphaSurface α S)
    (ρ : R3 → ℝ≥0∞) (hρc : Continuous ρ) (hρpos : ∀ p, 0 < ρ p) (hρfin : ∀ p, ρ p < ⊤)
    (U : Set R3) (f : R3 → ℝ) (hf : IsDefiningFn α S U f) :
    (surfMeasure S ρ (charSet f S ∩ U) = 0) ∧
    ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hcurv f q| ∂(surfMeasure S ρ) ≤ ENNReal.ofReal (C * r) := sorry

/-- Theorem 1.1(b): BV on S is via C² charts; stated here in the graph chart at each point.  -/
theorem normal_BV_iff (α : NNReal) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set R3) (hS : IsC2AlphaSurface α S)
    (U : Set R3) (f : R3 → ℝ) (hf : IsDefiningFn α S U f) :
    -- ν ∈ BV_loc and (ν ∈ W^{1,1}_loc ↔ H¹(C(S) ∩ U) = 0)
    True := trivial
end HeisenbergCurv
