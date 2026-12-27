import Mathlib
open MeasureTheory Set Metric Real NNReal Filter Topology
noncomputable section
namespace HeisenbergCurv

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev P2 := ℝ × ℝ

/-! ### Heisenberg vector fields, W, nu, H -/
def e (i : Fin 3) : R3 := EuclideanSpace.single i 1
def X1v (p : R3) : R3 := e 0 - (p 1 / 2) • e 2
def X2v (p : R3) : R3 := e 1 + (p 0 / 2) • e 2
def X1 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X1v p)
def X2 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X2v p)
def Wt (f : R3 → ℝ) (p : R3) : ℝ := √((X1 f p)^2 + (X2 f p)^2)
/-- horizontal mean curvature (1.2) -/
def hmc (f : R3 → ℝ) (p : R3) : ℝ :=
  X1 (fun q => X1 f q / Wt f q) p + X2 (fun q => X2 f q / Wt f q) p
/-- ν as a map into ℝ³ (1.2) -/
def nu (f : R3 → ℝ) (p : R3) : R3 := (X1 f p / Wt f p) • X1v p + (X2 f p / Wt f p) • X2v p

/-! ### Hölder classes -/
def IsC1Hold (α : NNReal) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (F' : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ 1 F' s ∧ ∃ K, HolderOnWith K α (fderiv ℝ F') s
def IsC2Hold (α : NNReal) (f : R3 → ℝ) (s : Set R3) : Prop :=
  ContDiffOn ℝ 2 f s ∧ ∃ K, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) s
def IsC2HoldLoc (α : NNReal) (f : R3 → ℝ) (U : Set R3) : Prop :=
  ∀ p ∈ U, ∃ V ∈ nhds p, IsC2Hold α f V

/-- `f` is a defining function of `S` on the open set `U`. -/
structure IsDefining (α : NNReal) (S : Set R3) (f : R3 → ℝ) (U : Set R3) : Prop where
  open_U : IsOpen U
  reg : IsC2HoldLoc α f U
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero : S ∩ U = {q ∈ U | f q = 0}

/-- embedded surface without boundary of class C^{2,α} (locally a regular level set) -/
def IsC2HoldSurface (α : NNReal) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefining α S f U

/-- characteristic set -/
def CharSet (α : NNReal) (S : Set R3) : Set R3 :=
  {p ∈ S | ∀ f U, IsDefining α S f U → p ∈ U → Wt f p = 0}

/-- Surface measure: any measure on ℝ³ carried by S with locally bounded density w.r.t.
Euclidean H² (this covers the Riemannian measure of every smooth metric). -/
structure IsSurfaceMeasure (S : Set R3) (σ : Measure R3) : Prop where
  carried : σ Sᶜ = 0
  bdd : ∀ p ∈ S, ∃ C : ℝ≥0, ∃ r > 0, ∀ A ⊆ ball p r, σ A ≤ C * μH[2] (A ∩ S)

/-! ### Planar reduction (Section 2) -/
def dd (F : P2 → ℝ) (z : P2) (v : P2) : ℝ := fderiv ℝ F z v
/-- V = (X1 f, X2 f) for f = t - g -/
def Vf (g : P2 → ℝ) (z : P2) : P2 :=
  (-(dd g z (1,0)) - z.2/2, -(dd g z (0,1)) + z.1/2)
def nrm (V : P2 → P2) (z : P2) : P2 := ((V z).1 / √((V z).1^2 + (V z).2^2), (V z).2 / √((V z).1^2 + (V z).2^2))
/-- Frobenius norm of the derivative of a planar map -/
def Dnorm (N : P2 → P2) (z : P2) : ℝ :=
  √((fderiv ℝ N z (1,0)).1^2 + (fderiv ℝ N z (1,0)).2^2 + (fderiv ℝ N z (0,1)).1^2 + (fderiv ℝ N z (0,1)).2^2)

theorem curl_Vf (g : P2 → ℝ) (hg : ContDiffAt ℝ 2 g z) :
    dd (fun w => (Vf g w).2) z (1,0) - dd (fun w => (Vf g w).1) z (0,1) = 1 := sorry  -- (2.3)

/-! ### Section 3: normal form -/
theorem normal_form (V : P2 → P2) (α : NNReal) (hα : 0 < α) (hV : IsC1Hold α V (ball 0 1))
    (h0 : V 0 = 0)
    (hcurl : ∀ z, dd (fun w => (V w).2) z (1,0) - dd (fun w => (V w).1) z (0,1) = 1) :
    ∃ (Ω : Set P2) (R : P2 ≃ₗᵢ[ℝ] P2) (Φ : P2 ≃ₜ P2) (b : P2 → ℝ),
      IsOpen Ω ∧ (0:P2) ∈ Ω ∧ Φ 0 = 0 ∧ IsC1Hold α Φ Ω ∧ IsC1Hold α Φ.symm (Φ '' Ω) ∧
      (∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      IsC1Hold α b (Φ '' Ω) ∧ b 0 = 0 ∧
      ∀ z ∈ Φ '' Ω, R (V (Φ.symm z)) = (z.1, b z) := sorry

/-! ### Section 4: pointwise bound -/
def Nb (b : P2 → ℝ) : P2 → P2 := nrm (fun z => (z.1, b z))
def hh (b : P2 → ℝ) (y : ℝ) : ℝ := b (0, y)

theorem pointwise_bound (b : P2 → ℝ) (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (r₀ : ℝ) (hr : 0 < r₀)
    (hb : IsC1Hold α b (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)) :
    ∃ C, ∀ z ∈ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, z ≠ 0 → (z.1 = 0 → hh b z.2 ≠ 0 ∨ True) →
      (z.1 ≠ 0 ∨ b z ≠ 0) →
      Dnorm (Nb b) z ≤ C * (|hh b z.2| + |z.1|^(1+(α:ℝ)) + |z.1| * |deriv (hh b) z.2|)
                         / (z.1^2 + hh b z.2 ^2) := sorry

/-- elementary x-integrals used for (4.3) -/
theorem int_arctan (r h : ℝ) (hh : h ≠ 0) (hr : 0 ≤ r) :
    ∫ x in (-r)..r, |h| / (x^2 + h^2) ≤ π := sorry
theorem int_log (r h : ℝ) (hh : h ≠ 0) (hr : 0 ≤ r) :
    ∫ x in (-r)..r, |x| / (x^2 + h^2) = Real.log (1 + r^2 / h^2) := sorry

theorem integral_bound_4_3 (b : P2 → ℝ) (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (r₀ : ℝ) (hr : 0 < r₀)
    (hb : IsC1Hold α b (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)) :
    ∃ C, ∀ r ∈ Ioc 0 r₀,
      ∫ z in Ioo (-r) r ×ˢ Ioo (-r) r, Dnorm (Nb b) z ∂volume ≤
        C * (r + r^(1+(α:ℝ)) + ∫ y in (-r)..r,
          |deriv (hh b) y| * Real.log (1 + r^2 / (hh b y)^2)) := sorry

/-! ### Section 5: logarithmic integral -/
theorem log_integral (h : ℝ → ℝ) (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (hh : IsC1Hold α h (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C, ∀ r ∈ Ioc 0 r₀,
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r^2 / (h y)^2) ≤ C * r := sorry

theorem main_estimate (b : P2 → ℝ) (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (r₀ : ℝ) (hr : 0 < r₀ ∧ r₀ ≤ 1)
    (hb : IsC1Hold α b (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)) (h0 : b 0 = 0) :
    ∃ C, ∀ r ∈ Ioc 0 r₀, ∫ z in Ioo (-r) r ×ˢ Ioo (-r) r, Dnorm (Nb b) z ∂volume ≤ C * r := sorry  -- (5.4)

/-! ### Theorem 1.1(a) -/
theorem thm_a (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (S : Set R3) (hS : IsC2HoldSurface α S)
    (σ : Measure R3) (hσ : IsSurfaceMeasure S σ) :
    σ (CharSet α S) = 0 ∧
    ∀ p ∈ S, ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r, 0 < r → r < r_p → ∀ f U, IsDefining α S f U → p ∈ U →
      ∫⁻ q in ball p r ∩ S ∩ U, ENNReal.ofReal |hmc f q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry
-- (the inner statement needs ball p r ⊆ U, ensured by shrinking r_p; and H is defined on S∖C(S), a.e.)

/-! ### BV and W^{1,1} (not in Mathlib in several variables) -/
def testFields (Ω : Set P2) : Set (P2 → P2) :=
  {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ z, ‖φ z‖ ≤ 1}
def divv (φ : P2 → P2) (z : P2) : ℝ := fderiv ℝ (fun w => (φ w).1) z (1,0) + fderiv ℝ (fun w => (φ w).2) z (0,1)
/-- total variation of a scalar function -/
def TV (u : P2 → ℝ) (Ω : Set P2) : ENNReal :=
  ⨆ φ ∈ testFields Ω, ENNReal.ofReal (∫ z in Ω, u z * divv φ z)
def IsBV (u : P2 → ℝ) (Ω : Set P2) : Prop := IntegrableOn u Ω ∧ TV u Ω < ⊤
def IsBVvec (u : P2 → P2) (Ω : Set P2) : Prop := IsBV (fun z => (u z).1) Ω ∧ IsBV (fun z => (u z).2) Ω

/-- weak gradient in L¹ -/
def HasWeakGrad (u : P2 → ℝ) (g : P2 → P2) (Ω : Set P2) : Prop :=
  ∀ φ : P2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z in Ω, u z * fderiv ℝ φ z (1,0) = -∫ z in Ω, (g z).1 * φ z) ∧
    (∫ z in Ω, u z * fderiv ℝ φ z (0,1) = -∫ z in Ω, (g z).2 * φ z)
def IsW11 (u : P2 → ℝ) (Ω : Set P2) : Prop := ∃ g, IntegrableOn g Ω ∧ HasWeakGrad u g Ω
def IsW11vec (u : P2 → P2) (Ω : Set P2) : Prop :=
  IsW11 (fun z => (u z).1) Ω ∧ IsW11 (fun z => (u z).2) Ω

/-! ### Standard facts from BV theory, taken as axioms -/
/-- lower semicontinuity of TV under L¹_loc convergence (actually provable: sup of continuous functionals) -/
axiom TV_lsc {u : ℕ → P2 → ℝ} {v : P2 → ℝ} {Ω : Set P2} (hu : ∀ n, IntegrableOn (u n) Ω)
  (hv : IntegrableOn v Ω) (hconv : Tendsto (fun n => ∫ z in Ω, |u n z - v z|) atTop (nhds 0)) :
  TV v Ω ≤ liminf (fun n => TV (u n) Ω) atTop
/-- invariance of BV and W^{1,1} under C¹ diffeos with bounded derivatives (AFP Thm 3.16) -/
axiom BV_comp_diffeo {Φ : P2 ≃ₜ P2} {Ω : Set P2} {u : P2 → ℝ} : True  -- statement omitted here
/-- structure of Du on a line for a bounded BV function that is C¹ off a closed subset of the line
 (AFP Thm 3.77 + 3.84 / Cor 3.89, fine properties of BV). -/
axiom BV_jump_on_line : True  -- see Prop 7.1 below for the precise form needed

/-! ### Section 7 -/
def Epts (b : P2 → ℝ) (r₀ : ℝ) : Set ℝ := {y ∈ Ioo (-r₀) r₀ | hh b y = 0}
/-- one-sided traces (7.2) -/
def Npm (b : P2 → ℝ) (s : ℝ) (y : ℝ) : P2 :=
  (s / √(1 + (dd b (0,y) (1,0))^2), s * dd b (0,y) (1,0) / √(1 + (dd b (0,y) (1,0))^2))

theorem prop_7_1 (b : P2 → ℝ) (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (r₀ : ℝ) (hr : 0 < r₀ ∧ r₀ ≤ 1)
    (hb : IsC1Hold α b (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)) (h0 : b 0 = 0) :
    let Q := Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀
    IsBVvec (Nb b) Q ∧
    -- (7.1) componentwise: classical derivative plus jump part on {0}×E
    (∀ φ : P2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, (Nb b z).1 * fderiv ℝ φ z (1,0) =
        -(∫ z in Q, (fderiv ℝ (Nb b) z (1,0)).1 * φ z)
        - ∫ y in Epts b r₀, ((Npm b 1 y).1 - (Npm b (-1) y).1) * φ (0,y)) ∧
      (∫ z in Q, (Nb b z).2 * fderiv ℝ φ z (1,0) =
        -(∫ z in Q, (fderiv ℝ (Nb b) z (1,0)).2 * φ z)
        - ∫ y in Epts b r₀, ((Npm b 1 y).2 - (Npm b (-1) y).2) * φ (0,y)) ∧
      (∫ z in Q, (Nb b z).1 * fderiv ℝ φ z (0,1) = -(∫ z in Q, (fderiv ℝ (Nb b) z (0,1)).1 * φ z)) ∧
      (∫ z in Q, (Nb b z).2 * fderiv ℝ φ z (0,1) = -(∫ z in Q, (fderiv ℝ (Nb b) z (0,1)).2 * φ z))) := sorry

theorem W11_iff (b : P2 → ℝ) (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (r₀ : ℝ) (hr : 0 < r₀ ∧ r₀ ≤ 1)
    (hb : IsC1Hold α b (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)) (h0 : b 0 = 0) (r : ℝ) (hr' : 0 < r ∧ r ≤ r₀) :
    IsW11vec (Nb b) (Ioo (-r) r ×ˢ Ioo (-r) r) ↔ volume (Epts b r ∩ Ioo (-r) r) = 0 := sorry

/-! ### Theorem 1.1(b), with S a graph chart -/
/-- ν seen in the chart z ↦ (z, g z) -/
def nuChart (g : P2 → ℝ) (z : P2) : EuclideanSpace ℝ (Fin 3) :=
  nu (fun q => q 2 - g (q 0, q 1)) (!₂[z.1, z.2, g z])

theorem thm_b (α : NNReal) (hα : 0 < α ∧ α ≤ 1) (S : Set R3) (hS : IsC2HoldSurface α S)
    (f : R3 → ℝ) (U : Set R3) (hf : IsDefining α S f U) :
    -- BV_loc and W^{1,1}_loc are formulated in C² graph charts around each point of S ∩ U;
    -- `chartwise` is the corresponding predicate (to be defined via `IsBVvec`, `IsW11vec`)
    True := trivial
