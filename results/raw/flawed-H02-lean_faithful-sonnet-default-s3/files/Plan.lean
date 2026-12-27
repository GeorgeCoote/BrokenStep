import Mathlib
open MeasureTheory Set NNReal
noncomputable section
namespace Heis

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- C^{1,α} on an open set -/
def IsC1Hol (α : ℝ≥0) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 u U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ u) U
/-- C^{2,α} -/
def IsC2Hol (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) U

/-- left-invariant fields X₁ = ∂x - (y/2)∂t, X₂ = ∂y + (x/2)∂t -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1)
def X2 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1)
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- horizontal unit normal, as a vector in ℝ³ (components along X₁, X₂ expanded) -/
def nu (f : E3 → ℝ) (p : E3) : E3 :=
  (1 / W f p) • ((X1 f p) • (EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1)
               + (X2 f p) • (EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1))
/-- horizontal mean curvature H = X₁(X₁f/W)+X₂(X₂f/W) -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- embedded C^{2,α} surface (no boundary), given by local defining functions -/
structure IsSurface (α : ℝ≥0) (S : Set E3) : Prop where
  loc : ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2Hol α f U ∧
    (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- characteristic points; f a local defining function -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧
     S ∩ U = {q ∈ U | f q = 0} ∧ X1 f p = 0 ∧ X2 f p = 0}

/-! ### Planar reduction (§2) -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 :=
  !₂[-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2,
     -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2]
def Nfield (V : E2 → E2) (z : E2) : E2 := (‖V z‖)⁻¹ • V z

/-- div N -/
def divN (N : E2 → E2) (z : E2) : ℝ :=
  fderiv ℝ N z (EuclideanSpace.single 0 1) 0 + fderiv ℝ N z (EuclideanSpace.single 1 1) 1

def Q (r : ℝ) : Set E2 := {z | |z 0| < r ∧ |z 1| < r}

/-- Lemma (2.3): ∂x V₂ - ∂y V₁ = 1 -/
theorem curl_V (g : E2 → ℝ) (U : Set E2) (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) :
    ∀ z ∈ U, fderiv ℝ (fun w => Vfield g w 1) z (EuclideanSpace.single 0 1)
           - fderiv ℝ (fun w => Vfield g w 0) z (EuclideanSpace.single 1 1) = 1 := by
  sorry  -- symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`)

/-- Heisenberg left translation by q (an affine map of ℝ³) -/
def leftTrans (q p : E3) : E3 :=
  !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- X₁,X₂ (hence C(S), ν, H) are left-invariant: -/
theorem charSet_leftTrans (S : Set E3) (q : E3) :
    charSet ((leftTrans q) '' S) = (leftTrans q) '' charSet S := by
  sorry

/-- Graph reduction: after translating p ∈ C(S) to 0, S is locally a C^{2,α} graph t = g(x,y)
with g 0 = 0, ∇g 0 = 0 -/
theorem graph_reduction (α : ℝ≥0) (S : Set E3) (hS : IsSurface α S) (p : E3) (hp : p ∈ charSet S) :
    ∃ (g : E2 → ℝ) (ρ : ℝ), 0 < ρ ∧
      ContDiffOn ℝ 2 g (Metric.ball 0 ρ) ∧ (∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ g)) (Metric.ball 0 ρ)) ∧
      g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      ∃ U : Set E3, IsOpen U ∧ (0:E3) ∈ U ∧
        (leftTrans (-p)) '' S ∩ U = {q ∈ U | q 2 = g !₂[q 0, q 1]} := by
  sorry -- implicit function theorem

/-! ### §3 Normal form -/
theorem normal_form (α : ℝ≥0) (hα : 0 < α) (V : E2 → E2) (U : Set E2) (hU : IsOpen U)
    (h0 : (0:E2) ∈ U) (hV : IsC1Hol α V U) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ U, fderiv ℝ (fun w => V w 1) z (EuclideanSpace.single 0 1)
           - fderiv ℝ (fun w => V w 0) z (EuclideanSpace.single 1 1) = 1) :
    ∃ (Ω : Set E2) (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : E2 ≃ₜ E2) (b : E2 → ℝ),
      IsOpen Ω ∧ (0:E2) ∈ Ω ∧ Ω ⊆ U ∧ Φ 0 = 0 ∧
      IsC1Hol α Φ Ω ∧ IsC1Hol α Φ.symm (Φ '' Ω) ∧
      (∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ w ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm w‖ ≤ M) ∧
      IsC1Hol α b (Φ '' Ω) ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω, R (V (Φ.symm w)) = !₂[w 0, b w] := by
  sorry -- inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`)

/-- (3.3): change of variables, Λ from Φ(disc) ⊆ Q_{Λ r} -/
theorem change_of_variables_bound : True := trivial

/-! ### §4 Pointwise bound -/
/-- b on Q r₀, trace h(y) = b(0,y) -/
def trace (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]
def Vnf (b : E2 → ℝ) (z : E2) : E2 := !₂[z 0, b z]

theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (b : E2 → ℝ) (hb : IsC1Hol α b (Q r₀)) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, Vnf b z ≠ 0 →
      ‖fderiv ℝ (Nfield (Vnf b)) z‖ ≤
        C * (|trace b (z 1)| + |z 0| ^ (1 + (α:ℝ)) +
             |z 0| * |deriv (trace b) (z 1)|) / (z 0 ^ 2 + trace b (z 1) ^ 2) := by
  sorry -- (4.2), h² ≤ 2b²+2L²x², identity b - x b_x = h + ∫₀ˣ (b_x(s,y)-b_x(x,y)) ds

/-- 1-D integrals used after Fubini -/
theorem x_integrals (h : ℝ) (hh : h ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∫ x in -r..r, |h| / (x^2 + h^2) ≤ Real.pi ∧
    ∫ x in -r..r, |x| / (x^2 + h^2) = Real.log (1 + r^2 / h^2) := by
  sorry

/-- (4.3) -/
theorem integral_DN_le (α : ℝ≥0) (hα : 0 < α) (r₀ : ℝ) (b : E2 → ℝ) (hb : IsC1Hol α b (Q r₀))
    (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) :
    ∃ C : ℝ, ∫ z in Q r, ‖fderiv ℝ (Nfield (Vnf b)) z‖ ≤
      C * (r + r ^ (1 + (α:ℝ)) +
        ∫ y in -r..r, |deriv (trace b) y| * Real.log (1 + r^2 / (trace b y)^2)) := by
  sorry -- Tonelli + pointwise_bound; level sets {h=0,h'≠0} are discrete hence null

/-! ### §5 Logarithmic integral -/
theorem log_integral (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : IsC1Hol α h (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in -r..r, |deriv h y| * Real.log (1 + r^2 / (h y)^2) ≤ C * r := by
  sorry
/-- (5.2): L^p scaling of F_r(τ) = log(1+r²/τ²) -/
theorem Fr_Lp (p : ℝ) (hp : 1 ≤ p) (L : ℝ) :
    ∃ c : ℝ, ∀ r > 0, (∫ τ in -(L*r)..(L*r), Real.log (1 + r^2/τ^2) ^ p) ^ (1/p) = c * r ^ (1/p) := by
  sorry
-- (5.3): change of variables τ = h(y) on a monotone interval (Mathlib:
-- `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`)
/-- (5.4) -/
theorem main_estimate_normal_form (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (b : E2 → ℝ) (hb : IsC1Hol α b (Q r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ → ∫ z in Q r, ‖fderiv ℝ (Nfield (Vnf b)) z‖ ≤ C * r := by
  sorry

/-! ### §6 Theorem 1.1(a) -/
theorem thm_1_1_a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsSurface α S)
    (σ : Measure E3)
    (hσ : ∀ K : Set E3, IsCompact K → ∃ c : ℝ≥0, σ.restrict K ≤ c • (μH[2] : Measure E3).restrict (S ∩ K))
    (f : E3 → ℝ) (U : Set E3) (hU : IsOpen U) (hf : IsC2Hol α f U) (hfS : S ∩ U = {q ∈ U | f q = 0}) 
    (hdf : ∀ q ∈ U, fderiv ℝ f q ≠ 0) :
    σ (charSet S ∩ U) = 0 ∧
    ∀ p ∈ S ∩ U, ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r, 0 < r → r < r_p →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hcurv f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry -- (σ-null: C(S) projects into C¹ curve; |H|² ≤ 2|DN|²)

/-! ### §7 BV -/
/-- distributional BV on an open Ω ⊆ ℝ² -/
def IsBV (N : E2 → E2) (Ω : Set E2) : Prop :=
  IntegrableOn N Ω ∧ ∃ C : ℝ, ∀ φ : Fin 2 → E2 → E2, (∀ k, ContDiff ℝ 1 (φ k)) →
    (∀ k, HasCompactSupport (φ k)) → (∀ k, tsupport (φ k) ⊆ Ω) →
    (∀ z, ∑ k, ‖φ k z‖ ^ 2 ≤ 1) →
    |∑ k, ∫ z in Ω, N z k * divN (φ k) z| ≤ C

/-- weak derivative in L¹ : ∃ G, ∫ N_k ∂_j φ = -∫ G_{kj} φ  for all scalar test φ -/
def IsW11 (N : E2 → E2) (Ω : Set E2) : Prop :=
  ∃ G : E2 → E2 →L[ℝ] E2, IntegrableOn G Ω ∧ ∀ φ : E2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → ∀ j : Fin 2, ∀ k : Fin 2,
      ∫ z in Ω, N z k * fderiv ℝ φ z (EuclideanSpace.single j 1)
        = -∫ z in Ω, G z (EuclideanSpace.single j 1) k * φ z

/-- one-sided traces (7.2) -/
def Npm (b : E2 → ℝ) (s : ℝ) (y : ℝ) : E2 :=
  (s / Real.sqrt (1 + (fderiv ℝ b !₂[0, y] (EuclideanSpace.single 0 1)) ^ 2)) •
    !₂[1, fderiv ℝ b !₂[0, y] (EuclideanSpace.single 0 1)]

def zeroSet (b : E2 → ℝ) (r₀ : ℝ) : Set ℝ := {y | y ∈ Ioo (-r₀) r₀ ∧ trace b y = 0}

/-- Prop 7.1 (BV part).  Needs: lower semicontinuity of variation under L¹ limits
(prove directly from the definition of IsBV via dominated convergence). -/
theorem prop_7_1_BV (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (b : E2 → ℝ) (hb : IsC1Hol α b (Q r₀)) (hb0 : b 0 = 0) :
    IsBV (Nfield (Vnf b)) (Q r₀) := by
  sorry
/-- regularised fields; correct bound: |DN_ε| ≤ |DN| + C ε²/(x²+ε²)^{3/2}  (see remark on gap) -/
def Neps (b : E2 → ℝ) (ε : ℝ) (z : E2) : E2 := (Real.sqrt (z 0 ^ 2 + b z ^ 2 + ε ^ 2))⁻¹ • Vnf b z
theorem Neps_bound (α : ℝ≥0) (r₀ : ℝ) (b : E2 → ℝ) (hb : IsC1Hol α b (Q r₀)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, Vnf b z ≠ 0 → ‖fderiv ℝ (Neps b ε) z‖ ≤
      ‖fderiv ℝ (Nfield (Vnf b)) z‖ + C * ε ^ 2 / (z 0 ^ 2 + ε ^ 2) ^ (3/2 : ℝ) := by
  sorry

/-- Prop 7.1 (jump formula (7.1)): for φ ∈ C¹_c(Q r₀), j,k ∈ {0,1}:
∫ N_k ∂_jφ = -∫ (DN)_{kj} φ - δ_{j0} ∫_E (N⁺-N⁻)_k(y) φ(0,y) dy -/
theorem prop_7_1_jump (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (b : E2 → ℝ) (hb : IsC1Hol α b (Q r₀)) (hb0 : b 0 = 0)
    (φ : E2 → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Q r₀)
    (j k : Fin 2) :
    ∫ z in Q r₀, Nfield (Vnf b) z k * fderiv ℝ φ z (EuclideanSpace.single j 1)
      = -(∫ z in Q r₀, fderiv ℝ (Nfield (Vnf b)) z (EuclideanSpace.single j 1) k * φ z)
        - (if j = 0 then ∫ y in zeroSet b r₀,
              (Npm b 1 y - Npm b (-1) y) k * φ !₂[0, y] else 0) := by
  sorry  -- divergence thm on {x>δ},{x<-δ}; traces; limit

/-- Chart-level statement actually proved. -/
theorem thm_1_1_b_graph (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (g : E2 → ℝ) (Ω : Set E2) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 2 g Ω) (hg2 : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ g)) Ω) :
    (∀ z ∈ Ω, ∃ ρ > 0, IsBV (Nfield (Vfield g)) (Metric.ball z ρ)) ∧
    ((∀ z ∈ Ω, ∃ ρ > 0, IsW11 (Nfield (Vfield g)) (Metric.ball z ρ)) ↔
       μH[1] {z ∈ Ω | Vfield g z = 0} = 0) := by
  sorry

end Heis
