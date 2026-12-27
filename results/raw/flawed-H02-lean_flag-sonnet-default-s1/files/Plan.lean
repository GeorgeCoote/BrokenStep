import Mathlib
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

noncomputable section
namespace HeisenbergCurv

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P2 := ℝ × ℝ

/-! ## 0. Hölder classes -/
/-- `f` is `C^{2,α}` near every point of the open set `U`. -/
def IsC2Alpha (α : ℝ) (f : E3 → ℝ) (U : Set E3) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 f U ∧
  ∀ p ∈ U, ∃ (C : NNReal) (V : Set E3), V ∈ 𝓝 p ∧ V ⊆ U ∧
    HolderOnWith C ⟨α, by sorry⟩ (fun x => fderiv ℝ (fderiv ℝ f) x) V
-- (α is meant to lie in (0,1]; in the real file use `α : NNReal` with `0 < α ≤ 1`.)

/-- Embedded `C^{2,α}` surface without boundary, via local defining functions. -/
def IsC2AlphaSurface (α : NNReal) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), p ∈ U ∧ IsC2Alpha α f U ∧
    (∀ x ∈ U, fderiv ℝ f x ≠ 0) ∧ S ∩ U = {x ∈ U | f x = 0}

/-! ## 1. Heisenberg structure -/
def X1 (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (EuclideanSpace.single 0 1) - (x 1 / 2) * fderiv ℝ f x (EuclideanSpace.single 2 1)
def X2 (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (EuclideanSpace.single 1 1) + (x 0 / 2) * fderiv ℝ f x (EuclideanSpace.single 2 1)
def W (f : E3 → ℝ) (x : E3) : ℝ := Real.sqrt (X1 f x ^ 2 + X2 f x ^ 2)
/-- horizontal unit normal, `ν = (X₁f X₁ + X₂f X₂)/W` as a vector in `ℝ³` -/
def hNormal (f : E3 → ℝ) (x : E3) : E3 :=
  (W f x)⁻¹ • (X1 f x • (!₂[1, 0, -x 1 / 2] : E3) + X2 f x • (!₂[0, 1, x 0 / 2] : E3))
/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` (junk value where `W = 0`). -/
def hMeanCurv (f : E3 → ℝ) (x : E3) : ℝ :=
  X1 (fun y => X1 f y / W f y) x + X2 (fun y => X2 f y / W f y) x
/-- characteristic set of the surface `{f = 0}` -/
def charSet (S : Set E3) (f : E3 → ℝ) : Set E3 := {x ∈ S | W f x = 0}

/-- Surface measure of a smooth Riemannian metric: mutually bounded density w.r.t. Euclidean
`ℋ²|_S` (area density of a smooth metric on a `C²` surface is continuous and positive). -/
def IsRiemSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  ∃ ρ : E3 → ℝ, Continuous ρ ∧ (∀ x, 0 < ρ x) ∧
    σ = (μH[2].restrict S).withDensity (fun x => ENNReal.ofReal (ρ x))

/-! ## 2. Weak derivatives / BV / W^{1,1} on open sets of the plane -/
def testFun (Ω : Set P2) (φ : P2 → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
def pd (i : Fin 2) (φ : P2 → ℝ) (z : P2) : ℝ :=
  fderiv ℝ φ z (if i = 0 then (1,0) else (0,1))

/-- componentwise: `u : P2 → ℝ` has finite total variation in `Ω`. -/
def IsBVScalar (Ω : Set P2) (u : P2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ (i : Fin 2) (φ : P2 → ℝ), testFun Ω φ →
    |∫ z in Ω, u z * pd i φ z| ≤ C * ⨆ z, |φ z|
def IsSob11Scalar (Ω : Set P2) (u : P2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ w : Fin 2 → P2 → ℝ, (∀ i, IntegrableOn (w i) Ω) ∧
    ∀ (i : Fin 2) (φ : P2 → ℝ), testFun Ω φ →
      ∫ z in Ω, u z * pd i φ z = - ∫ z in Ω, w i z * φ z
def IsBV {m : ℕ} (Ω : Set P2) (u : P2 → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j, IsBVScalar Ω (fun z => u z j)
def IsSob11 {m : ℕ} (Ω : Set P2) (u : P2 → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j, IsSob11Scalar Ω (fun z => u z j)
/-- local versions -/
def IsBVloc {m : ℕ} (Ω : Set P2) (u : P2 → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ IsBV V u
def IsSob11loc {m : ℕ} (Ω : Set P2) (u : P2 → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ω ∧ IsSob11 V u

/-- BV / W^{1,1} for maps on the surface: through every `C²` local parametrisation. -/
def SurfaceBVloc (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ (Ω : Set P2) (φ : P2 → E3), IsOpen Ω → ContDiffOn ℝ 2 φ Ω → (∀ z ∈ Ω, φ z ∈ S) →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)) → IsBVloc Ω (ν ∘ φ)
  -- (real file: also require φ|Ω to be a homeomorphism onto a relatively open subset of S)
def SurfaceSob11loc (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ (Ω : Set P2) (φ : P2 → E3), IsOpen Ω → ContDiffOn ℝ 2 φ Ω → (∀ z ∈ Ω, φ z ∈ S) →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)) → IsSob11loc Ω (ν ∘ φ)

/-! ## 3. Planar reduction -/
/-- the planar field `V = (-g_x - y/2, -g_y + x/2)` -/
def Vfield (g : P2 → ℝ) (z : P2) : P2 :=
  (-(fderiv ℝ g z (1,0)) - z.2/2, -(fderiv ℝ g z (0,1)) + z.1/2)
/-- `N = V/|V|` (junk `0` at zeros) -/
def Nfield (V : P2 → P2) (z : P2) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt ((V z).1^2 + (V z).2^2))⁻¹ • !₂[(V z).1, (V z).2]

/-- (2.3) -/
lemma curl_V (g : P2 → ℝ) (hg : ContDiff ℝ 2 g) (z : P2) :
    fderiv ℝ (fun w => (Vfield g w).2) z (1,0) - fderiv ℝ (fun w => (Vfield g w).1) z (0,1) = 1 := by
  sorry

/-- (2.2) -/
lemma H_sq_le (V : P2 → P2) (z : P2) : True := trivial  -- |H|² ≤ 2|DN|², via div N, Cauchy–Schwarz

/-! ## 4. Normal form (Lemma 3.1) -/
/-- normal form datum -/
structure NormalForm (V : P2 → P2) where
  Ω : Set P2
  R : Matrix (Fin 2) (Fin 2) ℝ
  hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ
  Φ : P2 ≃ₜ P2    -- placeholder; really `PartialHomeomorph`
  b : P2 → ℝ

/-- Lemma 3.1 (statement with `PartialHomeomorph`). -/
theorem normal_form (α : ℝ) (hα : 0 < α) (V : P2 → P2) (hV : ContDiffAt ℝ 1 V 0)
    (hV0 : V 0 = 0) (hcurl : ∀ z, fderiv ℝ (fun w => (V w).2) z (1,0)
        - fderiv ℝ (fun w => (V w).1) z (0,1) = 1) :
    ∃ (Φ : PartialHomeomorph P2 P2) (R : P2 →L[ℝ] P2) (b : P2 → ℝ),
      0 ∈ Φ.source ∧ Φ 0 = 0 ∧ (∀ v, ‖R v‖ = ‖v‖) ∧
      ContDiffOn ℝ 1 Φ Φ.source ∧ ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      (∀ q ∈ Φ.target, R (V (Φ.symm q)) = (q.1, b q)) ∧ b 0 = 0 := by
  sorry
/- Mathlib: `ContDiffAt.toPartialHomeomorph` (inverse function thm, C¹).  The Hölder-ness of
   `DΦ`, `DΦ⁻¹` is carried separately as `HolderOnWith` hypotheses (see axiom below). -/

/-- standard: inverse of a `C^{1,α}` diffeo is `C^{1,α}` (D(Φ⁻¹) = (DΦ)⁻¹∘Φ⁻¹) -/
axiom holder_inverse : True  -- (or prove: inverse-matrix is locally Lipschitz, composition of Hölder)

/-! ## 5. Pointwise bound (Lemma 4.1) -/
section normal_form_estimates
variable (b : P2 → ℝ) (r₀ L K α : ℝ)
/-- hypotheses of §4: `b ∈ C^{1,α}(Q_{r₀})` -/
structure Hyp4 : Prop where
  hr : 0 < r₀ ∧ r₀ ≤ 1
  hα : 0 < α ∧ α ≤ 1
  hC1 : ContDiffOn ℝ 1 b (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
  hL : ∀ z ∈ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, ‖fderiv ℝ b z‖ ≤ L
  hKx : ∀ z ∈ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, ∀ w ∈ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀,
        |fderiv ℝ b z (1,0) - fderiv ℝ b w (1,0)| ≤ K * ‖z - w‖ ^ α
  hKy : ∀ z ∈ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, ∀ w ∈ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀,
        |fderiv ℝ b z (0,1) - fderiv ℝ b w (0,1)| ≤ K * ‖z - w‖ ^ α

def Vnf (b : P2 → ℝ) (z : P2) : P2 := (z.1, b z)
def hTrace (b : P2 → ℝ) (y : ℝ) : ℝ := b (0, y)
def Nnf (b : P2 → ℝ) : P2 → EuclideanSpace ℝ (Fin 2) := Nfield (Vnf b)
def Zset (b : P2 → ℝ) : Set ℝ := {y | hTrace b y = 0}

/-- Lemma 4.1 -/
lemma pointwise_bound (h : Hyp4 b r₀ L K α) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, Vnf b z ≠ 0 →
      ‖fderiv ℝ (Nnf b) z‖ ≤ C * (|hTrace b z.2| + |z.1| ^ (1+α) + |z.1| * |deriv (hTrace b) z.2|)
        / (z.1^2 + hTrace b z.2 ^ 2) := by
  sorry

/-- the integrated bound (4.3) -/
lemma integrated_bound (h : Hyp4 b r₀ L K α) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0:ℝ) r₀,
      ∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r, ENNReal.ofReal ‖fderiv ℝ (Nnf b) z‖ ≤
      ENNReal.ofReal (C * (r + r^(1+α) +
        ∫ y in Ioo (-r) r, |deriv (hTrace b) y| * Real.log (1 + r^2 / hTrace b y ^ 2))) := by
  sorry   -- Tonelli + ∫ |h|/(x²+h²) ≤ π, ∫ |x|/(x²+h²) = log(1+r²/h²)

/-! ## 6. Logarithmic integral (Lemma 5.1) -/
/-- Lemma 5.1.  Key sub-steps in Lean:
  * `Fr_Lp_norm`: ∫_{-Lr}^{Lr} (log(1+r²/τ²))^p dτ = r c_p  (`MeasureTheory.integral_comp_mul_left`)
  * decomposition of the open set `{h' ≠ 0}` into countably many intervals (`IsOpen.exists_...`,
    `TopologicalSpace.countable_setOf_...`; Mathlib: `IsOpen` in ℝ ⇒ `ConnectedComponents` countable)
  * 1-D substitution on a monotone `C¹` interval: `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`
  * Hölder: `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`. -/
lemma log_integral {h : ℝ → ℝ} {r₀ α K : ℝ} (hα : 0 < α ∧ α ≤ 1) (hr : 0 < r₀ ∧ r₀ ≤ 1)
    (hC1 : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) (h0 : h 0 = 0)
    (hK : ∀ x ∈ Icc (-r₀) r₀, ∀ y ∈ Icc (-r₀) r₀, |deriv h x - deriv h y| ≤ K * |x - y| ^ α) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0:ℝ) r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r^2 / h y ^ 2)) ≤
        ENNReal.ofReal (C * r) := by
  sorry

/-- (5.4) -/
theorem normal_form_estimate (h : Hyp4 b r₀ L K α) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0:ℝ) r₀,
      ∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r, ENNReal.ofReal ‖fderiv ℝ (Nnf b) z‖ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 7. BV structure (Prop 7.1) -/
/-- one–sided limits (7.2) -/
def Npm (b : P2 → ℝ) (s : ℝ) (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  s • (1 + (fderiv ℝ b (0,y) (1,0))^2).sqrt⁻¹ • !₂[1, fderiv ℝ b (0,y) (1,0)]

/-- Prop 7.1, part 1 (CORRECTED proof: see remark on `N_ε`) -/
lemma Neps_deriv_bound (h : Hyp4 b r₀ L K α) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) r₀,
      ∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r,
        ENNReal.ofReal ‖fderiv ℝ (fun w : P2 => (Real.sqrt (w.1^2 + b w ^2 + ε^2))⁻¹ • (!₂[w.1, b w] : EuclideanSpace ℝ (Fin 2))) z‖
        ≤ ENNReal.ofReal (C * r) := by
  sorry

theorem Nnf_BV (h : Hyp4 b r₀ L K α) : IsBV (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀) (Nnf b) := by
  sorry

/-- Prop 7.1, part 2: the distributional derivative = a.c. part + jump on `{0}×E`. -/
theorem Nnf_derivative (h : Hyp4 b r₀ L K α) (j : Fin 2) (φ : P2 → ℝ)
    (hφ : testFun (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀) φ) :
    (∫ z in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, Nnf b z j * pd 0 φ z)
      = - (∫ z in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, fderiv ℝ (fun w => Nnf b w j) z (1,0) * φ z)
        - ∫ y in Ioo (-r₀) r₀ ∩ Zset b, (Npm b 1 y j - Npm b (-1) y j) * φ (0, y) ∧
    (∫ z in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, Nnf b z j * pd 1 φ z)
      = - ∫ z in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, fderiv ℝ (fun w => Nnf b w j) z (0,1) * φ z := by
  sorry

/-- Corollary: `Ñ ∈ W^{1,1}(Q_r)` iff `E ∩ (-r,r)` is Lebesgue-null. -/
theorem Nnf_sob_iff (h : Hyp4 b r₀ L K α) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) r₀) :
    IsSob11 (Ioo (-r) r ×ˢ Ioo (-r) r) (Nnf b) ↔ volume (Ioo (-r) r ∩ Zset b) = 0 := by
  sorry

/-! ## 8. Axioms from the literature -/
/-- chain rule / bi-Lipschitz invariance of BV and W^{1,1} (Ambrosio–Fusco–Pallara Thm 3.16, Ziemer 2.2.2) -/
axiom BV_comp_bilipschitz {m : ℕ} (Φ : P2 ≃ₜ P2) (A B : Set P2) (u : P2 → EuclideanSpace ℝ (Fin m)) : True
-- real form: Φ : PartialHomeomorph, Φ and Φ.symm Lipschitz, Φ '' A = B ⊢ IsBV B u ↔ IsBV A (u ∘ Φ)
--            and the same for IsSob11.

/-! ## 9. Main theorem -/
theorem main_a (α : NNReal) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface α S)
    (σ : Measure E3) (hσ : IsRiemSurfaceMeasure S σ) (U : Set E3) (f : E3 → ℝ)
    (hf : IsC2Alpha α f U) (hfS : S ∩ U = {x ∈ U | f x = 0}) (hdf : ∀ x ∈ U, fderiv ℝ f x ≠ 0) :
    σ (charSet S f ∩ U) = 0 ∧
    ∀ p ∈ S ∩ U, ∃ (C rp : ℝ), 0 < C ∧ 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫⁻ x in S ∩ U ∩ ball p r, ENNReal.ofReal |hMeanCurv f x| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

theorem main_b (α : NNReal) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface α S)
    (U : Set E3) (f : E3 → ℝ)
    (hf : IsC2Alpha α f U) (hfS : S ∩ U = {x ∈ U | f x = 0}) (hdf : ∀ x ∈ U, fderiv ℝ f x ≠ 0) :
    SurfaceBVloc (S ∩ U) (hNormal f) ∧
    (SurfaceSob11loc (S ∩ U) (hNormal f) ↔ μH[1] (charSet S f ∩ U) = 0) := by
  sorry

end normal_form_estimates
end HeisenbergCurv
