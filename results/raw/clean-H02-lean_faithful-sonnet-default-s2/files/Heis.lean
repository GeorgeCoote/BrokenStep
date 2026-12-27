import Mathlib
open MeasureTheory Set Real Filter Topology
open scoped ContDiff ENNReal NNReal Matrix
open Classical

noncomputable section
namespace Heis

/-! ## 0. Basic objects -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := ℝ × ℝ

/-- left-invariant frame fields, as vectors of ℝ³ -/
def v1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def v2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]

/-- X₁ f = f_x - (y/2) f_t,  X₂ f = f_y + (x/2) f_t -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (v1 p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (v2 p)
def W (f : E3 → ℝ) (p : E3) : ℝ := √(X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal unit normal (1.2), as a vector in ℝ³ -/
def nu (f : E3 → ℝ) (p : E3) : E3 := (X1 f p / W f p) • v1 p + (X2 f p / W f p) • v2 p
/-- horizontal mean curvature (1.2) -/
def hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- horizontal plane D_p -/
def horizPlane (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {v1 p, v2 p}

/-- C^{2,α} regularity on an open set -/
def IsC2Alpha (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 f U ∧
    ∀ x ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, HolderOnWith K α (iteratedFDeriv ℝ 2 f) V

/-- `f` is a C^{2,α} defining function of `S` on `U`. -/
def IsDefFun (α : ℝ≥0) (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop :=
  IsC2Alpha α f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- embedded C^{2,α} surface without boundary -/
def IsC2AlphaSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefFun α S f U

/-- characteristic set: `T_pS = D_p` -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | Submodule.span ℝ (tangentConeAt ℝ S p) = horizPlane p}

/-- Riemannian area density of a metric `G` w.r.t. Hausdorff measure `ℋ²` on `S`:
 `dσ_G = √det G · √(nᵀ G⁻¹ n) dℋ²`, `n` a Euclidean unit normal of `S`. -/
def IsC2Alpha' (α : ℝ≥0) (g : R2 → ℝ) (Ω : Set R2) : Prop :=
  ContDiffOn ℝ 2 g Ω ∧ ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, HolderOnWith K α (iteratedFDeriv ℝ 2 g) V

def areaDensity (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (S : Set E3) (p : E3) : ℝ≥0∞ :=
  if h : ∃ n : E3, ‖n‖ = 1 ∧ ∀ v ∈ tangentConeAt ℝ S p, inner ℝ n v = 0 then
    ENNReal.ofReal (√((G p).det) * √(star h.choose.ofLp ⬝ᵥ ((G p)⁻¹ *ᵥ h.choose.ofLp)))
  else 0

def IsSmoothMetric (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ p, (G p).PosDef) ∧ ∀ i j, ContDiff ℝ ∞ (fun p => G p i j)

/-- surface measure induced by a Riemannian metric -/
def sigma (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (S : Set E3) : Measure E3 :=
  ((μH[2] : Measure E3).restrict S).withDensity (areaDensity G S)

/-! ## Planar notions (functions on ℝ × ℝ) -/
def d1 (u : R2 → ℝ) (z : R2) : ℝ := deriv (fun x => u (x, z.2)) z.1
def d2 (u : R2 → ℝ) (z : R2) : ℝ := deriv (fun y => u (z.1, y)) z.2
def pd (i : Fin 2) (u : R2 → ℝ) : R2 → ℝ := if i = 0 then d1 u else d2 u

def Qr (r : ℝ) : Set R2 := Ioo (-r) r ×ˢ Ioo (-r) r
def eu (a : R2) : ℝ := √(a.1 ^ 2 + a.2 ^ 2)
/-- N = V/|V| (components) -/
def Nc (V : R2 → R2) (i : Fin 2) (z : R2) : ℝ :=
  (if i = 0 then (V z).1 else (V z).2) / eu (V z)
/-- Frobenius norm of the derivative of N = V/|V| -/
def DN (V : R2 → R2) (z : R2) : ℝ :=
  √(d1 (Nc V 0) z ^ 2 + d2 (Nc V 0) z ^ 2 + d1 (Nc V 1) z ^ 2 + d2 (Nc V 1) z ^ 2)
/-- planar divergence of N -/
def divN (V : R2 → R2) (z : R2) : ℝ := d1 (Nc V 0) z + d2 (Nc V 1) z

/-- C^{1,α} on a set -/
def IsC1Alpha (α : ℝ≥0) (b : R2 → ℝ) (s : Set R2) : Prop :=
  ContDiffOn ℝ 1 b s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ b) s

/-- planar horizontal gradient (2.1) of `f = t - g` -/
def Vfield (g : R2 → ℝ) (z : R2) : R2 := (-(d1 g z) - z.2 / 2, -(d2 g z) + z.1 / 2)

/-! ### BV and W^{1,1} in weak form -/
def IsTest (Ω : Set R2) (φ : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- scalar BV(Ω): integrable and the distributional gradient has finite mass -/
def IsBV (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ (i : Fin 2) (φ : R2 → ℝ), IsTest Ω φ → (∀ z, |φ z| ≤ 1) →
    |∫ z in Ω, u z * pd i φ z| ≤ C

/-- scalar W^{1,1}(Ω) -/
def IsW11 (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∀ i : Fin 2, ∃ g : R2 → ℝ, IntegrableOn g Ω ∧
    ∀ φ, IsTest Ω φ → ∫ z in Ω, u z * pd i φ z = - ∫ z in Ω, g z * φ z

/-- local versions: on a neighbourhood of every point of the open set `Ω`. -/
def LocalProp (P : Set R2 → (R2 → ℝ) → Prop) (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  ∀ z ∈ Ω, ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ Ω ∧ P O u

/-- vector-valued: componentwise -/
def LocalPropVec (P : Set R2 → (R2 → ℝ) → Prop) (Ω : Set R2) (u : R2 → E3) : Prop :=
  ∀ k : Fin 3, LocalProp P Ω (fun z => u z k)

/-- a map `u` defined on a subset `M ⊆ ℝ³` is in `BV_loc(M)` / `W^{1,1}_loc(M)` if its
 pull-back by every C² chart is. -/
def SurfLoc (P : Set R2 → (R2 → ℝ) → Prop) (M : Set E3) (u : E3 → E3) : Prop :=
  ∀ (Ω : Set R2) (φ : R2 → E3), IsOpen Ω → ContDiffOn ℝ 2 φ Ω → InjOn φ Ω →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)) →
    (∃ O, IsOpen O ∧ φ '' Ω = M ∩ O) →
    (∃ ψ : E3 → R2, ContinuousOn ψ (φ '' Ω) ∧ ∀ z ∈ Ω, ψ (φ z) = z) →
    LocalPropVec P Ω (u ∘ φ)

/-! ## 1. Main theorem -/

/-- Theorem 1.1 (a) -/
theorem main_a (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsC2AlphaSurface α S) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (hG : IsSmoothMetric G) :
    sigma G S (charSet S) = 0 ∧
    ∀ (U : Set E3) (f : E3 → ℝ), IsDefFun α S f U → ∀ p ∈ S ∩ U,
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        IntegrableOn (hmc f) (S ∩ Metric.ball p r) (sigma G S) ∧
        ∫⁻ x in S ∩ Metric.ball p r, ENNReal.ofReal |hmc f x| ∂(sigma G S) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- Theorem 1.1 (b) -/
theorem main_b (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsC2AlphaSurface α S) (U : Set E3) (f : E3 → ℝ) (hf : IsDefFun α S f U) :
    SurfLoc IsBV (S ∩ U) (nu f) ∧
    (SurfLoc IsW11 (S ∩ U) (nu f) ↔ μH[1] (charSet S ∩ U) = 0) := by
  sorry

/-! ## 2. Reduction to a planar field -/

/-- left translation `L_q` -/
def leftTrans (q p : E3) : E3 := !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- translations are affine diffeos preserving X₁, X₂ (hence ν, H, C(S)) -/
theorem X_leftTrans (q : E3) (f : E3 → ℝ) (hf : Differentiable ℝ f) (p : E3) :
    X1 (f ∘ leftTrans q) p = X1 f (leftTrans q p) ∧ X2 (f ∘ leftTrans q) p = X2 f (leftTrans q p) := by
  sorry
theorem charSet_leftTrans (q : E3) (S : Set E3) :
    charSet (leftTrans q '' S) = leftTrans q '' charSet S := by sorry
theorem hmc_leftTrans (q : E3) (f : E3 → ℝ) (hf : ContDiff ℝ 2 f) (p : E3) :
    hmc (f ∘ leftTrans q) p = hmc f (leftTrans q p) := by sorry
/-- push-forward of a smooth Riemannian surface measure under an affine map is one again -/
theorem sigma_leftTrans (q : E3) (S : Set E3) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : IsSmoothMetric G) :
    ∃ G', IsSmoothMetric G' ∧ (sigma G S).map (leftTrans q) = sigma G' (leftTrans q '' S) := by sorry

/-- At a characteristic point `0`, `S` is locally the graph of `g` with `g(0)=0`, `∇g(0)=0`
 (implicit function theorem; `T₀S = {t = 0}`). -/
theorem graph_at_char (α : ℝ≥0) (S : Set E3) (hS : IsC2AlphaSurface α S) (h0 : (0 : E3) ∈ charSet S) :
    ∃ (Ω : Set R2) (g : R2 → ℝ) (O : Set E3), IsOpen Ω ∧ IsOpen O ∧ (0 : E3) ∈ O ∧ (0 : R2) ∈ Ω ∧
      IsC2Alpha' α g Ω ∧ g 0 = 0 ∧ d1 g 0 = 0 ∧ d2 g 0 = 0 ∧
      S ∩ O = {p ∈ O | ∃ z ∈ Ω, p = !₂[z.1, z.2, g z]} := by sorry



/-- (2.2)-(2.3): for `f = t - g`, planar field `V`; algebraic facts -/
theorem Vfield_curl (g : R2 → ℝ) (Ω : Set R2) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ z ∈ Ω, d1 (fun w => (Vfield g w).2) z - d2 (fun w => (Vfield g w).1) z = 1 := by sorry

theorem hmc_graph (g : R2 → ℝ) (z : R2) :
    hmc (fun p : E3 => p 2 - g (p 0, p 1)) !₂[z.1, z.2, g z] = divN (Vfield g) z := by sorry
-- (X_i f only depends on (x,y); H = ∂x N₁ + ∂y N₂) valid where V ≠ 0

theorem divN_sq_le (V : R2 → R2) (z : R2) : divN V z ^ 2 ≤ 2 * DN V z ^ 2 := by sorry

theorem charSet_graph_iff (g : R2 → ℝ) (z : R2) :
    W (fun p : E3 => p 2 - g (p 0, p 1)) !₂[z.1, z.2, g z] = 0 ↔ Vfield g z = 0 := by sorry

/-! ## 3. Normal form -/

/-- action of a 2×2 matrix on ℝ×ℝ -/
def rot (R : Matrix (Fin 2) (Fin 2) ℝ) (a : R2) : R2 :=
  (R 0 0 * a.1 + R 0 1 * a.2, R 1 0 * a.1 + R 1 1 * a.2)

/-- Lemma 3.1 (inverse function theorem in class C^{1,α}) -/
theorem normal_form (α : ℝ≥0) (hα : 0 < α) (V : R2 → R2) (Ω₀ : Set R2) (h0 : IsOpen Ω₀)
    (hV : IsC1Alpha α (fun z => (V z).1) Ω₀ ∧ IsC1Alpha α (fun z => (V z).2) Ω₀)
    (hV0 : V 0 = 0) (hcurl : d1 (fun w => (V w).2) 0 - d2 (fun w => (V w).1) 0 = 1) :
    ∃ (Ω : Set R2) (R : Matrix (Fin 2) (Fin 2) ℝ) (Φ : OpenPartialHomeomorph R2 R2) (b : R2 → ℝ),
      IsOpen Ω ∧ (0 : R2) ∈ Ω ∧ R ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Φ.source = Ω ∧ Φ 0 = 0 ∧
      ContDiffOn ℝ 1 Φ Ω ∧ ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      (∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M) ∧
      IsC1Alpha α b Φ.target ∧ b 0 = 0 ∧
      ∀ w ∈ Φ.target, rot R (V (Φ.symm w)) = (w.1, b w) := by sorry

/-- Inverse of a C^{1,α} local homeo with invertible derivative is C^{1,α}
 (D(Φ⁻¹) = (DΦ)⁻¹ ∘ Φ⁻¹: Hölder ∘ Lipschitz, and inversion is smooth). Used in 3.1. -/
theorem holder_inverse (α : ℝ≥0) (Φ : OpenPartialHomeomorph R2 R2) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hK : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ Φ) Φ.source)
    (hinv : ∀ z ∈ Φ.source, (fderiv ℝ Φ z).IsInvertible)  :
    ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ Φ.symm) Φ.target := by sorry

/-- (3.3): comparison of `∫|DN|` under the change of variables -/
theorem change_of_variables_bound (V Vt : R2 → R2) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (Φ : OpenPartialHomeomorph R2 R2) (Ω : Set R2) (hΦ : Φ.source = Ω)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hV : ∀ w ∈ Φ.target, rot R (V (Φ.symm w)) = Vt w) (Λ M : ℝ) :
    ∃ C : ℝ, ∀ r > 0, (∀ z, eu z < r → Φ z ∈ Qr (Λ * r)) →
      ∫⁻ z in {z | eu z < r}, ENNReal.ofReal (DN V z) ≤
        ENNReal.ofReal C * ∫⁻ w in Qr (Λ * r), ENNReal.ofReal (DN Vt w) := by sorry

/-- the projection of C(S) is contained in a C¹ curve hence null -/
theorem zeroset_null (Φ : OpenPartialHomeomorph R2 R2) (h : ℝ → ℝ) (E : Set ℝ) :
    volume (Φ.symm '' ({0} ×ˢ E)) = 0 := by sorry   -- hypotheses: Φ.symm C¹ (Lipschitz); see plan

/-! ## 4. Pointwise bound -/

/-- normal form field `V = (x, b)` -/
def Vnf (b : R2 → ℝ) (z : R2) : R2 := (z.1, b z)
def htrace (b : R2 → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1 -/
theorem pointwise_bound (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (b : R2 → ℝ) (hb : IsC1Alpha α b (Qr r₀)) :
    ∃ C : ℝ, ∀ z ∈ Qr r₀, Vnf b z ≠ 0 →
      DN (Vnf b) z ≤ C * (|htrace b z.2| + |z.1| ^ (1 + (α:ℝ)) + |z.1| * |deriv (htrace b) z.2|) /
        (z.1 ^ 2 + htrace b z.2 ^ 2) := by sorry

/-- (4.2) -/
theorem partials_formula (b : R2 → ℝ) (z : R2) (hb : DifferentiableAt ℝ b z) (hz : Vnf b z ≠ 0) :
    √(d1 (Nc (Vnf b) 0) z ^ 2 + d1 (Nc (Vnf b) 1) z ^ 2) = |b z - z.1 * d1 b z| / (z.1 ^ 2 + b z ^ 2) ∧
    √(d2 (Nc (Vnf b) 0) z ^ 2 + d2 (Nc (Vnf b) 1) z ^ 2) = |z.1 * d2 b z| / (z.1 ^ 2 + b z ^ 2) := by sorry

/-- the two elementary x–integrals before (4.3) -/
theorem x_integrals (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ π ∧
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by sorry

/-- (4.3) -/
theorem integral_bound_4_3 (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (b : R2 → ℝ) (hb : IsC1Alpha α b (Qr r₀)) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Qr r, ENNReal.ofReal (DN (Vnf b) z) ≤
        ENNReal.ofReal (C * (2 * π * r + 4 / α * r ^ (1 + (α:ℝ)) +
          ∫ y in (-r)..r, |deriv (htrace b) y| * Real.log (1 + r ^ 2 / htrace b y ^ 2))) := by sorry

/-! ## 5. The logarithmic integral -/

/-- (5.2) -/
theorem Fr_Lp_norm (p : ℝ) (hp : 1 ≤ p) :
    ∃ c : ℝ, ∀ r > 0, ∀ L > 0, ∫ τ in (-(L * r))..(L * r), Real.log (1 + r ^ 2 / τ ^ 2) ^ p
      = c ^ p * r := by sorry
/-- (5.3): substitution on an interval of monotonicity (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`) -/
theorem log_substitution (h : ℝ → ℝ) (a b r : ℝ) (hmono : StrictMonoOn h (Ioo a b) ∨ StrictAntiOn h (Ioo a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt h (deriv h y) y) :
    ∫ y in Ioo a b, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) =
      ∫ τ in h '' Ioo a b, Real.log (1 + r ^ 2 / τ ^ 2) := by sorry

/-- Lemma 5.1 -/
theorem log_integral (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by sorry

/-- (5.4) -/
theorem DN_bound (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (b : R2 → ℝ) (hb : IsC1Alpha α b (Qr r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ → ∫⁻ z in Qr r, ENNReal.ofReal (DN (Vnf b) z) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 6. Integrability of the curvature: proof of (a) -/

/-- surface measure of a graph is `√det·… dz`; area formula (standard, not in Mathlib; axiom) -/
axiom area_formula_graph (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (hG : IsSmoothMetric G)
    (g : R2 → ℝ) (Ω : Set R2) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ∃ ρ : R2 → ℝ, ContinuousOn ρ Ω ∧ (∀ z ∈ Ω, 0 < ρ z) ∧
      ∀ (F : E3 → ℝ≥0∞) (A : Set R2), A ⊆ Ω → MeasurableSet A →
        ∫⁻ p in (fun z : R2 => (!₂[z.1, z.2, g z] : E3)) '' A,
            F p ∂(sigma G ((fun z : R2 => (!₂[z.1, z.2, g z] : E3)) '' Ω)) =
          ∫⁻ z in A, F !₂[z.1, z.2, g z] * ENNReal.ofReal (ρ z)

/-- local statement at a characteristic point, in the planar picture -/
theorem local_bound_char (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (g : R2 → ℝ) (Ω : Set R2)
    (hg : IsC2Alpha' α g Ω) (h0 : g 0 = 0) (hd : d1 g 0 = 0 ∧ d2 g 0 = 0) (h0Ω : (0:R2) ∈ Ω) :
    (∃ ε > 0, volume {z : R2 | eu z < ε ∧ Vfield g z = 0} = 0) ∧
    ∃ C ε : ℝ, 0 < ε ∧ ∀ r, 0 < r → r < ε →
      ∫⁻ z in {z | eu z < r}, ENNReal.ofReal |divN (Vfield g) z| ≤ ENNReal.ofReal (C * r) := by sorry

/- Theorem 1.1(a) is then `main_a` (declared above), proved by: noncharacteristic points
 (H continuous, σ(B_r) ≤ C r²), characteristic points via `graph_at_char`, `sigma_leftTrans`,
 `area_formula_graph`, `local_bound_char`, and second countability of `S` (σ(C(S))=0). -/

/-! ## 7. The horizontal normal -/

/-- `N⁺` and `N⁻` of (7.2) -/
def Nplus (b : R2 → ℝ) (y : ℝ) : R2 := (1 / √(1 + d1 b (0, y) ^ 2), d1 b (0, y) / √(1 + d1 b (0, y) ^ 2))
def Nminus (b : R2 → ℝ) (y : ℝ) : R2 := - Nplus b y

/-- Proposition 7.1, weak form: N ∈ BV(Q_{r₀}) and
 `∫ N_k ∂_iφ = -∫ φ ∂_iN_k dz - δ_{i0} ∫_E φ(0,y)(N⁺-N⁻)_k dy`. -/
theorem prop_7_1 (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (b : R2 → ℝ) (hb : IsC1Alpha α b (Qr r₀)) (hb0 : b 0 = 0) :
    let E : Set ℝ := {y | y ∈ Ioo (-r₀) r₀ ∧ htrace b y = 0}
    (∀ k : Fin 2, IsBV (Qr r₀) (Nc (Vnf b) k)) ∧
    ∀ (k i : Fin 2) (φ : R2 → ℝ), IsTest (Qr r₀) φ →
      ∫ z in Qr r₀, Nc (Vnf b) k z * pd i φ z =
        - ∫ z in Qr r₀, pd i (Nc (Vnf b) k) z * φ z
        - (if i = 0 then ∫ y in E, φ (0, y) *
              ((if k = 0 then (Nplus b y).1 - (Nminus b y).1 else (Nplus b y).2 - (Nminus b y).2)) else 0) := by
  sorry

/-- approximation `N_ε = V/(x²+b²+ε²)^{1/2}` and its derivative bound -/
def Neps (b : R2 → ℝ) (ε : ℝ) (k : Fin 2) (z : R2) : ℝ :=
  (if k = 0 then z.1 else b z) / √(z.1 ^ 2 + b z ^ 2 + ε ^ 2)
theorem Neps_deriv_bound (α : ℝ≥0) (r₀ : ℝ) (b : R2 → ℝ) (hb : IsC1Alpha α b (Qr r₀)) :
    ∃ C, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ z ∈ Qr r₀, Vnf b z ≠ 0 →
      √(d1 (Neps b ε 0) z ^ 2 + d2 (Neps b ε 0) z ^ 2 + d1 (Neps b ε 1) z ^ 2 + d2 (Neps b ε 1) z ^ 2)
        ≤ DN (Vnf b) z + C * ε ^ 2 / (z.1 ^ 2 + ε ^ 2) ^ (3 / 2 : ℝ) := by sorry

/-! ### Standard results from the literature (axioms) -/

/-- Composition with a C¹ diffeomorphism with bounded derivatives preserves BV and W^{1,1}
 [AFP, Thm 3.16] / chain rule for Sobolev maps. -/
axiom comp_diffeo_BV (Φ : OpenPartialHomeomorph R2 R2) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΨ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb1 : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb2 : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M)
    (O : Set R2) (hO : O ⊆ Φ.target) (u : R2 → ℝ) :
    (IsBV O u → IsBV (Φ.symm '' O) (u ∘ Φ)) ∧ (IsW11 O u → IsW11 (Φ.symm '' O) (u ∘ Φ))
axiom comp_diffeo_BV_iff (Φ : OpenPartialHomeomorph R2 R2) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΨ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb1 : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb2 : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M)
    (O : Set R2) (hO : O ⊆ Φ.target) (u : R2 → ℝ) :
    (IsBV (Φ.symm '' O) (u ∘ Φ) ↔ IsBV O u) ∧ (IsW11 (Φ.symm '' O) (u ∘ Φ) ↔ IsW11 O u)
/-- bounded smooth multipliers / constant linear combinations preserve BV and W^{1,1} (Leibniz). -/
axiom mul_smooth_BV (O : Set R2) (u : R2 → ℝ) (m : R2 → ℝ) (hm : ContDiff ℝ ∞ m) (hu : ∀ z, |u z| ≤ 1) :
    (IsBV O u → IsBV O (fun z => m z * u z)) ∧ (IsW11 O u → IsW11 O (fun z => m z * u z))
/-- (C¹ ⇒ locally W^{1,1}) -/
theorem C1_isW11 (O : Set R2) (hO : IsOpen O) (u : R2 → ℝ) (hu : ContDiffOn ℝ 1 u O) (K : Set R2)
    (hK : IsCompact K) (hKO : K ⊆ O) : IsW11 (interior K) u := by sorry
/-- invariance of BV_loc/W^{1,1}_loc under independence of the defining function -/
theorem nu_change_defining_fn (α : ℝ≥0) (S : Set E3) (U : Set E3) (f f' : E3 → ℝ)
    (hf : IsDefFun α S f U) (hf' : IsDefFun α S f' U) (p : E3) (hp : p ∈ S ∩ U) :
    ∃ O ∈ 𝓝 p, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ q ∈ S ∩ O, nu f' q = s • nu f q := by sorry
/-- in the graph chart `ν = (N₁, N₂, (xN₂ - yN₁)/2)` -/
theorem nu_graph (g : R2 → ℝ) (z : R2) (hz : Vfield g z ≠ 0) :
    nu (fun p : E3 => p 2 - g (p 0, p 1)) !₂[z.1, z.2, g z] =
      !₂[Nc (Vfield g) 0 z, Nc (Vfield g) 1 z,
         (z.1 * Nc (Vfield g) 1 z - z.2 * Nc (Vfield g) 0 z) / 2] := by sorry
/-- the characteristic set in normal-form coordinates, bi-Lipschitz equivalence of null sets -/
theorem charSet_H1_iff (g : R2 → ℝ) (Φ : OpenPartialHomeomorph R2 R2) (E : Set ℝ) :
    (∃ r > 0, volume (E ∩ Ioo (-r) r) = 0) ↔
      ∃ U' ∈ 𝓝 (0 : E3), μH[1] ({p : E3 | ∃ z, z ∈ Φ.symm '' ({0} ×ˢ E) ∧ p = !₂[z.1, z.2, g z]} ∩ U') = 0 := by
  sorry
/-- W^{1,1} iff jump set null, from Prop 7.1 (test with φ = χ(x/δ)ψ(y), δ → 0) -/
theorem W11_iff_E_null (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ ≤ 1)
    (b : R2 → ℝ) (hb : IsC1Alpha α b (Qr r₀)) (hb0 : b 0 = 0) (r : ℝ) (hr : 0 < r ∧ r ≤ r₀) :
    (∀ k : Fin 2, IsW11 (Qr r) (Nc (Vnf b) k)) ↔ volume {y | y ∈ Ioo (-r) r ∧ htrace b y = 0} = 0 := by
  sorry

/-! ## 8. Examples -/
def gEx (h : ℝ → ℝ) (z : R2) : ℝ := -z.1 ^ 2 / 2 - z.1 * z.2 / 2 - ∫ s in (0:ℝ)..z.2, h s
theorem Vfield_gEx (α : ℝ≥0) (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (z : R2) :
    Vfield (gEx h) z = (z.1, z.1 + h z.2) := by sorry
theorem example_8_1 : ∀ z : R2, z.1 ≠ 0 → divN (Vfield (gEx fun _ => 0)) z = 0 := by sorry
theorem example_8_2 (E : Set ℝ) (hE : IsCompact E) (hint : interior E = ∅) (hpos : 0 < volume E)
    (hsub : E ⊆ Icc 0 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, 0 ≤ h y) ∧ {y | h y = 0} = E := by sorry
-- (existence of such E: fat Cantor set; closed sets are zero sets of smooth functions)

end Heis
