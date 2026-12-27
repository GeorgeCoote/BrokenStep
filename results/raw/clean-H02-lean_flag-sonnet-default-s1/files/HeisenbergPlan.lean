import Mathlib

/-!
# Plan: horizontal mean curvature near characteristic points (Theorem 1.1)

Conventions.  Points of `ℍ = ℝ³` are `E3 = EuclideanSpace ℝ (Fin 3)`, coordinates `p 0 = x, p 1 = y, p 2 = t`.
Planar analysis is done with functions `ℝ × ℝ → ℝ` (norm irrelevant for `fderiv`/integrals).
-/

open MeasureTheory Set Filter Topology NNReal
open scoped ContDiff
noncomputable section
namespace HeisCurv

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ## 0. Hölder classes -/

/-- `C^{1,α}` on a set `U` (locally Hölder derivative). -/
def IsC1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∀ p ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 p, HolderOnWith K α (fderiv ℝ f) V

/-- `C^{2,α}` on a set `U`. -/
def IsC2Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ p ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 p, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) V

/-! ## 1. Heisenberg geometry -/

/-- `X₁ = ∂x - (y/2) ∂t` as an `E3`-valued vector field. -/
def X1v (p : E3) : E3 := EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1
/-- `X₂ = ∂y + (x/2) ∂t`. -/
def X2v (p : E3) : E3 := EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1

def X1 (u : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ u p (X1v p)
def X2 (u : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ u p (X2v p)

/-- `W = |(X₁f, X₂f)|`. -/
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- horizontal unit normal `ν`, as an `ℝ³`-valued map (junk value `0` where `W = 0`). -/
def nuH (f : E3 → ℝ) (p : E3) : E3 :=
  (X1 f p / W f p) • X1v p + (X2 f p / W f p) • X2v p

/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- `f` is a `C^{2,α}` defining function for `S` on the open set `U` (`df ≠ 0`, `S ∩ U = {f = 0}`). -/
def IsDefining (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop :=
  IsOpen U ∧ IsC2Alpha α f U ∧ (∀ p ∈ U, fderiv ℝ f p ≠ 0) ∧ S ∩ U = {p ∈ U | f p = 0}

/-- Embedded `C^{2,α}` surface without boundary. -/
def IsEmbSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

/-- Characteristic set `C(S)`: `T_pS = D_p`, i.e. `W f p = 0` for a (any) local defining function. -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ ∃ U f, p ∈ U ∧ IsDefining α S U f ∧ W f p = 0}

/-- Riemannian surface measure: `ℋ²⌞S` (Euclidean metric) times a continuous positive density `ρ`.
(Area measure of any smooth Riemannian metric on `ℝ³` has this form on a `C¹` surface.) -/
def surfMeas (S : Set E3) (ρ : E3 → ℝ) : Measure E3 :=
  (μH[2] : Measure E3).restrict S |>.withDensity (fun p => ENNReal.ofReal (ρ p))

/-- Left translation `L_q(p) = q * p`. -/
def leftTrans (q p : E3) : E3 :=
  WithLp.toLp 2 ![q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- Left-invariance of `X₁, X₂`: `X_i (u ∘ L_q) = (X_i u) ∘ L_q`. -/
theorem X1_leftTrans (q : E3) (u : E3 → ℝ) (p : E3) :
    X1 (u ∘ leftTrans q) p = X1 u (leftTrans q p) := by sorry
theorem X2_leftTrans (q : E3) (u : E3 → ℝ) (p : E3) :
    X2 (u ∘ leftTrans q) p = X2 u (leftTrans q p) := by sorry

/-- `W` and `ν`, `H` are invariant (`ν` up to a constant invertible matrix) under `L_q`;
`C(S)` is mapped to `C(L_q S)`. -/
theorem W_leftTrans (q : E3) (f : E3 → ℝ) (p : E3) :
    W (f ∘ leftTrans q) p = W f (leftTrans q p) := by sorry
theorem hmc_leftTrans (q : E3) (f : E3 → ℝ) (p : E3) :
    hmc (f ∘ leftTrans q) p = hmc f (leftTrans q p) := by sorry

/-- Changing the defining function: `f₁ = λ f₂` near `S`, `λ ≠ 0` continuous  ⇒  `ν₁ = ± ν₂`
locally constant sign on `S`. -/
theorem nuH_change_defining {α : ℝ≥0} {S U₁ U₂ : Set E3} {f₁ f₂ : E3 → ℝ}
    (h₁ : IsDefining α S U₁ f₁) (h₂ : IsDefining α S U₂ f₂) (p : E3) (hp : p ∈ S ∩ U₁ ∩ U₂) :
    ∃ V ∈ 𝓝 p, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ q ∈ V ∩ S, nuH f₁ q = s • nuH f₂ q := by sorry

/-! ## 2. Reduction to a planar field -/

/-- Near a characteristic point at the origin: `S` is a graph `t = g(x,y)`, `g ∈ C^{2,α}`,
`g 0 = 0`, `∇g 0 = 0` (implicit function theorem + Hölder regularity of implicit function). -/
theorem graph_at_char {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefining α S U f)
    {p : E3} (hp : p ∈ charSet α S) (hpU : p ∈ U) (hp0 : p = 0) :
    ∃ (g : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)), IsOpen Ω ∧ (0 : ℝ × ℝ) ∈ Ω ∧ IsC2Alpha α g Ω ∧
      g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      ∃ O : Set E3, IsOpen O ∧ (0 : E3) ∈ O ∧
        S ∩ O = {q ∈ O | (q 0, q 1) ∈ Ω ∧ q 2 = g (q 0, q 1)} := by sorry

/-- The planar field `V = (-g_x - y/2, -g_y + x/2)` (eq. (2.1)). -/
def Vfield (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-(fderiv ℝ g q (1, 0)) - q.2 / 2, -(fderiv ℝ g q (0, 1)) + q.1 / 2)

/-- (2.3):  `∂ₓV₂ - ∂ᵧV₁ = 1`. -/
theorem curl_Vfield {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {q : ℝ × ℝ} (hq : q ∈ Ω) :
    fderiv ℝ (fun z => (Vfield g z).2) q (1, 0) - fderiv ℝ (fun z => (Vfield g z).1) q (0, 1) = 1 := by
  sorry

/-- For the graph defining function `t - g`, `W`, `ν`, `H` are expressed through `N = V/|V|`:
`ν = (N₁, N₂, (xN₂ - yN₁)/2)`, `H = ∂ₓN₁ + ∂ᵧN₂`. -/
def Nplanar (V : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((V q).1 / Real.sqrt ((V q).1 ^ 2 + (V q).2 ^ 2), (V q).2 / Real.sqrt ((V q).1 ^ 2 + (V q).2 ^ 2))

/-! ## 3. Normal form (Lemma 3.1) -/

/-- Lemma 3.1.  `V` of class `C^{1,α}` near `0`, `V 0 = 0`, curl `V = 1`.  Then there are `R ∈ O(2)`
and a `C^{1,α}` diffeo `Φ` with `R V (Φ⁻¹(u,v)) = (u, b(u,v))`. -/
theorem normal_form {α : ℝ≥0} {V : ℝ × ℝ → ℝ × ℝ} {Ω₀ : Set (ℝ × ℝ)} (hΩ₀ : IsOpen Ω₀)
    (h0 : (0 : ℝ × ℝ) ∈ Ω₀) (hV : IsC1Alpha α V Ω₀) (hV0 : V 0 = 0)
    (hcurl : ∀ q ∈ Ω₀, fderiv ℝ (fun z => (V z).2) q (1, 0) - fderiv ℝ (fun z => (V z).1) q (0, 1) = 1) :
    ∃ (R : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ)) (Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (b : ℝ × ℝ → ℝ),
      (0 : ℝ × ℝ) ∈ Φ.source ∧ Φ.source ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      IsC1Alpha α Φ Φ.source ∧ IsC1Alpha α Φ.symm Φ.target ∧
      IsC1Alpha α b Φ.target ∧ b 0 = 0 ∧
      (∃ M, ∀ q ∈ Φ.source, ‖fderiv ℝ Φ q‖ ≤ M) ∧ (∃ M, ∀ q ∈ Φ.target, ‖fderiv ℝ Φ.symm q‖ ≤ M) ∧
      ∀ q ∈ Φ.target, R (V (Φ.symm q)) = (q.1, b q) := by sorry
-- (Needs the lemma: inverse of a C^{1,α} diffeo is C^{1,α}; composition of C^{1,α} maps is C^{1,α}.)

theorem holder_inverse {α : ℝ≥0} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (h : IsC1Alpha α Φ Φ.source) (hd : ∀ q ∈ Φ.source, (fderiv ℝ Φ q).IsInvertible) :
    IsC1Alpha α Φ.symm Φ.target := by sorry

/-! ## 4. Pointwise bound (Lemma 4.1) -/

/-- Components of `N = (x, b)/√(x²+b²)` for the normal form. -/
def Nc (b : ℝ × ℝ → ℝ) (i : Fin 2) (q : ℝ × ℝ) : ℝ :=
  (if i = 0 then q.1 else b q) / Real.sqrt (q.1 ^ 2 + b q ^ 2)

/-- Frobenius norm of `DN`. -/
def DNnorm (b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ((fderiv ℝ (Nc b i) q (1, 0)) ^ 2 + (fderiv ℝ (Nc b i) q (0, 1)) ^ 2))

/-- trace `h(y) = b(0,y)`. -/
def trace (b : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1. -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : ℝ × ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1Alpha α b (Set.Ioo (-r₀) r₀ ×ˢ Set.Ioo (-r₀) r₀)) :
    ∃ C : ℝ, ∀ x y : ℝ, |x| < r₀ → |y| < r₀ → (x ≠ 0 ∨ trace b y ≠ 0) →
      DNnorm b (x, y) ≤ C * (|trace b y| + |x| ^ (1 + (α : ℝ)) + |x| * |deriv (trace b) y|) /
        (x ^ 2 + trace b y ^ 2) := by sorry

/-- Elementary integrals used in (4.3). -/
theorem integral_arctan_bound (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := by sorry
theorem integral_log (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by sorry

/-- (4.3): `∫_{Q_r} |DN| ≤ C (r + ∫_{-r}^{r} |h'| log(1 + r²/h²) dy)`. -/
theorem integral_DN_le {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : ℝ × ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1Alpha α b (Set.Ioo (-r₀) r₀ ×ˢ Set.Ioo (-r₀) r₀)) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ q in Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r, ENNReal.ofReal (DNnorm b q) ∂volume ≤
        ENNReal.ofReal (C * (r + ∫ y in (-r)..r,
          |deriv (trace b) y| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := by sorry

/-! ## 5. The logarithmic integral (Lemma 5.1) -/

/-- Lemma 5.1. -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    {h : ℝ → ℝ} (hh : IsC1Alpha α h (Set.Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by sorry
/- Proof plan:  (i) `‖F_r‖_{L^p(-Lr,Lr)} = c_p r^{1/p}` by `integral_comp_mul_left`;
   (ii) `Z = {h' = 0}` closed, `(-r,r) \ Z` open ⇒ countable disjoint union of intervals
        (`IsOpen.exists_...` / `Set.Countable` of components; or `exists_disjoint_Ioo_of_isOpen`);
   (iii) on each interval change of variables `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`
        (injective since `h'` has constant sign), (iv) Hölder `MeasureTheory.integral_mul_le_Lp_mul_Lq`,
        (v) sum with `tsum`/`integral_iUnion`. -/

/-- (5.4): `∫_{Q_r} |DN| ≤ C r`. -/
theorem DN_integral_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : ℝ × ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hb : IsC1Alpha α b (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ q in Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r, ENNReal.ofReal (DNnorm b q) ∂volume ≤
        ENNReal.ofReal (C * r) := by sorry

/-! ## 6. Theorem 1.1 (a) -/

theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsEmbSurface α S)
    (ρ : E3 → ℝ) (hρ : ContinuousOn ρ S) (hρpos : ∀ p ∈ S, 0 < ρ p) :
    surfMeas S ρ (charSet α S) = 0 ∧
    ∀ (U : Set E3) (f : E3 → ℝ), IsDefining α S U f → ∀ p ∈ S ∩ U,
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |hmc f q| ∂(surfMeas S ρ) ≤ ENNReal.ofReal (C * r) := by
  sorry
/- Sub-lemmas: `charSet_null` (projection of `C(S)` lies in a C¹ curve), `hmc_le_DN`: `|H|² ≤ 2|DN|²`,
   change of variables `∫_{|z|<r}|DN| ≤ C ∫_{Q_{Λr}} |DÑ|`. -/

/-! ## 7. BV and Sobolev maps -/

/-- Divergence of `φ : ℝ² → ℝ²`. -/
def div2 (φ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun z => (φ z).1) x (1, 0) + fderiv ℝ (fun z => (φ z).2) x (0, 1)

/-- `u ∈ BV(Ω)` (scalar): `u ∈ L¹(Ω)` and `sup { ∫ u div φ : φ ∈ C_c^∞(Ω;ℝ²), |φ| ≤ 1 } < ∞`. -/
def IsBVOn (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (∀ x, (φ x).1 ^ 2 + (φ x).2 ^ 2 ≤ 1) → |∫ x in Ω, u x * div2 φ x| ≤ C

/-- `u ∈ W^{1,1}(Ω)`: weak gradient in `L¹`. -/
def IsW11On (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : ℝ × ℝ → ℝ × ℝ, IntegrableOn g Ω ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, u x * fderiv ℝ φ x (1, 0) = -∫ x in Ω, (g x).1 * φ x) ∧
      (∫ x in Ω, u x * fderiv ℝ φ x (0, 1) = -∫ x in Ω, (g x).2 * φ x)

/-- local versions, vector-valued (componentwise). -/
def IsBVLoc {n : ℕ} (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → (Fin n → ℝ)) : Prop :=
  ∀ Ω' : Set (ℝ × ℝ), IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → ∀ i, IsBVOn Ω' (fun x => u x i)
def IsW11Loc {n : ℕ} (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → (Fin n → ℝ)) : Prop :=
  ∀ Ω' : Set (ℝ × ℝ), IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → ∀ i, IsW11On Ω' (fun x => u x i)

/-- `ψ` is a local `C²` parametrisation of `S` (open piece of `S`, immersion, homeomorphism onto image). -/
def IsC2Param (S : Set E3) (ψ : ℝ × ℝ → E3) (Ω : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧ (∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)) ∧
  Topology.IsEmbedding (Ω.domRestrict ψ) ∧ ψ '' Ω ⊆ S ∧ ∃ O : Set E3, IsOpen O ∧ O ∩ S = ψ '' Ω

/-- `ν ∈ BV_loc(S)` / `W^{1,1}_loc(S)` through `C²` charts (components in `ℝ³`). -/
def IsBVLocSurf (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ ψ Ω, IsC2Param S ψ Ω → IsBVLoc Ω (fun x => (ν (ψ x)).ofLp)
def IsW11LocSurf (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ ψ Ω, IsC2Param S ψ Ω → IsW11Loc Ω (fun x => (ν (ψ x)).ofLp)

/-! ### Standard facts quoted as axioms (not proved in the paper) -/

/-- Bi-Lipschitz change of variables preserves BV [Ambrosio–Fusco–Pallara, Thm 3.16]. -/
axiom bv_comp_bilip {Ω Ω' : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hΩ : IsOpen Ω)
    (hΩ' : IsOpen Ω') (hΦ : Φ '' Ω = Ω') (hinj : InjOn Φ Ω) (hL : LipschitzOnWith K Φ Ω)
    (hL' : LipschitzOnWith K (Function.invFunOn Φ Ω) Ω') {u : ℝ × ℝ → ℝ} (hu : IsBVOn Ω' u) :
    IsBVOn Ω (u ∘ Φ)

/-- Same for `W^{1,1}` [Ziemer, Thm 2.2.2]. -/
axiom w11_comp_bilip {Ω Ω' : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hΩ : IsOpen Ω)
    (hΩ' : IsOpen Ω') (hΦ : Φ '' Ω = Ω') (hinj : InjOn Φ Ω) (hL : LipschitzOnWith K Φ Ω)
    (hL' : LipschitzOnWith K (Function.invFunOn Φ Ω) Ω') {u : ℝ × ℝ → ℝ} (hu : IsW11On Ω' u) :
    IsW11On Ω (u ∘ Φ)
-- Both are applied to Φ and Φ⁻¹ to get "iff"; also used for C²-chart changes on S.

/-! ### Proposition 7.1 (planar, normal form) -/

/-- zero set `E = {y ∈ (-r₀,r₀) : h(y) = 0}` of the trace. -/
def zeroSet (b : ℝ × ℝ → ℝ) (r₀ : ℝ) : Set ℝ := {y | |y| < r₀ ∧ trace b y = 0}

/-- one–sided traces `N^±(y) = ±(1, b_x(0,y))/√(1+b_x(0,y)²)` (7.2), component `i`. -/
def Npm (b : ℝ × ℝ → ℝ) (s : ℝ) (y : ℝ) (i : Fin 2) : ℝ :=
  let m := fderiv ℝ b (0, y) (1, 0)
  s * (if i = 0 then 1 else m) / Real.sqrt (1 + m ^ 2)

/-- Proposition 7.1 in integration-by-parts form (it contains both `N ∈ BV` and the jump formula (7.1)).
For `φ ∈ C_c^∞(Q_{r₀};ℝ²)` and `i = 0,1`:
`∫ N_i div φ = -∫ (∂ₓN_i φ₁ + ∂ᵧN_i φ₂) - ∫_E (N_i⁺ - N_i⁻)(y) φ₁(0,y) dy`.
Proof: classical divergence theorem on `{|x|>δ}` (there `N ∈ C¹`, `DN ∈ L¹` by (5.4)), then `δ → 0`
by dominated convergence in the boundary terms `N(±δ,y) → N^±(y)` (for `y ∉ E` by continuity of `N`
at `(0,y)`, for `y ∈ E` since `b(x,y) = x b_x(0,y) + o(x)`). -/
theorem jump_formula {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : ℝ × ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hb : IsC1Alpha α b (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀)) (hb0 : b 0 = 0)
    (φ : ℝ × ℝ → ℝ × ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Set.Ioo (-r₀) r₀ ×ˢ Set.Ioo (-r₀) r₀) (i : Fin 2) :
    ∫ q in Set.Ioo (-r₀) r₀ ×ˢ Set.Ioo (-r₀) r₀, Nc b i q * div2 φ q
      = -(∫ q in Set.Ioo (-r₀) r₀ ×ˢ Set.Ioo (-r₀) r₀,
            (fderiv ℝ (Nc b i) q (1, 0) * (φ q).1 + fderiv ℝ (Nc b i) q (0, 1) * (φ q).2))
        - ∫ y in zeroSet b r₀, (Npm b 1 y i - Npm b (-1) y i) * (φ (0, y)).1 := by sorry

/-- Consequence A: `N ∈ BV(Q_{r₀})`. -/
theorem Nplanar_BV {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : ℝ × ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hb : IsC1Alpha α b (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀)) (hb0 : b 0 = 0)
    (i : Fin 2) : IsBVOn (Set.Ioo (-r₀) r₀ ×ˢ Set.Ioo (-r₀) r₀) (Nc b i) := by sorry

/-- Consequence B: `N ∈ W^{1,1}(Q_r)` iff `E ∩ (-r,r)` is Lebesgue-null.
(⇐ from jump_formula; ⇒: test with `φ = ψ(y) χ(x/δ) e₁`, let `δ → 0`; then `∫_E 2 N₁⁺ ψ = 0`,
`N₁⁺ = (1+b_x²)^{-1/2} > 0`.) -/
theorem Nplanar_W11_iff {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : ℝ × ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hb : IsC1Alpha α b (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀)) (hb0 : b 0 = 0)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
    (∀ i : Fin 2, IsW11On (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) (Nc b i)) ↔
      volume (zeroSet b r ) = 0 := by sorry

/-! ## 8. Theorem 1.1 (b) -/

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsEmbSurface α S)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefining α S U f) :
    IsBVLocSurf (S ∩ U) (nuH f) ∧
      (IsW11LocSurf (S ∩ U) (nuH f) ↔ μH[1] (charSet α S ∩ U) = 0) := by sorry
/- Sub-lemmas: (i) chart independence (`C²` chart change = bi-Lipschitz, use the two axioms);
   (ii) `ν = (N₁,N₂,(xN₂ - yN₁)/2)`; (iii) `N = Rᵀ Ñ ∘ Φ`; (iv) `C(S)` near 0 is the bi-Lipschitz
   image of `{0} × E`, so `ℋ¹(C(S)) = 0 ⇔ |E| = 0`; (v) cover by countably many neighbourhoods
   (`TopologicalSpace.SecondCountableTopology`, `TopologicalSpace.countable_cover_nhdsWithin`). -/

/-! ## 9. Examples -/

/-- `g_h(x,y) = -x²/2 - xy/2 - ∫₀^y h`, whose graph `S_h` has `V = (x, x + h(y))`. -/
def gExample (h : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := -q.1 ^ 2 / 2 - q.1 * q.2 / 2 - ∫ s in (0 : ℝ)..q.2, h s

theorem gExample_V (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (q : ℝ × ℝ) :
    Vfield (gExample h) q = (q.1, q.1 + h q.2) := by sorry

/-- Example 8.2: for compact `E ⊆ [0,1]` there is a smooth `h ≥ 0` with zero set exactly `E`
(Mathlib: `exists_contDiff_zero_iff_one_iff_of_isClosed`).  Then `ν ∈ W^{1,1}_loc` iff `|E| = 0`. -/
theorem example_8_2 (E : Set ℝ) (hE : IsCompact E) (hE1 : E ⊆ Icc 0 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, 0 ≤ h y) ∧ {y | h y = 0} = E ∧
      (volume E = 0 ↔ IsW11LocSurf {p : E3 | p 2 = gExample h (p 0, p 1)}
        (nuH (fun p : E3 => p 2 - gExample h (p 0, p 1)))) := by sorry

end HeisCurv
