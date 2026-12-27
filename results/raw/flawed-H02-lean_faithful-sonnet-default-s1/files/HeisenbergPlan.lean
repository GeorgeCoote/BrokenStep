import Mathlib
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal

noncomputable section
namespace HeisenbergCurvature

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ## 0. Hölder classes -/

/-- `f ∈ C^{k,α}` near every point of the open set `U` (locally Hölder top derivative). -/
def IsCkAlpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧ ∀ x ∈ U, ∃ K, ∃ s ∈ 𝓝 x,
    ∀ y ∈ s, ∀ z ∈ s, y ∈ U → z ∈ U →
      ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ ≤ K * ‖y - z‖ ^ α

/-! ## 1. The Heisenberg group, characteristic points, ν and H  (§1) -/

/-- `X₁ = ∂x - (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` as vectors at `p`. -/
def Xvec : Fin 2 → E3 → E3
  | 0, p => !₂[1, 0, -(p 1) / 2]
  | 1, p => !₂[0, 1, (p 0) / 2]

/-- horizontal derivative `X_i f (p)`. -/
def hd (i : Fin 2) (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (Xvec i p)

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}`. -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (hd 0 f p ^ 2 + hd 1 f p ^ 2)

/-- horizontal unit normal, as a vector of `ℝ³` (`ν = N₁X₁ + N₂X₂`). -/
def nu (f : E3 → ℝ) (p : E3) : E3 :=
  (hd 0 f p / Wf f p) • Xvec 0 p + (hd 1 f p / Wf f p) • Xvec 1 p

/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def Hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  hd 0 (fun q => hd 0 f q / Wf f q) p + hd 1 (fun q => hd 1 f q / Wf f q) p

/-- `S` is an embedded (boundaryless) surface of class `C^{2,α}`: locally the regular zero set
of a `C^{2,α}` function. -/
def IsC2AlphaSurface (α : ℝ) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U : Set E3, IsOpen U ∧ p ∈ U ∧ ∃ f : E3 → ℝ,
    IsCkAlpha 2 α f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- `f` is a defining function of `S` on `U`. -/
def IsDefiningFunction (S : Set E3) (U : Set E3) (α : ℝ) (f : E3 → ℝ) : Prop :=
  IsOpen U ∧ IsCkAlpha 2 α f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- characteristic set: `T_pS = D_p`, i.e. `W = 0` for a defining function.  (Independent of `f`.) -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | ∀ U α f, IsDefiningFunction S U α f → p ∈ U → Wf f p = 0}

/-- Surface measures from a smooth Riemannian metric are locally comparable with `ℋ²`;
this is the only property of `σ` used in the paper. -/
def IsRiemannianSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  σ (Sᶜ) = 0 ∧ ∀ p ∈ S, ∃ C : ℝ≥0∞, C < ∞ ∧ ∃ ρ > 0,
    σ.restrict (ball p ρ) ≤ C • (μH[2] : Measure E3).restrict (S ∩ ball p ρ) ∧
    (μH[2] : Measure E3).restrict (S ∩ ball p ρ) ≤ C • σ.restrict (ball p ρ)

/-! ## 2. BV and Sobolev spaces on open sets of ℝ² (not in Mathlib) -/

/-- `C¹_c` vector fields `φ : Ω → ℝ^{2×m}` with sup‑norm ≤ 1; see `TV`. -/
def divTest (Ω : Set E2) (m : ℕ) : Set (E2 → Fin 2 → EuclideanSpace ℝ (Fin m)) :=
  {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x i, ‖φ x i‖ ≤ 1}

/-- total variation `|Du|(Ω)` of `u : E2 → ℝᵐ`. -/
def TV {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : ℝ≥0∞ :=
  ⨆ φ ∈ divTest Ω m, ENNReal.ofReal (∫ x, ∑ i : Fin 2, inner ℝ (u x)
      ((fderiv ℝ (fun y => φ y i) x) (EuclideanSpace.single i 1)))

/-- `u ∈ BV(Ω; ℝᵐ)`. -/
def IsBV {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : Prop :=
  IntegrableOn u Ω ∧ TV u Ω < ∞

/-- `u ∈ BV_loc(Ω)`: BV on every relatively compact open subset. -/
def IsBVloc {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : Prop :=
  ∀ Ω' : Set E2, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsBV u Ω'

/-- `u ∈ W^{1,1}_loc(Ω)`: weak partial derivatives in `L¹_loc`. -/
def IsW11loc {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ ∃ g : Fin 2 → E2 → EuclideanSpace ℝ (Fin m),
    (∀ i, LocallyIntegrableOn (g i) Ω volume) ∧
    ∀ φ : E2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ i : Fin 2,
      ∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x = -∫ x, φ x • g i x

/-- Local `C²` coordinates on `S`: `ψ : Ω ⊂ ℝ² → S` a `C²` embedding onto a neighbourhood of `p`. -/
def IsC2Chart (S : Set E3) (ψ : E2 → E3) (Ω : Set E2) (p : E3) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)) ∧
  ψ '' Ω ⊆ S ∧ p ∈ ψ '' Ω ∧ (∃ V, IsOpen V ∧ p ∈ V ∧ V ∩ S ⊆ ψ '' Ω) ∧
  IsOpen (ψ '' Ω) -- (open in S; formal version: ψ is a homeomorphism onto ψ '' Ω)

/-- `ν ∈ BV_loc(S ∩ U; ℝ³)` through local `C²` coordinates. -/
def IsBVlocSurf (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ p ∈ S, ∃ (ψ : E2 → E3) (Ω : Set E2), IsC2Chart S ψ Ω p ∧
    IsBVloc (fun z => (WithLp.toLp 2 (fun k : Fin 3 => ν (ψ z) k) : EuclideanSpace ℝ (Fin 3))) Ω

def IsW11locSurf (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ p ∈ S, ∃ (ψ : E2 → E3) (Ω : Set E2), IsC2Chart S ψ Ω p ∧
    IsW11loc (fun z => (WithLp.toLp 2 (fun k : Fin 3 => ν (ψ z) k) : EuclideanSpace ℝ (Fin 3))) Ω

/-! ## 3. Main theorem -/

theorem main_a (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface α S)
    (σ : Measure E3) (hσ : IsRiemannianSurfaceMeasure S σ) :
    σ (charSet S) = 0 ∧
    ∀ p ∈ S, ∃ C rp : ℝ, 0 < C ∧ 0 < rp ∧ ∀ r, 0 < r → r < rp → ∀ U f,
      IsDefiningFunction S U α f → p ∈ U →
      ∫⁻ q in S ∩ ball p r, ENNReal.ofReal |Hmc f q| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry
-- (H is only defined off C(S); on C(S), σ-null, it is irrelevant. Note: `U` should be allowed to
-- shrink with `r`; a cleaner form restricts to `ball p rp ⊆ U`. Also `Hmc` is independent of sign of f.)

theorem main_b (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S U : Set E3) (f : E3 → ℝ)
    (hf : IsDefiningFunction S U α f) :
    IsBVlocSurf (S ∩ U) (nu f) ∧
    (IsW11locSurf (S ∩ U) (nu f) ↔ μH[1] (charSet S ∩ U) = 0) := by
  sorry

/-! ## 4. Section 2: reduction to a planar field -/

/-- left translation `q * p` of the Heisenberg group (affine). -/
def leftTrans (q : E3) (p : E3) : E3 := !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

lemma leftTrans_smooth (q : E3) : ContDiff ℝ ⊤ (leftTrans q) := sorry
lemma leftTrans_Xvec (q p : E3) (i : Fin 2) :
    fderiv ℝ (leftTrans q) p (Xvec i p) = Xvec i (leftTrans q p) := sorry
lemma hd_comp_leftTrans (q : E3) (f : E3 → ℝ) (i : Fin 2) (p : E3) :
    hd i (f ∘ leftTrans q) p = hd i f (leftTrans q p) := sorry
lemma Hmc_comp_leftTrans (q : E3) (f : E3 → ℝ) (p : E3) :
    Hmc (f ∘ leftTrans q) p = Hmc f (leftTrans q p) := sorry
/- also: charSet / ν equivariance, σ ↦ pushforward is again Riemannian (IsRiemannianSurfaceMeasure). -/

/-- At a characteristic point at the origin, `S` is a graph `t = g(x,y)`, `g ∈ C^{2,α}`,
`g(0)=0, ∇g(0)=0`  (implicit function theorem + `T₀S = {t=0}`). -/
lemma graph_form (α : ℝ) (S : Set E3) (hS : IsC2AlphaSurface α S) (p0 : E3) (hp : p0 ∈ charSet S) :
    ∃ (g : E2 → ℝ) (ρ : ℝ), 0 < ρ ∧ IsCkAlpha 2 α g (ball 0 ρ) ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      ∀ q : E3, ‖(!₂[q 0, q 1] : E2)‖ < ρ → (q ∈ S ↔ q 2 = g !₂[q 0, q 1]) := sorry
  -- (after translating p0 to 0; the Euclidean ball/neighbourhood is shrunk accordingly)

/-- `V = (X₁f, X₂f)` for `f = t - g`:  (2.1). -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 :=
  !₂[-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2,
     -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2]

/-- `N = V/|V|` (off the zero set). -/
def Nfield (V : E2 → E2) (z : E2) : E2 := (‖V z‖)⁻¹ • V z

lemma Vfield_C1alpha (α : ℝ) (g : E2 → ℝ) (ρ : ℝ) (hg : IsCkAlpha 2 α g (ball 0 ρ)) :
    IsCkAlpha 1 α (Vfield g) (ball 0 ρ) := sorry

lemma Vfield_zero (g) : Vfield g 0 = 0 := sorry  -- given ∇g(0)=0

/-- (2.3)  `∂x V₂ - ∂y V₁ = 1`. -/
lemma curl_Vfield (g : E2 → ℝ) (ρ) (hg : ContDiffOn ℝ 2 g (ball 0 ρ)) (z) (hz : z ∈ ball 0 ρ) :
    fderiv ℝ (fun w => Vfield g w 1) z (EuclideanSpace.single 0 1)
    - fderiv ℝ (fun w => Vfield g w 0) z (EuclideanSpace.single 1 1) = 1 := sorry

/-- (2.2) on the graph: `ν = (N₁,N₂,(xN₂-yN₁)/2)`, `H = ∂x N₁ + ∂y N₂`, `|H|² ≤ 2|DN|²`. -/
lemma Hmc_graph (g : E2 → ℝ) (z : E2) (hz : Vfield g z ≠ 0) :
    ∃ f : E3 → ℝ, (∀ q, f q = q 2 - g !₂[q 0, q 1]) ∧ True := sorry
lemma H_eq_div (g : E2 → ℝ) (z : E2) (hz : Vfield g z ≠ 0) (t : ℝ) :
    Hmc (fun q => q 2 - g !₂[q 0, q 1]) !₂[z 0, z 1, t]
      = fderiv ℝ (fun w => Nfield (Vfield g) w 0) z (EuclideanSpace.single 0 1)
      + fderiv ℝ (fun w => Nfield (Vfield g) w 1) z (EuclideanSpace.single 1 1) := sorry
lemma H_sq_le (V : E2 → E2) (z : E2) :
    (fderiv ℝ (fun w => Nfield V w 0) z (EuclideanSpace.single 0 1)
      + fderiv ℝ (fun w => Nfield V w 1) z (EuclideanSpace.single 1 1))^2
    ≤ 2 * ‖fderiv ℝ (Nfield V) z‖ ^ 2 := sorry  -- Frobenius norm; use `Matrix.frobenius`-style norm

/-! ## 5. Section 3: normal form -/

/-- Lemma 3.1. -/
lemma normal_form (α : ℝ) (hα : 0 < α) (V : E2 → E2) (Ω₀ : Set E2) (hΩ₀ : IsOpen Ω₀) (h0 : (0:E2) ∈ Ω₀)
    (hV : IsCkAlpha 1 α V Ω₀) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, fderiv ℝ (fun w => V w 1) z (EuclideanSpace.single 0 1)
              - fderiv ℝ (fun w => V w 0) z (EuclideanSpace.single 1 1) = 1) :
    ∃ (Ω : Set E2) (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : E2 ≃ₜ E2) (b : E2 → ℝ),
      IsOpen Ω ∧ (0:E2) ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      IsCkAlpha 1 α Φ Ω ∧ IsCkAlpha 1 α Φ.symm (Φ '' Ω) ∧
      (∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      IsCkAlpha 1 α b (Φ '' Ω) ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω, R (V (Φ.symm w)) = !₂[w 0, b w] := sorry

/-- (3.3) change of variables for `∫|DN|` (chain rule + `lintegral_image_eq_lintegral_abs_det_fderiv_mul`). -/
lemma DN_change_of_variables : True := sorry

/-- Projection of C(S) is contained in a `C¹` curve, hence is Lebesgue-null:
`Φ⁻¹({0}×ℝ)` is the image of a `C¹` map `ℝ → ℝ²`. -/
lemma zero_set_null (Φ : E2 → E2) (hΦ : ContDiff ℝ 1 Φ) (Ω : Set E2) :
    volume (Φ '' ({w : E2 | w 0 = 0}) ∩ Ω) = 0 := sorry  -- via `addHaar_image_eq_zero_of_det_fderiv_eq_zero`/Lipschitz-null

/-! ## 6. Section 4: pointwise bound in normal form -/

/-- Data of §4: `b ∈ C^{1,α}(Q_{r₀})`, `L`, `K`, `h(y) = b(0,y)`. -/
structure NFData (α : ℝ) (r₀ : ℝ) (b : E2 → ℝ) (L K : ℝ) : Prop where
  r0_pos : 0 < r₀
  r0_le : r₀ ≤ 1
  c1 : ContDiffOn ℝ 1 b {z | |z 0| < r₀ ∧ |z 1| < r₀}
  grad : ∀ z, |z 0| < r₀ → |z 1| < r₀ → ‖fderiv ℝ b z‖ ≤ L
  holder : ∀ z w, |z 0| < r₀ → |z 1| < r₀ → |w 0| < r₀ → |w 1| < r₀ →
    ‖fderiv ℝ b z - fderiv ℝ b w‖ ≤ K * ‖z - w‖ ^ α
  b0 : b 0 = 0

def hfun (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]
def Vnf (b : E2 → ℝ) (z : E2) : E2 := !₂[z 0, b z]

/-- Lemma 4.1. -/
lemma pointwise_bound {α r₀ L K} {b : E2 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (D : NFData α r₀ b L K) :
    ∃ C, ∀ z : E2, |z 0| < r₀ → |z 1| < r₀ → Vnf b z ≠ 0 →
      ‖fderiv ℝ (Nfield (Vnf b)) z‖ ≤
        C * (|hfun b (z 1)| + |z 0| ^ (1 + α) + |z 0| * |deriv (hfun b) (z 1)|)
          / (z 0 ^ 2 + hfun b (z 1) ^ 2) := sorry

/-- the two elementary `x`-integrals used before (4.3) -/
lemma int_arctan_bound (h r : ℝ) (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := sorry
lemma int_log (h r : ℝ) (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := sorry

/-- (4.3) -/
lemma DN_integral_le_log {α r₀ L K} {b : E2 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (D : NFData α r₀ b L K) :
    ∃ C, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in {z : E2 | |z 0| < r ∧ |z 1| < r}, ENNReal.ofReal ‖fderiv ℝ (Nfield (Vnf b)) z‖
      ≤ ENNReal.ofReal (C * (2 * Real.pi * r + 4 / α * r ^ (1 + α)
          + ∫ y in (-r)..r, |deriv (hfun b) y| * Real.log (1 + r ^ 2 / hfun b y ^ 2))) := sorry

/-! ## 7. Section 5: the logarithmic integral -/

/-- (5.2): `‖F_r‖_{L^p(-Lr,Lr)} = c_p r^{1/p}` (scaling `τ = r s`). -/
lemma Fr_Lp_norm (p L : ℝ) (hp : 1 ≤ p) (hL : 0 < L) :
    ∃ c, 0 ≤ c ∧ ∀ r, 0 < r →
      ∫ τ in (-(L*r))..(L*r), Real.log (1 + r^2/τ^2) ^ p = c ^ p * r := sorry

/-- (5.3): monotone substitution on an interval where `h' ≠ 0`
(from `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`). -/
lemma subst_monotone (h : ℝ → ℝ) (I : Set ℝ) (hI : IsOpen I) (hI' : I.OrdConnected)
    (hh : ContDiffOn ℝ 1 h I) (hne : ∀ y ∈ I, deriv h y ≠ 0) (F : ℝ → ℝ) :
    ∫⁻ y in I, ENNReal.ofReal (|deriv h y| * F (h y)) = ∫⁻ τ in h '' I, ENNReal.ofReal (F τ) := sorry

/-- Lemma 5.1. -/
lemma log_integral {α r₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : IsCkAlpha 1 α h (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry

/-- (5.4) -/
theorem DN_integral_le {α r₀ L K} {b : E2 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (D : NFData α r₀ b L K) :
    ∃ C, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in {z : E2 | |z 0| < r ∧ |z 1| < r}, ENNReal.ofReal ‖fderiv ℝ (Nfield (Vnf b)) z‖
        ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 8. Section 6: proof of (a)  (assembled from the above) -/
-- steps: (i) off C(S): H continuous, σ(S∩B(p,r)) ≤ C r²;
--        (ii) at p ∈ C(S): translate, graph, V, normal form, (2.2),(3.3),(5.4);
--        (iii) σ(C(S)) = 0 via `zero_set_null` + countable cover (`SecondCountableTopology E3`).

/-! ## 9. Section 7: BV structure -/

/-- Mollified normals `N_ε = V/(x²+b²+ε²)^{1/2}`. -/
def Neps (b : E2 → ℝ) (ε : ℝ) (z : E2) : E2 := (Real.sqrt (z 0 ^ 2 + b z ^ 2 + ε ^ 2))⁻¹ • Vnf b z

/-- Uniform bound `∫|DN_ε| ≤ C`.  NOTE: the paper's pointwise claim `|∂N_ε| ≤ |∂N|` is not literally
true (extra terms `ε²(1,b_x)/ρ³`, `ε² b_y(…)/ρ³`); one proves `|DN_ε| ≤ C·(RHS of (4.1)) + C ε²/ρ³(1+|h'|)`
and integrates in `x`: `∫ ε²/(x²+h²+ε²)^{3/2}dx ≲ 1`. -/
lemma Neps_bound {α r₀ L K} {b : E2 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (D : NFData α r₀ b L K) :
    ∃ C, ∀ ε, 0 < ε → ε ≤ 1 →
      ∫⁻ z in {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀},
        ENNReal.ofReal ‖fderiv ℝ (Neps b ε) z‖ ≤ ENNReal.ofReal C := sorry

/-! ### Standard results from the literature (axioms) -/

/-- lower semicontinuity of the total variation w.r.t. `L¹_loc` convergence [AFP, Rem. 3.5]. -/
axiom TV_lsc {m : ℕ} (u : ℕ → E2 → EuclideanSpace ℝ (Fin m)) (u₀ : E2 → EuclideanSpace ℝ (Fin m))
    (Ω : Set E2) (hΩ : IsOpen Ω) (hconv : Tendsto (fun n => ∫⁻ x in Ω, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)) :
    TV u₀ Ω ≤ liminf (fun n => TV (u n) Ω) atTop

/-- for `C¹` maps `TV u Ω = ∫_Ω |Du|` (`TV_eq_lintegral_of_C1`). -/
axiom TV_of_C1 {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) : TV u Ω = ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ

/-- Jump structure of the derivative across a line:  [AFP, §3.7–3.8].  Formulated for
`u ∈ BV(Q)` which is `C¹` off the closed set `{0}×E`, with one–sided limits `u^±` on `{0}×E`
that are traces: `Du = ∇u dx + (u⁺-u⁻)⊗e₁ ℋ¹⌞({0}×E)`.  (Measure-valued, so stated through
the weak formulation.) -/
axiom BV_derivative_formula : True  -- state concretely with distributional pairing, see §7 below.

/-- invariance of `BV_loc`, `W^{1,1}_loc` under `C¹` bi-Lipschitz diffeomorphisms [AFP, Thm 3.16]. -/
axiom BV_comp_diffeo {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω Ω' : Set E2) (Φ : E2 → E2)
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΦ' : ContDiffOn ℝ 1 (Function.invFunOn Φ Ω) (Φ '' Ω))
    (hbd1 : ∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) (hbd2 : ∃ M, ∀ z ∈ Φ '' Ω, ‖fderiv ℝ (Function.invFunOn Φ Ω) z‖ ≤ M)
    (hO : IsOpen Ω) (hΩ' : Φ '' Ω = Ω') :
    IsBVloc u Ω' → IsBVloc (u ∘ Φ) Ω
axiom W11_comp_diffeo {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω Ω' : Set E2) (Φ : E2 → E2)
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΦ' : ContDiffOn ℝ 1 (Function.invFunOn Φ Ω) (Φ '' Ω))
    (hbd1 : ∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) (hbd2 : ∃ M, ∀ z ∈ Φ '' Ω, ‖fderiv ℝ (Function.invFunOn Φ Ω) z‖ ≤ M)
    (hO : IsOpen Ω) (hΩ' : Φ '' Ω = Ω') :
    IsW11loc u Ω' → IsW11loc (u ∘ Φ) Ω

/-- Proposition 7.1 (pieces). -/
lemma N_BV {α r₀ L K} {b : E2 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (D : NFData α r₀ b L K) :
    IsBV (Nfield (Vnf b)) {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀} := sorry

/-- the one-sided limits (7.2) -/
def Npm (b : E2 → ℝ) (s : ℝ) (y : ℝ) : E2 :=
  (Real.sqrt (1 + (fderiv ℝ b !₂[0, y] (EuclideanSpace.single 0 1)) ^ 2))⁻¹ •
    !₂[s, s * fderiv ℝ b !₂[0, y] (EuclideanSpace.single 0 1)]

lemma N_trace_limit {α r₀ L K} {b : E2 → ℝ} (D : NFData α r₀ b L K) (y : ℝ) (hy : |y| < r₀)
    (hE : hfun b y = 0) :
    Tendsto (fun x : ℝ => Nfield (Vnf b) !₂[x, y]) (𝓝[>] 0) (𝓝 (Npm b 1 y)) ∧
    Tendsto (fun x : ℝ => Nfield (Vnf b) !₂[x, y]) (𝓝[<] 0) (𝓝 (Npm b (-1) y)) := sorry

/-- Proposition 7.1, weak form of (7.1): for all `φ ∈ C¹_c(Q_{r₀}; ℝ²)`,
`∫ N·∂ᵢφ = -∫ (∂_iN)·φ - ∫_E (N⁺-N⁻)·φ(0,y) δ_{i,1} dy`. -/
theorem prop71 {α r₀ L K} {b : E2 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (D : NFData α r₀ b L K)
    (φ : E2 → E2) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀}) (i : Fin 2) :
    ∫ z, inner ℝ (Nfield (Vnf b) z) (fderiv ℝ φ z (EuclideanSpace.single i 1))
      = -(∫ z, inner ℝ (fderiv ℝ (Nfield (Vnf b)) z (EuclideanSpace.single i 1)) (φ z))
        - (if i = 0 then ∫ y in {y : ℝ | |y| < r₀ ∧ hfun b y = 0},
              inner ℝ (Npm b 1 y - Npm b (-1) y) (φ !₂[0, y]) else 0) := sorry

/-- Corollary: `Ñ ∈ W^{1,1}_loc ↔ E` null (since `|N⁺-N⁻| = 2` on `E`). -/
theorem N_W11_iff {α r₀ L K} {b : E2 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (D : NFData α r₀ b L K) (r : ℝ)
    (hr : 0 < r) (hrr : r ≤ r₀) :
    IsW11loc (Nfield (Vnf b)) {z : E2 | |z 0| < r ∧ |z 1| < r} ↔
      volume {y : ℝ | |y| < r ∧ hfun b y = 0} = 0 := sorry

/-- bi-Lipschitz transfer of `ℋ¹`-nullity of `C(S)` to Lebesgue-nullity of `E`
(`LipschitzWith.hausdorffMeasure_image_le`, `μH[1] = volume` on `ℝ`). -/
lemma charSet_null_iff_E_null : True := sorry

/-! ## 10. Section 8: examples -/

def exampleG (h : ℝ → ℝ) (z : E2) : ℝ := -(z 0)^2/2 - z 0 * z 1 / 2 - ∫ s in (0:ℝ)..(z 1), h s

lemma Vfield_example (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (z : E2) :
    Vfield (exampleG h) z = !₂[z 0, z 0 + h (z 1)] := sorry

example : True := trivial  -- Example 8.1: h = 0: N = sgn(x)/√2 (1,1); H = 0 off {x=0}; ν ∈ BV \ W^{1,1}.
-- Example 8.2: E compact, empty interior, positive length ⇒ ∃ h ∈ C^∞, h ≥ 0, h⁻¹(0)=E
--   (Whitney / smooth Urysohn: `exists_contDiff_zero_iff_mem_closed`-type lemma, to be checked).
end HeisenbergCurvature
