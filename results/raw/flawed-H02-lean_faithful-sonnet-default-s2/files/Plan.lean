import Mathlib
open MeasureTheory Set Filter Topology Metric ENNReal
noncomputable section
namespace HeisenbergCurvature

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ## 0. Basic definitions -/

/-- `C^{k,α}` on an open set: `C^k` and locally Hölder-`α` `k`-th derivative
(Hölder on compact subsets). -/
def IsCkAlpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧ ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
    ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ C * ‖x - y‖ ^ α

/-- Left-invariant fields `X₁ = ∂x - (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` (coordinates `0,1,2 = x,y,t`). -/
def e1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def e2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (e1 p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (e2 p)
/-- `W = ((X₁f)²+(X₂f)²)^{1/2}`. -/
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- Horizontal unit normal `ν` as an `E3`-valued map (formula (1.2)); junk value where `W = 0`. -/
def nu (f : E3 → ℝ) (p : E3) : E3 := (X1 f p / W f p) • e1 p + (X2 f p / W f p) • e2 p
/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefiningFunction (α : ℝ) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  open_U : IsOpen U
  reg : IsCkAlpha 2 α f U
  zero_set : S ∩ U = U ∩ f ⁻¹' {0}
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0

/-- Embedded `C^{2,α}` surface without boundary (locally a regular level set). -/
def IsC2AlphaSurface (α : ℝ) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

/-- Characteristic points: `T_pS = D_p`, with `T_pS = ker df`. -/
def charSet (S U : Set E3) (f : E3 → ℝ) : Set E3 :=
  {p ∈ S ∩ U | LinearMap.ker (fderiv ℝ f p : E3 →ₗ[ℝ] ℝ) = Submodule.span ℝ {e1 p, e2 p}}

lemma mem_charSet_iff {α} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) {p : E3}
    (hp : p ∈ S ∩ U) : p ∈ charSet S U f ↔ W f p = 0 := by
  sorry

/-- Riemannian surface measures: the only property used is that, locally, `σ` is dominated by
two–dimensional Hausdorff measure (bounded density in graph coordinates). -/
structure IsRiemannianSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop where
  restrict_S : σ Sᶜ = 0
  locally_le_hausdorff : ∀ K : Set E3, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ A ⊆ K, σ (A ∩ S) ≤ C * μH[2] (A ∩ S)
  -- (the density bounded *below* is not needed for the theorem)

/-! ### Function spaces on a planar open set (weak derivatives; not in Mathlib) -/

def IsTest (Ω : Set E2) (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def partialD (i : Fin 2) (φ : E2 → ℝ) (z : E2) : ℝ := fderiv ℝ φ z (EuclideanSpace.single i 1)

/-- `u ∈ BV_loc(Ω)`. -/
def IsBVloc (u : E2 → ℝ) (Ω : Set E2) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ φ : Fin 2 → E2 → ℝ,
    (∀ i, IsTest (interior K) (φ i)) → (∀ i z, |φ i z| ≤ 1) →
    |∫ z, u z * ∑ i, partialD i (φ i) z| ≤ M

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW11loc (u : E2 → ℝ) (Ω : Set E2) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ ∃ g : Fin 2 → E2 → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω volume) ∧
    ∀ φ, IsTest Ω φ → ∀ i, ∫ z, u z * partialD i φ z = - ∫ z, g i z * φ z

/-- A `C²` chart of `S`. -/
structure IsC2Chart (S : Set E3) (Ω : Set E2) (ψ : E2 → E3) : Prop where
  open_Ω : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  embedding : Topology.IsEmbedding (Ω.restrict ψ)
  open_in_S : ∃ O : Set E3, IsOpen O ∧ ψ '' Ω = S ∩ O

/-! ## 2. Reduction to a planar field -/

/-- `V = (X₁f, X₂f)` for `f = t - g(x,y)`, formula (2.1). -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 :=
  !₂[-(partialD 0 g z) - z 1 / 2, -(partialD 1 g z) + z 0 / 2]
def Nfield (V : E2 → E2) (z : E2) : E2 := ‖V z‖⁻¹ • V z
/-- planar divergence and Frobenius norm of the derivative -/
def divE2 (N : E2 → E2) (z : E2) : ℝ := ∑ i, fderiv ℝ N z (EuclideanSpace.single i 1) i
def frob (A : E2 →L[ℝ] E2) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A (EuclideanSpace.single j 1) i) ^ 2)

/-- Left translation `(a)·p` of `H`; affine, preserves `X₁,X₂`. -/
def leftTrans (a : E3) (p : E3) : E3 := !₂[a 0 + p 0, a 1 + p 1, a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2]

lemma leftTrans_X (a : E3) (f : E3 → ℝ) (p : E3) :
    X1 (f ∘ leftTrans a) p = X1 f (leftTrans a p) ∧ X2 (f ∘ leftTrans a) p = X2 f (leftTrans a p) := by
  sorry

/-- Local graph form at a characteristic point `0`: `t = g(x,y)`, `g(0)=0`, `∇g(0)=0`. -/
lemma graph_form {α} (hα : 0 < α) (S : Set E3) (hS : IsC2AlphaSurface α S) {p : E3}
    (hp : p ∈ S) (hchar : ∃ U f, IsDefiningFunction α S U f ∧ p ∈ charSet S U f) :
    ∃ (g : E2 → ℝ) (Ω : Set E2) , IsOpen Ω ∧ (0 : E2) ∈ Ω ∧ IsCkAlpha 2 α g Ω ∧ g 0 = 0 ∧
      fderiv ℝ g 0 = 0 ∧ ∃ (a : E3) (O : Set E3), IsOpen O ∧ 0 ∈ O ∧ leftTrans a p = 0 ∧
        (leftTrans a '' S) ∩ O = {q | q ∈ O ∧ q 2 = g !₂[q 0, q 1]} := by
  sorry

lemma V_regular {α} (hα : 0 < α) {g : E2 → ℝ} {Ω : Set E2} (hg : IsCkAlpha 2 α g Ω)
    (h0 : fderiv ℝ g 0 = 0) : IsCkAlpha 1 α (Vfield g) Ω ∧ Vfield g 0 = 0 := by sorry

/-- (2.3) -/
lemma curl_V {g : E2 → ℝ} {Ω : Set E2} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) {z : E2} (hz : z ∈ Ω) :
    partialD 0 (fun w => (Vfield g w) 1) z - partialD 1 (fun w => (Vfield g w) 0) z = 1 := by sorry

/-- (2.2) -/
lemma ν_formula (g : E2 → ℝ) (z : E2) (hV : Vfield g z ≠ 0) :
    True := trivial  -- ν = N₁X₁+N₂X₂, H = div N for f = t-g (needs `X_i f` independent of `t`)

lemma H_eq_div {g : E2 → ℝ} {Ω : Set E2} (hg : ContDiffOn ℝ 2 g Ω) (hΩ : IsOpen Ω) (z : E2) (hz : z ∈ Ω)
    (hV : Vfield g z ≠ 0) (f : E3 → ℝ) (hf : ∀ q : E3, f q = q 2 - g !₂[q 0, q 1]) (t : ℝ) :
    Hcurv f !₂[z 0, z 1, t] = divE2 (Nfield (Vfield g)) z := by sorry

lemma H_sq_le {N : E2 → E2} (z : E2) : (divE2 N z) ^ 2 ≤ 2 * frob (fderiv ℝ N z) ^ 2 := by sorry

/-- The projection of `C(S)` is `{V = 0}`; `D V(0) ≠ 0`. -/
lemma DV_ne_zero {g : E2 → ℝ} {Ω : Set E2} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) (h0 : (0:E2) ∈ Ω) :
    fderiv ℝ (Vfield g) 0 ≠ 0 := by sorry

/-! ## 3. Normal form -/

/-- Lemma 3.1. -/
lemma normal_form {α : ℝ} (hα : 0 < α) {V : E2 → E2} {Ω₀ : Set E2} (hΩ₀ : IsOpen Ω₀) (h0 : (0:E2) ∈ Ω₀)
    (hV : IsCkAlpha 1 α V Ω₀) (hV0 : V 0 = 0) (hdV : fderiv ℝ V 0 ≠ 0)
    (hcurl : ∀ z ∈ Ω₀, fderiv ℝ V z (EuclideanSpace.single 1 1) 0 - 0 = fderiv ℝ V z (EuclideanSpace.single 1 1) 0) :
    ∃ (Φ : PartialHomeomorph E2 E2) (R : E2 ≃ₗᵢ[ℝ] E2) (b : E2 → ℝ),
      (0:E2) ∈ Φ.source ∧ Φ.source ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      IsCkAlpha 1 α Φ Φ.source ∧ IsCkAlpha 1 α Φ.symm Φ.target ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      IsCkAlpha 1 α b Φ.target ∧ b 0 = 0 ∧
      ∀ w ∈ Φ.target, R (V (Φ.symm w)) = !₂[w 0, b w] := by sorry

/-- (3.3): `∫_{|z|<r}|DN| ≤ C ∫_{Q_{Λr}} |DÑ|`, from `N = Rᵀ Ñ ∘ Φ`, change of variables
(`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`) and chain rule. -/
def Q (r : ℝ) : Set E2 := {z | |z 0| < r ∧ |z 1| < r}

lemma change_of_variables_bound {Φ : PartialHomeomorph E2 E2} {R : E2 ≃ₗᵢ[ℝ] E2} {V Vt : E2 → E2}
    (hN : ∀ w ∈ Φ.target, R (V (Φ.symm w)) = Vt w) (r : ℝ) :
    ∃ Λ C : ℝ, 0 < Λ ∧ 0 < C ∧ ∀ r' ∈ Ioc (0:ℝ) r, ∫⁻ z in ball (0:E2) r', ENNReal.ofReal (frob (fderiv ℝ (Nfield V) z))
      ≤ ENNReal.ofReal C * ∫⁻ w in Q (Λ * r'), ENNReal.ofReal (frob (fderiv ℝ (Nfield Vt) w)) := by sorry

/-- `Vt = 0` iff `u=0 ∧ h(v)=0`; the projection of `C(S)` is a Lebesgue-null set
(`C¹` image of a subset of a line; `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`). -/
lemma projCharSet_null {Φ : PartialHomeomorph E2 E2} {V : E2 → E2} {R : E2 ≃ₗᵢ[ℝ] E2} {b : E2 → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb : ∀ w ∈ Φ.target, R (V (Φ.symm w)) = !₂[w 0, b w]) :
    volume {z ∈ Φ.source | V z = 0} = 0 := by sorry

/-! ## 4. Pointwise bound -/

/-- the trace `h(y) = b(0,y)` -/
def trace (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]
def Vnf (b : E2 → ℝ) (z : E2) : E2 := !₂[z 0, b z]

/-- Lemma 4.1. -/
lemma pointwise_bound {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsCkAlpha 1 α b (Q r₀)) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, Vnf b z ≠ 0 →
      frob (fderiv ℝ (Nfield (Vnf b)) z) ≤
        C * ((|trace b (z 1)| + |z 0| ^ (1 + α) + |z 0| * |deriv (trace b) (z 1)|) /
              (z 0 ^ 2 + trace b (z 1) ^ 2)) := by sorry

/-- (4.3) integrate in `x` (`∫ |x|/(x²+h²) = log(1+r²/h²)`, `∫ |h|/(x²+h²) ≤ π`). -/
lemma integral_bound_4_3 {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsCkAlpha 1 α b (Q r₀)) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫⁻ z in Q r, ENNReal.ofReal (frob (fderiv ℝ (Nfield (Vnf b)) z)) ≤
      ENNReal.ofReal (C * (r + ∫ y in (-r)..r, |deriv (trace b) y| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := by
  sorry

/-! ## 5. The logarithmic integral -/

/-- Lemma 5.1 (the key lemma). Plan: `F_r(τ) = log(1+r²/τ²)`, scaling `‖F_r‖_p = c_p r^{1/p}`,
decompose `{h' ≠ 0}` into intervals `I_j`, change of variables `τ = h(y)` on each
(`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul`, `h` monotone on `I_j`),
Hölder with `p = (1+α)/α` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`), and `|J_j| ≤ K |I_j|^{1+α}`.
NOTE: intervals touching `±r` do not have an endpoint in `Z`; at most two of them, handle them
with the `L¹` bound `c₁ r` each (paper omits this). -/
lemma log_integral {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {h : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hh : IsCkAlpha 1 α h (Set.Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2)) ≤ ENNReal.ofReal (C * r) := by
  sorry

lemma scaling_Lp (p : ℝ) (hp : 1 ≤ p) (L : ℝ) :
    ∃ c : ℝ, ∀ r > 0, ∫⁻ τ in Ioo (-(L*r)) (L*r), ENNReal.ofReal (Real.log (1 + r^2/τ^2)) ^ p
      = ENNReal.ofReal c ^ p * ENNReal.ofReal r := by sorry

/-- (5.4) -/
theorem DN_normal_form_bound {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (hb : IsCkAlpha 1 α b (Q r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫⁻ z in Q r, ENNReal.ofReal (frob (fderiv ℝ (Nfield (Vnf b)) z)) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 6. Theorem 1.1(a) -/

theorem thm_1_1_a {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2AlphaSurface α S)
    {σ : Measure E3} (hσ : IsRiemannianSurfaceMeasure S σ)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    σ (charSet S U f) = 0 ∧ ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧ ∀ r ∈ Ioo 0 rp,
      ∫⁻ q in S ∩ ball p r, ‖Hcurv f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## 7. The horizontal normal -/

/-- Prop 7.1, in terms of weak derivatives. `E = {h = 0}`. -/
def zeroSet (b : E2 → ℝ) (r₀ : ℝ) : Set ℝ := {y | |y| < r₀ ∧ trace b y = 0}

/-- one–sided limits (7.2) -/
def Npm (b : E2 → ℝ) (s : ℝ) (y : ℝ) : E2 :=
  s • (1 + (fderiv ℝ b !₂[0, y] (EuclideanSpace.single 0 1)) ^ 2).sqrt⁻¹ •
    !₂[1, fderiv ℝ b !₂[0, y] (EuclideanSpace.single 0 1)]

/-- BV part. Planned proof: either as in the paper via `N_ε = V/√(x²+b²+ε²)` and lower
semicontinuity — BUT see the correction below — or directly by Fubini + FTC on `x>0`, `x<0`
(which yields (7.1) and BV simultaneously). -/
lemma N_bounded_variation {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hb : IsCkAlpha 1 α b (Q r₀)) (hb0 : b 0 = 0) (i : Fin 2) :
    IsBVloc (fun z => Nfield (Vnf b) z i) (Q r₀) := by sorry

/-- Correction of the `ε`-estimate in Prop 7.1: the paper's claim `|∂Nε| ≤ |∂N|` is false
(`∂ₓNε = [(b - x bₓ)(b,-x) + ε²(1,bₓ)]/ρ³`). The extra term is integrable uniformly:
`∫_{Q_{r₀}} ε²/(x²+b²+ε²)^{3/2} ≤ C ∫ ε²/(h(y)²+ε²) dy ≤ 2 C r₀`. -/
lemma Neps_gradient_bound {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hb : IsCkAlpha 1 1 b (Q r₀)) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ z ∈ Q r₀, Vnf b z ≠ 0 →
      frob (fderiv ℝ (fun w => ((w 0)^2 + b w ^2 + ε^2).sqrt⁻¹ • Vnf b w) z) ≤
        frob (fderiv ℝ (Nfield (Vnf b)) z) + C * ε ^ 2 / (z 0 ^ 2 + b z ^ 2 + ε ^ 2) ^ (3/2:ℝ) := by sorry

/-- (7.1): for every test field, jump formula along `{0}×E`. -/
theorem distributional_derivative {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (hb : IsCkAlpha 1 α b (Q r₀)) (hb0 : b 0 = 0) (i j : Fin 2) (φ : E2 → ℝ)
    (hφ : IsTest (Q r₀) φ) :
    ∫ z, Nfield (Vnf b) z i * partialD j φ z =
      - ∫ z, fderiv ℝ (fun w => Nfield (Vnf b) w i) z (EuclideanSpace.single j 1) * φ z
      + (if j = 0 then ∫ y in zeroSet b r₀, (Npm b 1 y i - Npm b (-1) y i) * φ !₂[0, y] else 0) * (-1) := by
  sorry
-- (sign/normalisation to be fixed when proving; `∫ over zeroSet` is w.r.t. `volume` on ℝ = `H¹`.)

lemma Ntilde_W11_iff {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hb : IsCkAlpha 1 α b (Q r₀)) (hb0 : b 0 = 0) {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) (i : Fin 2) :
    (∀ i, IsW11loc (fun z => Nfield (Vnf b) z i) (Q r)) ↔ volume (zeroSet b r₀ ∩ Ioo (-r) r) = 0 := by sorry

/-- invariance of BV / W^{1,1} under `C¹` diffeos with bounded derivatives -/
lemma BV_comp_diffeo {u : E2 → ℝ} {Ω Ω' : Set E2} (Φ : PartialHomeomorph E2 E2) (hΩ : Ω ⊆ Φ.source)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    IsBVloc u (Φ '' Ω) → IsBVloc (u ∘ Φ) Ω := by sorry

lemma W11_comp_diffeo {u : E2 → ℝ} {Ω : Set E2} (Φ : PartialHomeomorph E2 E2) (hΩ : Ω ⊆ Φ.source)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    IsW11loc u (Φ '' Ω) ↔ IsW11loc (u ∘ Φ) Ω := by sorry

/-- Theorem 1.1(b), with `ν` read in `C²` charts. -/
theorem thm_1_1_b {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2AlphaSurface α S)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    (∀ (Ω : Set E2) (ψ : E2 → E3), IsC2Chart S Ω ψ → ψ '' Ω ⊆ U → ∀ k : Fin 3,
        IsBVloc (fun z => nu f (ψ z) k) Ω) ∧
    ((∀ (Ω : Set E2) (ψ : E2 → E3), IsC2Chart S Ω ψ → ψ '' Ω ⊆ U → ∀ k : Fin 3,
        IsW11loc (fun z => nu f (ψ z) k) Ω) ↔ μH[1] (charSet S U f) = 0) := by
  sorry

end HeisenbergCurvature
