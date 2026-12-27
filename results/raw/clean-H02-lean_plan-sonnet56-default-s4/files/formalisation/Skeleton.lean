import Mathlib

/-!
# Theorem 1.1: horizontal mean curvature and horizontal normal near characteristic points

Statement skeleton. `sorry` marks a result of the paper (or routine glue) still to be proved.
`axiom` is used only for the two standard results in the section `Literature`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Matrix ContDiff

namespace HeisenbergMC

/-! ## §0. Ambient spaces and regularity classes -/

/-- Parameter plane. The product (sup) metric makes balls into the squares `Q_r`. -/
abbrev R2 := ℝ × ℝ
/-- `ℝ³` with the Euclidean metric (used for balls and Hausdorff measure). -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

def pt (x y t : ℝ) : R3 := !₂[x, y, t]
def Q (r : ℝ) : Set R2 := Ioo (-r) r ×ˢ Ioo (-r) r

/-- Class `C^{k,α}_loc` on `U`. -/
def IsCkHolder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) W

/-! ## §1. Heisenberg calculus and surfaces -/

def X1 (p : R3) : R3 := pt 1 0 (-(p 1) / 2)
def X2 (p : R3) : R3 := pt 0 1 (p 0 / 2)
/-- `X f` is the derivative of `f` along the vector field `X`. -/
def along (X : R3 → R3) (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X p)

def Wh (f : R3 → ℝ) (p : R3) : ℝ := √(along X1 f p ^ 2 + along X2 f p ^ 2)
def n1 (f : R3 → ℝ) (p : R3) : ℝ := along X1 f p / Wh f p
def n2 (f : R3 → ℝ) (p : R3) : ℝ := along X2 f p / Wh f p
/-- Horizontal unit normal (junk value `0` on characteristic points). -/
def nu (f : R3 → ℝ) (p : R3) : R3 := n1 f p • X1 p + n2 f p • X2 p
/-- Horizontal mean curvature (junk value on characteristic points, a null set). -/
def meanCurv (f : R3 → ℝ) (p : R3) : ℝ := along X1 (n1 f) p + along X2 (n2 f) p

structure IsDefining (α : ℝ≥0) (S U : Set R3) (f : R3 → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : IsCkHolder 2 α f U
  mem_iff : ∀ p ∈ U, p ∈ S ↔ f p = 0
  regular : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

/-- Embedded surface of class `C^{2,α}` without boundary (not necessarily closed). -/
def IsSurface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

/-- Characteristic set `C(S)`. -/
def charSet (α : ℝ≥0) (S : Set R3) : Set R3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefining α S U f ∧ along X1 f p = 0 ∧ along X2 f p = 0}

/-! ### Independence of the defining function -/

theorem mem_charSet_iff {α S U f p} (hf : IsDefining α S U f) (hp : p ∈ S ∩ U) :
    p ∈ charSet α S ↔ along X1 f p = 0 ∧ along X2 f p = 0 := by sorry

theorem abs_meanCurv_eq {α S U U' f f' p} (hf : IsDefining α S U f)
    (hf' : IsDefining α S U' f') (hp : p ∈ S ∩ U ∩ U') (hc : p ∉ charSet α S) :
    |meanCurv f p| = |meanCurv f' p| := by sorry

theorem nu_eq_or_eq_neg {α S U U' f f' p} (hf : IsDefining α S U f)
    (hf' : IsDefining α S U' f') (hp : p ∈ S ∩ U ∩ U') :
    ∃ W ∈ 𝓝 p, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ q ∈ S ∩ W, q ∉ charSet α S → nu f' q = ε • nu f q := by sorry

/-! ### Left translations -/

def leftT (p q : R3) : R3 :=
  pt (p 0 + q 0) (p 1 + q 1) (p 2 + q 2 + (p 0 * q 1 - p 1 * q 0) / 2)

/-- The constant linear part of `leftT p`. -/
def leftLin (p v : R3) : R3 := pt (v 0) (v 1) (v 2 + (p 0 * v 1 - p 1 * v 0) / 2)

theorem isDefining_leftT {α S U f} (hf : IsDefining α S U f) (p : R3) :
    IsDefining α (leftT p ⁻¹' S) (leftT p ⁻¹' U) (f ∘ leftT p) := by sorry

theorem meanCurv_leftT (f : R3 → ℝ) (p q : R3) (hf : ContDiffAt ℝ 2 f (leftT p q))
    (hq : Wh f (leftT p q) ≠ 0) : meanCurv (f ∘ leftT p) q = meanCurv f (leftT p q) := by sorry

theorem nu_leftT (f : R3 → ℝ) (p q : R3) (hf : DifferentiableAt ℝ f (leftT p q)) :
    nu f (leftT p q) = leftLin p (nu (f ∘ leftT p) q) := by sorry

/-! ## §2. Planar fields and graphs -/

def dx (u : R2 → ℝ) (z : R2) : ℝ := fderiv ℝ u z (1, 0)
def dy (u : R2 → ℝ) (z : R2) : ℝ := fderiv ℝ u z (0, 1)

def N1 (V : R2 → R2) (z : R2) : ℝ := (V z).1 / √((V z).1 ^ 2 + (V z).2 ^ 2)
def N2 (V : R2 → R2) (z : R2) : ℝ := (V z).2 / √((V z).1 ^ 2 + (V z).2 ^ 2)
/-- Comparable to the Frobenius norm `|DN|`. -/
def gradNorm (V : R2 → R2) (z : R2) : ℝ :=
  |dx (N1 V) z| + |dy (N1 V) z| + |dx (N2 V) z| + |dy (N2 V) z|

/-- Parametrisation of the graph `t = g(x,y)`. -/
def Γ (g : R2 → ℝ) (z : R2) : R3 := pt z.1 z.2 (g z)
/-- Equation (2.1). -/
def Vg (g : R2 → ℝ) (z : R2) : R2 := (-dx g z - z.2 / 2, -dy g z + z.1 / 2)

/-- Normalised local model at a characteristic point. -/
structure GraphData (α : ℝ≥0) where
  g : R2 → ℝ
  Ω : Set R2
  isOpen : IsOpen Ω
  zero_mem : (0 : R2) ∈ Ω
  smooth : IsCkHolder 2 α g Ω
  g_zero : g 0 = 0
  grad_zero : fderiv ℝ g 0 = 0

/-- After translating `p` to `0`, `S` is a graph near `0`. -/
theorem exists_graphData {α S U f} (hf : IsDefining α S U f) {p : R3}
    (hp : p ∈ S ∩ U) (hc : p ∈ charSet α S) :
    ∃ G : GraphData α, ∃ W ∈ 𝓝 (0 : R3),
      (leftT p ⁻¹' S) ∩ W = (Γ G.g '' G.Ω) ∩ W ∧
      IsDefining α (leftT p ⁻¹' S) W (fun q => f (leftT p q)) := by sorry

/-- Equation (2.3). -/
theorem curl_Vg {α : ℝ≥0} (G : GraphData α) : ∀ z ∈ G.Ω,
    dx (fun w => (Vg G.g w).2) z - dy (fun w => (Vg G.g w).1) z = 1 := by sorry

/-- Equation (2.2), for any defining function `f` of the graph. -/
theorem meanCurv_graph {α S U f} (G : GraphData α) (hf : IsDefining α S U f) {z : R2}
    (hz : z ∈ G.Ω) (hU : Γ G.g z ∈ U) (hS : ∀ᶠ w in 𝓝 z, Γ G.g w ∈ S)
    (hV : Vg G.g z ≠ 0) :
    |meanCurv f (Γ G.g z)| = |dx (N1 (Vg G.g)) z + dy (N2 (Vg G.g)) z| := by sorry

/-! ## §3. Normal form -/

/-- A profile `b ∈ C^{1,α}(Q_{r₀})` with `b(0)=0`, and its constants. -/
structure Profile (α : ℝ≥0) where
  r₀ : ℝ
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  b : R2 → ℝ
  bx : R2 → ℝ
  by' : R2 → ℝ
  L : ℝ
  K : ℝ
  hasFDeriv : ∀ z ∈ Q r₀, HasFDerivAt b
    (bx z • ContinuousLinearMap.fst ℝ ℝ ℝ + by' z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  bound : ∀ z ∈ Q r₀, |bx z| ≤ L ∧ |by' z| ≤ L
  holder_x : ∀ z ∈ Q r₀, ∀ w ∈ Q r₀, |bx z - bx w| ≤ K * dist z w ^ (α : ℝ)
  holder_y : ∀ z ∈ Q r₀, ∀ w ∈ Q r₀, |by' z - by' w| ≤ K * dist z w ^ (α : ℝ)
  b_zero : b 0 = 0

namespace Profile
variable {α : ℝ≥0} (P : Profile α)
def V (z : R2) : R2 := (z.1, P.b z)
def h (y : ℝ) : ℝ := P.b (0, y)
def h' (y : ℝ) : ℝ := P.by' (0, y)
/-- The zero set of `h`, inside `(-r, r)`. -/
def E (r : ℝ) : Set ℝ := {y ∈ Ioo (-r) r | P.h y = 0}
end Profile

/-- Rotation of the plane; `c^2 + s^2 = 1`. -/
def rot (c s : ℝ) (v : R2) : R2 := (c * v.1 + s * v.2, -s * v.1 + c * v.2)

/-- Inverse function theorem with Hölder control (routine, not in Mathlib in this form). -/
theorem exists_holder_local_inverse {α : ℝ≥0} (hα : α ≤ 1) {Φ : R2 → R2} {Ω : Set R2}
    (hΩ : IsOpen Ω) (h0 : (0 : R2) ∈ Ω) (hΦ : IsCkHolder 1 α Φ Ω)
    (hD : Function.Bijective (fderiv ℝ Φ 0)) :
    ∃ e : OpenPartialHomeomorph R2 R2, (0 : R2) ∈ e.source ∧ e.source ⊆ Ω ∧
      EqOn e Φ e.source ∧ IsCkHolder 1 α e.symm e.target := by sorry

/-- Lemma 3.1. -/
structure NormalForm {α : ℝ≥0} (G : GraphData α) extends Profile α where
  c : ℝ
  s : ℝ
  rot_unit : c ^ 2 + s ^ 2 = 1
  Φ : OpenPartialHomeomorph R2 R2
  zero_mem : (0 : R2) ∈ Φ.source
  map_zero : Φ 0 = 0
  source_sub : Φ.source ⊆ G.Ω
  target_eq : Φ.target = Q r₀
  smooth : ContDiffOn ℝ 1 Φ Φ.source
  smooth_symm : ContDiffOn ℝ 1 Φ.symm Φ.target
  M : ℝ≥0
  lip : LipschitzOnWith M Φ Φ.source
  lip_symm : LipschitzOnWith M Φ.symm Φ.target
  eq : ∀ w ∈ Φ.target, rot c s (Vg G.g (Φ.symm w)) = (w.1, b w)

theorem exists_normalForm {α : ℝ≥0} (hα : α ≤ 1) (G : GraphData α) :
    Nonempty (NormalForm G) := by sorry

/-- The characteristic set in the chart is `Φ⁻¹({0} × E)`. -/
theorem NormalForm.zeros {α : ℝ≥0} {G : GraphData α} (F : NormalForm G) :
    {z ∈ F.Φ.source | Vg G.g z = 0} = F.Φ.symm '' ((fun y => (0, y)) '' F.toProfile.E F.r₀) := by
  sorry

theorem NormalForm.volume_zeros {α : ℝ≥0} {G : GraphData α} (F : NormalForm G) :
    volume {z ∈ F.Φ.source | Vg G.g z = 0} = 0 := by sorry

/-- (3.3), with squares instead of discs. -/
theorem NormalForm.transfer {α : ℝ≥0} {G : GraphData α} (F : NormalForm G) :
    ∃ C Λ : ℝ, 0 < Λ ∧ ∀ r > 0, Λ * r ≤ F.r₀ →
      Q r ⊆ F.Φ.source →
      MapsTo F.Φ (Q r) (Q (Λ * r)) ∧
      ∫⁻ z in Q r, ENNReal.ofReal (gradNorm (Vg G.g) z) ≤
        ENNReal.ofReal C * ∫⁻ w in Q (Λ * r), ENNReal.ofReal (gradNorm F.toProfile.V w) := by sorry

/-! ## §4. Pointwise bound -/

/-- Equation (4.2). -/
theorem Profile.partials {α : ℝ≥0} (P : Profile α) {z : R2} (hz : z ∈ Q P.r₀)
    (hV : P.V z ≠ 0) :
    let ρ := √(z.1 ^ 2 + P.b z ^ 2)
    dx (N1 P.V) z = (P.b z - z.1 * P.bx z) * P.b z / ρ ^ 3 ∧
    dx (N2 P.V) z = -(P.b z - z.1 * P.bx z) * z.1 / ρ ^ 3 ∧
    dy (N1 P.V) z = -(z.1 * P.by' z) * P.b z / ρ ^ 3 ∧
    dy (N2 P.V) z = (z.1 * P.by' z) * z.1 / ρ ^ 3 := by sorry

/-- Lemma 4.1. -/
theorem Profile.pointwise_bound {α : ℝ≥0} (hα : 0 < α) (P : Profile α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q P.r₀, P.V z ≠ 0 →
      gradNorm P.V z ≤
        C * (|P.h z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |P.h' z.2|)
          / (z.1 ^ 2 + P.h z.2 ^ 2) := by sorry

/-- The integrand of the logarithmic integral. It is `0` when `h y = 0` (a null set matters not). -/
def logTerm (h h' : ℝ → ℝ) (r y : ℝ) : ℝ := |h' y| * Real.log (1 + r ^ 2 / h y ^ 2)

/-- Equation (4.3). -/
theorem Profile.integrated_bound {α : ℝ≥0} (hα : 0 < α) (P : Profile α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ P.r₀ →
      ∫⁻ z in Q r, ENNReal.ofReal (gradNorm P.V z) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (2 * Real.pi * r + 4 / α * r ^ (1 + (α : ℝ)))
          + ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm P.h P.h' r y)) := by sorry

/-! ## §5. The logarithmic integral -/

/-- (5.2): scaling of the `L^p` norm of `F_r`. -/
theorem lintegral_log_pow {L r p : ℝ} (hL : 0 < L) (hr : 0 < r) (hp : 1 ≤ p) :
    ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2) ^ p)
      = ENNReal.ofReal r *
        ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p) := by sorry

theorem lintegral_log_pow_lt_top {L p : ℝ} (hL : 0 < L) (hp : 1 ≤ p) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2) ^ p) < ⊤ := by sorry

/-- (5.3) with Hölder: one interval of monotonicity touching a critical point. -/
theorem lintegral_logTerm_component {α K L r a b : ℝ} {h h' : ℝ → ℝ} (hα : 0 < α) (hK : 0 < K)
    (hL : 0 < L) (hr : 0 < r) (hab : a < b) (hsub : Ioo a b ⊆ Ioo (-r) r)
    (hd : ∀ y ∈ Ioo a b, HasDerivAt h (h' y) y) (hne : ∀ y ∈ Ioo a b, h' y ≠ 0)
    (hcont : ContinuousOn h' (Ioo a b)) (hsmall : ∀ y ∈ Ioo a b, |h' y| ≤ K * (b - a) ^ α)
    (hrange : MapsTo h (Ioo a b) (Ioo (-(L * r)) (L * r))) :
    ∫⁻ y in Ioo a b, ENNReal.ofReal (logTerm h h' r y) ≤
      (∫⁻ τ in Ioo (-(L * r)) (L * r),
          ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2) ^ ((1 + α) / α))) ^ (α / (1 + α))
        * ENNReal.ofReal (K ^ (1 / (1 + α)) * (b - a)) := by sorry

/-- Lemma 5.1. Stated with `∫⁻` so that finiteness is part of the conclusion. -/
theorem log_integral {α K r₀ : ℝ} {h h' : ℝ → ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hd : ∀ y ∈ Ioo (-r₀) r₀, HasDerivAt h (h' y) y)
    (hbd : ∃ L, ∀ y ∈ Ioo (-r₀) r₀, |h' y| ≤ L)
    (hhol : ∀ y ∈ Ioo (-r₀) r₀, ∀ z ∈ Ioo (-r₀) r₀, |h' y - h' z| ≤ K * |y - z| ^ α)
    (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm h h' r y) ≤ ENNReal.ofReal (C * r) := by sorry

/-- The hypotheses of Lemma 5.1 hold for the trace of a profile. -/
theorem Profile.log_integral_h {α : ℝ≥0} (hα : 0 < α) (P : Profile α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ P.r₀ →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm P.h P.h' r y) ≤ ENNReal.ofReal (C * r) := by sorry

/-- (5.4), the main estimate. Proved here from (4.3) and Lemma 5.1 as an interface check. -/
theorem Profile.main_estimate {α : ℝ≥0} (hα : 0 < α) (P : Profile α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ P.r₀ →
      ∫⁻ z in Q r, ENNReal.ofReal (gradNorm P.V z) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨C₁, hC₁, h1⟩ := P.integrated_bound hα
  obtain ⟨C₂, hC₂, h2⟩ := P.log_integral_h hα
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  refine ⟨C₁ * (2 * Real.pi + 4 / α + C₂), by positivity, fun r hr hr' => ?_⟩
  have hr1 : r ≤ 1 := hr'.trans P.r₀_le
  have hpow : r ^ (1 + (α : ℝ)) ≤ r := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith : (1 : ℝ) ≤ 1 + α)
  refine (h1 r hr hr').trans ?_
  refine (mul_le_mul_right (add_le_add le_rfl (h2 r hr hr')) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₁]
  apply ENNReal.ofReal_le_ofReal
  have : 4 / (α : ℝ) * r ^ (1 + (α : ℝ)) ≤ 4 / α * r :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [mul_assoc C₁]
  apply mul_le_mul_of_nonneg_left _ hC₁
  nlinarith [this]

/-! ## §6. Integrability of the curvature -/

/-- Upper bound for surface measure on a Lipschitz graph. No area formula is needed. -/
theorem hausdorff_graph_le {g : R2 → ℝ} {s : Set R2} (hs : MeasurableSet s) {M : ℝ≥0}
    (hg : LipschitzOnWith M g s) :
    ∃ C : ℝ≥0, ∀ F : R3 → ℝ≥0∞, Measurable F →
      ∫⁻ q in Γ g '' s, F q ∂μH[2] ≤ C * ∫⁻ z in s, F (Γ g z) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K (Γ g) s := by
    refine ⟨2 + M, LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
    have h1 : |z.1 - w.1| ≤ dist z w := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have h2 : |z.2 - w.2| ≤ dist z w := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have h3 : |g z - g w| ≤ M * dist z w := by
      rw [← Real.dist_eq]; exact hg.dist_le_mul z hz w hw
    have h0 : (0 : ℝ) ≤ dist z w := dist_nonneg
    have hM : (0 : ℝ) ≤ M := M.coe_nonneg
    rw [EuclideanSpace.dist_eq]
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    simp only [Fin.sum_univ_three, Γ, pt, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have e3 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at e1 e2 e3
    nlinarith [mul_nonneg hM (sq_nonneg (dist z w)), sq_nonneg (dist z w)]
  refine ⟨K ^ (2 : ℝ), fun F hF => ?_⟩
  have hΓ : AEMeasurable (Γ g) (volume.restrict s) := hK.continuousOn.aemeasurable hs
  have key : μH[2].restrict (Γ g '' s) ≤
      (K ^ (2 : ℝ) : ℝ≥0) • Measure.map (Γ g) (volume.restrict s) := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA, _root_.smul_apply,
      Measure.map_apply_of_aemeasurable hΓ hA, Measure.restrict_apply' hs]
    have : A ∩ Γ g '' s = Γ g '' (Γ g ⁻¹' A ∩ s) := by
      rw [inter_comm, ← image_inter_preimage, inter_comm]
    rw [this]
    refine ((hK.mono inter_subset_right).hausdorffMeasure_image_le (by norm_num)).trans ?_
    rw [hausdorffMeasure_prod_real, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  refine (lintegral_mono' key le_rfl).trans ?_
  rw [lintegral_smul_measure, lintegral_map' hF.aemeasurable hΓ, ENNReal.smul_def, smul_eq_mul]

/-- The estimate for the graph model at the origin. -/
theorem graph_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set R3} {f : R3 → ℝ}
    (G : GraphData α) (hf : IsDefining α S U f) (h0 : (0 : R3) ∈ U)
    (hS : ∃ W ∈ 𝓝 (0 : R3), S ∩ W = (Γ G.g '' G.Ω) ∩ W) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in S ∩ ball 0 r, ‖meanCurv f q‖ₑ ∂μH[2] ≤ ENNReal.ofReal (C * r) := by sorry

theorem charSet_null {α : ℝ≥0} (hα1 : α ≤ 1) {S : Set R3} (hS : IsSurface α S) :
    μH[2] (charSet α S) = 0 := by sorry

/-- **Theorem 1.1 (a)**, for the Euclidean surface measure. -/
theorem theorem_1_1_a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set R3) (hS : IsSurface α S) :
    μH[2] (charSet α S) = 0 ∧
    ∀ U f, IsDefining α S U f →
      LocallyIntegrableOn (meanCurv f) (S ∩ U) μH[2] ∧
      ∀ p ∈ S ∩ U, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
        ∫⁻ q in S ∩ ball p r, ‖meanCurv f q‖ₑ ∂μH[2] ≤ ENNReal.ofReal (C * r) := by sorry

/-! ### Arbitrary smooth Riemannian metrics -/

structure Metric3 where
  G : R3 → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ fun p => G p i j
  posDef : ∀ p, (G p).PosDef

/-- Area of the `G`-metric relative to Euclidean area on the level set of `f`:
`√(det G · nᵀ G⁻¹ n)`, with `n` the Euclidean unit normal. -/
def areaDensity (m : Metric3) (f : R3 → ℝ) (p : R3) : ℝ :=
  let n : Fin 3 → ℝ := fun i => ‖gradient f p‖⁻¹ * gradient f p i
  √((m.G p).det * (n ⬝ᵥ (m.G p)⁻¹ *ᵥ n))

/-- Riemannian surface measure (area formula taken as the definition, up to a constant). -/
def surfaceMeasure (m : Metric3) (f : R3 → ℝ) : Measure R3 :=
  μH[2].withDensity fun p => ENNReal.ofReal (areaDensity m f p)

theorem theorem_1_1_a_riemannian (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S U : Set R3)
    (f : R3 → ℝ) (hS : IsSurface α S) (hf : IsDefining α S U f) (m : Metric3) :
    surfaceMeasure m f (charSet α S ∩ U) = 0 ∧
    LocallyIntegrableOn (meanCurv f) (S ∩ U) (surfaceMeasure m f) ∧
    ∀ p ∈ S ∩ U, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ q in S ∩ ball p r, ‖meanCurv f q‖ₑ ∂(surfaceMeasure m f) ≤ ENNReal.ofReal (C * r) := by
  sorry

/-! ## §7. BV and W^{1,1} -/

structure IsTest (Ω : Set R2) (φ : R2 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ Ω

def MemBV (u : R2 → ℝ) (Ω : Set R2) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ, IsTest Ω φ → (∀ z, |φ z| ≤ 1) →
    |∫ z in Ω, u z * dx φ z| ≤ C ∧ |∫ z in Ω, u z * dy φ z| ≤ C

/-- `gx, gy` are the weak partial derivatives of `u` on `Ω`. -/
def HasWeakGrad (u gx gy : R2 → ℝ) (Ω : Set R2) : Prop :=
  ∀ φ, IsTest Ω φ →
    (∫ z in Ω, u z * dx φ z = -∫ z in Ω, gx z * φ z) ∧
    (∫ z in Ω, u z * dy φ z = -∫ z in Ω, gy z * φ z)

def MemW11 (u : R2 → ℝ) (Ω : Set R2) : Prop :=
  IntegrableOn u Ω ∧ ∃ gx gy, IntegrableOn gx Ω ∧ IntegrableOn gy Ω ∧ HasWeakGrad u gx gy Ω

/-- Multiplication by `C¹` functions with bounded derivative (easy from the definitions). -/
theorem MemBV.mul {u a : R2 → ℝ} {Ω : Set R2} (hΩ : IsOpen Ω) (hu : MemBV u Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (hb : ∃ C, ∀ z ∈ Ω, |a z| ≤ C ∧ ‖fderiv ℝ a z‖ ≤ C) :
    MemBV (fun z => a z * u z) Ω := by sorry

theorem MemW11.mul {u a : R2 → ℝ} {Ω : Set R2} (hΩ : IsOpen Ω) (hu : MemW11 u Ω)
    (ha : ContDiffOn ℝ 1 a Ω) (hb : ∃ C, ∀ z ∈ Ω, |a z| ≤ C ∧ ‖fderiv ℝ a z‖ ≤ C) :
    MemW11 (fun z => a z * u z) Ω := by sorry

section Literature

/-- Ambrosio–Fusco–Pallara, *Functions of BV*, Theorem 3.16 (invariance under Lipschitz
diffeomorphisms). -/
axiom memBV_comp_diffeo (Φ : OpenPartialHomeomorph R2 R2)
    (h₁ : ContDiffOn ℝ 1 Φ Φ.source) (h₂ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (b₁ : ∃ C, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ C)
    (b₂ : ∃ C, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ C)
    (u : R2 → ℝ) (hu : MemBV u Φ.target) : MemBV (u ∘ Φ) Φ.source

/-- Brezis, *Functional Analysis, Sobolev Spaces and PDE*, Proposition 9.6. -/
axiom memW11_comp_diffeo (Φ : OpenPartialHomeomorph R2 R2)
    (h₁ : ContDiffOn ℝ 1 Φ Φ.source) (h₂ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (b₁ : ∃ C, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ C)
    (b₂ : ∃ C, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ C)
    (u : R2 → ℝ) (hu : MemW11 u Φ.target) : MemW11 (u ∘ Φ) Φ.source

end Literature

/-! ### Proposition 7.1 -/

namespace Profile
variable {α : ℝ≥0} (P : Profile α)

/-- `N⁺ - N⁻` on `{0} × E`, extended by zero. -/
def jump1 (y : ℝ) : ℝ := if P.h y = 0 then 2 / √(1 + P.bx (0, y) ^ 2) else 0
def jump2 (y : ℝ) : ℝ :=
  if P.h y = 0 then 2 * P.bx (0, y) / √(1 + P.bx (0, y) ^ 2) else 0

theorem integrableOn_partials (hα : 0 < α) :
    IntegrableOn (dx (N1 P.V)) (Q P.r₀) ∧ IntegrableOn (dy (N1 P.V)) (Q P.r₀) ∧
    IntegrableOn (dx (N2 P.V)) (Q P.r₀) ∧ IntegrableOn (dy (N2 P.V)) (Q P.r₀) := by sorry

/-- (7.1), first component. -/
theorem weak_formula_N1 (hα : 0 < α) (φ : R2 → ℝ) (hφ : IsTest (Q P.r₀) φ) :
    (∫ z in Q P.r₀, N1 P.V z * dx φ z
      = -(∫ z in Q P.r₀, dx (N1 P.V) z * φ z) - ∫ y in Ioo (-P.r₀) P.r₀, P.jump1 y * φ (0, y)) ∧
    (∫ z in Q P.r₀, N1 P.V z * dy φ z = -∫ z in Q P.r₀, dy (N1 P.V) z * φ z) := by sorry

/-- (7.1), second component. -/
theorem weak_formula_N2 (hα : 0 < α) (φ : R2 → ℝ) (hφ : IsTest (Q P.r₀) φ) :
    (∫ z in Q P.r₀, N2 P.V z * dx φ z
      = -(∫ z in Q P.r₀, dx (N2 P.V) z * φ z) - ∫ y in Ioo (-P.r₀) P.r₀, P.jump2 y * φ (0, y)) ∧
    (∫ z in Q P.r₀, N2 P.V z * dy φ z = -∫ z in Q P.r₀, dy (N2 P.V) z * φ z) := by sorry

theorem memBV_N (hα : 0 < α) : MemBV (N1 P.V) (Q P.r₀) ∧ MemBV (N2 P.V) (Q P.r₀) := by sorry

/-- W^{1,1} holds exactly where the jump set is null. Needed on arbitrary open sets, not only
squares, for the "only if" direction of Theorem 1.1(b). -/
theorem memW11_N_iff (hα : 0 < α) {W : Set R2} (hW : IsOpen W) (hsub : W ⊆ Q P.r₀) :
    MemW11 (N1 P.V) W ∧ MemW11 (N2 P.V) W ↔ volume {y : ℝ | (0, y) ∈ W ∧ P.h y = 0} = 0 := by
  sorry

end Profile

/-! ### Function spaces on the surface -/

/-- A `C²` local parametrisation of `S`. -/
structure IsChart (S : Set R3) (Ω : Set R2) (ψ : R2 → R3) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  embedding : IsEmbedding (Ω.domRestrict ψ)
  image : ∃ W, IsOpen W ∧ ψ '' Ω = S ∩ W

def MemBVLoc (S M : Set R3) (u : R3 → ℝ) : Prop :=
  ∀ p ∈ M, ∃ Ω ψ, IsChart S Ω ψ ∧ p ∈ ψ '' Ω ∧ ψ '' Ω ⊆ M ∧ MemBV (u ∘ ψ) Ω

def MemW11Loc (S M : Set R3) (u : R3 → ℝ) : Prop :=
  ∀ p ∈ M, ∃ Ω ψ, IsChart S Ω ψ ∧ p ∈ ψ '' Ω ∧ ψ '' Ω ⊆ M ∧ MemW11 (u ∘ ψ) Ω

/-- Well-definedness: the choice of chart does not matter. -/
theorem MemBVLoc.chart {S M u} (h : MemBVLoc S M u) {Ω ψ} (hψ : IsChart S Ω ψ)
    (hM : ψ '' Ω ⊆ M) : ∀ z ∈ Ω, ∃ Ω' ⊆ Ω, IsOpen Ω' ∧ z ∈ Ω' ∧ MemBV (u ∘ ψ) Ω' := by sorry

theorem MemW11Loc.chart {S M u} (h : MemW11Loc S M u) {Ω ψ} (hψ : IsChart S Ω ψ)
    (hM : ψ '' Ω ⊆ M) : ∀ z ∈ Ω, ∃ Ω' ⊆ Ω, IsOpen Ω' ∧ z ∈ Ω' ∧ MemW11 (u ∘ ψ) Ω' := by sorry

/-- `ν` on a graph, in terms of the planar field. -/
theorem nu_graph (g : R2 → ℝ) (z : R2) (hg : DifferentiableAt ℝ g z) :
    let f : R3 → ℝ := fun q => q 2 - g (q 0, q 1)
    nu f (Γ g z) = pt (N1 (Vg g) z) (N2 (Vg g) z)
      ((z.1 * N2 (Vg g) z - z.2 * N1 (Vg g) z) / 2) := by sorry

/-- Theorem 1.1(b) for the graph model: the analogue of `graph_estimate`. -/
theorem graph_normal {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (G : GraphData α) :
    ∃ Ω : Set R2, IsOpen Ω ∧ (0 : R2) ∈ Ω ∧ Ω ⊆ G.Ω ∧
      MemBV (N1 (Vg G.g)) Ω ∧ MemBV (N2 (Vg G.g)) Ω ∧
      ∀ W ⊆ Ω, IsOpen W →
        (MemW11 (N1 (Vg G.g)) W ∧ MemW11 (N2 (Vg G.g)) W ↔
          μH[1] (Γ G.g '' {z ∈ W | Vg G.g z = 0}) = 0) := by sorry

/-- **Theorem 1.1 (b)**. -/
theorem theorem_1_1_b (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set R3) (hS : IsSurface α S)
    (U : Set R3) (f : R3 → ℝ) (hf : IsDefining α S U f) :
    (∀ i : Fin 3, MemBVLoc S (S ∩ U) (fun p => nu f p i)) ∧
    ((∀ i : Fin 3, MemW11Loc S (S ∩ U) (fun p => nu f p i)) ↔ μH[1] (charSet α S ∩ U) = 0) := by
  sorry

end HeisenbergMC
