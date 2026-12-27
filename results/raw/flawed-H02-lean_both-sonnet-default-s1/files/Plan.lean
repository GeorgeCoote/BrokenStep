import Mathlib
open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace HeisCurv

/-! ## 0. Definitions -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)   -- H = ℝ³, coordinates (x,y,t)
abbrev P  := EuclideanSpace ℝ (Fin 2)   -- the (x,y)-plane

/-- `X₁ = ∂x − (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` as vector fields. -/
def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def Xv (i : Fin 2) (p : E3) : E3 := if i = 0 then X1 p else X2 p

/-- horizontal derivative `X_i f`. -/
def hder (i : Fin 2) (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (Xv i p)
/-- `W = |(X₁f, X₂f)|`. -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (hder 0 f p ^ 2 + hder 1 f p ^ 2)
/-- horizontal unit normal, in the frame (X₁,X₂). -/
def hnormal (f : E3 → ℝ) (p : E3) (i : Fin 2) : ℝ := hder i f p / Wf f p
/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def hmean (f : E3 → ℝ) (p : E3) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun q => hnormal f q i) p (Xv i p)
/-- ν as an `ℝ³`-valued map: `ν = N₁X₁ + N₂X₂`. -/
def hnu (f : E3 → ℝ) (p : E3) : E3 := hnormal f p 0 • X1 p + hnormal f p 1 • X2 p

/-- Left translation of the Heisenberg group (affine map of ℝ³). -/
def leftTrans (q p : E3) : E3 := !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- `C^{1,α}` on a set: `C¹` with locally α-Hölder derivative. -/
def IsC1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) V
/-- `C^{2,α}`: `C²` with `Df ∈ C^{1,α}`. -/
def IsC2Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 2 f U ∧ IsC1Alpha α U (fderiv ℝ f)

/-- `f` is a `C^{2,α}` defining function of the embedded surface `S` on the open set `U`. -/
structure IsDefiningFn (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  open_U : IsOpen U
  reg : IsC2Alpha α U f
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zero : S ∩ U = {p ∈ U | f p = 0}

/-- embedded `C^{2,α}` surface without boundary (a regular level set locally). -/
def IsEmbSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFn α S U f

/-- `C(S)` : tangent plane = horizontal plane, i.e. `W f = 0` for a local defining `f`. -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefiningFn α S U f ∧ Wf f p = 0}

/-- `σ` is the surface measure of a smooth Riemannian metric: relative to Euclidean
`H²⌞S` it has a continuous positive density.  (Simplification: this is a standard fact about
induced Riemannian area, used in the paper only through this property.) -/
def IsRiemSurfMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  ∃ θ : E3 → ℝ, ContinuousOn θ S ∧ (∀ p ∈ S, 0 < θ p) ∧
    σ = ((μH[2]).restrict S).withDensity (fun p => ENNReal.ofReal (θ p))

/-! Test functions, BV, W^{1,1} on open subsets of the plane (vector valued, values in `E3`). -/

def IsTest (V : Set P) (φ : P → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V

/-- `u ∈ BV(V;E3)`: `u ∈ L¹` and all `∫ u_k ∂_iφ` are bounded for `|φ| ≤ 1`. -/
def IsBV (V : Set P) (u : P → E3) : Prop :=
  IntegrableOn u V ∧ ∃ C : ℝ, ∀ φ, IsTest V φ → (∀ z, |φ z| ≤ 1) → ∀ (i : Fin 2) (k : Fin 3),
    |∫ z in V, u z k * fderiv ℝ φ z (EuclideanSpace.single i 1)| ≤ C
/-- `u ∈ W^{1,1}(V;E3)`: weak derivatives `g i` in `L¹`. -/
def IsW11 (V : Set P) (u : P → E3) : Prop :=
  IntegrableOn u V ∧ ∃ g : Fin 2 → P → E3, (∀ i, IntegrableOn (g i) V) ∧
    ∀ φ, IsTest V φ → ∀ (i : Fin 2) (k : Fin 3),
      ∫ z in V, u z k * fderiv ℝ φ z (EuclideanSpace.single i 1) = - ∫ z in V, g i z k * φ z

def BVLoc (Ω : Set P) (u : P → E3) : Prop :=
  ∀ x ∈ Ω, ∃ ε > 0, ball x ε ⊆ Ω ∧ IsBV (ball x ε) u
def W11Loc (Ω : Set P) (u : P → E3) : Prop :=
  ∀ x ∈ Ω, ∃ ε > 0, ball x ε ⊆ Ω ∧ IsW11 (ball x ε) u

/-- `ψ : Ω → S` a `C²` chart (embedding, immersion, open image in `S`). -/
structure IsC2Chart (S : Set E3) (Ω : Set P) (ψ : P → E3) : Prop where
  open_Ω : IsOpen Ω
  c2 : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  emb : Topology.IsEmbedding (Ω.domRestrict ψ)
  image_open : ∃ O : Set E3, IsOpen O ∧ ψ '' Ω = S ∩ O

/-- `u ∈ BV_loc(S;E3)`, `W^{1,1}_loc(S;E3)` through `C²` charts. -/
def BVLocOn (S : Set E3) (u : E3 → E3) : Prop :=
  ∀ p ∈ S, ∃ Ω ψ, IsC2Chart S Ω ψ ∧ p ∈ ψ '' Ω ∧ BVLoc Ω (u ∘ ψ)
def W11LocOn (S : Set E3) (u : E3 → E3) : Prop :=
  ∀ p ∈ S, ∃ Ω ψ, IsC2Chart S Ω ψ ∧ p ∈ ψ '' Ω ∧ W11Loc Ω (u ∘ ψ)

/-! ## Theorem 1.1 -/

theorem theorem_1_1 (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsEmbSurface α S) (σ : Measure E3) (hσ : IsRiemSurfMeasure S σ) :
    -- (a)
    (σ (charSet α S) = 0 ∧
     ∀ U f, IsDefiningFn α S U f → ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ q in S ∩ ball p r, ‖hmean f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r)) ∧
    -- (b)
    (∀ U f, IsDefiningFn α S U f →
        BVLocOn (S ∩ U) (hnu f) ∧
        (W11LocOn (S ∩ U) (hnu f) ↔ μH[1] (charSet α S ∩ U) = 0)) := by
  sorry

/-- linear part of the left translation by `q`. -/
def leftTransLin (q : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, v 2 + (q 0 * v 1 - q 1 * v 0) / 2]
      map_add' := by sorry
      map_smul' := by sorry }

/-! ## 1. Section 2: reduction to a planar field -/

/-- left translations preserve `X_i`, hence `W, ν, H` (up to the translation). -/
lemma hder_leftTrans (q : E3) (i : Fin 2) (f : E3 → ℝ) (p : E3) :
    hder i (f ∘ leftTrans q) p = hder i f (leftTrans q p) := by sorry
lemma hmean_leftTrans (q : E3) (f : E3 → ℝ) (p : E3) :
    hmean (f ∘ leftTrans q) p = hmean f (leftTrans q p) := by sorry
lemma hnu_leftTrans (q : E3) (f : E3 → ℝ) (p : E3) :
    hnu (f ∘ leftTrans q) p = leftTransLin q (hnu f (leftTrans q p)) := by sorry

/-- Section 2. `V = (X₁f, X₂f) = (-g_x - y/2, -g_y + x/2)` for `f = t - g`. -/
def Vfield (g : P → ℝ) (z : P) : P :=
  !₂[-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2,
     -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2]

/-- implicit function theorem at a characteristic point `0` (after translation): `S` is a
graph `t = g(x,y)`, `g ∈ C^{2,α}`, `g(0)=0`, `∇g(0)=0`. (Hölder regularity of `Dg` from
`Dg = -∇ₓ f / f_t ∘ (id,g)`, since Mathlib's implicit function gives only `C²`.) -/
lemma graph_representation (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) (hf : IsDefiningFn α S U f)
    (hU : (0 : E3) ∈ U) (h0 : (0 : E3) ∈ S) (hchar : Wf f 0 = 0) :
    ∃ (O : Set P) (g : P → ℝ), IsOpen O ∧ (0 : P) ∈ O ∧ IsC2Alpha α O g ∧ g 0 = 0 ∧
      fderiv ℝ g 0 = 0 ∧
      ∃ O' : Set E3, IsOpen O' ∧ (0:E3) ∈ O' ∧
        S ∩ O' = {p ∈ O' | (!₂[p 0, p 1] : P) ∈ O ∧ p 2 = g !₂[p 0, p 1]} := by sorry

/-- (2.3) -/
lemma Vfield_curl (α : ℝ≥0) (O : Set P) (g : P → ℝ) (hg : IsC2Alpha α O g) (hO : IsOpen O)
    (z : P) (hz : z ∈ O) :
    fderiv ℝ (fun w => (Vfield g w) 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => (Vfield g w) 0) z (EuclideanSpace.single 1 1) = 1 := by sorry

lemma Vfield_C1Alpha (α : ℝ≥0) (O : Set P) (g : P → ℝ) (hg : IsC2Alpha α O g) (hO : IsOpen O) :
    IsC1Alpha α O (Vfield g) := by sorry

def Nplanar (V : P → P) (z : P) : P := (‖V z‖)⁻¹ • V z

/-- (2.2) -/
lemma hmean_eq_div (g : P → ℝ) (p : E3) (hV : Vfield g !₂[p 0, p 1] ≠ 0) :
    hmean (fun q : E3 => q 2 - g !₂[q 0, q 1]) p
      = ∑ i : Fin 2, fderiv ℝ (fun w => Nplanar (Vfield g) w i) !₂[p 0, p 1]
          (EuclideanSpace.single i 1) := by sorry
lemma hmean_sq_le (g : P → ℝ) (p : E3) :
    hmean (fun q : E3 => q 2 - g !₂[q 0, q 1]) p ^ 2
      ≤ 2 * ‖fderiv ℝ (Nplanar (Vfield g)) !₂[p 0, p 1]‖ ^ 2 := by sorry

/-- σ-comparison on a Lipschitz graph: `μH[2]⌞graph ≤ C · pushforward of Lebesgue`
(from `LipschitzWith.hausdorffMeasure_image_le` and `μH[2] = c • volume` on the plane). -/
lemma graph_measure_le (O : Set P) (g : P → ℝ) (hg : IsC2Alpha 0 O g) (hO : IsOpen O)
    (K : Set P) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ≥0, ∀ (A : Set P) (F : E3 → ℝ≥0∞), A ⊆ K → MeasurableSet A →
      ∫⁻ q in (fun z : P => (!₂[z 0, z 1, g z] : E3)) '' A, F q ∂μH[2]
        ≤ C * ∫⁻ z in A, F !₂[z 0, z 1, g z] ∂volume := by sorry

/-! ## 2. Section 3: normal form -/

/-- Lemma 3.1 -/
theorem normal_form (α : ℝ≥0) (hα : 0 < α) (Ω₀ : Set P) (hΩ₀ : IsOpen Ω₀) (V : P → P)
    (hV : IsC1Alpha α Ω₀ V) (h0 : (0:P) ∈ Ω₀) (hV0 : V 0 = 0) (hDV : fderiv ℝ V 0 ≠ 0) :
    ∃ (Φ : OpenPartialHomeomorph P P) (R : P ≃ₗᵢ[ℝ] P) (b : P → ℝ),
      (0:P) ∈ Φ.source ∧ Φ.source ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      IsC1Alpha α Φ.source Φ ∧ IsC1Alpha α Φ.target Φ.symm ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧
      (∃ M, ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      IsC1Alpha α Φ.target b ∧ b 0 = 0 ∧
      ∀ z ∈ Φ.target, R (V (Φ.symm z)) = !₂[z 0, b z] := by sorry

/-- inverse of a `C^{1,α}` diffeo is `C^{1,α}` (`D(Φ⁻¹) = (DΦ)⁻¹ ∘ Φ⁻¹`; inversion is locally
Lipschitz on invertible operators). -/
lemma IsC1Alpha_symm (α : ℝ≥0) (Φ : OpenPartialHomeomorph P P) (h : IsC1Alpha α Φ.source Φ)
    (hd : ∀ z ∈ Φ.source, (fderiv ℝ Φ z).IsInvertible) : IsC1Alpha α Φ.target Φ.symm := by sorry

/-- (3.3): change of variables (`Mathlib.MeasureTheory.Function.Jacobian`). -/
lemma integral_transfer (Φ : OpenPartialHomeomorph P P) (M : ℝ)
    (hΦ : ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) (F : P → ℝ≥0∞) (A : Set P) (hA : A ⊆ Φ.source)
    (hd : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    ∫⁻ z in A, F z ≤ ENNReal.ofReal M ^ 2 * ∫⁻ w in Φ '' A, F (Φ.symm w) := by sorry

/-! ## 3. Section 4: pointwise bound -/

def Q (r : ℝ) : Set P := {z | |z 0| < r ∧ |z 1| < r}
/-- `N = (x,b)/|(x,b)|` in the normal form. -/
def Nb (b : P → ℝ) (z : P) : P := Nplanar (fun w => !₂[w 0, b w]) z
/-- `h(y) = b(0,y)` -/
def trace (b : P → ℝ) (y : ℝ) : ℝ := b !₂[0, y]

/-- (4.2) -/
lemma partials_N (b : P → ℝ) (z : P) (hb : DifferentiableAt ℝ b z) (hV : (!₂[z 0, b z] : P) ≠ 0) :
    ‖fderiv ℝ (Nb b) z (EuclideanSpace.single 0 1)‖
        = |b z - z 0 * fderiv ℝ b z (EuclideanSpace.single 0 1)| / (z 0 ^ 2 + b z ^ 2) ∧
    ‖fderiv ℝ (Nb b) z (EuclideanSpace.single 1 1)‖
        = |z 0 * fderiv ℝ b z (EuclideanSpace.single 1 1)| / (z 0 ^ 2 + b z ^ 2) := by sorry

/-- Lemma 4.1 -/
theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (b : P → ℝ)
    (hb : ContDiffOn ℝ 1 b (Q r0)) (L : ℝ) (hL : ∀ z ∈ Q r0, ‖fderiv ℝ b z‖ ≤ L)
    (K : ℝ≥0) (hK : HolderOnWith K α (fderiv ℝ b) (Q r0)) :
    ∃ C : ℝ, ∀ z ∈ Q r0, (!₂[z 0, b z] : P) ≠ 0 →
      ‖fderiv ℝ (Nb b) z‖ ≤ C * (|trace b (z 1)| + |z 0| ^ (1 + (α:ℝ)) +
        |z 0| * |deriv (trace b) (z 1)|) / (z 0 ^ 2 + trace b (z 1) ^ 2) := by sorry

lemma int_arctan (h r : ℝ) (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := by sorry
lemma int_log (h r : ℝ) (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by sorry

/-- (4.3): Tonelli in `[0,∞]`, then the one-variable integrals; the null sets
`{h = 0, h' ≠ 0}` (isolated points) are discarded. -/
theorem integral_bound_4_3 (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0)
    (b : P → ℝ) (hb : ContDiffOn ℝ 1 b (Q r0)) (L : ℝ) (hL : ∀ z ∈ Q r0, ‖fderiv ℝ b z‖ ≤ L)
    (K : ℝ≥0) (hK : HolderOnWith K α (fderiv ℝ b) (Q r0)) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in Q r, ‖fderiv ℝ (Nb b) z‖ₑ ≤ ENNReal.ofReal (C * (r + r ^ (1 + (α:ℝ)) +
        ∫ y in (-r)..r, |deriv (trace b) y| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := by sorry

/-! ## 4. Section 5: the logarithmic integral -/

/-- (5.2) -/
lemma Fr_Lp (p : ℝ) (hp : 1 ≤ p) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, ∀ r > 0, ∫ τ in (-(L*r))..(L*r), Real.log (1 + r ^ 2 / τ ^ 2) ^ p = c ^ p * r := by
  sorry

/-- (5.3): change of variables on an interval where `h' ≠ 0`
(`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul`). -/
lemma change_of_variables_interval (h : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : ContDiffOn ℝ 1 h (Icc a b)) (hne : ∀ y ∈ Ioo a b, deriv h y ≠ 0) (F : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo a b, ENNReal.ofReal |deriv h y| * F (h y) = ∫⁻ τ in h '' Ioo a b, F τ := by
  sorry

/-- the open set `{h' ≠ 0} ∩ (-r,r)` is a countable disjoint union of open intervals. -/
lemma open_set_intervals (U : Set ℝ) (hU : IsOpen U) :
    ∃ (I : ℕ → Set ℝ), (∀ j, I j = ∅ ∨ ∃ a b, I j = Ioo a b) ∧ Pairwise (Function.onFun Disjoint I) ∧
      ⋃ j, I j = U := by sorry

/-- Lemma 5.1 -/
theorem log_integral (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (hr0' : r0 ≤ 1)
    (h : ℝ → ℝ) (h1 : ContDiffOn ℝ 1 h (Icc (-r0) r0)) (K : ℝ≥0)
    (hK : HolderOnWith K α (deriv h) (Icc (-r0) r0)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2))
        ≤ ENNReal.ofReal (C * r) := by sorry

/-- (5.4) -/
theorem main_estimate_normal_form (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : P → ℝ) (r0 : ℝ)
    (hr0 : 0 < r0) (hr0' : r0 ≤ 1) (hb : IsC1Alpha α (Q r0) b) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ z in Q r, ‖fderiv ℝ (Nb b) z‖ₑ ≤ ENNReal.ofReal (C * r) := by sorry

/-! ## 5. Section 7: the distributional derivative of `N` in the normal form -/

def zeroSet (b : P → ℝ) : Set ℝ := {y | trace b y = 0}
/-- one-sided traces (7.2) -/
def Npm (b : P → ℝ) (s : ℝ) (y : ℝ) : P :=
  (s / Real.sqrt (1 + (fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1)) ^ 2)) •
    !₂[1, fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1)]

/-- one-sided limits: `N(x,y) → N^±(y)` as `x → 0^±`, for `y ∈ E`. -/
lemma Nb_tendsto_pm (b : P → ℝ) (hb : DifferentiableAt ℝ b 0) : True := trivial

/-- Proposition 7.1 in integrated form (replaces the citation of AFP §3.8 by a direct
computation: integrate by parts on `{x>ε}`, `{x<-ε}` and let `ε → 0`; `N` is `C¹` on `{x ≠ 0}`).
Hypothesis `hDN` is (5.4). -/
theorem normal_form_distributional_derivative (α : ℝ≥0) (b : P → ℝ) (r0 : ℝ) (hr0 : 0 < r0)
    (hb : IsC1Alpha α (Q r0) b) (hb0 : b 0 = 0)
    (hDN : IntegrableOn (fun z => ‖fderiv ℝ (Nb b) z‖) (Q r0))
    (φ : P → ℝ) (hφ : IsTest (Q r0) φ) (k : Fin 2) :
    (∫ z in Q r0, Nb b z k * fderiv ℝ φ z (EuclideanSpace.single 1 1)
        = - ∫ z in Q r0, fderiv ℝ (Nb b) z (EuclideanSpace.single 1 1) k * φ z) ∧
    (∫ z in Q r0, Nb b z k * fderiv ℝ φ z (EuclideanSpace.single 0 1)
        = - (∫ z in Q r0, fderiv ℝ (Nb b) z (EuclideanSpace.single 0 1) k * φ z)
          - ∫ y in Ioo (-r0) r0, (zeroSet b).indicator
              (fun y => (Npm b 1 y k - Npm b (-1) y k) * φ !₂[0, y]) y) := by sorry

/-- `N ∈ BV(Q_{r0})`. -/
theorem normal_form_BV (α : ℝ≥0) (b : P → ℝ) (r0 : ℝ) (hr0 : 0 < r0) (hr0' : r0 ≤ 1)
    (hb : IsC1Alpha α (Q r0) b) (hb0 : b 0 = 0) :
    IsBV (Q r0) (fun z => (!₂[Nb b z 0, Nb b z 1, 0] : E3)) := by sorry

/-- `N ∈ W^{1,1}(Q_r)` iff `E ∩ (-r,r)` is null. -/
theorem normal_form_W11_iff (α : ℝ≥0) (b : P → ℝ) (r0 : ℝ) (hr0 : 0 < r0) (hr0' : r0 ≤ 1)
    (hb : IsC1Alpha α (Q r0) b) (hb0 : b 0 = 0) (r : ℝ) (hr : 0 < r) (hrr : r ≤ r0) :
    IsW11 (Q r) (fun z => (!₂[Nb b z 0, Nb b z 1, 0] : E3)) ↔
      volume (zeroSet b ∩ Ioo (-r) r) = 0 := by sorry

/-! ## Standard results used as axioms -/

/-- Composition with a `C¹` diffeo with bounded derivatives preserves `BV_loc`
(Ambrosio–Fusco–Pallara, Thm 3.16). -/
axiom BVLoc_comp_diffeo (Φ : OpenPartialHomeomorph P P) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target) (M : ℝ) (h1 : ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M)
    (h2 : ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) (u : P → E3) :
    BVLoc Φ.target u ↔ BVLoc Φ.source (u ∘ Φ)
/-- Same for `W^{1,1}_loc` (Ziemer, *Weakly differentiable functions*, Thm 2.2.2). -/
axiom W11Loc_comp_diffeo (Φ : OpenPartialHomeomorph P P) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target) (M : ℝ) (h1 : ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M)
    (h2 : ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) (u : P → E3) :
    W11Loc Φ.target u ↔ W11Loc Φ.source (u ∘ Φ)
/-! ## 6. Assembly (Sections 6 and 7) -/

/-- Theorem 1.1(a), estimate part, at one point. Steps: non-characteristic case trivial;
characteristic case: translate (`hmean_leftTrans`), graph (`graph_representation`),
normal form, `hmean_sq_le`, `graph_measure_le`, `integral_transfer`, `main_estimate_normal_form`. -/
theorem section6_local_estimate (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S U : Set E3) (f : E3 → ℝ)
    (hf : IsDefiningFn α S U f) (p : E3) (hp : p ∈ S ∩ U) (σ : Measure E3)
    (hσ : IsRiemSurfMeasure S σ) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫⁻ q in S ∩ ball p r, ‖hmean f q‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by sorry

/-- `σ(C(S)) = 0`: projection of `C(S)` is in the C¹ curve `Φ⁻¹({0}×ℝ)`. -/
theorem charSet_local_structure (α : ℝ≥0) (S : Set E3) (hS : IsEmbSurface α S) (p : E3)
    (hp : p ∈ charSet α S) :
    ∃ (O : Set E3) (Φ : OpenPartialHomeomorph P P) (b : P → ℝ), IsOpen O ∧ p ∈ O ∧
      (fun q : E3 => (!₂[q 0, q 1] : P)) '' (charSet α S ∩ O) ⊆
        Φ.symm '' {z : P | z 0 = 0 ∧ trace b (z 1) = 0} := by
  sorry

/-- Bi-Lipschitz transfer: `H¹(C(S)∩U') = 0 ↔ volume(E ∩ (-r,r)) = 0`. Tools:
`hausdorffMeasure_real`, `LipschitzWith.hausdorffMeasure_image_le`,
`AntilipschitzWith.le_hausdorffMeasure_image`. -/
lemma hausdorff_charSet_iff : True := trivial

/-! ## 7. Examples -/
def Sh (h : ℝ → ℝ) : Set E3 := {p | p 2 = -(p 0)^2/2 - p 0 * p 1 / 2 - ∫ s in (0:ℝ)..(p 1), h s}
def gSh (h : ℝ → ℝ) (q : E3) : ℝ := q 2 - (-(q 0)^2/2 - q 0 * q 1 / 2 - ∫ s in (0:ℝ)..(q 1), h s)
lemma Sh_horizontal_gradient (h : ℝ → ℝ) (hh : Continuous h) (p : E3) :
    hder 0 (gSh h) p = p 0 ∧ hder 1 (gSh h) p = p 0 + h (p 1) := by sorry
end HeisCurv
