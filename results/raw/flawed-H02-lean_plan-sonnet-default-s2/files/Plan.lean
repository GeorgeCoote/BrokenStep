import Mathlib
open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace HeisenbergCurvature

/-! ## 0. Basic objects -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := ℝ × ℝ            -- sup norm: Q_r = ball 0 r is the square (-r,r)²

def e (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- Hölder `C^{2,α}` regularity on an open set. -/
def IsC2Alpha (α : ℝ≥0) (f : R3 → ℝ) (U : Set R3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fun p => fderiv ℝ (fderiv ℝ f) p) U

/-- Horizontal vector fields `X₁ = ∂x - (y/2)∂t`, `X₂ = ∂y + (x/2)∂t`. -/
def X1 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (e 0) - p 1 / 2 * fderiv ℝ f p (e 2)
def X2 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (e 1) + p 0 / 2 * fderiv ℝ f p (e 2)

/-- `W = |∇_H f|`. -/
def W (f : R3 → ℝ) (p : R3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Horizontal unit normal `ν` as a vector of R³ (1.2). -/
def nu (f : R3 → ℝ) (p : R3) : R3 :=
  (X1 f p / W f p) • e 0 + (X2 f p / W f p) • e 1 +
  ((p 0 * (X2 f p / W f p) - p 1 * (X1 f p / W f p)) / 2) • e 2

/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` (junk value at `W = 0`). -/
def Hcurv (f : R3 → ℝ) (p : R3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- `f` is a `C^{2,α}` defining function of the surface `S` on the open set `U`. -/
structure IsDefining (α : ℝ≥0) (f : R3 → ℝ) (U : Set R3) (S : Set R3) : Prop where
  open_U : IsOpen U
  reg : IsC2Alpha α f U
  zero : S ∩ U = {p ∈ U | f p = 0}
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0

/-- `S` is an embedded `C^{2,α}` surface (no boundary): locally a regular level set. -/
def IsSurface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefining α f U S

/-- Characteristic set inside `U`, computed from a defining function. -/
def charSet (f : R3 → ℝ) (U S : Set R3) : Set R3 := {p ∈ S ∩ U | X1 f p = 0 ∧ X2 f p = 0}

/-- Intrinsic meaning: `T_pS = D_p` (independent of `f`). -/
lemma mem_charSet_iff {α} {f U S} (hf : IsDefining α f U S) {p} (hp : p ∈ S ∩ U) :
    p ∈ charSet f U S ↔
      ∀ v : R3, fderiv ℝ f p v = 0 → v 2 = p 1 / 2 * v 0 - p 0 / 2 * v 1 := by sorry
-- (ker df_p = D_p = span{X1,X2}(p).)

/-! ### Surface measure
`σ` is the area measure of a smooth Riemannian metric.  Only the *upper* comparison
`σ ≤ C·H²` locally is used, so we take it as hypothesis (Euclidean `H²` is the model case). -/
def IsAreaMeasureLike (S : Set R3) (σ : Measure R3) : Prop :=
  σ (Sᶜ) = 0 ∧ ∀ p ∈ S, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, σ.restrict U ≤ C • (μH[2]).restrict (S ∩ U)

/-! ## 1. Weak derivatives on planar domains (Mathlib has no BV / Sobolev) -/

def pd1 (u : R2 → ℝ) (p : R2) : ℝ := fderiv ℝ u p (1, 0)
def pd2 (u : R2 → ℝ) (p : R2) : ℝ := fderiv ℝ u p (0, 1)

/-- test fields `C_c^1(Ω; R²)` with `|φ| ≤ 1` -/
def IsTestField (Ω : Set R2) (φ : R2 → R2) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x, (φ x).1 ^ 2 + (φ x).2 ^ 2 ≤ 1

/-- `u ∈ BV(Ω)` (scalar): integrable with finite variation `sup ∫ u div φ`. -/
def IsBV (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ φ, IsTestField Ω φ → ∫ x in Ω, u x * (pd1 (fun y => (φ y).1) x + pd2 (fun y => (φ y).2) x) ≤ M

/-- `u ∈ W^{1,1}(Ω)`: weak gradient `g ∈ L¹`. -/
def IsW11 (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : R2 → R2, IntegrableOn g Ω ∧
    ∀ ψ : R2 → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, u x * pd1 ψ x = -∫ x in Ω, (g x).1 * ψ x) ∧
      (∫ x in Ω, u x * pd2 ψ x = -∫ x in Ω, (g x).2 * ψ x)

def IsBVloc (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  ∀ Ω' : Set R2, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsBV Ω' u
def IsW11loc (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  ∀ Ω' : Set R2, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsW11 Ω' u

/-- `C²` chart of `S` near `p`: `γ : R² → R³` injective immersion, homeomorphism onto
a relatively open piece of `S`. -/
structure Chart (S : Set R3) (p : R3) where
  dom : Set R2
  γ : R2 → R3
  open_dom : IsOpen dom
  c2 : ContDiffOn ℝ 2 γ dom
  inj : InjOn γ dom
  immersion : ∀ x ∈ dom, Function.Injective (fderiv ℝ γ x)
  img : ∃ U, IsOpen U ∧ p ∈ U ∧ γ '' dom = S ∩ U
  homeo : Topology.IsEmbedding (dom.restrict γ)

/-- `ν ∈ BV_loc(S)` : in some (equivalently every) `C²` chart. -/
def BVlocOnSurface (S : Set R3) (ν : R3 → R3) : Prop :=
  ∀ p ∈ S, ∃ c : Chart S p, ∀ i : Fin 3, IsBVloc c.dom (fun x => ν (c.γ x) i)
def W11locOnSurface (S : Set R3) (ν : R3 → R3) : Prop :=
  ∀ p ∈ S, ∃ c : Chart S p, ∀ i : Fin 3, IsW11loc c.dom (fun x => ν (c.γ x) i)

/-! ## Main theorem -/
theorem main_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set R3} (hS : IsSurface α S)
    {σ : Measure R3} (hσ : IsAreaMeasureLike S σ) {f U} (hf : IsDefining α f U S) :
    σ (charSet f U S) = 0 ∧
    ∀ p ∈ S ∩ U, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      ∫⁻ x in S ∩ closedBall p r, ‖Hcurv f x‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := by sorry

theorem main_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set R3} {f U}
    (hf : IsDefining α f U S) :
    BVlocOnSurface (S ∩ U) (nu f) ∧
    (W11locOnSurface (S ∩ U) (nu f) ↔ μH[1] (charSet f U S) = 0) := by sorry

/-! ## 2. Reduction to a planar field -/

/-- left translation `(q ∘ p)` of ℍ -/
def leftTrans (q p : R3) : R3 :=
  !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

lemma X_leftTrans (f : R3 → ℝ) (q p : R3) (hf : DifferentiableAt ℝ f (leftTrans q p)) :
    X1 (f ∘ leftTrans q) p = X1 f (leftTrans q p) ∧
    X2 (f ∘ leftTrans q) p = X2 f (leftTrans q p) := by sorry

/-- After translation and implicit function thm, near a characteristic point
`S = {t = g(x,y)}`, `g ∈ C^{2,α}`, `g(0)=0`, `∇g(0)=0`. -/
lemma graph_form {α : ℝ≥0} {S f U} (hf : IsDefining α f U S) {p} (hp : p ∈ charSet f U S) :
    ∃ (g : R2 → ℝ) (Ω : Set R2) (T : R3 → R3), IsOpen Ω ∧ (0:R2) ∈ Ω ∧
      ContDiffOn ℝ 2 g Ω ∧ (∃ K : ℝ≥0, HolderOnWith K α (fun z => fderiv ℝ (fderiv ℝ g) z) Ω) ∧
      g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧ T = leftTrans (-p) := by sorry  -- + graph statement

/-- planar field (2.1) -/
def Vfield (g : R2 → ℝ) (z : R2) : R2 := (-pd1 g z - z.2 / 2, -pd2 g z + z.1 / 2)

lemma curl_V {g : R2 → ℝ} {Ω} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ z ∈ Ω, pd1 (fun w => (Vfield g w).2) z - pd2 (fun w => (Vfield g w).1) z = 1 := by sorry
-- (symmetry of second derivatives: `ContDiffAt.isSymmSndFDerivAt`)

def Nfield (V : R2 → R2) (z : R2) : R2 := (Real.sqrt ((V z).1^2 + (V z).2^2))⁻¹ • V z

/-- `H = div N` and `|H|² ≤ 2|DN|²` on `{V ≠ 0}`, and `ν = N₁X₁+N₂X₂`. -/
lemma H_eq_div_N {g : R2 → ℝ} : True := trivial   -- statement: Hcurv (t - g) (x,y,g) = pd1N₁+pd2N₂

/-! ## 3. Normal form (Lemma 3.1) -/

structure NormalForm (V : R2 → R2) where
  Ω : Set R2
  R : R2 →L[ℝ] R2        -- orthogonal
  Φ : R2 ≃ₜ R2           -- (really an OpenPartialHomeomorph; here simplified)
  b : R2 → ℝ

lemma normal_form {V : R2 → R2} (hV : ContDiffOn ℝ 1 V (univ)) : True := trivial
/- Real statement: ∃ Ω open ∋ 0, R : orthogonal, Φ : OpenPartialHomeomorph R2 R2
   with 0 ∈ Φ.source, Φ C^{1,α}, derivatives of Φ, Φ.symm bounded,
   b C^{1,α} on Φ.target, b 0 = 0 and ∀ z ∈ Φ.target, R (V (Φ.symm z)) = (z.1, b z).
   Proof: inverse function theorem (`ContDiffAt.toOpenPartialHomeomorph`) applied to
   `(x,y) ↦ (Z₁, y)` or `(Z₁, x)`; Hölder regularity of D(Φ⁻¹) = (DΦ)⁻¹∘Φ⁻¹. -/

/-! ## 4–5. The analytic core, in normal form `V = (x, b(x,y))` -/

/-- squared-norm pieces of `N = (x,b)/√(x²+b²)` -/
def Nx (b : R2 → ℝ) (z : R2) : R2 := (z.1, b z) |> fun v => (Real.sqrt (v.1^2+v.2^2))⁻¹ • v

/-- Frobenius norm of the derivative of `N`. -/
def dN (b : R2 → ℝ) (z : R2) : ℝ :=
  Real.sqrt (pd1 (fun w => (Nx b w).1) z ^ 2 + pd2 (fun w => (Nx b w).1) z ^ 2 +
             pd1 (fun w => (Nx b w).2) z ^ 2 + pd2 (fun w => (Nx b w).2) z ^ 2)

def trace (b : R2 → ℝ) (y : ℝ) : ℝ := b (0, y)

structure NormalHyp (b : R2 → ℝ) (r₀ : ℝ) : Prop where
  r0_pos : 0 < r₀
  r0_le : r₀ ≤ 1
  c1 : ContDiffOn ℝ 1 b (ball 0 r₀)
  holder : ∃ K : ℝ≥0, ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
     HolderOnWith K α (fun z => fderiv ℝ b z) (ball 0 r₀)
  zero : b 0 = 0

/-- Lemma 4.1 (pointwise bound). -/
lemma pointwise_bound {b r₀ α} (hb : NormalHyp b r₀) :
    ∃ C : ℝ, ∀ z ∈ ball (0:R2) r₀, z ≠ 0 → (z.1 ≠ 0 ∨ trace b z.2 ≠ 0) →
      dN b z ≤ C * (|trace b z.2| + |z.1| ^ (1 + (α:ℝ)) + |z.1| * |deriv (trace b) z.2|)
                  / (z.1 ^ 2 + trace b z.2 ^ 2) := by sorry

/-- (4.3): integration in `x`. -/
lemma integral_bound_x {b r₀} (hb : NormalHyp b r₀) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in ball (0:R2) r, ENNReal.ofReal (dN b z) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + 0) +
          ∫ y in Ioo (-r) r, |deriv (trace b) y| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := by sorry
-- (the `α` in the exponent is the Hölder exponent from hb.holder; schematic.)

/-- Lemma 5.1 (logarithmic integral). Pure one-variable statement. -/
lemma log_integral {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by sorry

/-- sub-lemmas of 5.1: -/
lemma Fr_Lp_norm {p : ℝ} (hp : 1 ≤ p) : ∃ c : ℝ, ∀ r > 0, ∀ L > 0,
    (∫ τ in Ioo (-L * r) (L * r), Real.log (1 + r ^ 2 / τ ^ 2) ^ p) ≤ c ^ p * r := by sorry
-- Change of variables on monotone pieces: use `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`.

/-- (5.4): main estimate in normal form. -/
theorem DN_integral_le {b r₀} (hb : NormalHyp b r₀) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ → ∫⁻ z in ball (0:R2) r, ENNReal.ofReal (dN b z) ≤ ENNReal.ofReal (C * r) := by sorry

/-! ## 6. Proof of (a): change of variables (3.3) — Mathlib:
`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, plus `LipschitzOnWith.hausdorffMeasure_image_le`
to compare `μH[2]` on the graph with Lebesgue measure on the plane. -/

lemma sigma_graph_le {g : R2 → ℝ} {Ω} (hg : ContDiffOn ℝ 1 g Ω) (hΩ : IsOpen Ω) :
    ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ≥0, ∀ A ⊆ K, μH[2] ((fun z : R2 => (!₂[z.1, z.2, g z] : R3)) '' A) ≤ C * volume A := by sorry

lemma proj_char_null {b r₀} (hb : NormalHyp b r₀) :
    volume {z : R2 | z ∈ ball 0 r₀ ∧ z.1 = 0 ∧ trace b z.2 = 0} = 0 := by sorry   -- contained in a line

/-! ## 7. The distributional derivative of `N` (elementary replacement of AFP §3.8) -/

def Eset (b : R2 → ℝ) (r₀ : ℝ) : Set ℝ := {y | |y| < r₀ ∧ trace b y = 0}
/-- one-sided limits `N^±(y) = ±(1, b_x(0,y))/√(1+b_x(0,y)²)` -/
def Npm (b : R2 → ℝ) (s : ℝ) (y : ℝ) : R2 :=
  (s * Real.sqrt (1 + pd1 b (0,y) ^ 2)⁻¹ , s * pd1 b (0,y) * (Real.sqrt (1 + pd1 b (0,y) ^ 2))⁻¹)

lemma one_sided_limits {b r₀} (hb : NormalHyp b r₀) {y} (hy : y ∈ Eset b r₀) :
    Tendsto (Nx b) (𝓝[>] (0, y) ⊓ 𝓟 {z | z.2 = y}) (𝓝 (Npm b 1 y)) ∧
    Tendsto (Nx b) (𝓝[<] (0, y) ⊓ 𝓟 {z | z.2 = y}) (𝓝 (Npm b (-1) y)) := by sorry

/-- Proposition 7.1 in integration-by-parts form, for each component `i`:
for all `φ ∈ C¹_c(Q_{r₀})`,
`∫ N_i pd1φ = -∫ pd1N_i φ - ∫_E (N⁺_i - N⁻_i) φ(0,y) dy`, and
`∫ N_i pd2φ = -∫ pd2N_i φ`.  (Gauss–Green on `{|x|>ε}`, then `ε→0` by dominated convergence,
using integrability of `DN` from (5.4).) -/
theorem distributional_derivative {b r₀} (hb : NormalHyp b r₀) :
    IntegrableOn (fun z => dN b z) (ball 0 r₀) ∧
    ∀ (φ : R2 → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r₀ →
    (∫ z in ball (0:R2) r₀, (Nx b z).1 * pd1 φ z =
        -(∫ z in ball (0:R2) r₀, pd1 (fun w => (Nx b w).1) z * φ z)
        - ∫ y in Eset b r₀, ((Npm b 1 y).1 - (Npm b (-1) y).1) * φ (0, y)) ∧
    (∫ z in ball (0:R2) r₀, (Nx b z).1 * pd2 φ z =
        -(∫ z in ball (0:R2) r₀, pd2 (fun w => (Nx b w).1) z * φ z)) := by sorry
-- same for the second component of N.

theorem N_BV {b r₀} (hb : NormalHyp b r₀) :
    IsBV (ball 0 r₀) (fun z => (Nx b z).1) ∧ IsBV (ball 0 r₀) (fun z => (Nx b z).2) := by sorry

theorem N_W11_iff {b r₀} (hb : NormalHyp b r₀) :
    (IsW11 (ball 0 r₀) (fun z => (Nx b z).1) ∧ IsW11 (ball 0 r₀) (fun z => (Nx b z).2))
      ↔ volume (Eset b r₀) = 0 := by sorry
-- (⇐) weak gradient = classical DN; (⇒) uniqueness of weak derivative forces the jump
-- term to vanish: `∫_E (N⁺−N⁻)φ(0,y)=0 ∀φ`, |N⁺−N⁻| = 2 on E.

/-! ### Standard facts to be cited as axioms (not proved in the paper) -/

/-- BV and W^{1,1} are invariant under C¹ diffeos with bounded derivatives (AFP Thm 3.16, Ziemer 2.2.2). -/
axiom BV_comp_diffeo {Ω Ω' : Set R2} {u : R2 → ℝ} {Φ : R2 → R2} {Ψ : R2 → R2}
  (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω') (hΦΨ : Set.LeftInvOn Ψ Φ Ω)
  (hΨΦ : Set.LeftInvOn Φ Ψ Ω') (himg : Φ '' Ω = Ω') :
  (∃ M, ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M) → (∃ M, ∀ x ∈ Ω', ‖fderiv ℝ Ψ x‖ ≤ M) →
  IsBV Ω' u → IsBV Ω (u ∘ Φ)
axiom W11_comp_diffeo {Ω Ω' : Set R2} {u : R2 → ℝ} {Φ : R2 → R2} {Ψ : R2 → R2}
  (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω') (hΦΨ : Set.LeftInvOn Ψ Φ Ω)
  (hΨΦ : Set.LeftInvOn Φ Ψ Ω') (himg : Φ '' Ω = Ω') :
  (∃ M, ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M) → (∃ M, ∀ x ∈ Ω', ‖fderiv ℝ Ψ x‖ ≤ M) →
  (IsW11 Ω' u ↔ IsW11 Ω (u ∘ Φ))
-- Possibly also (if the implicit function theorem with C^{2,α} regularity is not in Mathlib):
-- `axiom implicit_function_C2alpha`.

end HeisenbergCurvature
