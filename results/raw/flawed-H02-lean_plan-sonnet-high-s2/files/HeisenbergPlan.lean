import Mathlib

/-!
# Plan: horizontal mean curvature near characteristic points in the Heisenberg group

Skeleton for Theorem 1.1 of the paper.  Everything is `sorry`/`axiom` only where indicated;
the file type-checks and is meant to be the "interface" of the formalisation.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal Matrix ContDiff

noncomputable section
namespace HeisenbergCurv

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## 0. Analytic conventions -/

/-- partial derivative `∂ⱼ F` of a map on the plane -/
def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin 2) (u : E2 → F) (x : E2) : F :=
  fderiv ℝ u x (EuclideanSpace.single j 1)

/-- `C^{1,α}` on a set: `C¹` and the derivative is `α`-Hölder (on all of `A`). -/
def IsC1AlphaOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (u : E2 → F) (A : Set E2) : Prop :=
  ContDiffOn ℝ 1 u A ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ u) A

/-- `C^{2,α}` on an open set of `ℝ³` (locally Hölder second derivative). -/
def IsC2Alpha (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧
    ∀ p ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 p, V ⊆ U ∧ HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) V

/-! ## 1. The Heisenberg group, surfaces, `ν`, `H`, characteristic set -/

/-- `X₁ f = ∂ₓ f − (y/2) ∂ₜ f`, `X₂ f = ∂ᵧ f + (x/2) ∂ₜ f` (coordinates `x,y,t = p 0, p 1, p 2`). -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 0 1) - (p 1 / 2) * fderiv ℝ f p (EuclideanSpace.single 2 1)
def X2 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 1 1) + (p 0 / 2) * fderiv ℝ f p (EuclideanSpace.single 2 1)

/-- `W = ((X₁f)² + (X₂f)²)^{1/2}` -/
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- horizontal unit normal `ν = (X₁f/W) X₁ + (X₂f/W) X₂`, as a vector of `ℝ³`
(`X₁ = (1,0,-y/2)`, `X₂ = (0,1,x/2)`). -/
def hNormal (f : E3 → ℝ) (p : E3) : E3 :=
  !₂[X1 f p / W f p, X2 f p / W f p,
     (-(p 1) * (X1 f p / W f p) + p 0 * (X2 f p / W f p)) / 2]

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefining (α : ℝ≥0) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  c2alpha : IsC2Alpha α f U
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zeroSet : S ∩ U = {p ∈ U | f p = 0}

/-- embedded surface without boundary of class `C^{2,α}` -/
def IsC2AlphaSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, IsDefining α S U f ∧ p ∈ U

/-- `C(S)`: points where the horizontal gradient of a (equivalently, every) local
defining function vanishes, i.e. `T_pS = D_p`. -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ U f, IsDefining α S U f ∧ p ∈ U ∧ X1 f p = 0 ∧ X2 f p = 0}

open Classical in
/-- `|H|` as a function on `S` (independent of the choice of defining function off `C(S)`,
see `absH_eq`). -/
def absH (α : ℝ≥0) (S : Set E3) (p : E3) : ℝ :=
  if h : ∃ U f, IsDefining α S U f ∧ p ∈ U then |Hcurv h.choose_spec.choose p| else 0

/-! ### Riemannian surface measure -/

/-- Density of the area measure of a Riemannian metric `G` on a surface with
defining function `f`, relative to Euclidean Hausdorff measure `μH[2]`:
`√det G · √(⟨G⁻¹∇f,∇f⟩) / |∇f|`. -/
def surfDensity (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (f : E3 → ℝ) (p : E3) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.sqrt (G p).det *
      Real.sqrt (dotProduct (fun i => gradient f p i) ((G p)⁻¹.mulVec (fun i => gradient f p i)))
      / ‖gradient f p‖)

/-- `σ` is the surface measure induced on `S` by the smooth metric `G`. -/
def IsRiemannSurfaceMeasure (α : ℝ≥0) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (S : Set E3)
    (σ : Measure E3) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun p => G p i j)) ∧ (∀ p, (G p).PosDef) ∧
  ∀ p ∈ S, ∃ U f, IsDefining α S U f ∧ p ∈ U ∧
    σ.restrict (S ∩ U) = ((μH[2] : Measure E3).restrict (S ∩ U)).withDensity (surfDensity G f)

/-! ### Function spaces (on open subsets of the plane, then on `S` through `C²` charts) -/

def IsTestFn (Ω : Set E2) (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `u ∈ BV(Ω;F)`: `u ∈ L¹(Ω)` and the distributional derivative is a finite measure
(`⇔ |∫ u ∂ⱼφ| ≤ C‖φ‖_∞` for test functions, by Riesz). -/
def IsBV {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E2) (u : E2 → F) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ (j : Fin 2) (φ : E2 → ℝ), IsTestFn Ω φ →
    ‖∫ x in Ω, pd j φ x • u x‖ ≤ C * ⨆ x, |φ x|

/-- `u ∈ W^{1,1}(Ω;F)` (weak derivative in `L¹`) -/
def IsSobolev11 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E2) (u : E2 → F) :
    Prop :=
  IntegrableOn u Ω ∧ ∃ w : Fin 2 → E2 → F, (∀ j, IntegrableOn (w j) Ω) ∧
    ∀ (j : Fin 2) (φ : E2 → ℝ), IsTestFn Ω φ →
      ∫ x in Ω, pd j φ x • u x = - ∫ x in Ω, φ x • w j x

def LocBV {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E2) (u : E2 → F) : Prop :=
  ∀ x ∈ Ω, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsBV V u
def LocSobolev11 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E2) (u : E2 → F) :
    Prop :=
  ∀ x ∈ Ω, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsSobolev11 V u

/-- `φ : Ω → S` is a `C²` chart: a `C²` embedding onto a relatively open piece of `S`. -/
structure IsC2Chart (S : Set E3) (Ω : Set E2) (φ : E2 → E3) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 φ Ω
  inj : InjOn φ Ω
  immersion : ∀ x ∈ Ω, Function.Injective (fderiv ℝ φ x)
  embedding : ∀ V, IsOpen V → V ⊆ Ω → ∃ U' : Set E3, IsOpen U' ∧ φ '' V = S ∩ U'

/-- `BV_loc(S ∩ U; ℝ³)` / `W^{1,1}_loc(S ∩ U; ℝ³)`: in every `C²` chart. -/
def BVlocOn (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ Ω φ, IsC2Chart S Ω φ → LocBV (Ω ∩ φ ⁻¹' U) (ν ∘ φ)
def Sobolev11locOn (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ Ω φ, IsC2Chart S Ω φ → LocSobolev11 (Ω ∩ φ ⁻¹' U) (ν ∘ φ)

/-! ## THEOREM 1.1 -/

theorem theorem_1_1_a {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2AlphaSurface α S) {G : E3 → Matrix (Fin 3) (Fin 3) ℝ} {σ : Measure E3}
    (hσ : IsRiemannSurfaceMeasure α G S σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
      ∫⁻ x in S ∩ ball p r, ENNReal.ofReal (absH α S x) ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

theorem theorem_1_1_b {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S U : Set E3} {f : E3 → ℝ}
    (hf : IsDefining α S U f) :
    BVlocOn S U (hNormal f) ∧
      (Sobolev11locOn S U (hNormal f) ↔ μH[1] (charSet α S ∩ U) = 0) := by
  sorry

/-! ## 2. Reduction to a planar field -/

/-- left translation `(a₁,a₂,a₃)·(x,y,t)` -/
def lt (a : E3) (p : E3) : E3 := !₂[a 0 + p 0, a 1 + p 1, a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2]

lemma X1_comp_lt (a : E3) (f : E3 → ℝ) (p : E3) : X1 (f ∘ lt a) p = X1 f (lt a p) := sorry
lemma X2_comp_lt (a : E3) (f : E3 → ℝ) (p : E3) : X2 (f ∘ lt a) p = X2 f (lt a p) := sorry
/-- `lt a` is affine with constant linear part (so `ν` changes by a constant matrix) -/
lemma lt_affine (a : E3) : ∃ (A : E3 ≃L[ℝ] E3) (c : E3), ∀ p, lt a p = A p + c := sorry
lemma isDefining_comp_lt {α S U f} (a : E3) (h : IsDefining α S U f) :
    IsDefining α ((lt a) ⁻¹' S) ((lt a) ⁻¹' U) (f ∘ lt a) := sorry

/-- `|H|` and `charSet` do not depend on the defining function. -/
lemma absH_eq {α S U f} (h : IsDefining α S U f) {p} (hp : p ∈ U) (hW : W f p ≠ 0) :
    absH α S p = |Hcurv f p| := sorry
lemma mem_charSet_iff {α S U f} (h : IsDefining α S U f) {p} (hp : p ∈ S ∩ U) :
    p ∈ charSet α S ↔ X1 f p = 0 ∧ X2 f p = 0 := sorry
/-- two defining functions have proportional gradients; `ν` differs by a locally constant sign -/
lemma hNormal_eq_sign {α S U₁ f₁ U₂ f₂} (h₁ : IsDefining α S U₁ f₁) (h₂ : IsDefining α S U₂ f₂)
    {p} (hp : p ∈ S ∩ U₁ ∩ U₂) (hW : W f₁ p ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ q in 𝓝[S] p, hNormal f₂ q = s • hNormal f₁ q := sorry

/-- AXIOM (standard; `C^{k,α}` implicit function theorem — Mathlib only has `C^k`):
near a point with `∂ₜ f ≠ 0` the zero set is a `C^{2,α}` graph over the `(x,y)`-plane. -/
axiom implicit_graph_C2alpha {α : ℝ≥0} {f : E3 → ℝ} {U : Set E3} (hU : IsOpen U)
    (hf : IsC2Alpha α f U) {p : E3} (hp : p ∈ U) (hf0 : f p = 0)
    (ht : fderiv ℝ f p (EuclideanSpace.single 2 1) ≠ 0) :
    ∃ (D : Set E2) (g : E2 → ℝ) (W' : Set E3), IsOpen D ∧ IsOpen W' ∧ p ∈ W' ∧ W' ⊆ U ∧
      IsC1AlphaOn α (fderiv ℝ g) D ∧ ContDiffOn ℝ 2 g D ∧
      {q ∈ W' | f q = 0} = {q ∈ W' | (!₂[q 0, q 1] : E2) ∈ D ∧ q 2 = g !₂[q 0, q 1]}

/-- the planar field `V = (X₁f, X₂f)` for `f = t - g`. -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 := !₂[-(pd 0 g z) - z 1 / 2, -(pd 1 g z) + z 0 / 2]

/-- (2.3) -/
lemma Vfield_curl {g : E2 → ℝ} {A : Set E2} (hA : IsOpen A) (hg : ContDiffOn ℝ 2 g A) {z} (hz : z ∈ A) :
    pd 0 (fun w => Vfield g w 1) z - pd 1 (fun w => Vfield g w 0) z = 1 := sorry
lemma Vfield_C1alpha {α g A} (hA : IsOpen A) (hg : ContDiffOn ℝ 2 g A)
    (hgα : IsC1AlphaOn α (fderiv ℝ g) A) : IsC1AlphaOn α (Vfield g) A := sorry

/-- planar normal `N = V/|V|` and (2.2): `H = ∂ₓN₁ + ∂ᵧN₂ ` on the graph, off `{V=0}` -/
def Nplanar (V : E2 → E2) (z : E2) : E2 := (‖V z‖)⁻¹ • V z
lemma Hcurv_graph_eq_div {g : E2 → ℝ} {A : Set E2} (hA : IsOpen A) (hg : ContDiffOn ℝ 2 g A)
    {z : E2} (hz : z ∈ A) (hV : Vfield g z ≠ 0) (t : ℝ) :
    Hcurv (fun q => q 2 - g !₂[q 0, q 1]) !₂[z 0, z 1, t] =
      pd 0 (fun w => Nplanar (Vfield g) w 0) z + pd 1 (fun w => Nplanar (Vfield g) w 1) z := sorry
lemma hNormal_graph_eq {g : E2 → ℝ} (z : E2) (t : ℝ) :
    hNormal (fun q => q 2 - g !₂[q 0, q 1]) !₂[z 0, z 1, t] =
      !₂[Nplanar (Vfield g) z 0, Nplanar (Vfield g) z 1,
         (-(z 1) * Nplanar (Vfield g) z 0 + z 0 * Nplanar (Vfield g) z 1) / 2] := sorry
/-- `(x,y,g) ∈ C(S) ⇔ V(x,y) = 0` -/
lemma char_iff_V_zero {g : E2 → ℝ} (z : E2) (t : ℝ) :
    (X1 (fun q => q 2 - g !₂[q 0, q 1]) !₂[z 0, z 1, t] = 0 ∧
     X2 (fun q => q 2 - g !₂[q 0, q 1]) !₂[z 0, z 1, t] = 0) ↔ Vfield g z = 0 := sorry

/-! ## 3. Normal form (Lemma 3.1) -/

theorem normal_form {α : ℝ≥0} {V : E2 → E2} {A : Set E2} (hA : A ∈ 𝓝 (0 : E2))
    (hV : IsC1AlphaOn α V A) (hV0 : V 0 = 0)
    (hdiv : ∀ z ∈ A, pd 0 (fun w => V w 1) z - pd 1 (fun w => V w 0) z = 1) :
    ∃ (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : OpenPartialHomeomorph E2 E2) (b : E2 → ℝ),
      (0 : E2) ∈ Φ.source ∧ Φ.source ⊆ A ∧ Φ 0 = 0 ∧
      IsC1AlphaOn α Φ Φ.source ∧ IsC1AlphaOn α Φ.symm Φ.target ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ q ∈ Φ.target, ‖fderiv ℝ Φ.symm q‖ ≤ M) ∧
      IsC1AlphaOn α b Φ.target ∧ b 0 = 0 ∧
      ∀ q ∈ Φ.target, R (V (Φ.symm q)) = !₂[q 0, b q] := sorry

/-- inverse of a `C^{1,α}` diffeo is `C^{1,α}` (used inside `normal_form`; Hölder calculus) -/
lemma isC1AlphaOn_symm {α} (Φ : OpenPartialHomeomorph E2 E2) (h : IsC1AlphaOn α Φ Φ.source)
    (hinv : ∀ z ∈ Φ.source, (fderiv ℝ Φ z).IsInvertible) : IsC1AlphaOn α Φ.symm Φ.target := sorry

/-! ## 4. The pointwise bound -/

/-- normal-form field `V = (x, b(x,y))`, `N = V/|V|`, and the Frobenius norm `|DN|` -/
def Vnf (b : E2 → ℝ) (p : E2) : E2 := !₂[p 0, b p]
def Nnf (b : E2 → ℝ) : E2 → E2 := Nplanar (Vnf b)
def DNnorm (b : E2 → ℝ) (p : E2) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (pd j (fun w => Nnf b w i) p) ^ 2)

def sqr (r : ℝ) : Set E2 := {p | |p 0| < r ∧ |p 1| < r}      -- `Q_r`
def csqr (r : ℝ) : Set E2 := {p | |p 0| ≤ r ∧ |p 1| ≤ r}
/-- trace `h(y) = b(0,y)` and its zero set `E` -/
def trace (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]
def zeroSet (b : E2 → ℝ) (r : ℝ) : Set ℝ := {y | |y| < r ∧ trace b y = 0}

/-- Lemma 4.1 -/
theorem pointwise_bound {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1AlphaOn α b (csqr r₀)) :
    ∃ C : ℝ, ∀ p ∈ sqr r₀, Vnf b p ≠ 0 →
      DNnorm b p ≤ C * (|trace b (p 1)| + |p 0| ^ ((1 : ℝ) + α) +
          |p 0| * |pd 1 b !₂[0, p 1]|) / (p 0 ^ 2 + trace b (p 1) ^ 2) := sorry

/-- (4.3), after integrating in `x` -/
theorem DN_integral_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hb : IsC1AlphaOn α b (csqr r₀)) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ p in sqr r, ENNReal.ofReal (DNnorm b p) ≤
        ENNReal.ofReal (C * (r + ∫ y in (-r)..r,
          |pd 1 b !₂[0, y]| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := sorry

/-! ## 5. The logarithmic integral (Lemma 5.1) -/

def Flog (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (5.2): scaling of `L^p` norms -/
lemma Flog_Lp {p : ℝ} (hp : 1 ≤ p) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, ∀ r > 0, (∫ τ in (-(L * r))..(L * r), Flog r τ ^ p) ^ (1 / p) = c * r ^ (1 / p) := sorry

/-- change of variables on one monotonicity interval (Mathlib: `integral_image_eq_integral_abs_deriv_smul`) -/
lemma piece_substitution {h h' : ℝ → ℝ} {a b r : ℝ}
    (hd : ∀ y ∈ Ioo a b, HasDerivAt h (h' y) y) (hinj : InjOn h (Ioo a b)) :
    ∫ y in Ioo a b, |h' y| * Flog r (h y) = ∫ τ in h '' Ioo a b, Flog r τ := sorry

/-- Hölder step on a piece whose derivative vanishes at an endpoint:
`∫_{J} F_r ≤ c_p r^{1/p} |J|^{1/(1+α)}`, `|J| ≤ K |I|^{1+α}`. -/
lemma piece_bound {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (L K : ℝ) :
    ∃ c : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ J : Set ℝ, J ⊆ Icc (-(L * r)) (L * r) → MeasurableSet J →
      ∫ τ in J, Flog r τ ≤ c * r ^ (α / (1 + α : ℝ)) * (volume J).toReal ^ (1 / (1 + α : ℝ)) := sorry

theorem log_integral_bound {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) {h h' : ℝ → ℝ} (h0 : h 0 = 0)
    (hd : ∀ y ∈ Icc (-r₀) r₀, HasDerivWithinAt h (h' y) (Icc (-r₀) r₀) y)
    (hH : ∃ K : ℝ≥0, HolderOnWith K α h' (Icc (-r₀) r₀)) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫ y in (-r)..r, |h' y| * Flog r (h y) ≤ C * r := sorry

/-- (5.4): the key estimate in the normal form -/
theorem normal_form_estimate {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (hb : IsC1AlphaOn α b (csqr r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫⁻ p in sqr r, ENNReal.ofReal (DNnorm b p) ≤ ENNReal.ofReal (C * r) :=
  sorry

/-! ## 6. Proof of (a): measure comparison + assembly -/

/-- Only Lipschitz-ness is needed (no area formula): for `Γ(z) = (z, g z)` Lipschitz,
`μH[2]⌞Γ(D) ≤ M² · Γ_*(μH[2]⌞D)` -/
def graphMap (g : E2 → ℝ) (z : E2) : E3 := !₂[z 0, z 1, g z]
lemma graph_hausdorff_le {g : E2 → ℝ} {M : ℝ≥0} {D : Set E2}
    (hg : LipschitzOnWith M (graphMap g) D) :
    (μH[2] : Measure E3).restrict (graphMap g '' D) ≤
      (M : ℝ≥0∞) ^ 2 • Measure.map (graphMap g) ((μH[2] : Measure E2).restrict D) := sorry
lemma hausdorff_two_eq_volume : ∃ c : ℝ≥0, (μH[2] : Measure E2) = c • volume := sorry
/-- area of a Lipschitz graph piece is `≤ C r²` (case `p ∉ C(S)`) -/
lemma area_ball_le {α S p σ G} (hS : IsC2AlphaSurface α S) (hσ : IsRiemannSurfaceMeasure α G S σ)
    (hp : p ∈ S) : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀, σ (S ∩ ball p r) ≤ ENNReal.ofReal (C * r ^ 2) :=
  sorry
/-- the density of `σ` is locally bounded above, so `σ ≪ μH[2]⌞S` with bounded density -/
lemma surfDensity_locally_bounded {α G S σ} (hσ : IsRiemannSurfaceMeasure α G S σ) {p} (hp : p ∈ S) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 p, σ.restrict (S ∩ U) ≤ C • (μH[2] : Measure E3).restrict (S ∩ U) := sorry

/-- Local step at a characteristic point (after left translation, graph + normal form + (3.3), (5.4)):
`∫_{S∩B(0,r)} |H| dσ ≤ C r`. -/
theorem local_estimate_char_point {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3}
    (hS : IsC2AlphaSurface α S) {G σ} (hσ : IsRiemannSurfaceMeasure α G S σ) {p : E3}
    (hp : p ∈ charSet α S) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
      ∫⁻ x in S ∩ ball p r, ENNReal.ofReal (absH α S x) ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- planar projection of `C(S)` is `Φ⁻¹({0} × E)`, contained in a `C¹` curve, hence null -/
lemma charSet_projection_null {α : ℝ≥0} {V : E2 → E2} {Φ : OpenPartialHomeomorph E2 E2}
    {R : E2 ≃ₗᵢ[ℝ] E2} {b : E2 → ℝ} (hΦ : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hVb : ∀ q ∈ Φ.target, R (V (Φ.symm q)) = !₂[q 0, b q]) :
    volume {z ∈ Φ.source | V z = 0} = 0 := sorry   -- uses `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`

/-! ## 7. The horizontal normal -/

/-- the one–sided limits `N^±(y) = ± (1, b_x(0,y)) / (1 + b_x(0,y)²)^{1/2}` (7.2) -/
def Npm (b : E2 → ℝ) (s : ℝ) (y : ℝ) : E2 :=
  (s / Real.sqrt (1 + pd 0 b !₂[0, y] ^ 2)) • !₂[1, pd 0 b !₂[0, y]]

/-- slice lemma: for each `y`, `x ↦ N(x,y)` is `C¹` on `(0,r₀)` and `(-r₀,0)`, has limits
`N^±(y)` at `0^±` if `y ∈ E` (and `N(0,y)` if `y ∉ E`). -/
lemma Nnf_onesided_limit {α b r₀} (hb : IsC1AlphaOn α b (csqr r₀)) {y : ℝ} (hy : |y| < r₀)
    (hE : trace b y = 0) :
    Tendsto (fun x : ℝ => Nnf b !₂[x, y]) (𝓝[>] 0) (𝓝 (Npm b 1 y)) ∧
    Tendsto (fun x : ℝ => Nnf b !₂[x, y]) (𝓝[<] 0) (𝓝 (Npm b (-1) y)) := sorry

/-- ε-regularisation -/
def Neps (b : E2 → ℝ) (ε : ℝ) (p : E2) : E2 := (Real.sqrt (p 0 ^ 2 + b p ^ 2 + ε ^ 2))⁻¹ • Vnf b p

/-- CORRECTED version of the paper's "`|∂Nε| ≤ |∂N|`", which is false (take `b = x`: `∂N = 0`
but `∂Nε ≠ 0`).  The correct estimate carries an extra term `ε²/(x²+ε²)^{3/2}`, whose
`x`-integral is `≤ 2` uniformly in `ε`: -/
lemma Neps_deriv_bound {α b r₀ L} (hb : IsC1AlphaOn α b (csqr r₀)) {p : E2} (hp : p ∈ sqr r₀)
    (hL : ∀ q ∈ csqr r₀, ‖fderiv ℝ b q‖ ≤ L) {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (∑ i, ∑ j, (pd j (fun w => Neps b ε w i) p) ^ 2) ≤
      DNnorm b p + 2 * (1 + L) * ε ^ 2 / (p 0 ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := sorry
lemma integral_eps_kernel (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∫ x in (-r)..r, ε ^ 2 / (x ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) ≤ 2 := sorry

/-- total variation is lower semicontinuous (with our definition of `IsBV` this is a one-line
argument: pass to the limit in `|∫ Nε ∂ⱼφ| = |∫ ∂ⱼNε φ| ≤ C‖φ‖∞`). -/
lemma isBV_of_L1_limit {Ω : Set E2} (hΩ : IsOpen Ω) {u : E2 → E2} {uε : ℕ → E2 → E2}
    (hC1 : ∀ n, ContDiffOn ℝ 1 (uε n) Ω)
    (hlim : Tendsto (fun n => ∫⁻ x in Ω, ‖uε n x - u x‖ₑ) atTop (𝓝 0))
    (hint : IntegrableOn u Ω)
    (C : ℝ) (hC : ∀ n, ∫ x in Ω, ‖fderiv ℝ (uε n) x‖ ≤ C) : IsBV Ω u := sorry

/-- Proposition 7.1: `N ∈ BV(Q_{r₀})` and `DN = (classical) dx dy + (N⁺ - N⁻) ⊗ e₁ H¹⌞({0}×E)`,
written as an integration-by-parts identity (this avoids the AFP trace theory: slice in `x`,
Fubini, 1-D FTC on `(0,r₀)` and `(-r₀,0)` using the one-sided limits). -/
theorem prop_7_1 {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (hb : IsC1AlphaOn α b (csqr r₀)) (hb0 : b 0 = 0) :
    IsBV (sqr r₀) (Nnf b) ∧
    ∀ (i : Fin 2) (φ : E2 → ℝ), IsTestFn (sqr r₀) φ →
      (∫ p in sqr r₀, pd 0 φ p * Nnf b p i =
          - (∫ p in sqr r₀, φ p * pd 0 (fun w => Nnf b w i) p)
          - ∫ y in zeroSet b r₀, φ !₂[0, y] * (Npm b 1 y i - Npm b (-1) y i)) ∧
      (∫ p in sqr r₀, pd 1 φ p * Nnf b p i = - ∫ p in sqr r₀, φ p * pd 1 (fun w => Nnf b w i) p) := sorry

/-- `N ∈ W^{1,1}(Q_r)` iff `E ∩ (-r,r)` is Lebesgue-null (`|N⁺-N⁻| = 2` on `E`;
"only if" by testing with `φ(x,y) = χ_δ(x)ψ(y)`, `δ → 0`) -/
theorem sobolev_iff_null {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (hb : IsC1AlphaOn α b (csqr r₀)) (hb0 : b 0 = 0) {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
    IsSobolev11 (sqr r) (Nnf b) ↔ volume (zeroSet b r) = 0 := sorry

/-! ### Standard results used as axioms (not in Mathlib) -/

/-- `C¹` diffeomorphisms with bounded derivatives in both directions preserve `BV` and `W^{1,1}`
(Ambrosio–Fusco–Pallara Thm 3.16; Ziemer Thm 2.2.2).  The paper only needs `C^{1,α}`. -/
structure BiLipC1 (Ω Ω' : Set E2) (Φ Ψ : E2 → E2) : Prop where
  isOpen : IsOpen Ω
  isOpen' : IsOpen Ω'
  mapsTo : MapsTo Φ Ω Ω'
  mapsTo' : MapsTo Ψ Ω' Ω
  left : LeftInvOn Ψ Φ Ω
  right : RightInvOn Ψ Φ Ω'
  c1 : ContDiffOn ℝ 1 Φ Ω
  c1' : ContDiffOn ℝ 1 Ψ Ω'
  bdd : ∃ M, (∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M) ∧ ∀ y ∈ Ω', ‖fderiv ℝ Ψ y‖ ≤ M

axiom isBV_comp_diffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' Φ Ψ}
    (h : BiLipC1 Ω Ω' Φ Ψ) {u : E2 → F} : IsBV Ω' u ↔ IsBV Ω (u ∘ Φ)
axiom isSobolev11_comp_diffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' Φ Ψ}
    (h : BiLipC1 Ω Ω' Φ Ψ) {u : E2 → F} : IsSobolev11 Ω' u ↔ IsSobolev11 Ω (u ∘ Φ)

/-- multiplication by a `C¹` function with bounded derivative (to handle the third component
`(xN₂ - yN₁)/2` of `ν`); elementary: `∫ m u ∂φ = ∫ u ∂(mφ) - ∫ u φ ∂m`. -/
lemma isBV_smul {Ω : Set E2} {u : E2 → E2} {m : E2 → ℝ} (hm : ContDiff ℝ 1 m)
    (hb : ∀ x ∈ Ω, ‖m x‖ ≤ 1 ∧ ‖fderiv ℝ m x‖ ≤ 1) (hu : IsBV Ω u) : IsBV Ω (fun x => m x • u x) :=
  sorry

/-! ## 8. Proof of (b): chart invariance and assembly -/

/-- the transition map `φ₂⁻¹ ∘ φ₁` of two `C²` charts is a local `C²` diffeo
(inverse function theorem + `immersion` + `embedding`) -/
lemma chart_transition {S : Set E3} {Ω₁ Ω₂ φ₁ φ₂}
    (h₁ : IsC2Chart S Ω₁ φ₁) (h₂ : IsC2Chart S Ω₂ φ₂) {x₁ x₂} (hx₁ : x₁ ∈ Ω₁) (hx₂ : x₂ ∈ Ω₂)
    (hx : φ₁ x₁ = φ₂ x₂) :
    ∃ (T T' : E2 → E2) (V₁ V₂ : Set E2), x₁ ∈ V₁ ∧ x₂ ∈ V₂ ∧ BiLipC1 V₁ V₂ T T' ∧
      ContDiffOn ℝ 2 T V₁ ∧ ∀ z ∈ V₁, φ₂ (T z) = φ₁ z := sorry

/-- locality of the two function-space conditions (Lindelöf / countable cover of `C(S) ∩ U`) -/
lemma BVlocOn_of_local {S U : Set E3} {ν : E3 → E3} (hU : IsOpen U)
    (h : ∀ p ∈ S ∩ U, ∃ V, IsOpen V ∧ p ∈ V ∧ BVlocOn S V ν) : BVlocOn S U ν := sorry
lemma Sobolev11locOn_of_local {S U : Set E3} {ν : E3 → E3} (hU : IsOpen U)
    (h : ∀ p ∈ S ∩ U, ∃ V, IsOpen V ∧ p ∈ V ∧ Sobolev11locOn S V ν) : Sobolev11locOn S U ν := sorry
lemma hausdorff_null_of_local {A U : Set E3} (hU : IsOpen U)
    (h : ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧ μH[1] (A ∩ V) = 0) : μH[1] (A ∩ U) = 0 := sorry
/-- non-characteristic points: `ν` is `C¹` in a chart, hence `W^{1,1}` and `BV` locally -/
lemma isSobolev11_of_contDiffOn {Ω : Set E2} (hΩ : IsOpen Ω) {u : E2 → E3}
    (hu : ContDiffOn ℝ 1 u Ω) {K : Set E2} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧ IsSobolev11 V u := sorry
lemma isBV_of_isSobolev11 {Ω : Set E2} {u : E2 → E3} (h : IsSobolev11 Ω u) :
    IsBV Ω u := sorry
lemma hNormal_contDiff_off_charSet {α S U f} (hf : IsDefining α S U f) {p} (hp : p ∈ U)
    (hW : W f p ≠ 0) : ContDiffAt ℝ 1 (hNormal f) p := sorry

/-- local form of (b) at a characteristic point, in the translated graph form -/
theorem local_BV_and_Sobolev_at_char_point {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S U f}
    (hf : IsDefining α S U f) {p} (hp : p ∈ charSet α S ∩ U) :
    ∃ V : Set E3, IsOpen V ∧ p ∈ V ∧
      BVlocOn S V (hNormal f) ∧
      (Sobolev11locOn S V (hNormal f) ↔ μH[1] (charSet α S ∩ V) = 0) := sorry

/-! ## 9. Examples -/

/-- (8.1): the surface `Sₕ` is the graph of `g_h`; `V = (x, x + h(y))`. -/
def gh (h : ℝ → ℝ) (z : E2) : ℝ := -z 0 ^ 2 / 2 - z 0 * z 1 / 2 - ∫ s in (0 : ℝ)..z 1, h s
lemma Vfield_gh {h : ℝ → ℝ} (hh : Continuous h) (z : E2) :
    Vfield (gh h) z = !₂[z 0, z 0 + h (z 1)] := sorry
/-- Example 8.2: for any compact `E ⊂ [0,1]` there is a smooth `h ≥ 0` with zero set `E`
(Mathlib: `exists_contDiff_zero_iff_one_iff_of_isClosed`), hence surfaces with
`H ∈ L¹_loc` and `ν ∈ BV_loc` that is `W^{1,1}_loc` iff `|E| = 0`. -/
lemma exists_smooth_nonneg_zeroSet {E : Set ℝ} (hE : IsClosed E) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, 0 ≤ h y) ∧ ∀ y, h y = 0 ↔ y ∈ E := sorry

end HeisenbergCurv
