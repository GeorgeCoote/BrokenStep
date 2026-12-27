import Mathlib

/-!
# Formalisation plan: horizontal mean curvature near characteristic points in ℍ¹
(Theorem 1.1 of the paper).  Every statement below type-checks; proofs are `sorry`
(except where trivial), and `axiom`s are only standard results from the literature.
-/

open MeasureTheory Set Filter Topology NNReal ENNReal
noncomputable section
open Classical
namespace HeisenbergCurv

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ## 0. Hölder classes -/

/-- `F ∈ C^{k,α}(U)`: `C^k` on `U` and `D^k F` is α-Hölder on every compact subset of `U`. -/
def IsCkHol {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) K

/-! ## 1. Heisenberg group, characteristic set, `ν`, `H` -/

/-- Horizontal frame (1.1), as tangent vectors of ℝ³ at `p = (x,y,t)`. -/
def X1dir (p : R3) : R3 := !₂[1, 0, -(p 1) / 2]
def X2dir (p : R3) : R3 := !₂[0, 1, (p 0) / 2]

def X1 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X1dir p)
def X2 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X2dir p)
/-- `W = ((X₁f)² + (X₂f)²)^{1/2}`. -/
def Wt (f : R3 → ℝ) (p : R3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- Coefficients `ν = ν₁X₁ + ν₂X₂` of the horizontal unit normal. -/
def nu1 (f : R3 → ℝ) (p : R3) : ℝ := X1 f p / Wt f p
def nu2 (f : R3 → ℝ) (p : R3) : ℝ := X2 f p / Wt f p
/-- `ν` as an `ℝ³`-valued map (junk value `0` where `W = 0`). -/
def nuVec (f : R3 → ℝ) (p : R3) : R3 := nu1 f p • X1dir p + nu2 f p • X2dir p
/-- Horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def Hcurv (f : R3 → ℝ) (p : R3) : ℝ := X1 (nu1 f) p + X2 (nu2 f) p

/-- `f` is a (local) `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefining (α : ℝ≥0) (S : Set R3) (f : R3 → ℝ) (U : Set R3) : Prop where
  open_U : IsOpen U
  reg : IsCkHol 2 α f U
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero_set : S ∩ U = {q ∈ U | f q = 0}

/-- Embedded `C^{2,α}` surface without boundary: locally a regular zero set. -/
def IsEmbSurface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ f U, IsDefining α S f U ∧ p ∈ U

/-- Characteristic points: `T_pS = D_p`, i.e. `ker df_p = span{X₁,X₂}`, i.e. `X₁f = X₂f = 0`. -/
def charSet (α : ℝ≥0) (S : Set R3) : Set R3 :=
  {p ∈ S | ∃ f U, IsDefining α S f U ∧ p ∈ U ∧ X1 f p = 0 ∧ X2 f p = 0}

/-- `|H|` is independent of the defining function (off `C(S)`); we use a choice. -/
def absH (α : ℝ≥0) (S : Set R3) (p : R3) : ℝ :=
  if h : ∃ f U, IsDefining α S f U ∧ p ∈ U then |Hcurv h.choose p| else 0

/-- Independence of the choice of defining function (change of defining function by a
`C^1` factor `λ ≠ 0`; ν changes by the sign of λ). -/
lemma charSet_iff (α : ℝ≥0) (S : Set R3) (p : R3) (f : R3 → ℝ) (U : Set R3)
    (hf : IsDefining α S f U) (hp : p ∈ S ∩ U) :
    p ∈ charSet α S ↔ X1 f p = 0 ∧ X2 f p = 0 := by
  sorry

lemma absH_eq (α : ℝ≥0) (S : Set R3) (p : R3) (f : R3 → ℝ) (U : Set R3)
    (hf : IsDefining α S f U) (hp : p ∈ S ∩ U) (hW : Wt f p ≠ 0) :
    absH α S p = |Hcurv f p| := by
  sorry

/-- Left translation `q · p = (q₁+p₁, q₂+p₂, q₃+p₃ + (q₁p₂ - q₂p₁)/2)`. -/
def leftTrans (q p : R3) : R3 := !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- Left translations preserve `X₁, X₂`. -/
lemma X1_comp_leftTrans (q : R3) (f : R3 → ℝ) (p : R3) :
    X1 (f ∘ leftTrans q) p = X1 f (leftTrans q p) := by sorry
lemma X2_comp_leftTrans (q : R3) (f : R3 → ℝ) (p : R3) :
    X2 (f ∘ leftTrans q) p = X2 f (leftTrans q p) := by sorry
lemma Hcurv_comp_leftTrans (q : R3) (f : R3 → ℝ) (p : R3) :
    Hcurv (f ∘ leftTrans q) p = Hcurv f (leftTrans q p) := by sorry
lemma charSet_leftTrans (α : ℝ≥0) (q : R3) (S : Set R3) :
    charSet α (leftTrans q ⁻¹' S) = leftTrans q ⁻¹' charSet α S := by sorry

/-! ## 1'. Riemannian surface measure, via charts -/

/-- A smooth Riemannian metric on ℝ³. -/
structure RiemMetric where
  G : R3 → R3 →L[ℝ] R3 →L[ℝ] ℝ
  smooth : ContDiff ℝ ⊤ G
  symm : ∀ p v w, G p v w = G p w v
  pos : ∀ p v, v ≠ 0 → 0 < G p v v

/-- `C²` chart of `S`: an injective `C²` immersion of an open `Ω ⊂ ℝ²` which is a homeomorphism
onto a relatively open subset of `S`. -/
structure IsChart (S : Set R3) (Ω : Set R2) (φ : R2 → R3) : Prop where
  open_dom : IsOpen Ω
  smooth : ContDiffOn ℝ 2 φ Ω
  inj : InjOn φ Ω
  immersion : ∀ x ∈ Ω, Function.Injective (fderiv ℝ φ x)
  image_sub : φ '' Ω ⊆ S
  image_open : ∃ U, IsOpen U ∧ φ '' Ω = S ∩ U
  inv_cont : ∃ ψ : R3 → R2, ContinuousOn ψ (φ '' Ω) ∧ ∀ x ∈ Ω, ψ (φ x) = x

/-- Gram-determinant density `√(det (Dφᵀ G Dφ))`. -/
def areaDensity (g : RiemMetric) (φ : R2 → R3) (x : R2) : ℝ :=
  let a := fderiv ℝ φ x (EuclideanSpace.single 0 1)
  let b := fderiv ℝ φ x (EuclideanSpace.single 1 1)
  Real.sqrt (g.G (φ x) a a * g.G (φ x) b b - (g.G (φ x) a b) ^ 2)

/-- `σ` is the Riemannian surface measure of `g` on `S`:
supported on `S` and, in every chart, the push-forward of `areaDensity • Lebesgue`. -/
def IsSurfaceMeasure (g : RiemMetric) (S : Set R3) (σ : Measure R3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ Ω φ, IsChart S Ω φ →
    σ.restrict (φ '' Ω) = Measure.map φ ((volume.restrict Ω).withDensity
      fun x => ENNReal.ofReal (areaDensity g φ x))

/-- Charts exist around every point (implicit function theorem). -/
lemma exists_chart (α : ℝ≥0) (S : Set R3) (hS : IsEmbSurface α S) (p : R3) (hp : p ∈ S) :
    ∃ Ω φ, IsChart S Ω φ ∧ p ∈ φ '' Ω := by sorry

/-! ## 1''. BV and `W^{1,1}` on open sets of ℝ², and on surfaces via `C²` charts -/

def divergence2 (φ : R2 → R2) (x : R2) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- Admissible test fields for the total variation in `Ω`. -/
def IsTestField (Ω : Set R2) (φ : R2 → R2) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x, ‖φ x‖ ≤ 1

/-- Total variation `|Du|(Ω) = sup { ∫ u div φ : φ ∈ C¹_c(Ω;ℝ²), |φ| ≤ 1 }`. -/
def totalVar (u : R2 → ℝ) (Ω : Set R2) : ℝ≥0∞ :=
  ⨆ (φ : R2 → R2) (_ : IsTestField Ω φ), ENNReal.ofReal (∫ x, u x * divergence2 φ x)

def IsBV (u : R2 → ℝ) (Ω : Set R2) : Prop := IntegrableOn u Ω ∧ totalVar u Ω < ⊤
def IsBVloc (u : R2 → ℝ) (Ω : Set R2) : Prop :=
  ∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ Ω → IsBV u V

/-- `g` is a weak gradient of `u` in `Ω`. -/
def HasWeakGrad (u : R2 → ℝ) (g : R2 → R2) (Ω : Set R2) : Prop :=
  ∀ φ : R2 → R2, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, u x * divergence2 φ x = - ∫ x, inner ℝ (g x) (φ x)

def IsW11loc (u : R2 → ℝ) (Ω : Set R2) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : R2 → R2, LocallyIntegrableOn g Ω ∧ HasWeakGrad u g Ω

/-- Vector-valued versions: componentwise. -/
def IsBVlocVec (u : R2 → R3) (Ω : Set R2) : Prop := ∀ i, IsBVloc (fun x => u x i) Ω
def IsW11locVec (u : R2 → R3) (Ω : Set R2) : Prop := ∀ i, IsW11loc (fun x => u x i) Ω

/-- `u ∈ BV_loc(S ∩ U; ℝ³)`, via all `C²` charts of `S` with image in `U`. -/
def IsBVlocOn (S : Set R3) (U : Set R3) (u : R3 → R3) : Prop :=
  ∀ Ω φ, IsChart S Ω φ → φ '' Ω ⊆ U → IsBVlocVec (u ∘ φ) Ω
def IsW11locOn (S : Set R3) (U : Set R3) (u : R3 → R3) : Prop :=
  ∀ Ω φ, IsChart S Ω φ → φ '' Ω ⊆ U → IsW11locVec (u ∘ φ) Ω

/-! ### Standard facts from the literature (stated as axioms)

* (Ambrosio–Fusco–Pallara, Thm 3.16 / Ziemer 2.2.2) `BV` and `W^{1,1}` are invariant under
  `C¹` diffeomorphisms with bounded derivatives in both directions.  Used for the chart
  independence and for `N = Rᵀ Ñ ∘ Φ`. -/
axiom BV_comp_diffeo (Ω Ω' : Set R2) (Φ Ψ : R2 → R2) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmap : MapsTo Φ Ω Ω') (hmap' : MapsTo Ψ Ω' Ω)
    (hl : LeftInvOn Ψ Φ Ω) (hr : RightInvOn Ψ Φ Ω')
    (u : R2 → ℝ) (hu : IsBVloc u Ω') : IsBVloc (u ∘ Φ) Ω
axiom W11_comp_diffeo (Ω Ω' : Set R2) (Φ Ψ : R2 → R2) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmap : MapsTo Φ Ω Ω') (hmap' : MapsTo Ψ Ω' Ω)
    (hl : LeftInvOn Ψ Φ Ω) (hr : RightInvOn Ψ Φ Ω')
    (u : R2 → ℝ) : IsW11loc u Ω' → IsW11loc (u ∘ Φ) Ω
-- (the two statements are applied to Φ and Ψ, so each also gives the converse.)

/-! ## 2. Reduction to a planar field -/

/-- Surface `t = g(x,y)`, defining function `f = t - g`. -/
def graphDef (g : R2 → ℝ) (p : R3) : ℝ := p 2 - g !₂[p 0, p 1]

/-- `V = (-g_x - y/2, -g_y + x/2)`, eq. (2.1). -/
def Vfield (g : R2 → ℝ) (z : R2) : R2 :=
  !₂[-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2,
     -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2]

/-- `(X₁f, X₂f)(x,y,t) = V(x,y)` for `f = t - g`. -/
lemma X_graphDef (g : R2 → ℝ) (hg : ContDiff ℝ 2 g) (p : R3) :
    (X1 (graphDef g) p, X2 (graphDef g) p) = (Vfield g !₂[p 0, p 1] 0, Vfield g !₂[p 0, p 1] 1) :=
  by sorry

/-- (2.3): `∂ₓV₂ - ∂ᵧV₁ = 1`. -/
lemma curl_Vfield (g : R2 → ℝ) (hg : ContDiff ℝ 2 g) (z : R2) :
    fderiv ℝ (fun w => Vfield g w 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => Vfield g w 0) z (EuclideanSpace.single 1 1) = 1 := by sorry

/-- Regularity: `g ∈ C^{2,α}` ⇒ `V ∈ C^{1,α}`, `V(0)=0` if `∇g(0)=0`, and `DV(0) ≠ 0`. -/
lemma Vfield_C1Hol (α : ℝ≥0) (g : R2 → ℝ) (U : Set R2) (hg : IsCkHol 2 α g U) :
    IsCkHol 1 α (Vfield g) U := by sorry
lemma Vfield_zero (g : R2 → ℝ) (h0 : fderiv ℝ g 0 = 0) : Vfield g 0 = 0 := by sorry
lemma DVfield_ne_zero (g : R2 → ℝ) (hg : ContDiff ℝ 2 g) (z : R2) : fderiv ℝ (Vfield g) z ≠ 0 :=
  by sorry

/-- Planar normal `N = V/|V|` and its divergence. -/
def Nplanar (V : R2 → R2) (z : R2) : R2 := (‖V z‖)⁻¹ • V z

/-- (2.2): `H = ∂ₓN₁ + ∂ᵧN₂` and `|H|² ≤ 2|DN|²` (Frobenius norm). -/
def frobDeriv (N : R2 → R2) (z : R2) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (fderiv ℝ N z (EuclideanSpace.single j 1) i) ^ 2)

lemma Hcurv_graph (g : R2 → ℝ) (hg : ContDiff ℝ 2 g) (p : R3) (hV : Vfield g !₂[p 0, p 1] ≠ 0) :
    Hcurv (graphDef g) p =
      fderiv ℝ (fun z => Nplanar (Vfield g) z 0) !₂[p 0, p 1] (EuclideanSpace.single 0 1)
      + fderiv ℝ (fun z => Nplanar (Vfield g) z 1) !₂[p 0, p 1] (EuclideanSpace.single 1 1) :=
  by sorry
lemma Hcurv_sq_le (N : R2 → R2) (z : R2) (hN : DifferentiableAt ℝ N z) :
    (fderiv ℝ (fun w => N w 0) z (EuclideanSpace.single 0 1)
      + fderiv ℝ (fun w => N w 1) z (EuclideanSpace.single 1 1)) ^ 2 ≤ 2 * frobDeriv N z ^ 2 := by
  sorry
/-- `ν = (N₁, N₂, (xN₂ - yN₁)/2)` in the graph coordinates. -/
lemma nuVec_graph (g : R2 → ℝ) (p : R3) :
    nuVec (graphDef g) p =
      !₂[Nplanar (Vfield g) !₂[p 0, p 1] 0, Nplanar (Vfield g) !₂[p 0, p 1] 1,
         (p 0 * Nplanar (Vfield g) !₂[p 0, p 1] 1 - p 1 * Nplanar (Vfield g) !₂[p 0, p 1] 0) / 2] :=
  by sorry

/-- In graph coordinates `(x,y) ↦ (x,y,g(x,y))` the density of `σ` is continuous and positive. -/
lemma graph_density_cont_pos (gm : RiemMetric) (g : R2 → ℝ) (hg : ContDiff ℝ 2 g) :
    Continuous (areaDensity gm (fun z : R2 => (!₂[z 0, z 1, g z] : R3))) ∧
    ∀ z, 0 < areaDensity gm (fun z : R2 => (!₂[z 0, z 1, g z] : R3)) z := by sorry

/-! ## 3. Normal form -/

/-- Lemma 3.1. -/
theorem normal_form (α : ℝ≥0) (V : R2 → R2) (U : Set R2) (hU : IsOpen U) (h0 : (0 : R2) ∈ U)
    (hV : IsCkHol 1 α V U) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ U, fderiv ℝ (fun w => V w 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => V w 0) z (EuclideanSpace.single 1 1) = 1) :
    ∃ (Ω Ω' : Set R2) (R : R2 ≃ₗᵢ[ℝ] R2) (Φ Ψ : R2 → R2) (b : R2 → ℝ),
      IsOpen Ω ∧ IsOpen Ω' ∧ Ω ⊆ U ∧ (0 : R2) ∈ Ω ∧ Φ 0 = 0 ∧
      MapsTo Φ Ω Ω' ∧ MapsTo Ψ Ω' Ω ∧ LeftInvOn Ψ Φ Ω ∧ RightInvOn Ψ Φ Ω' ∧
      IsCkHol 1 α Φ Ω ∧ IsCkHol 1 α Ψ Ω' ∧
      (∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M) ∧
      IsCkHol 1 α b Ω' ∧ b 0 = 0 ∧
      ∀ z ∈ Ω', R (V (Ψ z)) = !₂[z 0, b z] := by sorry

/-! ## 4. Pointwise bound (planar, curried coordinates) -/

section planar
variable (b : ℝ → ℝ → ℝ)

/-- `N = (x, b)/√(x²+b²)`, components. -/
def N1 (x y : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + b x y ^ 2)
def N2 (x y : ℝ) : ℝ := b x y / Real.sqrt (x ^ 2 + b x y ^ 2)
/-- `|DN|` (Frobenius). -/
def DN (x y : ℝ) : ℝ :=
  Real.sqrt ((deriv (fun s => N1 b s y) x) ^ 2 + (deriv (fun t => N1 b x t) y) ^ 2
    + (deriv (fun s => N2 b s y) x) ^ 2 + (deriv (fun t => N2 b x t) y) ^ 2)
def bx (x y : ℝ) : ℝ := deriv (fun s => b s y) x
def by' (x y : ℝ) : ℝ := deriv (fun t => b x t) y
/-- trace `h(y) = b(0,y)`. -/
def htrace (y : ℝ) : ℝ := b 0 y

/-- Hypotheses of §4: `b ∈ C^{1,α}(Q_{r₀})`, `|∇b| ≤ L`, Hölder constant `K`. -/
structure BHyp (α : ℝ≥0) (r₀ L K : ℝ) : Prop where
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  c1 : ContDiffOn ℝ 1 (Function.uncurry b) (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
  bxL : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, |bx b x y| ≤ L
  byL : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, |by' b x y| ≤ L
  bxK : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, ∀ x' ∈ Ioo (-r₀) r₀, ∀ y' ∈ Ioo (-r₀) r₀,
    |bx b x y - bx b x' y'| ≤ K * ‖((x, y) : ℝ × ℝ) - (x', y')‖ ^ (α : ℝ)
  byK : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, ∀ x' ∈ Ioo (-r₀) r₀, ∀ y' ∈ Ioo (-r₀) r₀,
    |by' b x y - by' b x' y'| ≤ K * ‖((x, y) : ℝ × ℝ) - (x', y')‖ ^ (α : ℝ)
  b00 : b 0 0 = 0

/-- Lemma 4.1.  `C` depends only on `L, K, α`. -/
theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α) (L K : ℝ) :
    ∃ C : ℝ, ∀ (b : ℝ → ℝ → ℝ) (r₀ : ℝ), BHyp b α r₀ L K →
      ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, (x ≠ 0 ∨ b x y ≠ 0) →
        DN b x y ≤ C * (|htrace b y| + |x| ^ (1 + (α : ℝ)) + |x| * |deriv (htrace b) y|)
                      / (x ^ 2 + htrace b y ^ 2) := by sorry

/-- Elementary integrals used for (4.3): for `h ≠ 0`,
`∫_{-r}^{r} |h|/(x²+h²) dx ≤ π`, `∫_{-r}^{r} |x|/(x²+h²) dx = log(1 + r²/h²)`. -/
lemma int_abs_h_div (r h : ℝ) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ π := by sorry
lemma int_abs_x_div (r h : ℝ) (hr : 0 ≤ r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by sorry
lemma abs_pow_div_le (α : ℝ≥0) (x h : ℝ) (hx : x ≠ 0) :
    |x| ^ (1 + (α : ℝ)) / (x ^ 2 + h ^ 2) ≤ |x| ^ ((α : ℝ) - 1) := by sorry

/-- (4.3): integrate Lemma 4.1 over `Q_r`. -/
theorem integral_bound_4_3 (α : ℝ≥0) (hα : 0 < α) (L K : ℝ) :
    ∃ C : ℝ, ∀ (b : ℝ → ℝ → ℝ) (r₀ : ℝ), BHyp b α r₀ L K → ∀ r, 0 < r → r ≤ r₀ →
      ∫ p in Ioo (-r) r ×ˢ Ioo (-r) r, DN b p.1 p.2 ∂volume ≤
        C * (2 * π * r + 4 / α * r ^ (1 + (α : ℝ)) +
          ∫ y in Ioo (-r) r, |deriv (htrace b) y| * Real.log (1 + r ^ 2 / htrace b y ^ 2)) := by
  sorry

end planar

/-! ## 5. The logarithmic integral -/

/-- `F_r(τ) = log(1 + r²/τ²)`. -/
def Flog (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (5.2): `‖F_r‖_{L^p(-Lr,Lr)} = c_p r^{1/p}`, with `c_p < ∞`. -/
lemma Flog_Lp (p : ℝ) (hp : 1 ≤ p) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, ∀ r, 0 < r → IntegrableOn (fun τ => Flog r τ ^ p) (Ioo (-(L * r)) (L * r)) ∧
      ∫ τ in Ioo (-(L * r)) (L * r), Flog r τ ^ p = c ^ p * r := by sorry

/-- Change of variables on a monotone `C¹` piece (5.3). -/
lemma flog_change_var (r a b' : ℝ) (h : ℝ → ℝ) (hmono : StrictMonoOn h (Ioo a b') ∨ StrictAntiOn h (Ioo a b'))
    (hd : ContDiffOn ℝ 1 h (Ioo a b')) :
    ∫ y in Ioo a b', |deriv h y| * Flog r (h y) = ∫ τ in h '' Ioo a b', Flog r τ := by sorry

/-- Lemma 5.1. -/
theorem log_integral (α : ℝ≥0) (hα : 0 < α) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      IntegrableOn (fun y => |deriv h y| * Flog r (h y)) (Ioo (-r) r) ∧
      ∫ y in Ioo (-r) r, |deriv h y| * Flog r (h y) ≤ C * r := by sorry

/-- (5.4): `∫_{Q_r} |DN| ≤ C r` in the normal form. -/
theorem DN_integral_bound (α : ℝ≥0) (hα : 0 < α) (b : ℝ → ℝ → ℝ) (r₀ L K : ℝ)
    (hb : BHyp b α r₀ L K) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      IntegrableOn (fun p : ℝ × ℝ => DN b p.1 p.2) (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      ∫ p in Ioo (-r) r ×ˢ Ioo (-r) r, DN b p.1 p.2 ≤ C * r := by sorry

/-! ## 6. Theorem 1.1 (a) -/

/-- Zero set `{V = 0}` projects `C(S)`: in the normal form it is `Φ⁻¹({0} × E)`, contained in a
`C¹` curve; hence Lebesgue-null. -/
lemma projection_char_null (α : ℝ≥0) (hα : 0 < α) (V : R2 → R2) (U : Set R2)
    (hU : IsOpen U) (h0 : (0 : R2) ∈ U) (hV : IsCkHol 1 α V U) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ U, fderiv ℝ (fun w => V w 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => V w 0) z (EuclideanSpace.single 1 1) = 1) :
    ∃ U' ⊆ U, (0 : R2) ∈ U' ∧ IsOpen U' ∧ volume ({z ∈ U' | V z = 0}) = 0 := by sorry

/-- Local estimate in the original planar coordinates: from (3.3), (5.4). -/
theorem planar_DN_bound (α : ℝ≥0) (hα : 0 < α) (V : R2 → R2) (U : Set R2)
    (hU : IsOpen U) (h0 : (0 : R2) ∈ U) (hV : IsCkHol 1 α V U) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ U, fderiv ℝ (fun w => V w 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => V w 0) z (EuclideanSpace.single 1 1) = 1) :
    ∃ C r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ →
      ∫ z in Metric.ball (0 : R2) r, frobDeriv (Nplanar V) z ≤ C * r := by sorry

/-- Away from characteristic points, `H` is continuous (so bounded on compacts). -/
lemma H_continuous_off_char (α : ℝ≥0) (S : Set R3) (f : R3 → ℝ) (U : Set R3)
    (hf : IsDefining α S f U) : ContinuousOn (Hcurv f) {p ∈ U | Wt f p ≠ 0} := by sorry

/-- **Theorem 1.1 (a)**. -/
theorem theorem_1_1_a (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set R3)
    (hS : IsEmbSurface α S) (gm : RiemMetric) (σ : Measure R3) (hσ : IsSurfaceMeasure gm S σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫ q in S ∩ Metric.ball p r, absH α S q ∂σ ≤ C * r ∧
      IntegrableOn (absH α S) (S ∩ Metric.ball p r) σ := by sorry

/-! ## 7. The horizontal normal -/

section prop71
variable (b : ℝ → ℝ → ℝ)

/-- Traces (7.2). -/
def Nplus (y : ℝ) : ℝ × ℝ := ((1 + bx b 0 y ^ 2) ^ (-(1 / 2 : ℝ))) • (1, bx b 0 y)
def Nminus (y : ℝ) : ℝ × ℝ := -(Nplus b y)

/-- Regularised normal `N_ε = V/(x²+b²+ε²)^{1/2}`. -/
def Neps (ε : ℝ) (x y : ℝ) : ℝ × ℝ :=
  ((x ^ 2 + b x y ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) • (x, b x y)

/-- The precise bound on `∂Nε` (**the paper's claim `|∂Nε| ≤ |∂N|` is false**, e.g.
`b = x`, where `DN = 0` but `DN_ε ≠ 0`; the correct bound has an extra term
`ε² (1+L)/(x²+b²+ε²)^{3/2}`, see the note after the file). -/
theorem Neps_deriv_bound (α : ℝ≥0) (L K : ℝ) :
    ∃ C : ℝ, ∀ (b : ℝ → ℝ → ℝ) (r₀ : ℝ), BHyp b α r₀ L K →
      ∀ ε, 0 < ε → ε ≤ 1 → ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀,
        Real.sqrt ((deriv (fun s => (Neps b ε s y).1) x) ^ 2 + (deriv (fun s => (Neps b ε s y).2) x) ^ 2
          + (deriv (fun t => (Neps b ε x t).1) y) ^ 2 + (deriv (fun t => (Neps b ε x t).2) y) ^ 2)
          ≤ DN b x y + C * ε ^ 2 / (x ^ 2 + ε ^ 2) ^ (3 / 2 : ℝ) := by sorry

/-- `∫_{-r₀}^{r₀} ε²/(x²+ε²)^{3/2} dx ≤ 2`. -/
lemma int_eps_kernel (ε r₀ : ℝ) (hε : 0 < ε) :
    ∫ x in (-r₀)..r₀, ε ^ 2 / (x ^ 2 + ε ^ 2) ^ (3 / 2 : ℝ) ≤ 2 := by sorry

/-- Uniform bound `∫ |DN_ε| ≤ C`. -/
theorem Neps_uniform_bound (α : ℝ≥0) (hα : 0 < α) (L K : ℝ) :
    ∃ C : ℝ, ∀ (b : ℝ → ℝ → ℝ) (r₀ : ℝ), BHyp b α r₀ L K →
      ∀ ε, 0 < ε → ε ≤ 1 →
        ∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀,
          Real.sqrt ((deriv (fun s => (Neps b ε s p.2).1) p.1) ^ 2
            + (deriv (fun s => (Neps b ε s p.2).2) p.1) ^ 2
            + (deriv (fun t => (Neps b ε p.1 t).1) p.2) ^ 2
            + (deriv (fun t => (Neps b ε p.1 t).2) p.2) ^ 2) ≤ C := by sorry

/-- `Nε → N` pointwise off `{V=0}` and `|Nε| ≤ 1`; lower semicontinuity of the total variation
(follows from the definition by dominated convergence — no axiom needed). -/
lemma totalVar_lsc (u : ℕ → R2 → ℝ) (u₀ : R2 → ℝ) (Ω : Set R2)
    (hconv : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n => u n x) atTop (𝓝 (u₀ x)))
    (hbd : ∃ M, ∀ n x, |u n x| ≤ M) :
    totalVar u₀ Ω ≤ liminf (fun n => totalVar (u n) Ω) atTop := by sorry

/-- Traces on `{x = 0}`: one-sided `L¹(dy)` limits. -/
def HasTraces (u : ℝ → ℝ → ℝ) (up um : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  Tendsto (fun x : ℝ => ∫ y in Ioo (-r₀) r₀, |u x y - up y|) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun x : ℝ => ∫ y in Ioo (-r₀) r₀, |u x y - um y|) (𝓝[<] 0) (𝓝 0)

/-- Standard BV fact [AFP §3.8, Thm 3.77/3.84], in weak form: a BV function on a square which is
`C¹` off the line `{x=0}` with `L¹` gradient and traces `u^±` on that line has
`D_x u = ∂ₓu dxdy + (u⁺-u⁻) H¹⌞{x=0}`, `D_y u = ∂ᵧu dxdy`. -/
axiom BV_jump_formula (u : ℝ → ℝ → ℝ) (r₀ : ℝ) (hr : 0 < r₀)
    (hBV : IsBV (fun z : R2 => u (z 0) (z 1)) (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀ |>.image fun p => (!₂[p.1, p.2] : R2)))
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry u)
      ((Ioo (-r₀) r₀ \ {0}) ×ˢ Ioo (-r₀) r₀))
    (up um : ℝ → ℝ) (ht : HasTraces u up um r₀) :
    ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀ →
      (∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, u p.1 p.2 * deriv (fun s => φ s p.2) p.1 =
        -(∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, φ p.1 p.2 * deriv (fun s => u s p.2) p.1)
        - ∫ y in Ioo (-r₀) r₀, φ 0 y * (up y - um y)) ∧
      (∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, u p.1 p.2 * deriv (fun t => φ p.1 t) p.2 =
        -(∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, φ p.1 p.2 * deriv (fun t => u p.1 t) p.2))

/-- Proposition 7.1, first part: `N ∈ BV(Q_{r₀}; ℝ²)`. -/
theorem N_BV (α : ℝ≥0) (hα : 0 < α) (r₀ L K : ℝ) (hb : BHyp b α r₀ L K) :
    IsBV (fun z : R2 => N1 b (z 0) (z 1)) (Metric.ball 0 r₀ ∩ {z | |z 0| < r₀ ∧ |z 1| < r₀}) ∧
    IsBV (fun z : R2 => N2 b (z 0) (z 1)) (Metric.ball 0 r₀ ∩ {z | |z 0| < r₀ ∧ |z 1| < r₀}) := by
  sorry

/-- One-sided limits (traces) of `N`: for `y` with `h(y)=0`, `N(x,y) → N^±(y)` as `x → 0^±`; for `h(y) ≠ 0`, `N` is
continuous at `(0,y)` with value `N^+ = N^- := N(0,y)`. -/
lemma N_limits_on_E (α : ℝ≥0) (r₀ L K : ℝ) (hb : BHyp b α r₀ L K) (y : ℝ) (hy : y ∈ Ioo (-r₀) r₀)
    (hE : htrace b y = 0) :
    Tendsto (fun x => (N1 b x y, N2 b x y)) (𝓝[>] 0) (𝓝 (Nplus b y)) ∧
    Tendsto (fun x => (N1 b x y, N2 b x y)) (𝓝[<] 0) (𝓝 (Nminus b y)) := by sorry

/-- Proposition 7.1, second part: formula (7.1) in weak form, jump part supported on `{0}×E`:
for all test functions `φ`,
`∫ N ∂ₓφ = -∫ φ ∂ₓN - ∫_E φ(0,y) (N⁺-N⁻)(y) dy`, and `∫ N ∂ᵧφ = -∫ φ ∂ᵧN`. -/
theorem N_derivative_formula (α : ℝ≥0) (hα : 0 < α) (r₀ L K : ℝ) (hb : BHyp b α r₀ L K) :
    ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀ →
      ∀ i : Fin 2,
      (∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀,
          (if i = 0 then N1 b p.1 p.2 else N2 b p.1 p.2) * deriv (fun s => φ s p.2) p.1 =
        -(∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, φ p.1 p.2 *
            deriv (fun s => if i = 0 then N1 b s p.2 else N2 b s p.2) p.1)
        - ∫ y in Ioo (-r₀) r₀, (if htrace b y = 0 then 1 else 0) * φ 0 y *
            (if i = 0 then (Nplus b y).1 - (Nminus b y).1 else (Nplus b y).2 - (Nminus b y).2)) ∧
      (∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀,
          (if i = 0 then N1 b p.1 p.2 else N2 b p.1 p.2) * deriv (fun t => φ p.1 t) p.2 =
        -(∫ p in Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀, φ p.1 p.2 *
            deriv (fun t => if i = 0 then N1 b p.1 t else N2 b p.1 t) p.2)) := by sorry

/-- `|N⁺ - N⁻| = 2` on `E`. -/
lemma Nplus_sub_Nminus_norm (y : ℝ) : ‖Nplus b y - Nminus b y‖ = 2 * ‖Nplus b y‖ ∧ ‖Nplus b y‖ = 1 := by
  sorry

/-- `Ñ ∈ W^{1,1}(Q_r)  ⇔  |E ∩ (-r,r)| = 0`. -/
theorem N_W11_iff (α : ℝ≥0) (hα : 0 < α) (r₀ L K : ℝ) (hb : BHyp b α r₀ L K) (r : ℝ)
    (hr : 0 < r) (hrr : r ≤ r₀) :
    (IsW11loc (fun z : R2 => N1 b (z 0) (z 1)) {z | |z 0| < r ∧ |z 1| < r} ∧
     IsW11loc (fun z : R2 => N2 b (z 0) (z 1)) {z | |z 0| < r ∧ |z 1| < r}) ↔
    volume ({y ∈ Ioo (-r) r | htrace b y = 0}) = 0 := by sorry

end prop71

/-- **Theorem 1.1 (b)**. -/
theorem theorem_1_1_b (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set R3)
    (hS : IsEmbSurface α S) (f : R3 → ℝ) (U : Set R3) (hf : IsDefining α S f U) :
    IsBVlocOn S U (nuVec f) ∧
    (IsW11locOn S U (nuVec f) ↔ μH[1] (charSet α S ∩ U) = 0) := by sorry

/-- **Theorem 1.1**. -/
theorem theorem_1_1 (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set R3)
    (hS : IsEmbSurface α S) (gm : RiemMetric) (σ : Measure R3) (hσ : IsSurfaceMeasure gm S σ) :
    (σ (charSet α S) = 0 ∧ ∀ p ∈ S, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫ q in S ∩ Metric.ball p r, absH α S q ∂σ ≤ C * r) ∧
    (∀ f U, IsDefining α S f U →
      IsBVlocOn S U (nuVec f) ∧ (IsW11locOn S U (nuVec f) ↔ μH[1] (charSet α S ∩ U) = 0)) :=
  ⟨⟨(theorem_1_1_a α hα0 hα1 S hS gm σ hσ).1,
    fun p hp => by
      obtain ⟨C, rp, h1, h2⟩ := (theorem_1_1_a α hα0 hα1 S hS gm σ hσ).2 p hp
      exact ⟨C, rp, h1, fun r hr hr' => (h2 r hr hr').1⟩⟩,
   fun f U hf => theorem_1_1_b α hα0 hα1 S hS f U hf⟩

/-! ## 8. Examples -/

/-- `g_h(x,y) = -x²/2 - xy/2 - ∫₀^y h`. -/
def egGraph (h : ℝ → ℝ) (z : R2) : ℝ := -(z 0) ^ 2 / 2 - z 0 * z 1 / 2 - ∫ s in (0 : ℝ)..(z 1), h s

lemma egGraph_V (α : ℝ≥0) (h : ℝ → ℝ) (hh : IsCkHol 1 α h univ) (z : R2) :
    Vfield (egGraph h) z = !₂[z 0, z 0 + h (z 1)] := by sorry

/-- Example 8.1: `h = 0`: `H = 0` off `{x = 0}` but `ν` jumps there. -/
example : True := trivial

/-- Example 8.2: Whitney-type input.  A smooth `h ≥ 0` with zero set exactly a given closed `E`
(Mathlib: `exists_contDiff_zero_iff_one_iff_of_isClosed`, or a standard axiom). -/
lemma exists_smooth_nonneg_zeroset (E : Set ℝ) (hE : IsClosed E) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ⊤ h ∧ (∀ y, 0 ≤ h y) ∧ {y | h y = 0} = E := by sorry

end HeisenbergCurv
