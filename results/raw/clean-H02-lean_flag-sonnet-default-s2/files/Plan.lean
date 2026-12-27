import Mathlib
open MeasureTheory Set Real
open scoped NNReal

namespace Heis
/-! ## 0. Setting: H = ℝ³ with X₁ = ∂x - (y/2)∂t, X₂ = ∂y + (x/2)∂t -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def X1 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 0 1) - (p 1 / 2) * fderiv ℝ f p (EuclideanSpace.single 2 1)
noncomputable def X2 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 1 1) + (p 0 / 2) * fderiv ℝ f p (EuclideanSpace.single 2 1)
noncomputable def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal unit normal, coefficients in the frame X₁, X₂ -/
noncomputable def nu₁ (f : E3 → ℝ) (p : E3) : ℝ := X1 f p / W f p
noncomputable def nu₂ (f : E3 → ℝ) (p : E3) : ℝ := X2 f p / W f p
/-- horizontal mean curvature (junk value where W = 0) -/
noncomputable def Hcurv (f : E3 → ℝ) (p : E3) : ℝ := X1 (nu₁ f) p + X2 (nu₂ f) p
/-- ν as an ℝ³-valued map: ν₁ X₁ + ν₂ X₂ -/
noncomputable def nuVec (f : E3 → ℝ) (p : E3) : E3 :=
  !₂[nu₁ f p, nu₂ f p, (p 0 * nu₂ f p - p 1 * nu₁ f p) / 2]

/-- C^{2,α} on an open set (locally): C² with locally α-Hölder second derivative. -/
def C2Alpha (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ x ∈ U, ∃ V ∈ nhds x, ∃ C : ℝ≥0,
    HolderOnWith C α (fderiv ℝ (fderiv ℝ f)) V

/-- `f` is a defining function of `S` on the open set `U` -/
def IsDefining (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop :=
  IsOpen U ∧ (∀ p ∈ U, fderiv ℝ f p ≠ 0) ∧ S ∩ U = {p ∈ U | f p = 0}

/-- embedded boundaryless surface of class C^{2,α} -/
def IsC2AlphaSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining S f U ∧ C2Alpha α f U

def charSet (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Set E3 := {p ∈ S ∩ U | W f p = 0}

/-- Riemannian surface measure of a smooth metric = smooth positive density × Euclidean area
(this is a standard fact; it lets us avoid Riemannian geometry). -/
noncomputable def sigma (S : Set E3) (ρ : E3 → ℝ) : Measure E3 :=
  ((μH[2]).restrict S).withDensity (fun p => ENNReal.ofReal (ρ p))

/-! ## BV / W^{1,1} on open subsets of ℝ² via test functions (Mathlib has no multi-d BV) -/
def IsTest (Ω : Set E2) (K : Set E2) (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ tsupport φ ⊆ K ∧ K ⊆ Ω ∧ IsCompact K

noncomputable def pd (φ : E2 → ℝ) (j : Fin 2) (z : E2) : ℝ :=
  fderiv ℝ φ z (EuclideanSpace.single j 1)

def BVloc (u : E2 → E3) (Ω : Set E2) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ φ, IsTest Ω K φ → (∀ z, |φ z| ≤ 1) →
    ∀ i j, |∫ z, u z i * pd φ j z| ≤ C

def W11loc (u : E2 → E3) (Ω : Set E2) : Prop :=
  ∃ G : E2 → Fin 3 → Fin 2 → ℝ, (∀ i j, LocallyIntegrableOn (fun z => G z i j) Ω) ∧
    ∀ K φ, IsTest Ω K φ → ∀ i j, ∫ z, u z i * pd φ j z = - ∫ z, G z i j * φ z

/-- BV / W^{1,1} on a surface through C² charts (parametrisations ψ : Ω → S). -/
def IsChart (S : Set E3) (ψ : E2 → E3) (Ω : Set E2) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧ Set.InjOn ψ Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)) ∧
  (∃ O : Set E3, IsOpen O ∧ ψ '' Ω = S ∩ O) ∧ Topology.IsEmbedding (Ω.restrict ψ)

def SurfBVloc (ν : E3 → E3) (S U : Set E3) : Prop :=
  ∀ ψ Ω, IsChart S ψ Ω → ψ '' Ω ⊆ U → BVloc (ν ∘ ψ) Ω
def SurfW11loc (ν : E3 → E3) (S U : Set E3) : Prop :=
  ∀ ψ Ω, IsChart S ψ Ω → ψ '' Ω ⊆ U → W11loc (ν ∘ ψ) Ω

/-! ## 2. Planar reduction (graph t = g(x,y), f = t - g) -/
variable (g : ℝ → ℝ → ℝ)

noncomputable def px (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => F s y) x
noncomputable def py (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => F x s) y

/-- V = (X₁f, X₂f) = (-g_x - y/2, -g_y + x/2) -/
noncomputable def V1 (x y : ℝ) : ℝ := - px g x y - y / 2
noncomputable def V2 (x y : ℝ) : ℝ := - py g x y + x / 2

/-- (2.3): ∂x V₂ - ∂y V₁ = 1 for g ∈ C² -/
theorem curl_V (hg : ContDiff ℝ 2 (Function.uncurry g)) (x y : ℝ) :
    px (V2 g) x y - py (V1 g) x y = 1 := sorry

/-- the planar unit field N = V/|V| for V = (x, b) -/
noncomputable def N1 (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := x / Real.sqrt (x^2 + b x y ^ 2)
noncomputable def N2 (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := b x y / Real.sqrt (x^2 + b x y ^ 2)
/-- |DN| (Frobenius) -/
noncomputable def DN (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt (px (N1 b) x y ^ 2 + py (N1 b) x y ^ 2 + px (N2 b) x y ^ 2 + py (N2 b) x y ^ 2)

/-- C^{1,α} on the square Q_r, with constants L (|∇b|) and K (Hölder const of ∂b) -/
structure NormalForm (b : ℝ → ℝ → ℝ) (r₀ : ℝ) (α : ℝ≥0) (L K : ℝ≥0) : Prop where
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  α_pos : 0 < α
  α_le : α ≤ 1
  smooth : ContDiffOn ℝ 1 (Function.uncurry b) (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
  zero : b 0 0 = 0
  gradx : ∀ x y, |x| < r₀ → |y| < r₀ → |px b x y| ≤ L
  grady : ∀ x y, |x| < r₀ → |y| < r₀ → |py b x y| ≤ L
  holx : ∀ x y x' y', |x| < r₀ → |y| < r₀ → |x'| < r₀ → |y'| < r₀ →
    |px b x y - px b x' y'| ≤ K * (|x - x'| + |y - y'|) ^ (α : ℝ)
  holy : ∀ x y x' y', |x| < r₀ → |y| < r₀ → |x'| < r₀ → |y'| < r₀ →
    |py b x y - py b x' y'| ≤ K * (|x - x'| + |y - y'|) ^ (α : ℝ)

/-- trace h(y) = b(0,y) and the zero set E -/
noncomputable def hTr (b : ℝ → ℝ → ℝ) (y : ℝ) : ℝ := b 0 y
def Ezero (b : ℝ → ℝ → ℝ) (r₀ : ℝ) : Set ℝ := {y | |y| < r₀ ∧ b 0 y = 0}

/-- Lemma 4.1 -/
theorem pointwise_bound {b r₀ α L K} (hb : NormalForm b r₀ α L K) :
    ∃ C : ℝ, ∀ x y, |x| < r₀ → |y| < r₀ → (x ≠ 0 ∨ b x y ≠ 0) →
      DN b x y ≤ C * (|hTr b y| + |x| ^ (1 + (α:ℝ)) + |x| * |py b 0 y|) / (x^2 + hTr b y ^ 2) := sorry

/-- (4.3) -/
theorem integral_bound_x {b r₀ α L K} (hb : NormalForm b r₀ α L K) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in Ioo (-r) r, ∫ x in Ioo (-r) r, DN b x y ≤
        C * (r + r ^ (1 + (α:ℝ)) + ∫ y in Ioo (-r) r,
          |py b 0 y| * Real.log (1 + r^2 / hTr b y ^ 2)) := sorry

/-- Lemma 5.1 (the logarithmic integral). Needs: change of variables for monotone C¹ maps
(`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`), Hölder (`integral_mul_le_Lp_mul_Lq`),
decomposition of an open set of ℝ into countably many intervals (`IsOpen.exists_...`/`TopologicalSpace`). -/
theorem log_integral {h : ℝ → ℝ} {r₀ : ℝ} {α : ℝ≥0} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (h0 : h 0 = 0)
    (hd : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r^2 / h y ^ 2) ≤ C * r := sorry

/-- (5.4) -/
theorem DN_integral_le {b r₀ α L K} (hb : NormalForm b r₀ α L K) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ → ∫ y in Ioo (-r) r, ∫ x in Ioo (-r) r, DN b x y ≤ C * r := sorry

/-! ## 3. Normal form (Lemma 3.1): uses `ContDiffAt.toPartialHomeomorph` (IFT) in Mathlib;
the Hölder regularity of Φ⁻¹ and of b = Z₂∘Φ⁻¹ must be proved by hand. -/
theorem normal_form (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (V : E2 → E2)
    (hV : ContDiffOn ℝ 2 V univ) -- placeholder: V is C^{1,α} near 0, V 0 = 0, DV 0 ≠ 0
    : True := trivial

/-! ## 7. Proposition 7.1, in the measure-free (Gauss–Green) form -/
noncomputable def Ncomp (b : ℝ → ℝ → ℝ) (i : Fin 2) (x y : ℝ) : ℝ := if i = 0 then N1 b x y else N2 b x y
/-- one-sided limits N^±(y) = ± (1, b_x(0,y))/√(1+b_x(0,y)²) on E -/
noncomputable def Npm (b : ℝ → ℝ → ℝ) (s : ℝ) (i : Fin 2) (y : ℝ) : ℝ :=
  s * (if i = 0 then 1 else px b 0 y) / Real.sqrt (1 + px b 0 y ^ 2)

/-- Gauss–Green: for φ ∈ C¹_c(Q_{r₀}), the distributional derivative of N is DN dx dy plus the jump
term on {0}×E. (proved by cutting out |x|<ε, integrating by parts, letting ε→0 with (5.4)) -/
theorem gauss_green {b r₀ α L K} (hb : NormalForm b r₀ α L K) (φ : ℝ → ℝ → ℝ)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hsupp : tsupport (Function.uncurry φ) ⊆ Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
    (i : Fin 2) :
    ∫ y, ∫ x, Ncomp b i x y * px φ x y = - ∫ y, ∫ x, px (Ncomp b i) x y * φ x y
        - ∫ y in Ezero b r₀, (Npm b 1 i y - Npm b (-1) i y) * φ 0 y ∧
    ∫ y, ∫ x, Ncomp b i x y * py φ x y = - ∫ y, ∫ x, py (Ncomp b i) x y * φ x y := sorry

/-- Prop 7.1: N ∈ BV(Q_{r₀}) -/
theorem N_BV {b r₀ α L K} (hb : NormalForm b r₀ α L K) :
    BVloc (fun z : E2 => !₂[N1 b (z 0) (z 1), N2 b (z 0) (z 1), 0]) 
      {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀} := sorry

/-- N ∈ W^{1,1} iff |E| = 0 -/
theorem N_W11_iff {b r₀ α L K} (hb : NormalForm b r₀ α L K) :
    W11loc (fun z : E2 => !₂[N1 b (z 0) (z 1), N2 b (z 0) (z 1), 0])
      {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀} ↔ volume (Ezero b r₀) = 0 := sorry

/-! ## Standard facts (axioms) -/
/- BV/W^{1,1} invariance under C¹ diffeos (AFP / Ziemer): axiom `BVloc_comp_diffeo`, to be stated
   for a C¹ diffeo Φ between open sets with bounded derivatives. Hausdorff measure under
   Lipschitz maps is in Mathlib (`LipschitzOnWith.hausdorffMeasure_image_le`). -/

/-! ## 1.1 -/
theorem theorem_1_1a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface α S)
    (ρ : E3 → ℝ) (hρ : Continuous ρ) (hρpos : ∀ p, 0 < ρ p)
    (U : Set E3) (f : E3 → ℝ) (hf : IsDefining S f U) (hf2 : C2Alpha α f U) :
    sigma S ρ (charSet S f U) = 0 ∧
    ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hcurv f q| ∂(sigma S ρ) ≤ ENNReal.ofReal (C * r) := sorry

theorem theorem_1_1b (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface α S)
    (U : Set E3) (f : E3 → ℝ) (hf : IsDefining S f U) (hf2 : C2Alpha α f U) :
    SurfBVloc (nuVec f) S U ∧
    (SurfW11loc (nuVec f) S U ↔ μH[1] (charSet S f U) = 0) := sorry
end Heis
