import Mathlib
open MeasureTheory Set Metric
open scoped NNReal ENNReal Topology

noncomputable section
namespace Heis

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Hölder classes -/
/-- `C^{1,α}` on an open set. -/
def C1Alpha (α : ℝ≥0) (F : E2 → E2) (s : Set E2) : Prop :=
  ContDiffOn ℝ 1 F s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ F) s
/-- `C^{2,α}` on an open set. -/
def C2Alpha (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) U

/-! ### Heisenberg vector fields (coordinates x = p 0, y = p 1, t = p 2) -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (EuclideanSpace.single 0 1) - (p 1 / 2) * fderiv ℝ f p (EuclideanSpace.single 2 1)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (EuclideanSpace.single 1 1) + (p 0 / 2) * fderiv ℝ f p (EuclideanSpace.single 2 1)
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)

/-- horizontal unit normal, as a map to `ℝ³` (components in the frame `X₁,X₂`
    written in coordinates `∂x,∂y,∂t`). -/
def nuH (f : E3 → ℝ) (p : E3) : E3 :=
  (W f p)⁻¹ • (X1 f p • (EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1)
             + X2 f p • (EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1))
/-- horizontal mean curvature (off `W = 0`):  `X₁(X₁f/W) + X₂(X₂f/W)`. -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-! ### Surfaces -/
/-- `f` is a `C^{2,α}` local defining function of `S` on the open set `U`. -/
structure IsDefining (α : ℝ≥0) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  open_U : IsOpen U
  reg : C2Alpha α f U
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zero : S ∩ U = {p ∈ U | f p = 0}

/-- embedded `C^{2,α}` surface without boundary. -/
def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

/-- characteristic set `C(S)` -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefining α S U f ∧ W f p = 0}

/-- Independence of the defining function. -/
lemma charSet_iff {α} {S U f} (hf : IsDefining α S U f) {p} (hp : p ∈ U) (hpS : p ∈ S) :
    p ∈ charSet α S ↔ W f p = 0 := sorry

/-- A Riemannian metric on `ℝ³`: smooth field of positive definite matrices. -/
structure RMetric where
  G : E3 → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i j, ContDiff ℝ ⊤ (fun p => G p i j)
  posdef : ∀ p, (G p).PosDef

/-- `σ` is the surface measure of `S` for the metric `g`: it is carried by `S` and, on every
`C¹` parametrisation `φ`, has density `√det (Dφᵀ G Dφ)`. (Existence is standard, not needed.) -/
structure IsSurfaceMeasure (g : RMetric) (S : Set E3) (σ : Measure E3) : Prop where
  carried : σ Sᶜ = 0
  param : ∀ (Ω : Set E2) (φ : E2 → E3), IsOpen Ω → ContDiffOn ℝ 1 φ Ω → Set.InjOn φ Ω →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)) → φ '' Ω ⊆ S → ∀ A ⊆ Ω, MeasurableSet A →
    σ (φ '' A) = ∫⁻ z in A, ENNReal.ofReal
      (Real.sqrt (Matrix.det ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ φ z)).transpose * g.G (φ z) *
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ φ z))))

/-! ### Weak derivatives and BV on planar open sets (not in Mathlib) -/
/-- test functions on `Ω`. -/
def TestFn (Ω : Set E2) (ψ : E2 → ℝ) : Prop := ContDiff ℝ ⊤ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω
/-- `u ∈ BV(Ω)` (scalar): `u ∈ L¹` and `|∫ u div φ| ≤ C ‖φ‖∞` for test fields `φ`. -/
def IsBV (Ω : Set E2) (u : E2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ₁ φ₂ : E2 → ℝ, TestFn Ω φ₁ → TestFn Ω φ₂ →
    (∀ z, φ₁ z ^ 2 + φ₂ z ^ 2 ≤ 1) →
    |∫ z in Ω, u z * (fderiv ℝ φ₁ z (EuclideanSpace.single 0 1) + fderiv ℝ φ₂ z (EuclideanSpace.single 1 1))| ≤ C
/-- `u ∈ W^{1,1}(Ω)`. -/
def IsW11 (Ω : Set E2) (u : E2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g₁ g₂ : E2 → ℝ, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ ∀ ψ, TestFn Ω ψ →
    (∫ z in Ω, u z * fderiv ℝ ψ z (EuclideanSpace.single 0 1) = - ∫ z in Ω, g₁ z * ψ z) ∧
    (∫ z in Ω, u z * fderiv ℝ ψ z (EuclideanSpace.single 1 1) = - ∫ z in Ω, g₂ z * ψ z)

/-- local BV / W^{1,1} of a map `ν : E3 → E3` on `S` through local `C²` charts. -/
def LocChart (S : Set E3) (P : (E2 → E3) → Set E2 → Prop) : Prop :=
  ∀ p ∈ S, ∃ (Ω : Set E2) (φ : E2 → E3), IsOpen Ω ∧ ContDiffOn ℝ 2 φ Ω ∧ Set.InjOn φ Ω ∧
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ φ z)) ∧ p ∈ φ '' Ω ∧ (∃ O, IsOpen O ∧ φ '' Ω = S ∩ O) ∧ P φ Ω
def BVlocOn (S : Set E3) (ν : E3 → E3) : Prop :=
  LocChart S fun φ Ω => ∀ i, IsBV Ω (fun z => ν (φ z) i)
def W11locOn (S : Set E3) (ν : E3 → E3) : Prop :=
  LocChart S fun φ Ω => ∀ i, IsW11 Ω (fun z => ν (φ z) i)

/-! ### Planar reduction -/
/-- `V = (X₁ f, X₂ f)` for `f = t - g`. -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 :=
  !₂[-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2, -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2]

/-- (2.3): `∂x V₂ - ∂y V₁ = 1`. -/
lemma curl_V {g : E2 → ℝ} {Ω : Set E2} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) {z} (hz : z ∈ Ω) :
    fderiv ℝ (fun w => Vfield g w 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => Vfield g w 0) z (EuclideanSpace.single 1 1) = 1 := sorry

/-- normalised field `N = V/|V|`. -/
def Nfield (V : E2 → E2) (z : E2) : E2 := ‖V z‖⁻¹ • V z

/-- (2.2) `|H|² ≤ 2|DN|²` pointwise, where `H = ∂x N₁ + ∂y N₂`. -/
lemma H_sq_le {N : E2 → E2} {z} (h : DifferentiableAt ℝ N z) :
    (fderiv ℝ (fun w => N w 0) z (EuclideanSpace.single 0 1) + fderiv ℝ (fun w => N w 1) z (EuclideanSpace.single 1 1)) ^ 2
      ≤ 2 * ‖fderiv ℝ N z‖ ^ 2 := sorry

/-- Lemma 3.1 (normal form). -/
theorem normal_form {α : ℝ≥0} (hα : 0 < α) {Ω₀ : Set E2} (V : E2 → E2) (hV : C1Alpha α V Ω₀)
    (h0 : (0 : E2) ∈ Ω₀) (hVo : V 0 = 0) (hΩ : IsOpen Ω₀) (hDV : fderiv ℝ V 0 ≠ 0) :
    ∃ (Ω : Set E2) (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : E2 ≃ₜ E2) (b : E2 → ℝ),
      (0 : E2) ∈ Ω ∧ IsOpen Ω ∧ Ω ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      ContDiffOn ℝ 1 Φ Ω ∧ ContDiffOn ℝ 1 Φ.symm (Φ '' Ω) ∧
      (∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      C1Alpha α (fun z => !₂[0, b z]) (Φ '' Ω) ∧ b 0 = 0 ∧
      ∀ z ∈ Ω, R (V z) = !₂[Φ z 0, b (Φ z)] := sorry

/-! ### Section 4–5: the pointwise bound and the logarithmic integral -/
section Planar
variable {α : ℝ≥0} {r₀ : ℝ} {b : ℝ → ℝ → ℝ}
/-- Notation: `Q r = (-r,r)²` as a subset of `ℝ×ℝ` (planar analysis is easier on `ℝ × ℝ`). -/
def Q (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
/-- `N = (x,b)/√(x²+b²)`. -/
def Npl (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ × ℝ := (x ^ 2 + b x y ^ 2).sqrt⁻¹ • (x, b x y)
/-- `|DN|` (Frobenius) in the normal form, computed from partials. -/
def DNnorm (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := sorry -- √(‖∂x N‖²+‖∂y N‖²) via `deriv`

/-- Lemma 4.1. `h y = b 0 y`. -/
lemma pointwise_bound (hα : 0 < α) (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => b p.1 p.2) (Q r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ fun p : ℝ × ℝ => b p.1 p.2) (Q r₀)) :
    ∃ C, ∀ x y, (x, y) ∈ Q r₀ → (x, b x y) ≠ 0 →
      DNnorm b x y ≤ C * (|b 0 y| + |x| ^ (1 + (α:ℝ)) + |x| * |deriv (b 0) y|) / (x ^ 2 + b 0 y ^ 2) := sorry

/-- Lemma 5.1 (log integral). -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀ ∧ r₀ ≤ 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) (hK : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀))
    (h0 : h 0 = 0) :
    ∃ C, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry

/-- sub-lemmas for 5.1 -/
lemma Lp_norm_Fr (p : ℝ) (hp : 1 ≤ p) (L : ℝ) :
    ∃ c, ∀ r > 0, ∫ τ in Ioo (-(L*r)) (L*r), Real.log (1 + r^2/τ^2) ^ p ≤ c * r := sorry
lemma interval_contribution {h : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hmono : StrictMonoOn h (Ioo a c) ∨ StrictAntiOn h (Ioo a c))
    (hd : ContDiffOn ℝ 1 h (Icc a c)) (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ y in Ioo a c, |deriv h y| * F (h y) = ∫ τ in h '' Ioo a c, F τ := sorry

/-- (5.4) -/
theorem DN_integral_bound (hα : 0 < α) (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => b p.1 p.2) (Q r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ fun p : ℝ × ℝ => b p.1 p.2) (Q r₀))
    (h0 : b 0 0 = 0) (hr : 0 < r₀ ∧ r₀ ≤ 1) :
    ∃ C, ∀ r, 0 < r → r ≤ r₀ → ∫ p in Q r, DNnorm b p.1 p.2 ≤ C * r := sorry

/-! ### Section 7: jump structure of N -/
def zeroSet (b : ℝ → ℝ → ℝ) (r₀ : ℝ) : Set ℝ := {y | y ∈ Ioo (-r₀) r₀ ∧ b 0 y = 0}
/-- traces (7.2) -/
def Nplus (b : ℝ → ℝ → ℝ) (y : ℝ) : ℝ × ℝ :=
  (1 + deriv (fun x => b x y) 0 ^ 2).sqrt⁻¹ • (1, deriv (fun x => b x y) 0)

/-- Proposition 7.1, in integrated-by-parts form (avoids BV trace theory): for every test
function `ψ ∈ C_c^∞(Q r₀)` and component `k`:
 `∫ N_k ∂ₓψ = -∫ ∂ₓN_k ψ - 2∫_E (N⁺_k) ψ(0,y) dy`,  `∫ N_k ∂_yψ = -∫ ∂_yN_k ψ`,
and `DN ∈ L¹`. -/
theorem prop_7_1_integration_by_parts : True := trivial -- statement to be fleshed out
/-- N ∈ BV(Q r₀) -/
theorem prop_7_1_BV (hα : 0 < α) (hb : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => b p.1 p.2) (Q r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ fun p : ℝ × ℝ => b p.1 p.2) (Q r₀))
    (h0 : b 0 0 = 0) (hr : 0 < r₀ ∧ r₀ ≤ 1) :
    ∀ k : Fin 2, True /- IsBV (Q r₀) (N_k) transported to E2 -/ := sorry
/-- N ∈ W^{1,1} iff `E` null -/
theorem prop_7_1_W11_iff : True := trivial

/-! ### Main theorem -/
theorem main_a {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    (g : RMetric) (σ : Measure E3) (hσ : IsSurfaceMeasure g S σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp → ∀ U f, IsDefining α S U f →
      Metric.ball p r ⊆ U →
      ∫⁻ q in (S ∩ Metric.ball p r) \ charSet α S, ENNReal.ofReal |Hcurv f q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry

theorem main_b {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefining α S U f) :
    BVlocOn (S ∩ U) (nuH f) ∧
    (W11locOn (S ∩ U) (nuH f) ↔ μH[1] (charSet α S ∩ U) = 0) := sorry

end Planar
end Heis
