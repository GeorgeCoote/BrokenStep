import Mathlib
open MeasureTheory Set Metric
open scoped NNReal ENNReal Topology

namespace Heis
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Hölder classes -/
/-- `C^{1,α}` near every point of `U` (locally Hölder derivative). -/
def C1Alpha (α : ℝ≥0) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) W
/-- `C^{2,α}`. -/
def C2Alpha (α : ℝ≥0) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) W

/-! ### Heisenberg group -/
/-- `X₁ = ∂x - (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` as vector fields on `ℝ³`. -/
noncomputable def X1 (p : R3) : R3 := !₂[1, 0, -(p 1) / 2]
noncomputable def X2 (p : R3) : R3 := !₂[0, 1, (p 0) / 2]
/-- `X_i f` -/
noncomputable def D1 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X1 p)
noncomputable def D2 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (X2 p)
noncomputable def W (f : R3 → ℝ) (p : R3) : ℝ := Real.sqrt (D1 f p ^ 2 + D2 f p ^ 2)
/-- horizontal unit normal, as a map to `ℝ³` (junk value `0` where `W = 0`). -/
noncomputable def nu (f : R3 → ℝ) (p : R3) : R3 := (D1 f p / W f p) • X1 p + (D2 f p / W f p) • X2 p
/-- horizontal mean curvature `X₁(X₁f/W)+X₂(X₂f/W)`. -/
noncomputable def Hcurv (f : R3 → ℝ) (p : R3) : ℝ :=
  fderiv ℝ (fun q => D1 f q / W f q) p (X1 p) + fderiv ℝ (fun q => D2 f q / W f q) p (X2 p)

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefining (α : ℝ≥0) (S : Set R3) (U : Set R3) (f : R3 → ℝ) : Prop where
  open_U : IsOpen U
  reg : C2Alpha α U f
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zero : S ∩ U = {p ∈ U | f p = 0}

/-- embedded `C^{2,α}` surface without boundary: locally a regular level set. -/
def IsSurface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

/-- characteristic points: horizontal gradient of a defining function vanishes. -/
def charSet (α : ℝ≥0) (S : Set R3) : Set R3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefining α S U f ∧ W f p = 0}

/-- (sanity lemma) independence of the defining function. -/
theorem char_indep {α} {S U U' f f'} (h : IsDefining α S U f) (h' : IsDefining α S U' f')
    {p} (hp : p ∈ S) (hU : p ∈ U) (hU' : p ∈ U') : W f p = 0 ↔ W f' p = 0 := sorry

/-! ### Surface measure -/
/-- `C²` local parametrisation of `S ∩ U` by an open set of the plane. -/
structure IsParam (S U : Set R3) (Ω : Set R2) (ψ : R2 → R3) : Prop where
  open_Ω : IsOpen Ω
  c2 : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)
  image : ψ '' Ω ⊆ S ∩ U
  open_image : ∃ O : Set R3, IsOpen O ∧ ψ '' Ω = S ∩ U ∩ O
  homeo : ∃ inv : R3 → R2, ContinuousOn inv (ψ '' Ω) ∧ ∀ x ∈ Ω, inv (ψ x) = x

/-- Riemannian metric on `ℝ³`: smooth field of positive definite bilinear forms. -/
structure Metric3 where
  g : R3 → (R3 →L[ℝ] R3 →L[ℝ] ℝ)
  smooth : ContDiff ℝ ⊤ g
  symm : ∀ p v w, g p v w = g p w v
  pos : ∀ p v, v ≠ 0 → 0 < g p v v

/-- area density `√det (g(∂ᵢψ,∂ⱼψ))`. -/
noncomputable def areaDensity (G : Metric3) (ψ : R2 → R3) (x : R2) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 2 =>
    G.g (ψ x) (fderiv ℝ ψ x (EuclideanSpace.single i 1)) (fderiv ℝ ψ x (EuclideanSpace.single j 1))))

/-- `σ` is the surface measure of `S` for `G` (determined on `S` by chart formulas). -/
def IsSurfaceMeasure (S : Set R3) (G : Metric3) (σ : Measure R3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ U Ω ψ, IsParam S U Ω ψ → ∀ A ⊆ Ω, MeasurableSet A →
    σ (ψ '' A) = ∫⁻ x in A, ENNReal.ofReal (areaDensity G ψ x)

/-! ### BV and Sobolev on open sets of the plane (not in Mathlib in this form) -/
noncomputable def divg (φ : R2 → R2) (x : R2) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single 0 1) 0 + fderiv ℝ φ x (EuclideanSpace.single 1 1) 1

/-- scalar BV on `Ω`. -/
def IsBV (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ φ : R2 → R2, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (∀ x, ‖φ x‖ ≤ 1) → |∫ x in Ω, u x * divg φ x| ≤ M
/-- scalar `W^{1,1}`: weak gradient `gr ∈ L¹`. -/
def IsW11 (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ gr : R2 → R2, IntegrableOn gr Ω ∧ ∀ φ : R2 → ℝ, ContDiff ℝ 1 φ →
    HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ j : Fin 2,
      ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single j 1) = -∫ x in Ω, gr x j * φ x
def BVloc (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  ∀ Ω' : Set R2, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsBV Ω' u
def W11loc (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  ∀ Ω' : Set R2, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsW11 Ω' u

/-- BV_loc / W^{1,1}_loc of `v : ℝ³ → ℝ³` on `S ∩ U` through `C²` charts, componentwise. -/
def SurfBVloc (S U : Set R3) (v : R3 → R3) : Prop :=
  ∀ Ω ψ, IsParam S U Ω ψ → ∀ i : Fin 3, BVloc Ω (fun x => v (ψ x) i)
def SurfW11loc (S U : Set R3) (v : R3 → R3) : Prop :=
  ∀ Ω ψ, IsParam S U Ω ψ → ∀ i : Fin 3, W11loc Ω (fun x => v (ψ x) i)

/-! ### Theorem 1.1 -/
theorem theorem_1_1a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set R3}
    (hS : IsSurface α S) (G : Metric3) (σ : Measure R3) (hσ : IsSurfaceMeasure S G σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∀ U f, p ∈ U → IsDefining α S U f →
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ x in S ∩ ball p r, ‖Hcurv f x‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := sorry

theorem theorem_1_1b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set R3} {f : R3 → ℝ}
    (hS : IsSurface α S) (hf : IsDefining α S U f) :
    SurfBVloc S U (nu f) ∧
    (SurfW11loc S U (nu f) ↔ MeasureTheory.Measure.hausdorffMeasure 1 (charSet α S ∩ U) = 0) := sorry

/-! ### Intermediate results (planar part) -/
/-- `V = (X₁f, X₂f)` for `f = t - g`. -/
noncomputable def Vfield (g : R2 → ℝ) (z : R2) : ℝ × ℝ :=
  (-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2,
   -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2)

/-- (2.3) -/
theorem curl_V {g : R2 → ℝ} (hg : ContDiff ℝ 2 g) (z : R2) :
    fderiv ℝ (fun w => (Vfield g w).2) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => (Vfield g w).1) z (EuclideanSpace.single 1 1) = 1 := sorry

/-- unit field `N = V/|V|` (junk `0` at zeros) for a planar field `(x, b)`. -/
noncomputable def Nfield (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ × ℝ :=
  (x / Real.sqrt (x^2 + b x y ^2), b x y / Real.sqrt (x^2 + b x y ^2))

/-- Lemma 3.1 (normal form). -/
theorem normal_form {α : ℝ≥0} {V : R2 → R2} (hV : C1Alpha α univ V) (h0 : V 0 = 0)
    (hcurl : fderiv ℝ (fun w => V w 1) 0 (EuclideanSpace.single 0 1)
           - fderiv ℝ (fun w => V w 0) 0 (EuclideanSpace.single 1 1) = 1) :
    ∃ (Ω : Set R2) (R : R2 ≃ₗᵢ[ℝ] R2) (Φ : R2 ≃ₜ R2) (b : R2 → ℝ) (L : ℝ),
      IsOpen Ω ∧ (0:R2) ∈ Ω ∧ Φ 0 = 0 ∧ C1Alpha α (Φ '' Ω) b ∧ b 0 = 0 ∧
      C1Alpha α Ω Φ ∧ C1Alpha α (Φ '' Ω) Φ.symm ∧
      (∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ L) ∧ (∀ w ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm w‖ ≤ L) ∧
      ∀ w ∈ Φ '' Ω, R (V (Φ.symm w)) = !₂[w 0, b w] := sorry

/-- Lemma 4.1 (pointwise bound), `h y = b 0 y`. -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α) {r0 : ℝ} (b : ℝ → ℝ → ℝ)
    (hb : C1Alpha α (Ioo (-r0) r0 ×ˢ Ioo (-r0) r0) (fun p : ℝ × ℝ => b p.1 p.2)) :
    ∃ C : ℝ, ∀ x y, |x| < r0 → |y| < r0 → (x ≠ 0 ∨ b x y ≠ 0) →
      ‖fderiv ℝ (fun p : ℝ × ℝ => (Nfield b p.1 p.2).1) (x,y)‖
        + ‖fderiv ℝ (fun p : ℝ × ℝ => (Nfield b p.1 p.2).2) (x,y)‖
      ≤ C * ((|b 0 y| + |x|^(α:ℝ)*|x| + |x| * |deriv (b 0) y|) / (x^2 + b 0 y ^2)) := sorry

/-- (4.3): `∫_{Q_r}|DN| ≤ C(r + ∫ |h'| log(1 + r²/h²))`. -/
theorem integral_bound {α : ℝ≥0} (hα : 0 < α) (b : ℝ → ℝ → ℝ) (r0 : ℝ) (hr0 : 0 < r0)
    (hb : C1Alpha α (Ioo (-r0) r0 ×ˢ Ioo (-r0) r0) (fun p : ℝ × ℝ => b p.1 p.2)) :
    ∃ C, ∀ r, 0 < r → r ≤ r0 → ∫⁻ p in Ioo (-r) r ×ˢ Ioo (-r) r,
       ENNReal.ofReal (‖fderiv ℝ (fun q : ℝ × ℝ => (Nfield b q.1 q.2).1) p‖
         + ‖fderiv ℝ (fun q : ℝ × ℝ => (Nfield b q.1 q.2).2) p‖) ≤
      ENNReal.ofReal (C * (r + ∫ y in Ioo (-r) r,
         |deriv (b 0) y| * Real.log (1 + r^2 / (b 0 y)^2))) := sorry

/-- Lemma 5.1 (logarithmic integral). -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    (h : ℝ → ℝ) (hh : C1Alpha α (Icc (-r0) r0) h) (h0 : h 0 = 0) :
    ∃ C, ∀ r, 0 < r → r ≤ r0 →
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r^2 / (h y)^2) ≤ C * r := sorry

/-- (5.4). -/
theorem main_estimate {α : ℝ≥0} (hα : 0 < α) (b : ℝ → ℝ → ℝ) (r0 : ℝ) (hr0 : 0 < r0)
    (hb : C1Alpha α (Ioo (-r0) r0 ×ˢ Ioo (-r0) r0) (fun p : ℝ × ℝ => b p.1 p.2)) (hb0 : b 0 0 = 0) :
    ∃ C, ∀ r, 0 < r → r ≤ r0 → ∫⁻ p in Ioo (-r) r ×ˢ Ioo (-r) r,
       ENNReal.ofReal (‖fderiv ℝ (fun q : ℝ × ℝ => (Nfield b q.1 q.2).1) p‖
         + ‖fderiv ℝ (fun q : ℝ × ℝ => (Nfield b q.1 q.2).2) p‖) ≤ ENNReal.ofReal (C * r) := sorry

/-- one-sided limits (7.2) -/
noncomputable def Nplus (b : ℝ → ℝ → ℝ) (y : ℝ) : ℝ × ℝ :=
  (1 / Real.sqrt (1 + (deriv (fun x => b x y) 0)^2),
   deriv (fun x => b x y) 0 / Real.sqrt (1 + (deriv (fun x => b x y) 0)^2))

/-- Prop 7.1 in weak form (avoids the vector-measure `[DN]`): for all test `φ ∈ C¹_c(Q_{r0})`,
`∫ N ∂ₓφ = -∫ ∂ₓN φ - ∫_E (N⁺ - N⁻) φ(0,y) dy`, `∫ N ∂_yφ = -∫ ∂_yN φ`;
and `N ∈ BV`. Here `N⁻ = -N⁺`. -/
theorem prop_7_1 {α : ℝ≥0} (hα : 0 < α) (b : ℝ → ℝ → ℝ) (r0 : ℝ) (hr0 : 0 < r0)
    (hb : C1Alpha α (Ioo (-r0) r0 ×ˢ Ioo (-r0) r0) (fun p : ℝ × ℝ => b p.1 p.2)) :
    let E := {y | |y| < r0 ∧ b 0 y = 0}
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (-r0) r0 ×ˢ Ioo (-r0) r0 →
      (∫ p, (Nfield b p.1 p.2).1 * fderiv ℝ φ p (1,0)
        = -∫ p, fderiv ℝ (fun q : ℝ × ℝ => (Nfield b q.1 q.2).1) p (1,0) * φ p
          - ∫ y in E, 2 * (Nplus b y).1 * φ (0,y)) ∧
      (∫ p, (Nfield b p.1 p.2).1 * fderiv ℝ φ p (0,1)
        = -∫ p, fderiv ℝ (fun q : ℝ × ℝ => (Nfield b q.1 q.2).1) p (0,1) * φ p) := sorry
end Heis
