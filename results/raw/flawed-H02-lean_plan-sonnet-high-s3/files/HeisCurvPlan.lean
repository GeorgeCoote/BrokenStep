import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section
namespace HeisCurv

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := ℝ × ℝ            -- planar coordinates (x,y); product Lebesgue measure for Fubini

/-! ## 0. Hölder classes C^{k,α} (local Hölder continuity of the k-th derivative) -/
def IsCkα {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ x ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, V ⊆ U ∧ HolderOnWith K α.toNNReal (iteratedFDeriv ℝ k f) V

/-! ## 1. Heisenberg group data on ℝ³ -/
def hx1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def hx2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def X₁ (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (hx1 p)
def X₂ (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (hx2 p)
def Wf (f : E3 → ℝ) (p : E3) : ℝ := √(X₁ f p ^ 2 + X₂ f p ^ 2)
/-- horizontal unit normal ν, as a vector of ℝ³ (equals (N₁, N₂, (xN₂ - yN₁)/2)) -/
def nu (f : E3 → ℝ) (p : E3) : E3 := (X₁ f p / Wf f p) • hx1 p + (X₂ f p / Wf f p) • hx2 p
/-- horizontal mean curvature (1.2) (Lean: junk value where `W = 0`) -/
def Hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  X₁ (fun q => X₁ f q / Wf f q) p + X₂ (fun q => X₂ f q / Wf f q) p

/-- left translation (group law `(x,y,t)(x',y',t') = (x+x', y+y', t+t'+(xy'-yx')/2)`) -/
def lt (a p : E3) : E3 := !₂[a 0 + p 0, a 1 + p 1, a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2]

/-- `f` is a `C^{2,α}` defining function of the embedded surface `S` on the open set `U`. -/
structure IsDefiningFn (α : ℝ) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  reg : IsCkα 2 α f U
  zeroSet : S ∩ U = {p | p ∈ U ∧ f p = 0}
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0

/-- embedded surface without boundary of class C^{2,α} -/
def IsC2αSurface (α : ℝ) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFn α S U f

/-- characteristic set C(S) -/
def charSet (α : ℝ) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefiningFn α S U f ∧ Wf f p = 0}

/-- `W f p = 0 ↔ T_pS = D_p`, so `charSet` does not depend on `f` -/
theorem Wf_eq_zero_iff {α S U f p} (hf : IsDefiningFn α S U f) (hp : p ∈ U) :
    Wf f p = 0 ↔ LinearMap.ker (fderiv ℝ f p : E3 →ₗ[ℝ] ℝ) = Submodule.span ℝ {hx1 p, hx2 p} := sorry

theorem charSet_indep {α S U₁ U₂ f₁ f₂ p} (h₁ : IsDefiningFn α S U₁ f₁)
    (h₂ : IsDefiningFn α S U₂ f₂) (hp₁ : p ∈ U₁) (hp₂ : p ∈ U₂) (hpS : p ∈ S) :
    Wf f₁ p = 0 ↔ Wf f₂ p = 0 := sorry

/-- left translations preserve X₁, X₂ (hence ν, H, C(S)) -/
theorem X₁_comp_lt (a : E3) (f : E3 → ℝ) (p : E3) :
    X₁ (fun q => f (lt a q)) p = X₁ f (lt a p) := sorry

/-! ## 2. Riemannian surface measure -/
structure RiemMetric where
  g : E3 → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p => g p i j)
  posDef : ∀ p, (g p).PosDef

/-- Euclidean unit normal of `S` at `p` (sign chosen arbitrarily, density below is even in it). -/
def unitNormal (α : ℝ) (S : Set E3) (p : E3) : E3 :=
  open Classical in
  if h : ∃ U f, p ∈ U ∧ IsDefiningFn α S U f then
    ‖gradient h.choose_spec.choose p‖⁻¹ • gradient h.choose_spec.choose p
  else 0

/-- Riemannian area density w.r.t. Euclidean area: `√(det G · nᵀG⁻¹n)` -/
def areaDensity (G : RiemMetric) (n p : E3) : ℝ :=
  √((G.g p).det * (fun i => n i) ⬝ᵥ ((G.g p)⁻¹ *ᵥ (fun i => n i)))

/-- the surface measure σ on S induced by `G` -/
def surfMeasure (G : RiemMetric) (α : ℝ) (S : Set E3) : Measure E3 :=
  (μHE[2].restrict S).withDensity (fun p => ENNReal.ofReal (areaDensity G (unitNormal α S p) p))

/-- parametrisation by a chart and the Gram density -/
def gramDensity (G : RiemMetric) (ψ : E2 → E3) (z : E2) : ℝ :=
  let u : Fin 3 → ℝ := fun i => fderiv ℝ ψ z (1, 0) i
  let v : Fin 3 → ℝ := fun i => fderiv ℝ ψ z (0, 1) i
  let M := G.g (ψ z)
  √((u ⬝ᵥ M *ᵥ u) * (v ⬝ᵥ M *ᵥ v) - (u ⬝ᵥ M *ᵥ v) ^ 2)

/-- Euclidean Gram density `√(|u|²|v|² - ⟨u,v⟩²)` of a chart -/
def eucGramDensity (ψ : E2 → E3) (z : E2) : ℝ :=
  let u : Fin 3 → ℝ := fun i => fderiv ℝ ψ z (1, 0) i
  let v : Fin 3 → ℝ := fun i => fderiv ℝ ψ z (0, 1) i
  √((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2)

/-- AXIOM (Euclidean area formula, Federer 3.2.3 / Evans–Gariepy §3.3) for a C¹ injective
immersion `ψ` of an open planar set. -/
axiom area_formula {Ω : Set E2} {ψ : E2 → E3} (hΩ : IsOpen Ω) (h1 : ContDiffOn ℝ 1 ψ Ω)
    (hinj : InjOn ψ Ω) (himm : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)) :
    (μHE[2] : Measure E3).restrict (ψ '' Ω) =
      Measure.map ψ ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (eucGramDensity ψ z)))

/-- Consequence (linear algebra + `area_formula`): in a graph chart the surface measure has a
continuous positive density w.r.t. Lebesgue measure.  This is the only property of σ used. -/
theorem surfMeasure_graph {α S} {G : RiemMetric} {Ω : Set E2} {g : E2 → ℝ} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 2 g Ω) (hS : S ∩ {p | (p 0, p 1) ∈ Ω} = {p | (p 0, p 1) ∈ Ω ∧ p 2 = g (p 0, p 1)}) :
    ∃ θ : E2 → ℝ, ContinuousOn θ Ω ∧ (∀ z ∈ Ω, 0 < θ z) ∧
      (surfMeasure G α S).restrict ((fun z : E2 => (!₂[z.1, z.2, g z] : E3)) '' Ω) =
        Measure.map (fun z : E2 => (!₂[z.1, z.2, g z] : E3))
          ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (θ z))) := sorry

/-! ## 3. Sobolev / BV on planar open sets (absent from Mathlib) -/
def pd (i : Fin 2) (φ : E2 → ℝ) (z : E2) : ℝ := fderiv ℝ φ z (if i = 0 then (1, 0) else (0, 1))

def TestFn (Ω : Set E2) (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def HasWeakDeriv (Ω : Set E2) (u : E2 → ℝ) (i : Fin 2) (w : E2 → ℝ) : Prop :=
  IntegrableOn w Ω ∧ ∀ φ, TestFn Ω φ → ∫ z in Ω, u z * pd i φ z = -∫ z in Ω, w z * φ z

def IsW11 (Ω : Set E2) (u : E2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∀ i, ∃ w, HasWeakDeriv Ω u i w

def IsBV (Ω : Set E2) (u : E2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧
    ∃ C : ℝ, ∀ i φ, TestFn Ω φ → |∫ z in Ω, u z * pd i φ z| ≤ C * ⨆ z, |φ z|

def IsW11loc (Ω : Set E2) (u : E2 → ℝ) : Prop := ∀ z ∈ Ω, ∃ r > 0, Metric.ball z r ⊆ Ω ∧ IsW11 (Metric.ball z r) u
def IsBVloc (Ω : Set E2) (u : E2 → ℝ) : Prop := ∀ z ∈ Ω, ∃ r > 0, Metric.ball z r ⊆ Ω ∧ IsBV (Metric.ball z r) u

/-- AXIOM (standard; Ziemer Thm 2.2.2, AFP Thm 3.16): composition with a bi-Lipschitz C¹
diffeomorphism preserves BV and W^{1,1}. -/
axiom IsW11.comp_diffeo {Ω Ω' : Set E2} {Φ Ψ : E2 → E2} {M : ℝ} {u : E2 → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmaps : MapsTo Φ Ω Ω') (hinv : InvOn Ψ Φ Ω Ω')
    (hb : ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) (hb' : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M) :
    IsW11 Ω' u → IsW11 Ω (u ∘ Φ)
axiom IsBV.comp_diffeo {Ω Ω' : Set E2} {Φ Ψ : E2 → E2} {M : ℝ} {u : E2 → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmaps : MapsTo Φ Ω Ω') (hinv : InvOn Ψ Φ Ω Ω')
    (hb : ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) (hb' : ∀ z ∈ Ω', ‖fderiv ℝ Ψ z‖ ≤ M) :
    IsBV Ω' u → IsBV Ω (u ∘ Φ)

/-- C² local parametrisations of S; BV_loc / W^{1,1}_loc on S are defined through them. -/
structure IsC2Chart (S : Set E3) (ψ : E2 → E3) (Ω : Set E2) : Prop where
  isOpen : IsOpen Ω
  c2 : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  emb : Topology.IsEmbedding (Ω.domRestrict ψ)
  open_in_S : ∃ O : Set E3, IsOpen O ∧ ψ '' Ω = S ∩ O

def SurfBVloc (S : Set E3) (u : E3 → E3) (A : Set E3) : Prop :=
  ∀ ψ Ω, IsC2Chart S ψ Ω → ψ '' Ω ⊆ A → ∀ j, IsBVloc Ω (fun z => u (ψ z) j)
def SurfW11loc (S : Set E3) (u : E3 → E3) (A : Set E3) : Prop :=
  ∀ ψ Ω, IsC2Chart S ψ Ω → ψ '' Ω ⊆ A → ∀ j, IsW11loc Ω (fun z => u (ψ z) j)

/-! ## 4. Planar reduction (Section 2) -/
/-- `V = (X₁ f, X₂ f)` for `f = t - g`. -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 := (-pd 0 g z - z.2 / 2, -pd 1 g z + z.1 / 2)

theorem curl_V {g Ω} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ z ∈ Ω, pd 0 (fun w => (Vfield g w).2) z - pd 1 (fun w => (Vfield g w).1) z = 1 := sorry   -- (2.3)

theorem X₁_graph {g : E2 → ℝ} (p : E3) :
    X₁ (fun q : E3 => q 2 - g (q 0, q 1)) p = (Vfield g (p 0, p 1)).1 := sorry
theorem X₂_graph {g : E2 → ℝ} (p : E3) :
    X₂ (fun q : E3 => q 2 - g (q 0, q 1)) p = (Vfield g (p 0, p 1)).2 := sorry

/-- (2.2): H = ∂ₓN₁ + ∂ᵧN₂ off the characteristic set, with `N = V/|V|`. -/
def Nplanar (V : E2 → E2) (z : E2) : Fin 2 → ℝ := ![(V z).1 / √((V z).1^2 + (V z).2^2), (V z).2 / √((V z).1^2 + (V z).2^2)]
theorem Hmc_graph {g : E2 → ℝ} {Ω} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) (p : E3)
    (hp : (p 0, p 1) ∈ Ω) (hV : Vfield g (p 0, p 1) ≠ 0) :
    Hmc (fun q : E3 => q 2 - g (q 0, q 1)) p =
      pd 0 (fun z => Nplanar (Vfield g) z 0) (p 0, p 1) + pd 1 (fun z => Nplanar (Vfield g) z 1) (p 0, p 1) := sorry
theorem nu_graph {g : E2 → ℝ} (p : E3) :
    nu (fun q : E3 => q 2 - g (q 0, q 1)) p =
      !₂[Nplanar (Vfield g) (p 0, p 1) 0, Nplanar (Vfield g) (p 0, p 1) 1,
         (p 0 * Nplanar (Vfield g) (p 0, p 1) 1 - p 1 * Nplanar (Vfield g) (p 0, p 1) 0) / 2] := sorry

/-! ## 5. Normal form (Section 3) -/
def rot (R : Matrix.orthogonalGroup (Fin 2) ℝ) (v : E2) : E2 :=
  (R.1 0 0 * v.1 + R.1 0 1 * v.2, R.1 1 0 * v.1 + R.1 1 1 * v.2)

theorem normal_form {α : ℝ} (hα : 0 < α) {Ω : Set E2} (hΩ : IsOpen Ω) (h0 : (0 : E2) ∈ Ω)
    {V : E2 → E2} (hV : IsCkα 1 α V Ω) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω, pd 0 (fun w => (V w).2) z - pd 1 (fun w => (V w).1) z = 1) :
    ∃ (Ω₁ : Set E2) (R : Matrix.orthogonalGroup (Fin 2) ℝ) (Φ Ψ : E2 → E2) (b : E2 → ℝ) (M : ℝ),
      IsOpen Ω₁ ∧ (0 : E2) ∈ Ω₁ ∧ Ω₁ ⊆ Ω ∧ IsCkα 1 α Φ Ω₁ ∧ Φ 0 = 0 ∧
      IsOpen (Φ '' Ω₁) ∧ IsCkα 1 α Ψ (Φ '' Ω₁) ∧ InvOn Ψ Φ Ω₁ (Φ '' Ω₁) ∧
      (∀ z ∈ Ω₁, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∀ w ∈ Φ '' Ω₁, ‖fderiv ℝ Ψ w‖ ≤ M) ∧
      IsCkα 1 α b (Φ '' Ω₁) ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω₁, rot R (V (Ψ w)) = (w.1, b w) := sorry          -- (3.1)

/-- zero set of the trace `h(y) = b(0,y)` -/
def trace (b : E2 → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- the projection of C(S) is null: it lies in `Ψ({0} × ℝ)`, a C¹ image of a Lebesgue-null set.
 (Mathlib: `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`) -/
theorem projCharSet_null {Ω₁ : Set E2} {Φ Ψ : E2 → E2} {b : E2 → ℝ} {R : Matrix.orthogonalGroup (Fin 2) ℝ}
    {V : E2 → E2} (hΦ : ContDiffOn ℝ 1 Ψ (Φ '' Ω₁))
    (hnf : ∀ w ∈ Φ '' Ω₁, rot R (V (Ψ w)) = (w.1, b w)) (hinv : InvOn Ψ Φ Ω₁ (Φ '' Ω₁)) :
    volume {z ∈ Ω₁ | V z = 0} = 0 := sorry

/-! ## 6. The planar estimate in normal form (Sections 4-5) -/
def Q (r : ℝ) : Set E2 := Ioo (-r) r ×ˢ Ioo (-r) r

structure NormalFormData (b : E2 → ℝ) (α r₀ L K : ℝ) : Prop where
  α_pos : 0 < α
  α_le : α ≤ 1
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  c1 : ContDiffOn ℝ 1 b (Q r₀)
  b0 : b 0 = 0
  grad_le : ∀ z ∈ Q r₀, |pd 0 b z| ≤ L ∧ |pd 1 b z| ≤ L
  holder : ∀ i, ∀ z ∈ Q r₀, ∀ w ∈ Q r₀, |pd i b z - pd i b w| ≤ K * ‖z - w‖ ^ α

/-- N = (x,b)/|(x,b)| -/
def Nvec (b : E2 → ℝ) (z : E2) : Fin 2 → ℝ := Nplanar (fun z => (z.1, b z)) z
/-- ∂ᵢ N_j -/
def dN (b : E2 → ℝ) (i j : Fin 2) (z : E2) : ℝ := pd i (fun w => Nvec b w j) z
/-- Frobenius norm |DN| -/
def dNabs (b : E2 → ℝ) (z : E2) : ℝ := √(∑ i, ∑ j, dN b i j z ^ 2)

/-- Lemma 4.1 -/
theorem pointwise_bound {b α r₀ L K} (hb : NormalFormData b α r₀ L K) :
    ∃ C > 0, ∀ z ∈ Q r₀, (z.1 ≠ 0 ∨ trace b z.2 ≠ 0) →
      dNabs b z ≤ C * (|trace b z.2| + |z.1| ^ (1 + α) + |z.1| * |deriv (trace b) z.2|) /
        (z.1 ^ 2 + trace b z.2 ^ 2) := sorry

/-- (4.3): integration in x -/
theorem lintegral_bound_4_3 {b α r₀ L K} (hb : NormalFormData b α r₀ L K) :
    ∃ C > 0, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Q r, ENNReal.ofReal (dNabs b z) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + α) +
          ∫ y in (-r)..r, |deriv (trace b) y| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := sorry

/-- Lemma 5.1 (logarithmic integral) -/
theorem log_integral {h : ℝ → ℝ} {α r₀ K : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) (hh0 : h 0 = 0)
    (hK : ∀ y ∈ Icc (-r₀) r₀, ∀ z ∈ Icc (-r₀) r₀, |deriv h y - deriv h z| ≤ K * |y - z| ^ α) :
    ∃ C, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2)) ≤
        ENNReal.ofReal (C * r) := sorry

/-- (5.4) -/
theorem integral_bound_normal_form {b α r₀ L K} (hb : NormalFormData b α r₀ L K) :
    ∃ C, ∀ r ∈ Ioc 0 r₀, ∫⁻ z in Q r, ENNReal.ofReal (dNabs b z) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 7. Distributional derivative of N (Section 7, repaired) -/
def Eset (b : E2 → ℝ) (r₀ : ℝ) : Set ℝ := {y | y ∈ Ioo (-r₀) r₀ ∧ b (0, y) = 0}
/-- jump `N⁺ - N⁻` of component j at (0,y), y ∈ E, cf. (7.2) -/
def jumpN (b : E2 → ℝ) (y : ℝ) (j : Fin 2) : ℝ :=
  2 * ![1, pd 0 b (0, y)] j / √(1 + pd 0 b (0, y) ^ 2)

/-- Proposition 7.1 in weak form.  NB: the paper's proof via `N_ε` claims
`∫|DN_ε| ≤ ∫|DN|`, which is false (Example 8.1); we instead prove this identity by Fubini plus
1-D integration by parts on slices (x-slices for ∂ₓ, y-slices at fixed x ≠ 0 for ∂ᵧ). -/
theorem weak_derivative_N {b α r₀ L K} (hb : NormalFormData b α r₀ L K) (i j : Fin 2) :
    Integrable (dN b i j) (volume.restrict (Q r₀)) ∧
    ∀ φ, TestFn (Q r₀) φ →
      ∫ z in Q r₀, Nvec b z j * pd i φ z =
        -(∫ z in Q r₀, dN b i j z * φ z) -
          (if i = 0 then ∫ y in Eset b r₀, jumpN b y j * φ (0, y) else 0) := sorry

theorem isBV_N {b α r₀ L K} (hb : NormalFormData b α r₀ L K) (j : Fin 2) :
    IsBV (Q r₀) (fun z => Nvec b z j) := sorry

theorem isW11_N_iff {b α r₀ L K} (hb : NormalFormData b α r₀ L K) {r : ℝ} (hr : r ∈ Ioc 0 r₀) (j : Fin 2) :
    (∀ j, IsW11 (Q r) (fun z => Nvec b z j)) ↔ volume (Eset b r) = 0 := sorry

/-! ## 8. Main theorem -/
theorem theorem_1_1_a {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2αSurface α S)
    (G : RiemMetric) :
    surfMeasure G α S (charSet α S) = 0 ∧
    ∀ U f, IsDefiningFn α S U f →
      AEStronglyMeasurable (Hmc f) ((surfMeasure G α S).restrict U) ∧
      ∀ p ∈ S ∩ U, ∃ C > 0, ∃ rp > 0, Metric.ball p rp ⊆ U ∧ ∀ r ∈ Ioo 0 rp,
        ∫⁻ q in Metric.ball p r, ENNReal.ofReal |Hmc f q| ∂(surfMeasure G α S) ≤ ENNReal.ofReal (C * r) := sorry

theorem theorem_1_1_b {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2αSurface α S)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S U f) :
    SurfBVloc S (nu f) (S ∩ U) ∧
    (SurfW11loc S (nu f) (S ∩ U) ↔ μH[1] (charSet α S ∩ U) = 0) := sorry

end HeisCurv
