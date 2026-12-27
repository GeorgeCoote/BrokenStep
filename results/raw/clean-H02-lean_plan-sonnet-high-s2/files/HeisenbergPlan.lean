import Mathlib

/-!
# Plan: horizontal mean curvature near characteristic points in the Heisenberg group

Skeleton for a formalisation of Theorem 1.1 of `paper.pdf`.
Everything below is statement-only (`sorry`) except for the three `axiom`s of §9,
which are standard facts from the literature that are not in Mathlib.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section
namespace HeisenbergCurvature

/-! ## 0. Ambient spaces and Hölder classes -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)   -- ℝ³ with the Euclidean metric (balls, Hausdorff measure)
abbrev Pl := ℝ × ℝ                      -- the (x,y)–plane, with `volume` = Lebesgue measure

/-- `C^{k,α}` on a set `s`: `C^k` and `D^k u` locally α‑Hölder. -/
def IsCkα {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (u : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ k u s ∧
    ∀ x ∈ s, ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k u) V

/-! ## 1. The Heisenberg group, (1.1) -/

/-- `X₁ = ∂ₓ − (y/2) ∂ₜ`, `X₂ = ∂ᵧ + (x/2) ∂ₜ` as vectors in `ℝ³`. -/
def X1v (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2v (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def hvec (i : Fin 2) (p : E3) : E3 := if i = 0 then X1v p else X2v p

/-- `Xᵢ u` -/
def hder (i : Fin 2) (u : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ u p (hvec i p)

/-- Group law of `H` (left translation by `q`). -/
def lmul (q p : E3) : E3 :=
  !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- left translations are affine, invertible and preserve `X₁, X₂`. -/
theorem lmul_inv (q p : E3) : lmul (-q) (lmul q p) = p := sorry
theorem lmul_lipschitz (q : E3) : ∃ K : ℝ≥0, LipschitzWith K (lmul q) := sorry
theorem hder_comp_lmul (q : E3) (u : E3 → ℝ) (i : Fin 2) (p : E3) :
    hder i (u ∘ lmul q) p = hder i u (lmul q p) := sorry

/-! ## 2. Embedded surfaces, defining functions, characteristic set -/

/-- `f` is a `C^{2,α}` defining function for `S` on the open set `U`. -/
structure IsDefining (α : ℝ≥0) (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop where
  isOpen : IsOpen U
  smooth : IsCkα 2 α f U
  nondeg : ∀ x ∈ U, fderiv ℝ f x ≠ 0
  zeroset : S ∩ U = {x ∈ U | f x = 0}

/-- embedded surface without boundary of class `C^{2,α}` (locally a regular level set;
equivalent to the usual definition by the implicit function theorem). -/
def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefining α S f U

/-- characteristic points: `T_p S = D_p`. -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | tangentConeAt ℝ S p = (Submodule.span ℝ {X1v p, X2v p} : Set E3)}

/-- (1.2): `W`, the components of `ν`, `ν` itself, and `H`.  In Lean `x / 0 = 0`, so these are
total functions; on `{W = 0}` they take junk values, which is harmless since `σ(C(S)) = 0`. -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (hder 0 f p ^ 2 + hder 1 f p ^ 2)
def hN (f : E3 → ℝ) (i : Fin 2) (p : E3) : ℝ := hder i f p / Wf f p
def hnu (f : E3 → ℝ) (p : E3) : E3 := hN f 0 p • X1v p + hN f 1 p • X2v p
def hmc (f : E3 → ℝ) (p : E3) : ℝ := hder 0 (hN f 0) p + hder 1 (hN f 1) p

/-- Tangent cone of a regular level set is the kernel of the differential. -/
theorem tangentCone_eq_ker {α : ℝ≥0} {S : Set E3} {f : E3 → ℝ} {U : Set E3}
    (hf : IsDefining α S f U) {p : E3} (hp : p ∈ S ∩ U) :
    tangentConeAt ℝ S p = {v | fderiv ℝ f p v = 0} := sorry

/-- `p ∈ C(S) ↔ X₁ f = X₂ f = 0` (independent of the defining function). -/
theorem mem_charSet_iff {α : ℝ≥0} {S : Set E3} {f : E3 → ℝ} {U : Set E3}
    (hf : IsDefining α S f U) {p : E3} (hp : p ∈ S ∩ U) :
    p ∈ charSet S ↔ hder 0 f p = 0 ∧ hder 1 f p = 0 := sorry

/-! ## 3. Surface measure of a Riemannian metric -/

/-- smooth Riemannian metric on `ℝ³`. -/
structure RiemMetric where
  g : E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ)
  smooth : ContDiff ℝ ⊤ g
  symm : ∀ p v w, g p v w = g p w v
  pos : ∀ p v, v ≠ 0 → 0 < g p v v

def RiemMetric.mat (G : RiemMetric) (p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => G.g p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- density of the `G`-area element w.r.t. Euclidean `ℋ²` along a plane with unit conormal `n`:
`√det G · √(nᵀ G⁻¹ n)`. -/
def RiemMetric.areaDensity (G : RiemMetric) (p : E3) (n : E3) : ℝ :=
  Real.sqrt (G.mat p).det * Real.sqrt (n.ofLp ⬝ᵥ ((G.mat p)⁻¹ *ᵥ n.ofLp))

/-- `σ` is the surface measure of `S` induced by `G`. -/
def IsInducedMeasure (α : ℝ≥0) (G : RiemMetric) (S : Set E3) (σ : Measure E3) : Prop :=
  ∀ f U, IsDefining α S f U →
    σ.restrict U = ((μH[2] : Measure E3).restrict (S ∩ U)).withDensity
      (fun p => ENNReal.ofReal (G.areaDensity p ((‖gradient f p‖)⁻¹ • gradient f p)))

/-- The only property of `σ` used in the proof: `σ ≤ C ℋ²⌞S` locally. -/
def IsLocallyDominated (S : Set E3) (σ : Measure E3) : Prop :=
  ∀ p ∈ S, ∃ C : ℝ≥0, ∃ ε > 0, ∀ A, MeasurableSet A → A ⊆ ball p ε →
    σ A ≤ C * (μH[2] : Measure E3) (A ∩ S)

theorem isLocallyDominated_of_induced {α : ℝ≥0} {G : RiemMetric} {S : Set E3} {σ : Measure E3}
    (hS : IsSurface α S) (hσ : IsInducedMeasure α G S σ) : IsLocallyDominated S σ := sorry
-- (density is continuous, hence bounded on a small compact ball)

theorem isLocallyDominated_map_lmul {S : Set E3} {σ : Measure E3} (q : E3)
    (h : IsLocallyDominated S σ) : IsLocallyDominated (lmul q '' S) (σ.map (lmul q)) := sorry
-- via `LipschitzWith.hausdorffMeasure_image_le` for `lmul q` and `lmul (-q)`.

/-! ## 4. BV and Sobolev spaces (not in Mathlib): through test functions -/

def IsTestFn (Ω : Set Pl) (φ : Pl → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def pd1 (u : Pl → ℝ) (z : Pl) : ℝ := fderiv ℝ u z (1, 0)
def pd2 (u : Pl → ℝ) (z : Pl) : ℝ := fderiv ℝ u z (0, 1)

/-- `u ∈ BV(Ω)`: `sup { ∫ u div φ : φ ∈ C_c^∞(Ω;ℝ²), |φ| ≤ 1 } < ∞`. -/
def BVOn (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ φ₁ φ₂ : Pl → ℝ, IsTestFn Ω φ₁ → IsTestFn Ω φ₂ →
    (∀ z, φ₁ z ^ 2 + φ₂ z ^ 2 ≤ 1) → ∫ z in Ω, u z * (pd1 φ₁ z + pd2 φ₂ z) ≤ M

def LocBV (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  ∀ z ∈ Ω, ∃ V, IsOpen V ∧ z ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω ∧ BVOn V u

/-- `u ∈ W^{1,1}_loc(Ω)`: a locally integrable weak gradient exists. -/
def LocW11 (Ω : Set Pl) (u : Pl → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g₁ g₂ : Pl → ℝ,
    LocallyIntegrableOn g₁ Ω ∧ LocallyIntegrableOn g₂ Ω ∧
    ∀ φ, IsTestFn Ω φ →
      (∫ z in Ω, u z * pd1 φ z = - ∫ z in Ω, g₁ z * φ z) ∧
      (∫ z in Ω, u z * pd2 φ z = - ∫ z in Ω, g₂ z * φ z)

/-- `C²` chart of `S`. -/
structure IsC2Chart (S : Set E3) (Ω : Set Pl) (ψ : Pl → E3) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  injOn : InjOn ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  onto : ∃ W, IsOpen W ∧ ψ '' Ω = S ∩ W
  homeo : ∃ χ : E3 → Pl, ContinuousOn χ (ψ '' Ω) ∧ ∀ z ∈ Ω, χ (ψ z) = z

/-- `F ∈ BV_loc(S ∩ U; ℝ³)` / `W^{1,1}_loc`: componentwise, in every `C²` chart. -/
def LocBVOn (S U : Set E3) (F : E3 → E3) : Prop :=
  ∀ Ω ψ, IsC2Chart S Ω ψ → ψ '' Ω ⊆ U → ∀ i : Fin 3, LocBV Ω (fun z => F (ψ z) i)
def LocW11On (S U : Set E3) (F : E3 → E3) : Prop :=
  ∀ Ω ψ, IsC2Chart S Ω ψ → ψ '' Ω ⊆ U → ∀ i : Fin 3, LocW11 Ω (fun z => F (ψ z) i)

/-! ## 5. Planar normal form (Sections 3–4) -/

/-- `V = (X₁ f, X₂ f)` for `f = t − g`, (2.1). -/
def Vfield (g : Pl → ℝ) (z : Pl) : Pl := (-(pd1 g z) - z.2 / 2, -(pd2 g z) + z.1 / 2)

theorem Vfield_curl (g : Pl → ℝ) (hg : ContDiffOn ℝ 2 g (ball 0 1)) (z : Pl) (hz : z ∈ ball (0:Pl) 1) :
    pd1 (fun w => (Vfield g w).2) z - pd2 (fun w => (Vfield g w).1) z = 1 := sorry   -- (2.3)

/-- rotation of the plane -/
def rot (θ : ℝ) (z : Pl) : Pl :=
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2)

/-- Lemma 3.1 (normal form), for any `C^{1,α}` planar field with `V(0)=0` and curl `1` at `0`. -/
theorem normal_form_exists (α : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) (V : Pl → Pl)
    (hV : IsCkα 1 α V (ball 0 ρ)) (h0 : V 0 = 0)
    (hcurl : pd1 (fun w => (V w).2) 0 - pd2 (fun w => (V w).1) 0 = 1) :
    ∃ (θ : ℝ) (Ω : Set Pl) (Φ Ψ : Pl → Pl) (b : Pl → ℝ),
      IsOpen Ω ∧ (0 : Pl) ∈ Ω ∧ IsOpen (Φ '' Ω) ∧ Φ 0 = 0 ∧
      IsCkα 1 α Φ Ω ∧ IsCkα 1 α Ψ (Φ '' Ω) ∧
      (∀ z ∈ Ω, Ψ (Φ z) = z) ∧ (∀ w ∈ Φ '' Ω, Φ (Ψ w) = w) ∧
      (∃ C, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ C) ∧ (∃ C, ∀ w ∈ Φ '' Ω, ‖fderiv ℝ Ψ w‖ ≤ C) ∧
      IsCkα 1 α b (Φ '' Ω) ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω, rot θ (V (Ψ w)) = (w.1, b w) := sorry

/-- The data of Section 4: `V = (x, b(x,y))` on `Q_{r₀}` with `b ∈ C^{1,α}`, `b(0,0)=0`. -/
structure NormalForm (α : ℝ≥0) (r₀ : ℝ) (b bx by' : ℝ → ℝ → ℝ) (L K : ℝ≥0) : Prop where
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  hasx : ∀ x y, |x| < r₀ → |y| < r₀ → HasDerivAt (fun s => b s y) (bx x y) x
  hasy : ∀ x y, |x| < r₀ → |y| < r₀ → HasDerivAt (fun s => b x s) (by' x y) y
  boundx : ∀ x y, |x| < r₀ → |y| < r₀ → |bx x y| ≤ L
  boundy : ∀ x y, |x| < r₀ → |y| < r₀ → |by' x y| ≤ L
  holx : HolderOnWith K α (fun z : Pl => bx z.1 z.2) (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
  holy : HolderOnWith K α (fun z : Pl => by' z.1 z.2) (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
  b00 : b 0 0 = 0

/-- `N = (x, b)/√(x²+b²)`, its classical partial derivatives, Frobenius norm of `DN`. -/
def Nc (b : ℝ → ℝ → ℝ) (i : Fin 2) (x y : ℝ) : ℝ :=
  (if i = 0 then x else b x y) / Real.sqrt (x ^ 2 + b x y ^ 2)
def dxN (b : ℝ → ℝ → ℝ) (i : Fin 2) (x y : ℝ) : ℝ := deriv (fun s => Nc b i s y) x
def dyN (b : ℝ → ℝ → ℝ) (i : Fin 2) (x y : ℝ) : ℝ := deriv (fun s => Nc b i x s) y
def DNnorm (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt (∑ i, ((dxN b i x y) ^ 2 + (dyN b i x y) ^ 2))

/-- Lemma 4.1 (pointwise bound), with `h(y) = b(0,y)`, `h'(y) = b_y(0,y)`. -/
theorem pointwise_bound {α : ℝ≥0} {r₀ : ℝ} {b bx by' : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hb : NormalForm α r₀ b bx by' L K) (hα : 0 < α) :
    ∃ C : ℝ, ∀ x y, |x| < r₀ → |y| < r₀ → (x ≠ 0 ∨ b x y ≠ 0) →
      DNnorm b x y ≤ C * ((|b 0 y| + |x| ^ (1 + (α : ℝ)) + |x| * |by' 0 y|) /
                          (x ^ 2 + b 0 y ^ 2)) := sorry

/-- Integration in `x` (inequality (4.3)). -/
theorem Q_integral_bound {α : ℝ≥0} {r₀ : ℝ} {b bx by' : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hb : NormalForm α r₀ b bx by' L K) (hα : 0 < α) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r, ENNReal.ofReal (DNnorm b z.1 z.2) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + (α : ℝ)) +
          ∫ y in Ioo (-r) r, |by' 0 y| * Real.log (1 + r ^ 2 / b 0 y ^ 2))) := sorry

/-! ## 6. The logarithmic integral (Section 5) — pure real analysis -/

/-- Scaling of `F_r(τ) = log(1 + r²/τ²)` in `L^p`, (5.2). -/
theorem Fr_Lp_scaling (p L r : ℝ) (hp : 1 ≤ p) (hL : 0 < L) (hr : 0 < r) :
    ∫⁻ τ in Ioo (-(L * r)) (L * r), ENNReal.ofReal (Real.log (1 + r ^ 2 / τ ^ 2)) ^ p =
      ENNReal.ofReal r * ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2)) ^ p := sorry

theorem Fr_Lp_finite (p L : ℝ) (hp : 1 ≤ p) :
    ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (Real.log (1 + 1 / s ^ 2)) ^ p < ∞ := sorry

/-- Change of variables `τ = h(y)` on an interval where `h' ≠ 0`, (5.3). -/
theorem monotone_change_of_variables {h h' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    (hd : ∀ y ∈ I, HasDerivAt h (h' y) y) (hne : ∀ y ∈ I, h' y ≠ 0) (F : ℝ → ℝ≥0∞) :
    ∫⁻ y in I, ENNReal.ofReal |h' y| * F (h y) = ∫⁻ τ in h '' I, F τ := sorry

/-- Lemma 5.1. -/
theorem log_integral_bound (α : ℝ≥0) (hα : 0 < α) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (h h' : ℝ → ℝ) (hd : ∀ y ∈ Icc (-r₀) r₀, HasDerivAt h (h' y) y)
    (K : ℝ≥0) (hK : HolderOnWith K α h' (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|h' y| * Real.log (1 + r ^ 2 / h y ^ 2)) ≤
        ENNReal.ofReal (C * r) := sorry

/-- (5.4): main estimate in normal form. -/
theorem DN_integral_bound {α : ℝ≥0} {r₀ : ℝ} {b bx by' : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hb : NormalForm α r₀ b bx by' L K) (hα : 0 < α) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r, ENNReal.ofReal (DNnorm b z.1 z.2) ≤
        ENNReal.ofReal (C * r) := sorry   -- Q_integral_bound + log_integral_bound

/-! ## 7. Reductions from a surface to the normal form -/

/-- independence of the defining function (intrinsic formula `H = ⟨τ, D_τ ν⟩`). -/
theorem hmc_abs_eq {α : ℝ≥0} {S : Set E3} {f f' : E3 → ℝ} {U U' : Set E3}
    (hf : IsDefining α S f U) (hf' : IsDefining α S f' U') {p : E3} (hp : p ∈ S ∩ U ∩ U') :
    |hmc f p| = |hmc f' p| := sorry

theorem hnu_sign_eq {α : ℝ≥0} {S : Set E3} {f f' : E3 → ℝ} {U U' : Set E3}
    (hf : IsDefining α S f U) (hf' : IsDefining α S f' U') {p : E3} (hp : p ∈ S ∩ U ∩ U') :
    ∃ V ∈ 𝓝 p, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ S ∩ V, hnu f' x = s • hnu f x := sorry

/-- `L_q` carries defining functions, `C(S)`, `ν`, `H` to the same objects. -/
theorem isDefining_translate {α : ℝ≥0} {S : Set E3} {f : E3 → ℝ} {U : Set E3} (q : E3)
    (hf : IsDefining α S f U) :
    IsDefining α (lmul q '' S) (f ∘ lmul (-q)) (lmul q '' U) := sorry
theorem charSet_translate (S : Set E3) (q : E3) :
    charSet (lmul q '' S) = lmul q '' charSet S := sorry
theorem hmc_translate (q : E3) (f : E3 → ℝ) (p : E3) :
    hmc (f ∘ lmul q) p = hmc f (lmul q p) := sorry
theorem hnu_translate (q : E3) (f : E3 → ℝ) (p : E3) :
    hnu f (lmul q p) = fderiv ℝ (lmul q) p (hnu (f ∘ lmul q) p) := sorry
theorem fderiv_lmul_const (q p p' : E3) : fderiv ℝ (lmul q) p = fderiv ℝ (lmul q) p' := sorry

/-- Graph form at a characteristic point `p = 0` (implicit function theorem). -/
theorem exists_graph {α : ℝ≥0} {S : Set E3} (hS : IsSurface α S) (h0 : (0 : E3) ∈ charSet S) :
    ∃ (g : Pl → ℝ) (ρ : ℝ) (U : Set E3), 0 < ρ ∧ (0 : E3) ∈ U ∧
      IsCkα 2 α g (ball 0 ρ) ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      (∀ x ∈ U, ((x 0, x 1) : Pl) ∈ ball (0 : Pl) ρ) ∧
      IsDefining α S (fun x => x 2 - g (x 0, x 1)) U := sorry

/-- (2.1)–(2.2) for `f = t − g`: `hder i f = Vᵢ(x,y)`, hence `ν = N₁X₁ + N₂X₂`,
`H = ∂ₓN₁ + ∂ᵧN₂`, `|H| ≤ √2 |DN|` away from `{V = 0}`. -/
theorem hder_graph (g : Pl → ℝ) (x : E3) :
    hder 0 (fun x => x 2 - g (x 0, x 1)) x = (Vfield g (x 0, x 1)).1 ∧
    hder 1 (fun x => x 2 - g (x 0, x 1)) x = (Vfield g (x 0, x 1)).2 := sorry

/-- components of `V` and of the planar normal `N = V/|V|`. -/
def Vc (g : Pl → ℝ) (i : Fin 2) (z : Pl) : ℝ := if i = 0 then (Vfield g z).1 else (Vfield g z).2
def Npl (g : Pl → ℝ) (i : Fin 2) (z : Pl) : ℝ :=
  Vc g i z / Real.sqrt (Vc g 0 z ^ 2 + Vc g 1 z ^ 2)

/-- (2.2): `H = ∂ₓN₁ + ∂ᵧN₂` along the graph, hence `|H| ≤ |∂ₓN₁| + |∂ᵧN₂|`. -/
theorem hmc_graph (g : Pl → ℝ) (hg : ContDiffOn ℝ 2 g univ) (x : E3) :
    hmc (fun x => x 2 - g (x 0, x 1)) x = pd1 (Npl g 0) (x 0, x 1) + pd2 (Npl g 1) (x 0, x 1) := sorry

/-! ## 8. The measure-theoretic estimate (Theorem 1.1 (a)) -/

/-- Section 6, near a characteristic point at the origin, for a locally dominated measure. -/
theorem main_a_at_char {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    {σ : Measure E3} (hσ : IsLocallyDominated S σ) {f : E3 → ℝ} {U : Set E3}
    (hf : IsDefining α S f U) {p : E3} (hp : p ∈ charSet S) (hpU : p ∈ U) :
    (∃ ε > 0, σ (charSet S ∩ ball p ε) = 0) ∧ ∃ C : ℝ, ∃ rp > 0, ∀ r, 0 < r → r < rp →
      ∫⁻ x in S ∩ ball p r, ‖hmc f x‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- **Theorem 1.1 (a)**. -/
theorem main_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    (G : RiemMetric) {σ : Measure E3} (hσ : IsInducedMeasure α G S σ) :
    σ (charSet S) = 0 ∧
    ∀ f U, IsDefining α S f U → ∀ p ∈ S ∩ U, ∃ C : ℝ, ∃ rp > 0, ∀ r, 0 < r → r < rp →
      ∫⁻ x in S ∩ ball p r, ‖hmc f x‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 9. Standard facts from the literature, stated as axioms -/

/-- BV is invariant under `C¹` diffeomorphisms of open planar sets
(Ambrosio–Fusco–Pallara, Thm 3.16; for bi-Lipschitz maps). -/
axiom BV_comp_diffeo {Ω Ω' : Set Pl} {Φ Ψ : Pl → Pl} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hΦΩ : MapsTo Φ Ω Ω') (hΨΩ : MapsTo Ψ Ω' Ω)
    (h1 : ∀ z ∈ Ω, Ψ (Φ z) = z) (h2 : ∀ w ∈ Ω', Φ (Ψ w) = w) {u : Pl → ℝ} :
    LocBV Ω' u → LocBV Ω (u ∘ Φ)

/-- Same for `W^{1,1}_loc` (Ziemer, *Weakly differentiable functions*, Thm 2.2.2). -/
axiom W11_comp_diffeo {Ω Ω' : Set Pl} {Φ Ψ : Pl → Pl} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hΦΩ : MapsTo Φ Ω Ω') (hΨΩ : MapsTo Ψ Ω' Ω)
    (h1 : ∀ z ∈ Ω, Ψ (Φ z) = z) (h2 : ∀ w ∈ Ω', Φ (Ψ w) = w) {u : Pl → ℝ} :
    LocW11 Ω' u → LocW11 Ω (u ∘ Φ)

/-! ## 10. The horizontal normal (Section 7; Theorem 1.1 (b)) -/

/-- one–sided limits `N^±(y)` of (7.2). -/
def Ntr (bx : ℝ → ℝ → ℝ) (s : ℝ) (i : Fin 2) (y : ℝ) : ℝ :=
  s * (if i = 0 then 1 else bx 0 y) / Real.sqrt (1 + bx 0 y ^ 2)

/-- One–sided limits of `N` at points of `{0}×E`. -/
theorem Nc_tendsto_pm {α : ℝ≥0} {r₀ : ℝ} {b bx by' : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hb : NormalForm α r₀ b bx by' L K) {y : ℝ} (hy : |y| < r₀) (hE : b 0 y = 0) (i : Fin 2) :
    Tendsto (fun x => Nc b i x y) (𝓝[>] 0) (𝓝 (Ntr bx 1 i y)) ∧
    Tendsto (fun x => Nc b i x y) (𝓝[<] 0) (𝓝 (Ntr bx (-1) i y)) := sorry

/-- Proposition 7.1, in the form actually needed: an explicit integration–by–parts formula.
Deviation from the paper: instead of quoting the structure theory of BV traces
[AFP, §3.8] we prove (7.1) directly by Fubini and the 1‑D fundamental theorem of calculus
on `{x ≠ 0}` (where `N` is `C¹`), cutting out `|x| < δ` and letting `δ → 0`;
integrability of `DN` comes from (5.4).  This also removes the need for the
approximations `N_ε` and lower semicontinuity of the variation. -/
theorem prop71_ibp {α : ℝ≥0} {r₀ : ℝ} {b bx by' : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hb : NormalForm α r₀ b bx by' L K) (hα : 0 < α) (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀)
    (i : Fin 2) :
    let Q : Set Pl := Ioo (-r) r ×ˢ Ioo (-r) r
    let E : Set ℝ := {y | b 0 y = 0}
    IntegrableOn (fun z : Pl => dxN b i z.1 z.2) Q ∧ IntegrableOn (fun z : Pl => dyN b i z.1 z.2) Q ∧
    ∀ φ : Pl → ℝ, IsTestFn Q φ →
      (∫ z in Q, Nc b i z.1 z.2 * pd1 φ z =
        - (∫ z in Q, dxN b i z.1 z.2 * φ z)
        - ∫ y in Ioo (-r) r ∩ E, (Ntr bx 1 i y - Ntr bx (-1) i y) * φ (0, y)) ∧
      (∫ z in Q, Nc b i z.1 z.2 * pd2 φ z = - ∫ z in Q, dyN b i z.1 z.2 * φ z) := sorry

/-- `N ∈ BV(Q_r)`  (first half of Prop. 7.1). -/
theorem Nc_BV {α : ℝ≥0} {r₀ : ℝ} {b bx by' : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hb : NormalForm α r₀ b bx by' L K) (hα : 0 < α) (i : Fin 2) :
    BVOn (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀) (fun z => Nc b i z.1 z.2) := sorry

/-- `N ∈ W^{1,1}_loc(Q_r) ↔ |E ∩ (−r,r)| = 0`  (second half; uses `|N⁺ − N⁻| = 2`
and `ae_eq_zero_of_integral_contDiff_smul_eq_zero`). -/
theorem Nc_W11_iff {α : ℝ≥0} {r₀ : ℝ} {b bx by' : ℝ → ℝ → ℝ} {L K : ℝ≥0}
    (hb : NormalForm α r₀ b bx by' L K) (hα : 0 < α) (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) :
    (∀ i : Fin 2, LocW11 (Ioo (-r) r ×ˢ Ioo (-r) r) (fun z => Nc b i z.1 z.2)) ↔
      volume (Ioo (-r) r ∩ {y | b 0 y = 0}) = 0 := sorry

/-- Product with a `C¹` function preserves `BV_loc`/`W^{1,1}_loc` (for `ν₃ = (xN₂ − yN₁)/2`). -/
theorem LocBV_mul_C1 {Ω : Set Pl} (hΩ : IsOpen Ω) {u a : Pl → ℝ} (ha : ContDiff ℝ 1 a) :
    LocBV Ω u → LocBV Ω (fun z => a z * u z) := sorry
theorem LocW11_mul_C1 {Ω : Set Pl} (hΩ : IsOpen Ω) {u a : Pl → ℝ} (ha : ContDiff ℝ 1 a) :
    LocW11 Ω u → LocW11 Ω (fun z => a z * u z) := sorry
-- (for `W^{1,1}` the converse `u = a⁻¹ (a u)` is not available at `a = 0`; for `ν` the converse
--  is obtained from the first two components, which are `N₁, N₂` themselves.)

/-- Chart independence: BV_loc / W^{1,1}_loc on `S` can be tested in any single `C²` chart
(transition maps are `C²` diffeomorphisms, then `BV_comp_diffeo`, `W11_comp_diffeo`). -/
theorem chart_independence {S : Set E3} {Ω₁ Ω₂ : Set Pl} {ψ₁ ψ₂ : Pl → E3}
    (h₁ : IsC2Chart S Ω₁ ψ₁) (h₂ : IsC2Chart S Ω₂ ψ₂) {u : E3 → ℝ} :
    LocBV Ω₁ (u ∘ ψ₁) → ∀ z ∈ Ω₂, ψ₂ z ∈ ψ₁ '' Ω₁ → ∃ V ∈ 𝓝 z, LocBV (V ∩ Ω₂) (u ∘ ψ₂) := sorry

/-- **Theorem 1.1 (b)**. -/
theorem main_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    {f : E3 → ℝ} {U : Set E3} (hf : IsDefining α S f U) :
    LocBVOn S U (hnu f) ∧
    (LocW11On S U (hnu f) ↔ (μH[1] : Measure E3) (charSet S ∩ U) = 0) := sorry

/-! ## 11. Examples (Section 8) -/

def exG (h : ℝ → ℝ) (z : Pl) : ℝ := -z.1 ^ 2 / 2 - z.1 * z.2 / 2 - ∫ s in (0 : ℝ)..z.2, h s
def exSurf (h : ℝ → ℝ) : Set E3 := {p | p 2 = exG h (p 0, p 1)}

theorem exSurf_isSurface (α : ℝ≥0) (h : ℝ → ℝ) (hh : IsCkα 1 α h univ) : IsSurface α (exSurf h) := sorry
theorem exSurf_charSet (α : ℝ≥0) (h : ℝ → ℝ) (hh : IsCkα 1 α h univ) :
    charSet (exSurf h) = {p | p ∈ exSurf h ∧ p 0 = 0 ∧ h (p 1) = 0} := sorry
/-- Example 8.1: `h = 0` — `ν` is BV but not `W^{1,1}`, while `H = 0` a.e. -/
theorem example_8_1 :
    let S := exSurf (fun _ => 0)
    LocBVOn S univ (hnu (fun x => x 2 - exG (fun _ => 0) (x 0, x 1))) ∧
    ¬ LocW11On S univ (hnu (fun x => x 2 - exG (fun _ => 0) (x 0, x 1))) := sorry
/-- Example 8.2: positive-length zero set of a smooth `h ≥ 0`. -/
theorem example_8_2 (K : Set ℝ) (hK : IsCompact K) (hint : interior K = ∅) (hpos : 0 < volume K)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ⊤ h) (hnn : ∀ y, 0 ≤ h y) (hz : {y | h y = 0} = K) :
    let f := fun x : E3 => x 2 - exG h (x 0, x 1)
    LocBVOn (exSurf h) univ (hnu f) ∧ ¬ LocW11On (exSurf h) univ (hnu f) := sorry

end HeisenbergCurvature
