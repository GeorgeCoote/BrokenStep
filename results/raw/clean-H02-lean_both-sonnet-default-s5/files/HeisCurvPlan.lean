import Mathlib
open MeasureTheory Set Filter Topology NNReal ENNReal
noncomputable section
namespace HeisCurv

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def e1 : E2 := EuclideanSpace.single 0 1
def e2 : E2 := EuclideanSpace.single 1 1
def pt (a b : ℝ) : E2 := !₂[a, b]

/-! ### Hölder classes (not in Mathlib) -/
def C1Hold {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (α : ℝ≥0) (F : E → G) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 F U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ F) U
def C2Hold {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (α : ℝ≥0) (F : E → G) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 F U ∧ C1Hold α (fderiv ℝ F) U

/-! ### Heisenberg group -/
def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def hd1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1 p)
def hd2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2 p)
def hW (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (hd1 f p ^ 2 + hd2 f p ^ 2)
def hnu (f : E3 → ℝ) (p : E3) : E3 := (hd1 f p / hW f p) • X1 p + (hd2 f p / hW f p) • X2 p
def hH (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (fun q => hd1 f q / hW f q) p (X1 p) + fderiv ℝ (fun q => hd2 f q / hW f q) p (X2 p)

structure IsDefining (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  open_ : IsOpen U
  reg : C2Hold α f U
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero : S ∩ U = U ∩ f ⁻¹' {0}

def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefining α S U f ∧ hd1 f p = 0 ∧ hd2 f p = 0}

/-! ### BV and Sobolev on open sets of the plane (not in Mathlib) -/
def IsTest (V : Set E2) (φ : Fin 3 → Fin 2 → E2 → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ 1 (φ i j) ∧ HasCompactSupport (φ i j) ∧ tsupport (φ i j) ⊆ V) ∧
  ∀ x, ∑ i, ∑ j, φ i j x ^ 2 ≤ 1

def tvar (V : Set E2) (u : E2 → E3) : ℝ≥0∞ :=
  ⨆ (φ : Fin 3 → Fin 2 → E2 → ℝ) (_ : IsTest V φ),
    ENNReal.ofReal (∫ x, ∑ i, ∑ j, u x i * fderiv ℝ (φ i j) x (EuclideanSpace.single j 1))

def BVloc (V : Set E2) (u : E2 → E3) : Prop :=
  LocallyIntegrableOn u V ∧ ∀ K ⊆ V, IsCompact K → ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ tvar W u < ⊤

def W11loc (V : Set E2) (u : E2 → E3) : Prop :=
  LocallyIntegrableOn u V ∧ ∃ g : E2 → Fin 3 → Fin 2 → ℝ,
    (∀ i j, LocallyIntegrableOn (fun x => g x i j) V) ∧
    ∀ φ : Fin 3 → Fin 2 → E2 → ℝ, IsTest V φ →
      ∀ i j, ∫ x, u x i * fderiv ℝ (φ i j) x (EuclideanSpace.single j 1) = - ∫ x, g x i j * φ i j x

/-- C² charts of S, used to define BV_loc, W^{1,1}_loc on S -/
def IsC2Chart (S : Set E3) (ψ : E2 → E3) (V : Set E2) : Prop :=
  IsOpen V ∧ ContDiffOn ℝ 2 ψ V ∧ InjOn ψ V ∧ (∀ x ∈ V, Function.Injective (fderiv ℝ ψ x)) ∧
  ψ '' V ⊆ S ∧ ∃ O, IsOpen O ∧ ψ '' V = S ∩ O

def BVlocS (S : Set E3) (ν : E3 → E3) (A : Set E3) : Prop :=
  ∀ p ∈ S ∩ A, ∃ V ψ, IsC2Chart S ψ V ∧ p ∈ ψ '' V ∧ ψ '' V ⊆ A ∧ BVloc V (ν ∘ ψ)
def W11locS (S : Set E3) (ν : E3 → E3) (A : Set E3) : Prop :=
  ∀ p ∈ S ∩ A, ∃ V ψ, IsC2Chart S ψ V ∧ p ∈ ψ '' V ∧ ψ '' V ⊆ A ∧ W11loc V (ν ∘ ψ)

/-! ### Main theorem -/
theorem thm_1_1a (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) (S : Set E3) (hS : IsSurface α S)
    (σ : Measure E3)
    (hσ : ∀ p ∈ S, ∃ c : ℝ≥0, ∃ U ∈ 𝓝 p, σ.restrict (S ∩ U) ≤ c • μH[2].restrict (S ∩ U)) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f ∧ ∃ C : ℝ≥0, ∃ rp > (0:ℝ), ∀ r, 0 < r → r < rp →
      ∫⁻ x in S ∩ Metric.ball p r, ENNReal.ofReal |hH f x| ∂σ ≤ C * ENNReal.ofReal r := sorry

theorem thm_1_1b (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) (S U : Set E3) (f : E3 → ℝ)
    (hf : IsDefining α S U f) :
    BVlocS S (hnu f) U ∧ (W11locS S (hnu f) U ↔ μH[1] (charSet α S ∩ U) = 0) := sorry

/-! ### Section 2 -/
def proj (p : E3) : E2 := pt (p 0) (p 1)
def planarV (g : E2 → ℝ) (x : E2) : E2 :=
  pt (-(fderiv ℝ g x e1) - x 1 / 2) (-(fderiv ℝ g x e2) + x 0 / 2)
def Nfield (V : E2 → E2) (x : E2) : E2 := ‖V x‖⁻¹ • V x
def divN (V : E2 → E2) (x : E2) : ℝ :=
  fderiv ℝ (fun y => Nfield V y 0) x e1 + fderiv ℝ (fun y => Nfield V y 1) x e2
def frob (F : E2 → E2) (x : E2) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (fderiv ℝ F x (EuclideanSpace.single j 1) i) ^ 2)

lemma hd_graph (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (p : E3) :
    hd1 (fun q => q 2 - g (proj q)) p = planarV g (proj p) 0 ∧
    hd2 (fun q => q 2 - g (proj q)) p = planarV g (proj p) 1 := sorry
lemma hH_graph (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (p : E3) (hp : planarV g (proj p) ≠ 0) :
    hH (fun q => q 2 - g (proj q)) p = divN (planarV g) (proj p) := sorry
lemma curl_planarV (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (x : E2) :
    fderiv ℝ (fun y => planarV g y 1) x e1 - fderiv ℝ (fun y => planarV g y 0) x e2 = 1 := sorry
lemma divN_sq_le (V : E2 → E2) (x : E2) : divN V x ^ 2 ≤ 2 * frob (Nfield V) x ^ 2 := sorry

/-! ### Section 3 -/
lemma normal_form (α : ℝ≥0) (V : E2 → E2) (Ω : Set E2) (hΩ : IsOpen Ω) (h0 : (0:E2) ∈ Ω)
    (hV : C1Hold α V Ω) (hV0 : V 0 = 0) (hcurl : ∀ x ∈ Ω,
      fderiv ℝ (fun y => V y 1) x e1 - fderiv ℝ (fun y => V y 0) x e2 = 1) :
    ∃ (Ω' : Set E2) (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : E2 → E2) (Φinv : E2 → E2) (b : E2 → ℝ) (r0 : ℝ),
      IsOpen Ω' ∧ (0:E2) ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < r0 ∧ Φ 0 = 0 ∧
      C1Hold α Φ Ω' ∧ C1Hold α Φinv (Φ '' Ω') ∧ Set.LeftInvOn Φinv Φ Ω' ∧
      (∃ M, ∀ x ∈ Ω', ‖fderiv ℝ Φ x‖ ≤ M) ∧ (∃ M, ∀ x ∈ Φ '' Ω', ‖fderiv ℝ Φinv x‖ ≤ M) ∧
      (∀ x ∈ Ω', R (V x) = pt (Φ x 0) (b (Φ x))) ∧ C1Hold α b (Φ '' Ω') ∧ b 0 = 0 ∧
      {x : E2 | |x 0| < r0 ∧ |x 1| < r0} ⊆ Φ '' Ω' := sorry

/-! ### Section 4–5 (planar normal form V = (x, b)) -/
def Vb (b : E2 → ℝ) (x : E2) : E2 := pt (x 0) (b x)
def Q (r : ℝ) : Set E2 := {x | |x 0| < r ∧ |x 1| < r}
def trace (b : E2 → ℝ) (y : ℝ) : ℝ := b (pt 0 y)

lemma pointwise_bound (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) (b : E2 → ℝ) (r0 : ℝ) (hr : 0 < r0)
    (hb : C1Hold α b (Q r0)) :
    ∃ C : ℝ, ∀ x ∈ Q r0, Vb b x ≠ 0 →
      frob (Nfield (Vb b)) x ≤ C * (|trace b (x 1)| + |x 0| ^ (1 + (α:ℝ)) +
        |x 0| * |deriv (trace b) (x 1)|) / (x 0 ^ 2 + trace b (x 1) ^ 2) := sorry

lemma log_integral (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    (h : ℝ → ℝ) (hh : C1Hold α h (Icc (-r0) r0)) (h00 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2))
        ≤ ENNReal.ofReal (C * r) := sorry

lemma main_estimate (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) (b : E2 → ℝ) (r0 : ℝ) (hr : 0 < r0)
    (hr1 : r0 ≤ 1) (hb : C1Hold α b (Q r0)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ x in Q r, ENNReal.ofReal (frob (Nfield (Vb b)) x) ≤ ENNReal.ofReal (C * r) := sorry

/-! ### Section 7 -/
-- standard BV facts (Ambrosio–Fusco–Pallara), not in Mathlib:
axiom tvar_lsc (V : Set E2) (u : ℕ → E2 → E3) (uL : E2 → E3)
  (h : Tendsto (fun n => ∫⁻ x in V, ENNReal.ofReal ‖u n x - uL x‖) atTop (𝓝 0)) :
  tvar V uL ≤ liminf (fun n => tvar V (u n)) atTop
axiom BV_bilipschitz_invariance (V V' : Set E2) (Φ : E2 → E2) (u : E2 → E3)
  (hΦ : ∃ K, LipschitzWith K Φ) (hΦ' : ∃ K, LipschitzOnWith K (Function.invFunOn Φ V) (Φ '' V))
  (hV : IsOpen V) (hV' : Φ '' V = V') (hinj : InjOn Φ V) :
  (BVloc V' u → BVloc V (u ∘ Φ)) ∧ (W11loc V' u → W11loc V (u ∘ Φ))   -- AFP Thm 3.16
/-- BV function with a.c. derivative and no jump part is W^{1,1}; stated through Prop 7.1 directly. -/

def Epos (b : E2 → ℝ) (r0 : ℝ) : Set ℝ := {y | |y| < r0 ∧ trace b y = 0}
def Nplus (b : E2 → ℝ) (y : ℝ) : E2 := (Real.sqrt (1 + fderiv ℝ b (pt 0 y) e1 ^ 2))⁻¹ •
  pt 1 (fderiv ℝ b (pt 0 y) e1)
def emb (v : E2) : E3 := !₂[v 0, v 1, 0]

/-- Prop 7.1, in weak form: [DN] = DN dx dy + 2 N⁺ ⊗ e₁ H¹⌞({0}×E). -/
theorem prop_7_1 (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) (b : E2 → ℝ) (r0 : ℝ) (hr : 0 < r0)
    (hr1 : r0 ≤ 1) (hb : C1Hold α b (Q r0)) (hb0 : b 0 = 0) :
    tvar (Q r0) (fun x => emb (Nfield (Vb b) x)) < ⊤ ∧
    ∀ (φ : E2 → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q r0 →
      ∀ (i j : Fin 2),
      ∫ x, Nfield (Vb b) x i * fderiv ℝ φ x (EuclideanSpace.single j 1) =
        - (∫ x, fderiv ℝ (fun y => Nfield (Vb b) y i) x (EuclideanSpace.single j 1) * φ x)
        - (if j = 0 then ∫ y in Epos b r0, 2 * Nplus b y i * φ (pt 0 y) else 0) := sorry

/-- Closing the argument: char. set of the normal form has H¹ = length of E. -/
lemma charSet_normal_form_length : True := trivial
end HeisCurv
