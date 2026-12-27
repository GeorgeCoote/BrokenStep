import Mathlib
open MeasureTheory Set Metric Filter Topology
noncomputable section
namespace HeisCurv

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P := ℝ × ℝ

/-! ### Heisenberg data -/
def X1v (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2v (p : E3) : E3 := !₂[0, 1, p 0 / 2]
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1v p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2v p)
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal unit normal (junk value 0 on `W = 0`, since `x/0 = 0` in Lean) -/
def nu (f : E3 → ℝ) (p : E3) : ℝ × ℝ := (X1 f p / W f p, X2 f p / W f p)
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => (nu f q).1) p + X2 (fun q => (nu f q).2) p

/-- C^{2,α} on an open set -/
def C2Alpha (α : ℝ) (U : Set E3) (f : E3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U,
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ K * ‖x - y‖ ^ α

def IsDefiningFn (S : Set E3) (U : Set E3) (f : E3 → ℝ) (α : ℝ) : Prop :=
  IsOpen U ∧ C2Alpha α U f ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- embedded surface without boundary of class C^{2,α} -/
def IsC2AlphaSurface (α : ℝ) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFn S U f α

/-- characteristic set: `T_p S = D_p` -/
def charSet (α : ℝ) (S : Set E3) : Set E3 :=
  {p ∈ S | ∀ U f, p ∈ U → IsDefiningFn S U f α → W f p = 0}

/-! ### BV / Sobolev in the plane (Mathlib has no multi-dimensional BV) -/
def divF (φ : P → P) (x : P) : ℝ := fderiv ℝ (fun z => (φ z).1) x (1,0) + fderiv ℝ (fun z => (φ z).2) x (0,1)
def IsTest (Ω : Set P) (φ : P → P) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
def IsBVOn (Ω : Set P) (u : P → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ φ, IsTest Ω φ → (∀ x, (φ x).1 ^ 2 + (φ x).2 ^ 2 ≤ 1) →
    |∫ x in Ω, u x * divF φ x| ≤ M
def IsW11On (Ω : Set P) (u : P → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : P → P, IntegrableOn (fun x => (g x).1) Ω ∧ IntegrableOn (fun x => (g x).2) Ω ∧
    ∀ φ, IsTest Ω φ → ∫ x in Ω, u x * divF φ x = -∫ x in Ω, ((g x).1 * (φ x).1 + (g x).2 * (φ x).2)
def IsBVLoc (Ω : Set P) (u : P → ℝ) : Prop :=
  ∀ Ω' : Set P, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsBVOn Ω' u
def IsW11Loc (Ω : Set P) (u : P → ℝ) : Prop :=
  ∀ Ω' : Set P, IsOpen Ω' → IsCompact (closure Ω') → closure Ω' ⊆ Ω → IsW11On Ω' u

/-- C² chart of the surface -/
structure IsC2Chart (S : Set E3) (ψ : P → E3) (Ω : Set P) : Prop where
  open_dom : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  open_in_S : ∃ U, IsOpen U ∧ ψ '' Ω = S ∩ U
  homeo : Topology.IsInducing (Ω.domRestrict ψ)

/-- `ν : S → ℝ³` is BV_loc / W^{1,1}_loc, via all C² charts. `ν` is viewed in ℝ³ using `X1v, X2v`. -/
def nuR3 (f : E3 → ℝ) (p : E3) : E3 := (nu f p).1 • X1v p + (nu f p).2 • X2v p
def SurfBVLoc (S : Set E3) (F : E3 → E3) : Prop :=
  ∀ ψ Ω, IsC2Chart S ψ Ω → ∀ k : Fin 3, IsBVLoc Ω (fun z => F (ψ z) k)
def SurfW11Loc (S : Set E3) (F : E3 → E3) : Prop :=
  ∀ ψ Ω, IsC2Chart S ψ Ω → ∀ k : Fin 3, IsW11Loc Ω (fun z => F (ψ z) k)

/-- σ: any measure locally dominated by Euclidean area (covers any smooth Riemannian metric) -/
def LocallyDominated (σ : Measure E3) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ (C : NNReal) (r : ℝ), 0 < r ∧ σ.restrict (ball p r) ≤ C • (μH[2]).restrict (S ∩ ball p r)

/-! ### Main theorem -/
theorem main_a (α : ℝ) (hα : 0 < α ∧ α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface α S)
    (σ : Measure E3) (hσ : LocallyDominated σ S) :
    σ (charSet α S) = 0 ∧ ∀ U f, IsDefiningFn S U f α → ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧
      ∀ r, 0 < r → r < rp → ∫ x in S ∩ ball p r, |Hcurv f x| ∂σ ≤ C * r := sorry

theorem main_b (α : ℝ) (hα : 0 < α ∧ α ≤ 1) (S : Set E3) (hS : IsC2AlphaSurface α S)
    (U : Set E3) (f : E3 → ℝ) (hf : IsDefiningFn S U f α) :
    SurfBVLoc (S ∩ U) (nuR3 f) ∧
    (SurfW11Loc (S ∩ U) (nuR3 f) ↔ μH[1] (charSet α S ∩ U) = 0) := sorry


/-! ### Section 2: graph reduction -/
def leftTrans (a p : E3) : E3 := !₂[a 0 + p 0, a 1 + p 1, a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2]
lemma X_leftTrans (a : E3) (f : E3 → ℝ) (hf : Differentiable ℝ f) (p : E3) :
    X1 (f ∘ leftTrans a) p = X1 f (leftTrans a p) ∧ X2 (f ∘ leftTrans a) p = X2 f (leftTrans a p) := sorry
-- hence W, nu, Hcurv, charSet are left-invariant (lemmas `W_comp`, `Hcurv_comp`, `charSet_image`)

def pd1 (F : P → ℝ) (z : P) : ℝ := fderiv ℝ F z (1, 0)
def pd2 (F : P → ℝ) (z : P) : ℝ := fderiv ℝ F z (0, 1)
def C1Alpha (α : ℝ) (U : Set P) (F : P → ℝ) : Prop :=
  ContDiffOn ℝ 1 F U ∧ ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K * ‖x - y‖ ^ α

/-- V = (X1 f, X2 f) for f = t - g -/
def Vf (g : P → ℝ) (z : P) : P := (-(pd1 g z) - z.2 / 2, -(pd2 g z) + z.1 / 2)

lemma graph_reduction (α : ℝ) (S : Set E3) (hS : IsC2AlphaSurface α S) (p : E3) (hp : p ∈ charSet α S) :
    ∃ g : P → ℝ, ∃ Ω : Set P, IsOpen Ω ∧ (0 : P) ∈ Ω ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      C1Alpha α Ω (fun z => (Vf g z).1) ∧ C1Alpha α Ω (fun z => (Vf g z).2) ∧
      (∃ U, IsOpen U ∧ leftTrans (-p) '' S ∩ U = {q | q ∈ U ∧ ∃ z ∈ Ω, q = !₂[z.1, z.2, g z]}) := sorry
-- (g is C^{2,α}; the defining function is t - g)

lemma curl_V (g : P → ℝ) (hg : ContDiff ℝ 2 g) (z : P) :
    pd1 (fun w => (Vf g w).2) z - pd2 (fun w => (Vf g w).1) z = 1 := sorry   -- (2.3)

/-! ### Section 3: normal form -/
lemma normal_form (α : ℝ) (V : P → P) (Ω : Set P) (hΩ : IsOpen Ω) (h0 : (0:P) ∈ Ω)
    (hV1 : C1Alpha α Ω (fun z => (V z).1)) (hV2 : C1Alpha α Ω (fun z => (V z).2))
    (hV0 : V 0 = 0) (hcurl : ∀ z ∈ Ω, pd1 (fun w => (V w).2) z - pd2 (fun w => (V w).1) z = 1) :
    ∃ (R : P ≃L[ℝ] P) (Φ : OpenPartialHomeomorph P P) (b : P → ℝ),
      (∀ x, (R x).1 ^ 2 + (R x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2) ∧   -- R orthogonal
      (0:P) ∈ Φ.source ∧ Φ.source ⊆ Ω ∧ Φ 0 = 0 ∧
      ContDiffOn ℝ 1 Φ Φ.source ∧ ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      C1Alpha α Φ.target b ∧ b 0 = 0 ∧
      ∀ z ∈ Φ.target, R (V (Φ.symm z)) = (z.1, b z) := sorry
-- helper lemma needed: C^{1,α} is stable under composition with C^{1,α} maps, products, and matrix inversion
-- (to show b = Z₂ ∘ Φ⁻¹ ∈ C^{1,α}); this is not argued in the paper.

/-! ### Section 4: the pointwise bound -/
def Nf (b : P → ℝ) (z : P) : P := (z.1 / Real.sqrt (z.1^2 + b z^2), b z / Real.sqrt (z.1^2 + b z^2))
def hTrace (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)
def DNnorm (b : P → ℝ) (z : P) : ℝ :=
  Real.sqrt (pd1 (fun w => (Nf b w).1) z ^ 2 + pd2 (fun w => (Nf b w).1) z ^ 2 +
             pd1 (fun w => (Nf b w).2) z ^ 2 + pd2 (fun w => (Nf b w).2) z ^ 2)
def Q (r : ℝ) : Set P := Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r

lemma pointwise_bound (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1) (b : P → ℝ)
    (hb : C1Alpha α (Q r0) b) (hb0 : b 0 = 0) :
    ∃ C, ∀ x y, (x, y) ∈ Q r0 → (x, b (x, y)) ≠ 0 →
      DNnorm b (x, y) ≤ C * (|hTrace b y| + |x| ^ (1 + α) + |x| * |deriv (hTrace b) y|) /
        (x ^ 2 + hTrace b y ^ 2) := sorry

/-! ### Section 5 -/
lemma log_integral (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1) (h : ℝ → ℝ)
    (h0 : h 0 = 0) (hC : ContDiffOn ℝ 1 h (Icc (-r0) r0))
    (hH : ∃ K, ∀ x ∈ Icc (-r0) r0, ∀ y ∈ Icc (-r0) r0, |deriv h x - deriv h y| ≤ K * |x - y| ^ α) :
    ∃ C, ∀ r, 0 < r → r ≤ r0 →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry
-- ingredients in Mathlib: `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` (1D change of variables, (5.3)),
-- `MeasureTheory.integral_union`/countable additivity over the components Ij (`IsOpen.exists_..` / `ConnectedComponents`),
-- Hölder: `MeasureTheory.integral_mul_le_Lp_mul_Lq`.

theorem DN_integral_bound (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1) (b : P → ℝ)
    (hb : C1Alpha α (Q r0) b) (hb0 : b 0 = 0) :
    IntegrableOn (DNnorm b) (Q r0) ∧ ∃ C, ∀ r, 0 < r → r ≤ r0 → ∫ z in Q r, DNnorm b z ≤ C * r := sorry  -- (5.4)

/-! ### Section 7 -/
def Echar (b : P → ℝ) : Set ℝ := {y | hTrace b y = 0}
def Npm (b : P → ℝ) (s : ℝ) (y : ℝ) : P := (s / Real.sqrt (1 + pd1 b (0,y) ^ 2), s * pd1 b (0,y) / Real.sqrt (1 + pd1 b (0,y)^2))

/-- weak form of (7.1): for test functions φ ∈ C¹_c(Q r0): 
  ∫ N_k ∂_j φ = - ∫ (∂_j N_k) φ - δ_{j1} ∫_E (N⁺_k - N⁻_k) φ(0,y) dy -/
theorem weak_derivative_formula (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1) (b : P → ℝ)
    (hb : C1Alpha α (Q r0) b) (hb0 : b 0 = 0) (φ : P → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Q r0) :
    (∫ z in Q r0, (Nf b z).1 * pd1 φ z = -(∫ z in Q r0, pd1 (fun w => (Nf b w).1) z * φ z)
        - ∫ y in Echar b, ((Npm b 1 y).1 - (Npm b (-1) y).1) * φ (0, y)) ∧
    (∫ z in Q r0, (Nf b z).2 * pd1 φ z = -(∫ z in Q r0, pd1 (fun w => (Nf b w).2) z * φ z)
        - ∫ y in Echar b, ((Npm b 1 y).2 - (Npm b (-1) y).2) * φ (0, y)) ∧
    (∫ z in Q r0, (Nf b z).1 * pd2 φ z = -(∫ z in Q r0, pd2 (fun w => (Nf b w).1) z * φ z)) ∧
    (∫ z in Q r0, (Nf b z).2 * pd2 φ z = -(∫ z in Q r0, pd2 (fun w => (Nf b w).2) z * φ z)) := sorry
-- Proof: integrate by parts on {|x|>δ} (N is C¹ there since V=(x,b)≠0), let δ→0 using (5.4) and
-- dominated convergence for the boundary terms N(±δ,y)→N^±(y) (y∈E) or N(0,y) (y∉E). No BV trace theorem needed.

theorem N_BV (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1) (b : P → ℝ)
    (hb : C1Alpha α (Q r0) b) (hb0 : b 0 = 0) :
    IsBVOn (Q r0) (fun z => (Nf b z).1) ∧ IsBVOn (Q r0) (fun z => (Nf b z).2) := sorry
    -- via the weak formula (bounded RHS) -- avoids the faulty ε-regularisation of the paper

theorem N_W11_iff (α r0 : ℝ) (hα : 0 < α ∧ α ≤ 1) (hr0 : 0 < r0 ∧ r0 ≤ 1) (b : P → ℝ)
    (hb : C1Alpha α (Q r0) b) (hb0 : b 0 = 0) :
    (IsW11On (Q r0) (fun z => (Nf b z).1) ∧ IsW11On (Q r0) (fun z => (Nf b z).2)) ↔
      volume (Echar b ∩ Ioo (-r0) r0) = 0 := sorry

/-- invariance of BV_loc and W^{1,1}_loc under C¹ diffeomorphisms with bounded derivatives (change of variables) -/
lemma BVLoc_comp_diffeo (Φ : OpenPartialHomeomorph P P) (u : P → ℝ) (Ω : Set P) : True := trivial -- statement TBD

/-- Example 8.2 needs: any closed set is the zero set of a smooth nonnegative function (Whitney; not in Mathlib) -/
axiom smooth_nonneg_with_zero_set (E : Set ℝ) (hE : IsClosed E) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ⊤ h ∧ (∀ y, 0 ≤ h y) ∧ {y | h y = 0} = E

end HeisCurv
