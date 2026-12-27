import Mathlib

/-!
# Plan: Horizontal mean curvature and horizontal normal near characteristic points
# in the first Heisenberg group (Theorem 1.1)

All statements below are intended to typecheck; proofs are `sorry` except for the
two `axiom`s of Section 9 (standard facts on BV / Sobolev functions that are not in Mathlib).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace Heis

/-! ## 0. Ambient spaces -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)   -- ℝ³ with Euclidean norm (balls B(p,r))
abbrev E2 := EuclideanSpace ℝ (Fin 2)   -- the (x,y)-plane

/-! ## 1. Hölder classes C^{k,α}

Mathlib has `ContDiff` and `HolderOnWith` but no `C^{k,α}`. We use the *local* Hölder condition
(Hölder on every compact subset), which is all the paper uses. -/

section Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def CkAlpha (k : ℕ) (α : ℝ≥0) (U : Set E) (f : E → F) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ k f U ∧
    ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) K

/-- Hölder closure properties used repeatedly (products, quotients by non-vanishing functions,
composition with `C¹` maps, inverse of a `C^{1,α}` diffeo is `C^{1,α}`). -/
lemma CkAlpha.comp_C1 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ≥0} {U : Set F} {V : Set E} {f : F → G} {φ : E → F}
    (hf : CkAlpha 1 α U f) (hφ : ContDiffOn ℝ 1 φ V) (hV : IsOpen V) (hm : MapsTo φ V U) :
    CkAlpha 1 α V (f ∘ φ) := sorry
-- (similar: `mul`, `div`, `inverse of C^{1,α} diffeo`, and the passage C^{2,α} → C^{1,α} of ∇g)
end Holder

/-! ## 2. The Heisenberg group, horizontal quantities -/

/-- `X₁ = ∂ₓ - (y/2)∂ₜ`, `X₂ = ∂ᵧ + (x/2)∂ₜ` as vector fields on `ℝ³`. -/
def X₁ (q : E3) : E3 := !₂[1, 0, -(q 1) / 2]
def X₂ (q : E3) : E3 := !₂[0, 1, (q 0) / 2]
def Xvec (i : Fin 2) (q : E3) : E3 := if i = 0 then X₁ q else X₂ q

/-- horizontal derivative `X_i f`. -/
def Xf (i : Fin 2) (f : E3 → ℝ) (q : E3) : ℝ := fderiv ℝ f q (Xvec i q)

/-- `W = |(X₁f, X₂f)|`. -/
def W (f : E3 → ℝ) (q : E3) : ℝ := Real.sqrt (Xf 0 f q ^ 2 + Xf 1 f q ^ 2)

/-- components of the horizontal unit normal `N = (X₁f, X₂f)/W` (junk value 0 where `W = 0`). -/
def Ncomp (i : Fin 2) (f : E3 → ℝ) (q : E3) : ℝ := Xf i f q / W f q

/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)`. -/
def hCurv (f : E3 → ℝ) (q : E3) : ℝ := Xf 0 (Ncomp 0 f) q + Xf 1 (Ncomp 1 f) q

/-- the horizontal normal `ν = N₁X₁ + N₂X₂`, as a map into `ℝ³`. -/
def hNu (f : E3 → ℝ) (q : E3) : E3 := Ncomp 0 f q • X₁ q + Ncomp 1 f q • X₂ q

/-- left translation by `q` (affine diffeomorphism of `ℝ³`). -/
def lt (q p : E3) : E3 := !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-- `X_i` is left-invariant. -/
lemma Xf_comp_lt (i : Fin 2) (f : E3 → ℝ) (hf : Differentiable ℝ f) (q p : E3) :
    Xf i (f ∘ lt q) p = Xf i f (lt q p) := sorry

/-! ## 3. Surfaces, characteristic set, surface measure -/

/-- `f` is a `C^{2,α}` defining function for `S` on `U`. -/
structure DefiningFn (α : ℝ≥0) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  reg : CkAlpha 2 α U f
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero : S ∩ U = {q ∈ U | f q = 0}

/-- embedded `C^{2,α}` surface without boundary (locally a regular level set). -/
def IsC2AlphaSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ DefiningFn α S U f

/-- horizontal plane `D_p = span{X₁(p), X₂(p)}`. -/
def horiz (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {X₁ p, X₂ p}

/-- characteristic points: `T_pS = D_p` (tangent space via Mathlib's tangent cone). -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | Submodule.span ℝ (tangentConeAt ℝ S p) = horiz p}

/-- Basic lemma: `p` is characteristic iff `W f p = 0` for one (equivalently any) defining
function; in that case, a graph `t = g(x,y)` description exists (implicit function thm). -/
lemma mem_charSet_iff {α} {S U f} (hf : DefiningFn α S U f) {p} (hp : p ∈ S ∩ U) :
    p ∈ charSet S ↔ W f p = 0 := sorry

/-- Riemannian surface measure for a (smooth, positive definite) metric `G` on `ℝ³`,
characterised through the area formula in every `C¹` local parametrisation. -/
def gram (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (γ : E2 → E3) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    (fderiv ℝ γ z (EuclideanSpace.single i 1)).ofLp ⬝ᵥ
      (G (γ z)).mulVec (fderiv ℝ γ z (EuclideanSpace.single j 1)).ofLp

def IsRiemannianSurfaceMeasure (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (S : Set E3)
    (σ : Measure E3) : Prop :=
  σ Sᶜ = 0 ∧
  ∀ (Ω : Set E2) (γ : E2 → E3), IsOpen Ω → ContDiffOn ℝ 1 γ Ω → InjOn γ Ω →
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ γ z)) →
    (∃ O, IsOpen O ∧ γ '' Ω = S ∩ O) →
    (∃ g, ContinuousOn g (γ '' Ω) ∧ ∀ z ∈ Ω, g (γ z) = z) →
    σ.restrict (γ '' Ω) =
      Measure.map γ ((volume.restrict Ω).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (gram G γ z).det)))

/-- Standard (area formula / existence of Riemannian measure of a `C¹` surface). -/
axiom exists_surfaceMeasure (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ i j, ContDiff ℝ ⊤ (fun q => G q i j))
    (hpos : ∀ q, (G q).PosDef) (α : ℝ≥0) (S : Set E3) (hS : IsC2AlphaSurface α S) :
    ∃ σ, IsRiemannianSurfaceMeasure G S σ

/-! ## 4. BV and Sobolev spaces on planar open sets (not in Mathlib) -/

/-- partial derivative `∂_j`. -/
def pd (j : Fin 2) (u : E2 → ℝ) (z : E2) : ℝ := fderiv ℝ u z (EuclideanSpace.single j 1)

def TestFn (Ω : Set E2) (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g = ∂_j u` in the sense of distributions on `Ω`. -/
def IsWeakPartial (Ω : Set E2) (u : E2 → ℝ) (j : Fin 2) (g : E2 → ℝ) : Prop :=
  ∀ φ, TestFn Ω φ → ∫ z in Ω, u z * pd j φ z = - ∫ z in Ω, g z * φ z

def IsW11 (Ω : Set E2) (u : E2 → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∀ j, ∃ g, IntegrableOn g Ω ∧ IsWeakPartial Ω u j g

/-- total variation `|Du|(Ω) = sup { ∫ u div φ : φ ∈ C¹_c(Ω;ℝ²), |φ| ≤ 1 }`. -/
def totalVar (Ω : Set E2) (u : E2 → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : Fin 2 → E2 → ℝ) (_ : (∀ j, TestFn Ω (φ j)) ∧ ∀ z, ∑ j, φ j z ^ 2 ≤ 1),
    ENNReal.ofReal (∫ z in Ω, u z * ∑ j, pd j (φ j) z)

def IsBV (Ω : Set E2) (u : E2 → ℝ) : Prop := IntegrableOn u Ω ∧ totalVar Ω u < ∞

def IsBVloc (Ω : Set E2) (u : E2 → ℝ) : Prop := ∀ z ∈ Ω, ∃ ε > 0, ball z ε ⊆ Ω ∧ IsBV (ball z ε) u
def IsW11loc (Ω : Set E2) (u : E2 → ℝ) : Prop := ∀ z ∈ Ω, ∃ ε > 0, ball z ε ⊆ Ω ∧ IsW11 (ball z ε) u

/-- `C²` local parametrisation `ψ : Ω → S` (a `C²` chart of the embedded surface). -/
structure IsC2Chart (S : Set E3) (ψ : E2 → E3) (Ω : Set E2) : Prop where
  open_ : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  relopen : ∃ O, IsOpen O ∧ ψ '' Ω = S ∩ O
  invcont : ∃ g, ContinuousOn g (ψ '' Ω) ∧ ∀ z ∈ Ω, g (ψ z) = z

/-- `ν ∈ BV_loc(S ∩ U; ℝ³)`, defined through `C²` charts. -/
def IsBVlocOn (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ (ψ : E2 → E3) (Ω : Set E2), IsC2Chart S ψ Ω ∧ ψ '' Ω ⊆ U ∧ p ∈ ψ '' Ω ∧
    ∀ i : Fin 3, IsBVloc Ω (fun z => ν (ψ z) i)

def IsW11locOn (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ (ψ : E2 → E3) (Ω : Set E2), IsC2Chart S ψ Ω ∧ ψ '' Ω ⊆ U ∧ p ∈ ψ '' Ω ∧
    ∀ i : Fin 3, IsW11loc Ω (fun z => ν (ψ z) i)

/-! ## 5. THE MAIN THEOREM -/

/-- **Theorem 1.1(a).**  `S` a `C^{2,α}` surface, `σ` a Riemannian surface measure. -/
theorem theorem_1_1_a (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsC2AlphaSurface α S) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ i j, ContDiff ℝ ⊤ (fun q => G q i j))
    (hGpos : ∀ q, (G q).PosDef) (σ : Measure E3) (hσ : IsRiemannianSurfaceMeasure G S σ) :
    σ (charSet S) = 0 ∧
    ∀ (U : Set E3) (f : E3 → ℝ), DefiningFn α S U f → ∀ p ∈ S ∩ U,
      ∃ (C rp : ℝ), 0 < rp ∧ ball p rp ⊆ U ∧
        (∀ r, 0 < r → r < rp →
          ∫⁻ q in S ∩ ball p r, ENNReal.ofReal |hCurv f q| ∂σ ≤ ENNReal.ofReal (C * r)) ∧
        IntegrableOn (hCurv f) (S ∩ ball p rp) σ := sorry

/-- **Theorem 1.1(b).** -/
theorem theorem_1_1_b (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsC2AlphaSurface α S) (U : Set E3) (f : E3 → ℝ) (hf : DefiningFn α S U f) :
    IsBVlocOn S U (hNu f) ∧ (IsW11locOn S U (hNu f) ↔ μH[1] (charSet S ∩ U) = 0) := sorry

/-! ## 6. Reduction to a planar field (Section 2) -/

/-- (6a) well-definedness: `|H|` and `ν` up to sign do not depend on the defining function.
(The paper asserts this; the proof uses `X_i = N_i N + N_i^⊥ N^⊥` and `N^⊥ f = 0`:
`H = Σ N_i^⊥ N^⊥(N_i)` only involves derivatives tangent to `S`.) -/
lemma hCurv_abs_indep {α S U₁ U₂ f₁ f₂} (h₁ : DefiningFn α S U₁ f₁) (h₂ : DefiningFn α S U₂ f₂)
    {q} (hq₁ : q ∈ S ∩ U₁) (hq₂ : q ∈ S ∩ U₂) (hW : W f₁ q ≠ 0) :
    |hCurv f₁ q| = |hCurv f₂ q| := sorry

lemma hNu_sign_indep {α S U₁ U₂ f₁ f₂} (h₁ : DefiningFn α S U₁ f₁) (h₂ : DefiningFn α S U₂ f₂)
    {p} (hp₁ : p ∈ S ∩ U₁) (hp₂ : p ∈ S ∩ U₂) :
    ∃ (s : ℝ) (_ : s = 1 ∨ s = -1) (O : Set E3), IsOpen O ∧ p ∈ O ∧
      ∀ q ∈ S ∩ O, hNu f₂ q = s • hNu f₁ q := sorry

/-- (6b) graph reduction at a characteristic point `0`, after a left translation. -/
lemma graph_at_char {α : ℝ≥0} {S U f} (hf : DefiningFn α S U f) (hp : (0 : E3) ∈ charSet S)
    (h0 : (0 : E3) ∈ U) :
    ∃ (g : E2 → ℝ) (Ω : Set E2) (T : ℝ), 0 ∈ Ω ∧ CkAlpha 2 α Ω g ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      ∃ O : Set E3, IsOpen O ∧ (0:E3) ∈ O ∧
        S ∩ O = {q ∈ O | q 2 = g (!₂[q 0, q 1])} := sorry

/-- planar field `V = (X₁f, X₂f) = (-g_x - y/2, -g_y + x/2)` for `f = t - g`, and `V` has
`curl V = ∂ₓV₂ - ∂ᵧV₁ = 1`. -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 :=
  !₂[-pd 0 g z - z 1 / 2, -pd 1 g z + z 0 / 2]

lemma curl_V {g : E2 → ℝ} {Ω} (hg : CkAlpha 2 1 Ω g) :
    ∀ z ∈ Ω, pd 0 (fun w => Vfield g w 1) z - pd 1 (fun w => Vfield g w 0) z = 1 := sorry

/-- planar unit normal `N = V/|V|` (`N = 0` where `V = 0`) and `ν = (N₁, N₂, (xN₂ - yN₁)/2)`. -/
def Nplanar (V : E2 → E2) (z : E2) : E2 := (‖V z‖)⁻¹ • V z

lemma hNu_graph {g : E2 → ℝ} (q : E3) :
    hNu (fun q : E3 => q 2 - g !₂[q 0, q 1]) q =
      !₂[(Nplanar (Vfield g) !₂[q 0, q 1]) 0, (Nplanar (Vfield g) !₂[q 0, q 1]) 1,
         (q 0 * (Nplanar (Vfield g) !₂[q 0, q 1]) 1 - q 1 * (Nplanar (Vfield g) !₂[q 0, q 1]) 0) / 2] :=
  sorry

/-- `H = div N` and `|H|² ≤ 2|DN|²` (2.2) -/
lemma hCurv_graph_le {g : E2 → ℝ} (z : E2) (hz : Vfield g z ≠ 0) (hN : DifferentiableAt ℝ (Nplanar (Vfield g)) z) :
    |hCurv (fun q : E3 => q 2 - g !₂[q 0, q 1]) !₂[z 0, z 1, g z]| ≤
      Real.sqrt 2 * ‖fderiv ℝ (Nplanar (Vfield g)) z‖ := sorry
-- (Frobenius norm of `DN`; one can use `HilbertSchmidt` norm, or define `frobSq` explicitly
--  by summing squares of the 4 partial derivatives, which is what the planar part uses.)

/-! ## 7. Normal form (Section 3) -/

/-- Lemma 3.1.  `V : Ω → ℝ²` of class `C^{1,α}`, `V 0 = 0`, `curl V = 1`. -/
theorem normal_form {α : ℝ≥0} {Ω : Set E2} {V : E2 → E2} (hΩ : (0 : E2) ∈ Ω)
    (hV : CkAlpha 1 α Ω V) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω, pd 0 (fun w => V w 1) z - pd 1 (fun w => V w 0) z = 1) :
    ∃ (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : OpenPartialHomeomorph E2 E2) (b : ℝ → ℝ → ℝ) (Λ : ℝ),
      0 < Λ ∧ 0 ∈ Φ.source ∧ Φ.source ⊆ Ω ∧ Φ 0 = 0 ∧
      CkAlpha 1 α Φ.source Φ ∧ CkAlpha 1 α Φ.target Φ.symm ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M) ∧
      (∀ u v, (!₂[u, v] : E2) ∈ Φ.target → R (V (Φ.symm !₂[u, v])) = !₂[u, b u v]) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : E2, ‖z‖ < r → ‖Φ z‖ < Λ * r) ∧   -- Φ(disc) ⊆ Q_{Λr}
      b 0 0 = 0 := sorry
-- proof: inverse function theorem (`ContDiffAt.toOpenPartialHomeomorph`), Hölder regularity of the
-- inverse via `D(Φ⁻¹) = (DΦ)⁻¹ ∘ Φ⁻¹` (`CkAlpha.comp_C1`, smoothness of `Ring.inverse`).

/-- (3.3) chain rule + change of variables. -/
lemma transfer_DN {V : E2 → E2} {R : E2 ≃ₗᵢ[ℝ] E2} {Φ : OpenPartialHomeomorph E2 E2}
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb1 : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb2 : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M)
    (A : Set E2) (hA : A ⊆ Φ.source) {Ntil : E2 → E2}
    (hN : ∀ z ∈ A, Nplanar V z = R.symm (Ntil (Φ z))) :
    ∃ C, ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ (Nplanar V) z‖ ≤
      ENNReal.ofReal C * ∫⁻ w in Φ '' A, ENNReal.ofReal ‖fderiv ℝ Ntil w‖ := sorry

/-! ## 8. Planar analysis in the normal form `V = (x, b(x,y))` (Sections 4, 5) -/

/-- Normal field of `(x, b(x,y))`. -/
def Nx (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + b x y ^ 2)
def Ny (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := b x y / Real.sqrt (x ^ 2 + b x y ^ 2)

/-- squared Frobenius norm of `D N` (classical derivative). -/
def dN (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt ((deriv (fun s => Nx b s y) x) ^ 2 + (deriv (fun t => Nx b x t) y) ^ 2 +
    (deriv (fun s => Ny b s y) x) ^ 2 + (deriv (fun t => Ny b x t) y) ^ 2)

/-- Standing hypotheses of Section 4: `b ∈ C^{1,α}(Q_{r₀})`, `|∇b| ≤ L`, Hölder constant `K`. -/
structure NF (b bx bY : ℝ → ℝ → ℝ) (α r₀ L K : ℝ) : Prop where
  α_pos : 0 < α
  α_le : α ≤ 1
  r₀_pos : 0 < r₀
  r₀_le : r₀ ≤ 1
  hasx : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, HasDerivAt (fun s => b s y) (bx x y) x
  hasy : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, HasDerivAt (fun t => b x t) (bY x y) y
  contx : ContinuousOn (fun p : ℝ × ℝ => bx p.1 p.2) (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
  conty : ContinuousOn (fun p : ℝ × ℝ => bY p.1 p.2) (Ioo (-r₀) r₀ ×ˢ Ioo (-r₀) r₀)
  boundx : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, |bx x y| ≤ L
  boundy : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, |bY x y| ≤ L
  holx : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, ∀ x' ∈ Ioo (-r₀) r₀, ∀ y' ∈ Ioo (-r₀) r₀,
    |bx x y - bx x' y'| ≤ K * (|x - x'| + |y - y'|) ^ α
  holy : ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, ∀ x' ∈ Ioo (-r₀) r₀, ∀ y' ∈ Ioo (-r₀) r₀,
    |bY x y - bY x' y'| ≤ K * (|x - x'| + |y - y'|) ^ α
  b00 : b 0 0 = 0

/-- **Lemma 4.1** (pointwise bound), with `h(y) = b(0,y)`, `h'(y) = ∂ᵧb(0,y)`. -/
lemma pointwise_bound {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) :
    ∃ C : ℝ, ∀ x ∈ Ioo (-r₀) r₀, ∀ y ∈ Ioo (-r₀) r₀, (x ≠ 0 ∨ b 0 y ≠ 0) →
      dN b x y ≤ C * (|b 0 y| + |x| ^ (1 + α) + |x| * |bY 0 y|) / (x ^ 2 + b 0 y ^ 2) := sorry
-- sub-lemmas: formulas `∂ₓN = (b - x bₓ)(b,-x)/ρ³`, `∂ᵧN = x b_y (-b,x)/ρ³`,
--   `x²+h² ≤ (2+2L²)(x²+b²)`, `b - x bₓ = h + ∫₀ˣ (bₓ(s,y) - bₓ(x,y)) ds`.

/-- elementary `x`-integrals (explicit antiderivatives: `arctan` and `½ log(x²+h²)`). -/
lemma integral_abs_div_le (h r : ℝ) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := sorry
lemma integral_abs_x_div (h r : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := sorry

/-- (4.3): reduction of `∫_{Q_r}|DN|` to a one–variable logarithmic integral. -/
lemma integral_DN_le_log {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r, ENNReal.ofReal (dN b z.1 z.2) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + α) +
          ∫ y in (-r)..r, |bY 0 y| * Real.log (1 + r ^ 2 / b 0 y ^ 2))) := sorry
-- (uses Tonelli `lintegral_prod`, null set `{y | h y = 0 ∧ h' y ≠ 0}` since these zeros are isolated.)

/-- **Lemma 5.1** (logarithmic integral).  With `lintegral` to avoid integrability issues. -/
lemma log_integral {h h' : ℝ → ℝ} {α r₀ K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1)
    (hd : ∀ y ∈ Icc (-r₀) r₀, HasDerivWithinAt h (h' y) (Icc (-r₀) r₀) y)
    (hc : ContinuousOn h' (Icc (-r₀) r₀))
    (hhol : ∀ y ∈ Icc (-r₀) r₀, ∀ y' ∈ Icc (-r₀) r₀, |h' y - h' y'| ≤ K * |y - y'| ^ α)
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|h' y| * Real.log (1 + r ^ 2 / h y ^ 2)) ≤
        ENNReal.ofReal (C * r) := sorry
/- Proof structure:
 * `Fr τ = log(1 + r²/τ²)`; `eLpNorm`/lintegral scaling `∫_{-Lr}^{Lr} Fr^p = r ∫_{-L}^{L} log(1+s⁻²)^p ds`
   (finite: `log(1+s⁻²) ≤ s⁻²`-type bound near 0 is not enough; use `log(1+s⁻²) ≤ 2 log(1/|s|)+log 2`
   near 0 and integrability of `|log|^p`);
 * `Z = {h' = 0}`, complement open in `(-r,r)` = countable disjoint union of intervals
   (`IsOpen` ⇒ connected components are open intervals, countably many: `Set.PairwiseDisjoint.countable_of_isOpen`);
 * on each `Ij`: `h` strictly monotone; `lintegral_image_eq_lintegral_abs_deriv_mul`
   (`MeasureTheory.JacobianOneDim`) gives `∫_{Ij}|h'|Fr(h) = ∫_{h(Ij)} Fr`;
 * `|h(Ij)| ≤ K|Ij|^{1+α}` (since `h'` vanishes at an endpoint of `Ij`), Hölder's inequality
   `lintegral_mul_le_Lp_mul_Lq` with `p = (1+α)/α`, and `∑|Ij| ≤ 2r`. -/

/-- **Main planar estimate** (5.4). -/
theorem main_planar_estimate {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r, ENNReal.ofReal (dN b z.1 z.2) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 9. Proof of (a) -/

/-- Characteristic set in the normal form projects into the C¹ curve `Φ⁻¹({0} × ℝ)`, a null set. -/
lemma char_proj_null {Φ : OpenPartialHomeomorph E2 E2} (hΦ' : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    volume (Φ.symm '' {w : E2 | w ∈ Φ.target ∧ w 0 = 0}) = 0 := sorry
-- `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`.

/-- local version of (a) at a characteristic point `p = 0` (after left translation):
combine `graph_at_char`, `normal_form`, `transfer_DN`, `main_planar_estimate`. -/
theorem local_a_at_origin {α : ℝ≥0} {S U f} (hf : DefiningFn α S U f) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h0 : (0:E3) ∈ U) (hp : (0:E3) ∈ charSet S) :
    ∃ (g : E2 → ℝ) (C r₁ : ℝ), 0 < r₁ ∧
      (∃ O : Set E3, IsOpen O ∧ (0:E3) ∈ O ∧ S ∩ O = {q ∈ O | q 2 = g (!₂[q 0, q 1])}) ∧
      ∀ r, 0 < r → r < r₁ →
        ∫⁻ z in ball (0 : E2) r, ENNReal.ofReal ‖fderiv ℝ (Nplanar (Vfield g)) z‖
          ≤ ENNReal.ofReal (C * r) := sorry

/-- A Euclidean ball in `ℝ³` projects into the planar disc of the same radius. -/
lemma proj_ball_subset (r : ℝ) (q : E3) (hq : q ∈ ball (0 : E3) r) :
    (!₂[q 0, q 1] : E2) ∈ ball (0 : E2) r := sorry

/-- Characteristic set near `0` is the bi-Lipschitz image of `E = {h = 0}`; this gives
`H¹(C(S) ∩ U') = 0 ⇔ |E ∩ (-r,r)| = 0` via `LipschitzOnWith.hausdorffMeasure_image_le`,
`AntilipschitzWith.le_hausdorffMeasure_image` and `hausdorffMeasure_real`. -/
lemma charSet_param {α : ℝ≥0} {S U f} (hf : DefiningFn α S U f) (hp : (0:E3) ∈ charSet S)
    (h0 : (0:E3) ∈ U) (b : ℝ → ℝ → ℝ) :
    ∃ (κ : ℝ → E3) (r : ℝ) (O : Set E3), 0 < r ∧ IsOpen O ∧ (0:E3) ∈ O ∧
      (∃ c, LipschitzOnWith c κ (Ioo (-r) r)) ∧ (∃ c, AntilipschitzWith c ((Ioo (-r) r).domRestrict κ)) ∧
      charSet S ∩ O = κ '' ({v : ℝ | b 0 v = 0} ∩ Ioo (-r) r) := sorry

/-! ## 10. Proof of (b): structure formula in the normal form (Section 7) -/

/-- jump set `E = {y : h y = 0}` and traces `N^±(y) = ±(1, bₓ(0,y))/√(1+bₓ(0,y)²)`. -/
def Nplus (bx : ℝ → ℝ → ℝ) (y : ℝ) : E2 := (Real.sqrt (1 + bx 0 y ^ 2))⁻¹ • !₂[1, bx 0 y]
def Nminus (bx : ℝ → ℝ → ℝ) (y : ℝ) : E2 := -(Nplus bx y)

/-- The planar normal as a map on `E2`. -/
def Nmap (b : ℝ → ℝ → ℝ) (z : E2) : E2 := !₂[Nx b (z 0) (z 1), Ny b (z 0) (z 1)]

/-- One–sided limits of `N` at `{x = 0}`. -/
lemma tendsto_Nplus {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) {y : ℝ} (hy : y ∈ Ioo (-r₀) r₀)
    (hE : b 0 y = 0) :
    Tendsto (fun x => Nmap b !₂[x, y]) (𝓝[>] 0) (𝓝 (Nplus bx y)) := sorry
lemma tendsto_Nminus {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) {y : ℝ} (hy : y ∈ Ioo (-r₀) r₀)
    (hE : b 0 y = 0) :
    Tendsto (fun x => Nmap b !₂[x, y]) (𝓝[<] 0) (𝓝 (Nminus bx y)) := sorry
lemma continuousAt_N {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) {y : ℝ} (hy : y ∈ Ioo (-r₀) r₀)
    (hE : b 0 y ≠ 0) : ContinuousAt (Nmap b) !₂[0, y] := sorry

/-! **Proposition 7.1, in integrated form** (the formula `[DN] = DN dxdy + (N⁺-N⁻)⊗e₁ H¹⌞({0}×E)`).
Proved directly by integrating by parts on `{|x|>δ}` and letting `δ → 0` (dominated convergence,
using `DN ∈ L¹` from `main_planar_estimate` and `|N| ≤ 1`).  This replaces the paper's
`N_ε`-regularisation + trace theory, see the remark in the plan. -/

def pdN (b : ℝ → ℝ → ℝ) (i j : Fin 2) (z : E2) : ℝ :=
  match i, j with
  | 0, 0 => deriv (fun s => Nx b s (z 1)) (z 0)
  | 0, 1 => deriv (fun t => Nx b (z 0) t) (z 1)
  | 1, 0 => deriv (fun s => Ny b s (z 1)) (z 0)
  | 1, 1 => deriv (fun t => Ny b (z 0) t) (z 1)

def Esq (r₀ : ℝ) : Set E2 := {z | |z 0| < r₀ ∧ |z 1| < r₀}

theorem structure_formula' {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) (i j : Fin 2)
    (φ : E2 → ℝ) (hφ : TestFn (Esq r₀) φ) :
    ∫ z : E2, Nmap b z i * pd j φ z =
      - (∫ z : E2, pdN b i j z * φ z)
      - (if j = 0 then ∫ y in {y : ℝ | b 0 y = 0},
            ((Nplus bx y) i - (Nminus bx y) i) * φ !₂[0, y] else 0) := sorry

/-- Consequence: `N ∈ BV(Q_{r₀})`. -/
theorem N_BV {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) (i : Fin 2) :
    IsBV (Esq r₀) (fun z => Nmap b z i) := sorry

/-- Consequence: `N ∈ W^{1,1}` iff `E = {h = 0}` is Lebesgue–null.  (The forward direction tests the
structure formula against `φ(x,y) = ψ(y) χ(x/ε)`, lets `ε → 0`, and applies
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.) -/
theorem N_W11_iff {b bx bY α r₀ L K} (H : NF b bx bY α r₀ L K) (r : ℝ) (hr : 0 < r) (hr' : r ≤ r₀) :
    (∀ i, IsW11 (Esq r) (fun z => Nmap b z i)) ↔ volume ({y : ℝ | b 0 y = 0} ∩ Ioo (-r) r) = 0 := sorry

/-! ## 11. Axioms: standard facts on BV / Sobolev functions not available in Mathlib -/

/-- Invariance of `BV` under `C¹` diffeomorphisms with bounded derivatives
(Ambrosio–Fusco–Pallara, Thm. 3.16). -/
axiom BVloc_comp_diffeo {Ω Ω' : Set E2} (Φ : OpenPartialHomeomorph E2 E2) (hΩ' : IsOpen Ω')
    (hΦ : Ω' ⊆ Φ.source) (hmaps : Φ '' Ω' = Ω) (hΩ : IsOpen Ω)
    (h1 : ContDiffOn ℝ 1 Φ Φ.source) (h2 : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb1 : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M)
    (hb2 : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M) {u : E2 → ℝ}
    (hu : IsBVloc Ω u) : IsBVloc Ω' (u ∘ Φ)

/-- Same for `W^{1,1}` (chain rule for Sobolev functions, e.g. Ziemer, Thm. 2.2.2). -/
axiom W11loc_comp_diffeo {Ω Ω' : Set E2} (Φ : OpenPartialHomeomorph E2 E2) (hΩ' : IsOpen Ω')
    (hΦ : Ω' ⊆ Φ.source) (hmaps : Φ '' Ω' = Ω) (hΩ : IsOpen Ω)
    (h1 : ContDiffOn ℝ 1 Φ Φ.source) (h2 : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb1 : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M)
    (hb2 : ∃ M, ∀ w ∈ Φ.target, ‖fderiv ℝ Φ.symm w‖ ≤ M) {u : E2 → ℝ}
    (hu : IsW11loc Ω u) : IsW11loc Ω' (u ∘ Φ)

/-- `BV`, `W^{1,1}` are stable under multiplication by `C^∞` (hence under the linear change
`ν = (N₁, N₂, (xN₂ - yN₁)/2)`).  Provable by hand from the definition (replace `φ` by `aφ`). -/
lemma IsBVloc.smul_smooth {Ω u} (hu : IsBVloc Ω u) {a : E2 → ℝ} (ha : ContDiff ℝ 1 a) :
    IsBVloc Ω (fun z => a z * u z) := sorry
lemma IsW11loc.smul_smooth {Ω u} (hu : IsW11loc Ω u) {a : E2 → ℝ} (ha : ContDiff ℝ 1 a) :
    IsW11loc Ω (fun z => a z * u z) := sorry

/-- A `C¹` function is `BV_loc` / `W^{1,1}_loc` (non-characteristic points). -/
lemma IsBVloc.of_contDiff {Ω u} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) : IsBVloc Ω u := sorry

end Heis
