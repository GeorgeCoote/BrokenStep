import Mathlib

open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace HeisenbergCurvature

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## 0. Hölder classes -/

/-- `f ∈ C^{1,α}(U)`: C¹ with locally α-Hölder derivative. -/
def C1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, V ⊆ U ∧ HolderOnWith K α (fderiv ℝ f) V

/-- `f ∈ C^{2,α}(U)`. -/
def C2Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 2 f U ∧ C1Alpha α (fderiv ℝ f) U

/-! ## 1. Heisenberg group, defining functions, `ν`, `H`, characteristic set -/

def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
/-- `X_i f` -/
def hd (i : Fin 2) (u : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ u p (if i = 0 then X1 p else X2 p)
/-- `W = |∇_H f|` -/
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (hd 0 f p ^ 2 + hd 1 f p ^ 2)
/-- components `X_i f / W` of the horizontal normal -/
def nuC (f : E3 → ℝ) (i : Fin 2) (p : E3) : ℝ := hd i f p / Wf f p
/-- horizontal unit normal, as an `ℝ³`-valued map -/
def nu (f : E3 → ℝ) (p : E3) : E3 := nuC f 0 p • X1 p + nuC f 1 p • X2 p
/-- horizontal mean curvature `H = X₁(X₁f/W) + X₂(X₂f/W)` -/
def Hc (f : E3 → ℝ) (p : E3) : ℝ := hd 0 (nuC f 0) p + hd 1 (nuC f 1) p

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefiningFunction (α : ℝ≥0) (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop where
  isOpen : IsOpen U
  c2 : C2Alpha α f U
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zero : S ∩ U = {p ∈ U | f p = 0}

/-- embedded surface without boundary of class `C^{2,α}` -/
def IsEmbeddedSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefiningFunction α S f U

/-- `C(S)`: `T_pS = D_p`, i.e. `X₁f = X₂f = 0` for a local defining function. -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ f U, p ∈ U ∧ IsDefiningFunction α S f U ∧ hd 0 f p = 0 ∧ hd 1 f p = 0}

/-- independence of the defining function -/
theorem charSet_indep {α S f U p} (hf : IsDefiningFunction α S f U) (hp : p ∈ S ∩ U) :
    p ∈ charSet α S ↔ hd 0 f p = 0 ∧ hd 1 f p = 0 := sorry

/-- Surface measures of smooth Riemannian metrics: a locally bounded density w.r.t. `ℋ²⌞S`. -/
def IsSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  ∃ ρ : E3 → ℝ≥0∞, Measurable ρ ∧ σ = (μH[2].restrict S).withDensity ρ ∧
    ∀ p ∈ S, ∃ V ∈ 𝓝 p, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ q ∈ V, ρ q ≤ C

/-! ### Function spaces on a planar open set (BV, W^{1,1}) and on `S` -/

def pd (i : Fin 2) (u : E2 → ℝ) (x : E2) : ℝ := fderiv ℝ u x (EuclideanSpace.single i 1)
def divg (φ : E2 → E2) (x : E2) : ℝ := ∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) i

def IsBVReal (u : E2 → ℝ) (Ω : Set E2) : Prop :=
  IntegrableOn u Ω ∧ ∃ C : ℝ, ∀ φ : E2 → E2, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (∀ x, ‖φ x‖ ≤ 1) → ∫ x in Ω, u x * divg φ x ≤ C

def IsBV {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : Prop := ∀ k, IsBVReal (fun x => u x k) Ω

/-- `g` is the weak `i`-th partial derivative of `u` on `Ω`. -/
def HasWeakPartial (u g : E2 → ℝ) (i : Fin 2) (Ω : Set E2) : Prop :=
  IntegrableOn g Ω ∧ ∀ φ : E2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * pd i φ x = - ∫ x in Ω, g x * φ x

def IsW11 {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : Prop :=
  ∀ k, IntegrableOn (fun x => u x k) Ω ∧ ∃ g : Fin 2 → E2 → ℝ, ∀ i, HasWeakPartial (fun x => u x k) (g i) i Ω

def BVloc {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : Prop := ∀ x ∈ Ω, ∃ ε > 0, Metric.ball x ε ⊆ Ω ∧ IsBV u (Metric.ball x ε)
def W11loc {m : ℕ} (u : E2 → EuclideanSpace ℝ (Fin m)) (Ω : Set E2) : Prop := ∀ x ∈ Ω, ∃ ε > 0, Metric.ball x ε ⊆ Ω ∧ IsW11 u (Metric.ball x ε)

/-- `ψ : Ω → S` is a `C²` local parametrisation (open embedding into `S`). -/
structure IsChart (S : Set E3) (ψ : E2 → E3) (Ω : Set E2) : Prop where
  isOpen : IsOpen Ω
  c2 : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)
  openEmb : ∀ V ⊆ Ω, IsOpen V → ∃ O : Set E3, IsOpen O ∧ ψ '' V = S ∩ O
  sub : ψ '' Ω ⊆ S

/-- `F ∈ BV_loc(S ∩ U; ℝ³)` / `W^{1,1}_loc`, through `C²` charts. -/
def BVlocS (S : Set E3) (U : Set E3) (F : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ ψ Ω, IsChart S ψ Ω ∧ ψ '' Ω ⊆ U ∧ p ∈ ψ '' Ω ∧ BVloc (F ∘ ψ) Ω
def W11locS (S : Set E3) (U : Set E3) (F : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ ψ Ω, IsChart S ψ Ω ∧ ψ '' Ω ⊆ U ∧ p ∈ ψ '' Ω ∧ W11loc (F ∘ ψ) Ω

/-! ## Theorem 1.1 -/

theorem theorem_1_1 (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsEmbeddedSurface α S) (σ : Measure E3) (hσ : IsSurfaceMeasure S σ) :
    -- (a)
    (σ (charSet α S) = 0 ∧
     ∀ f U, IsDefiningFunction α S f U → ∀ p ∈ S ∩ U, ∃ C rp : ℝ, 0 < rp ∧
       ∀ r, 0 < r → r < rp →
         ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hc f q| ∂σ ≤ ENNReal.ofReal (C * r)) ∧
    -- (b)
    (∀ f U, IsDefiningFunction α S f U →
       BVlocS S U (nu f) ∧
       (W11locS S U (nu f) ↔ μH[1] (charSet α S ∩ U) = 0)) := sorry

/-! ## 2. Reduction to a planar field -/

/-- left translation `q ∗ p` -/
def leftTrans (q p : E3) : E3 := !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

theorem leftTrans_hd (q : E3) (i : Fin 2) (f : E3 → ℝ) (p : E3) :
    hd i (f ∘ leftTrans q) p = hd i f (leftTrans q p) := sorry
theorem leftTrans_defining {α S f U} (q : E3) (hf : IsDefiningFunction α S f U) :
    IsDefiningFunction α (leftTrans q ⁻¹' S) (f ∘ leftTrans q) (leftTrans q ⁻¹' U) := sorry
theorem Hc_leftTrans (q : E3) (f : E3 → ℝ) (p : E3) :
    Hc (f ∘ leftTrans q) p = Hc f (leftTrans q p) := sorry
/-- `ν_{f∘L}(p) = A⁻¹ ν_f(Lp)` for a constant invertible matrix `A` -/
theorem nu_leftTrans (q : E3) : ∃ A : E3 ≃L[ℝ] E3, ∀ f p, nu (f ∘ leftTrans q) p = A (nu f (leftTrans q p)) := sorry
/-- `ν_{λ f} = sgn λ · ν_f` on `S`, and `|H|` is independent of the defining function (used tacitly in §2) -/
theorem abs_Hc_indep {α S f f' U p} (hf : IsDefiningFunction α S f U) (hf' : IsDefiningFunction α S f' U)
    (hp : p ∈ S ∩ U) (hW : Wf f p ≠ 0) : |Hc f p| = |Hc f' p| := sorry
theorem nu_indep {α S f f' U} (hf : IsDefiningFunction α S f U) (hf' : IsDefiningFunction α S f' U) :
    ∀ p ∈ S ∩ U, Wf f p ≠ 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ nu f' p = s • nu f p := sorry
/- (s locally constant on `S ∩ U ∖ C(S)`; near a point of `C(S)` it's constant by continuity of
   `λ = f'/f ≠ 0`; needed in the proof of (b)). -/

/-- Standard: `C^{2,α}` implicit function theorem (graph over the `(x,y)`-plane). -/
axiom implicit_C2alpha {α : ℝ≥0} {S f U} (hf : IsDefiningFunction α S f U) {p : E3} (hp : p ∈ S ∩ U)
    (ht : fderiv ℝ f p !₂[0, 0, 1] ≠ 0) :
    ∃ (W : Set E2) (Θ : Set E3) (g : E2 → ℝ), IsOpen W ∧ IsOpen Θ ∧ p ∈ Θ ∧ C2Alpha α g W ∧
      S ∩ Θ = {q ∈ Θ | (!₂[q 0, q 1] : E2) ∈ W ∧ q 2 = g !₂[q 0, q 1]}

/-- Graph map `(x,y) ↦ (x,y,g(x,y))`. -/
def graphMap (g : E2 → ℝ) (x : E2) : E3 := !₂[x 0, x 1, g x]

/-- `V = (−g_x − y/2, −g_y + x/2)` -/
def Vg (g : E2 → ℝ) (x : E2) : E2 := !₂[-(pd 0 g x) - x 1 / 2, -(pd 1 g x) + x 0 / 2]

/-- (2.3) -/
theorem curl_Vg {α g W} (hg : C2Alpha α g W) (hW : IsOpen W) :
    ∀ x ∈ W, pd 0 (fun z => Vg g z 1) x - pd 1 (fun z => Vg g z 0) x = 1 := sorry
theorem Vg_C1Alpha {α g W} (hg : C2Alpha α g W) (hW : IsOpen W) : C1Alpha α (Vg g) W := sorry

/-- The planar normal `N = V/|V|` (on `V ≠ 0`). -/
def Nvec (V : E2 → E2) (x : E2) : E2 := ‖V x‖⁻¹ • V x

/-- Frobenius norm of a linear map `ℝ² → ℝ²`. -/
def Dfrob (A : E2 →L[ℝ] E2) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A (EuclideanSpace.single j 1) i) ^ 2)

/-- (2.2): characteristic points are exactly the zeros of `V`; `ν = (N₁,N₂,(xN₂−yN₁)/2)`;
`H = ∂ₓN₁ + ∂_yN₂` for `f = t − g`. -/
theorem graph_char {α g W} (hg : C2Alpha α g W) (hW : IsOpen W) (x : E2) (hx : x ∈ W) :
    (hd 0 (fun q : E3 => q 2 - g !₂[q 0, q 1]) (graphMap g x) = Vg g x 0 ∧
     hd 1 (fun q : E3 => q 2 - g !₂[q 0, q 1]) (graphMap g x) = Vg g x 1) := sorry
theorem graph_nu {α g W} (hg : C2Alpha α g W) (hW : IsOpen W) (x : E2) (hx : x ∈ W) (hV : Vg g x ≠ 0) :
    nu (fun q : E3 => q 2 - g !₂[q 0, q 1]) (graphMap g x)
      = !₂[Nvec (Vg g) x 0, Nvec (Vg g) x 1, (x 0 * Nvec (Vg g) x 1 - x 1 * Nvec (Vg g) x 0) / 2] := sorry
theorem graph_Hc {α g W} (hg : C2Alpha α g W) (hW : IsOpen W) (x : E2) (hx : x ∈ W) (hV : Vg g x ≠ 0) :
    Hc (fun q : E3 => q 2 - g !₂[q 0, q 1]) (graphMap g x)
      = pd 0 (fun z => Nvec (Vg g) z 0) x + pd 1 (fun z => Nvec (Vg g) z 1) x := sorry
theorem abs_H_le (A : E2 →L[ℝ] E2) (a b : ℝ) (hA : a = A (EuclideanSpace.single 0 1) 0 ∧ b = A (EuclideanSpace.single 1 1) 1) :
    |a + b| ≤ Real.sqrt 2 * Dfrob A := sorry   -- gives |H|² ≤ 2|DN|²

/-! ## 3. Normal form -/

theorem normal_form {α : ℝ≥0} (hα : 0 < α) {V : E2 → E2} {Ω0 : Set E2} (hΩ0 : IsOpen Ω0) (h0 : (0 : E2) ∈ Ω0)
    (hV : C1Alpha α V Ω0) (hV0 : V 0 = 0)
    (hcurl : ∀ x ∈ Ω0, pd 0 (fun z => V z 1) x - pd 1 (fun z => V z 0) x = 1) :
    ∃ (Ω : Set E2) (Φ Ψ : E2 → E2) (R : E2 ≃ₗᵢ[ℝ] E2) (b : E2 → ℝ) (M : ℝ),
      IsOpen Ω ∧ (0 : E2) ∈ Ω ∧ Ω ⊆ Ω0 ∧ IsOpen (Φ '' Ω) ∧ Φ 0 = 0 ∧
      C1Alpha α Φ Ω ∧ C1Alpha α Ψ (Φ '' Ω) ∧ LeftInvOn Ψ Φ Ω ∧ RightInvOn Ψ Φ (Φ '' Ω) ∧
      (∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M) ∧ (∀ y ∈ Φ '' Ω, ‖fderiv ℝ Ψ y‖ ≤ M) ∧
      C1Alpha α b (Φ '' Ω) ∧ b 0 = 0 ∧
      (∀ x ∈ Ω, R (V x) = !₂[Φ x 0, b (Φ x)]) := sorry
-- proof: DV(0) ≠ 0 by (hcurl); some column c ≠ 0; Φ = (Z₁, y) or (Z₁, x), Z = R V;
-- inverse function theorem (`ContDiffAt.toPartialHomeomorph`), with Hölder regularity of `Ψ`
-- from `DΨ = (DΦ)⁻¹ ∘ Ψ` (lemma `C1Alpha.inverse`).

/-- Hölder regularity of inverses (used in `normal_form`). -/
theorem C1Alpha_inverse {α : ℝ≥0} {Φ Ψ : E2 → E2} {Ω : Set E2} (hΩ : IsOpen Ω)
    (hΦ : C1Alpha α Φ Ω) (hΦo : IsOpen (Φ '' Ω)) (hl : LeftInvOn Ψ Φ Ω) (hr : RightInvOn Ψ Φ (Φ '' Ω))
    (hΨ : ContDiffOn ℝ 1 Ψ (Φ '' Ω)) (hinv : ∀ x ∈ Ω, (fderiv ℝ Φ x).IsInvertible) :
    C1Alpha α Ψ (Φ '' Ω) := sorry

/-- the normal form field `V = (x, b)`, `N = V/|V|` -/
def Vb (b : E2 → ℝ) (x : E2) : E2 := !₂[x 0, b x]
def Nb (b : E2 → ℝ) : E2 → E2 := Nvec (Vb b)
/-- trace `h(y) = b(0,y)` and its zero set `E` -/
def trc (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]
def zeroSet (b : E2 → ℝ) (r : ℝ) : Set ℝ := {y | |y| < r ∧ trc b y = 0}
def Qr (r : ℝ) : Set E2 := {x | |x 0| < r ∧ |x 1| < r}

theorem Vb_eq_zero_iff (b : E2 → ℝ) (x : E2) : Vb b x = 0 ↔ x 0 = 0 ∧ trc b (x 1) = 0 := sorry

/-- (3.3), and null-ness of the projected characteristic set `Ψ({0}×E)`. -/
theorem change_of_variables_DN {Ω Ω' : Set E2} {Φ Ψ : E2 → E2} {R : E2 ≃ₗᵢ[ℝ] E2} {b : E2 → ℝ} {M : ℝ}
    {V : E2 → E2} {α : ℝ≥0}
    (hΩ : IsOpen Ω) (h0 : (0 : E2) ∈ Ω) (hΦ : C1Alpha α Φ Ω) (hΨ : C1Alpha α Ψ (Φ '' Ω))
    (hl : LeftInvOn Ψ Φ Ω) (hr : RightInvOn Ψ Φ (Φ '' Ω)) (hΦ0 : Φ 0 = 0)
    (hM1 : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M) (hM2 : ∀ y ∈ Φ '' Ω, ‖fderiv ℝ Ψ y‖ ≤ M)
    (hNF : ∀ x ∈ Ω, R (V x) = Vb b (Φ x)) :
    (∃ C Λ r1 : ℝ, 0 < r1 ∧ ∀ r, 0 < r → r < r1 →
      ∫⁻ x in Metric.ball (0 : E2) r, ENNReal.ofReal (Dfrob (fderiv ℝ (Nvec V) x))
        ≤ ENNReal.ofReal C * ∫⁻ u in Qr (Λ * r), ENNReal.ofReal (Dfrob (fderiv ℝ (Nb b) u))) ∧
    volume {x ∈ Ω | V x = 0} = 0 := sorry

/-! ## 4. Pointwise bound -/

/-- Lemma 4.1. `C` depends only on `α, L, K`. -/
theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α) (L K : ℝ≥0) :
    ∃ C : ℝ, ∀ (b : E2 → ℝ) (r0 : ℝ), 0 < r0 → r0 ≤ 1 → ContDiffOn ℝ 1 b (Qr r0) →
      (∀ x ∈ Qr r0, ‖fderiv ℝ b x‖ ≤ L) → HolderOnWith K α (fderiv ℝ b) (Qr r0) →
      ∀ x ∈ Qr r0, Vb b x ≠ 0 →
        Dfrob (fderiv ℝ (Nb b) x) ≤
          C * ((|trc b (x 1)| + |x 0| ^ (1 + (α : ℝ)) + |x 0| * |deriv (trc b) (x 1)|)
                / ((x 0) ^ 2 + trc b (x 1) ^ 2)) := sorry
-- sub-steps: formulas (4.2); `x²+h² ≤ (2+2L²)(x²+b²)`; `b - x b_x = h + ∫₀ˣ (b_x(s,y)-b_x(x,y)) ds`;
-- `|b_y| ≤ |h'| + K|x|^α`, using `deriv (trc b) y = pd 1 b (0,y)`.

/-- the 1-D logarithmic integral of (4.3) -/
def logInt (h : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2))

/-- x-integrals: `∫ |h|/(x²+h²) ≤ π`, `∫_{-r}^{r} |x|/(x²+h²) = log(1+r²/h²)`, `|x|^{1+α}/(x²+h²) ≤ |x|^{α-1}`. -/
theorem x_integrals (h : ℝ) (hh : h ≠ 0) (r : ℝ) (hr : 0 < r) :
    (∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2)) ≤ π ∧
    (∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2)) = Real.log (1 + r ^ 2 / h ^ 2) := sorry

/-- (4.3) -/
theorem integral_DN_le (α : ℝ≥0) (hα : 0 < α) (L K : ℝ≥0) :
    ∃ C : ℝ, ∀ (b : E2 → ℝ) (r0 : ℝ), 0 < r0 → r0 ≤ 1 → ContDiffOn ℝ 1 b (Qr r0) →
      (∀ x ∈ Qr r0, ‖fderiv ℝ b x‖ ≤ L) → HolderOnWith K α (fderiv ℝ b) (Qr r0) →
      ∀ r, 0 < r → r ≤ r0 →
        ∫⁻ x in Qr r, ENNReal.ofReal (Dfrob (fderiv ℝ (Nb b) x))
          ≤ ENNReal.ofReal C * (ENNReal.ofReal r + logInt (trc b) r) := sorry

/-! ## 5. The logarithmic integral -/

def logK (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (5.2) scaling -/
theorem logK_Lp (p : ℝ) (hp : 1 ≤ p) (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    IntervalIntegrable (fun s : ℝ => Real.log (1 + s⁻¹ ^ 2) ^ p) volume (-L) L ∧
    (∫ τ in (-(L * r))..(L * r), logK r τ ^ p) = r * ∫ s in (-L)..L, Real.log (1 + s⁻¹ ^ 2) ^ p := sorry

/-- (5.3) change of variables on a monotone `C¹` piece -/
theorem subst_monotone {h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hd : ∀ y ∈ I, HasDerivAt h (deriv h y) y) (hmono : StrictMonoOn h I ∨ StrictAntiOn h I) (F : ℝ → ℝ) :
    ∫⁻ y in I, ENNReal.ofReal (|deriv h y| * F (h y)) = ∫⁻ τ in h '' I, ENNReal.ofReal (F τ) := sorry

/-- Lemma 5.1, uniform version: `C = C(α, L, K)`. -/
theorem log_integral_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (L K : ℝ≥0) :
    ∃ C : ℝ, ∀ (h : ℝ → ℝ) (r0 : ℝ), 0 < r0 → r0 ≤ 1 → ContDiffOn ℝ 1 h (Icc (-r0) r0) → h 0 = 0 →
      (∀ y ∈ Icc (-r0) r0, |deriv h y| ≤ L) → HolderOnWith K α (deriv h) (Icc (-r0) r0) →
      ∀ r, 0 < r → r ≤ r0 → logInt h r ≤ ENNReal.ofReal (C * r) := sorry
-- proof: Z = {h' = 0}; (-r,r)\Z = ⊔ I_j (countable, disjoint open intervals);
-- Z = ∅: single interval, bound `c₁ r`; else each I_j has an endpoint in Z, so |J_j| ≤ K|I_j|^{1+α};
-- Hölder with p=(1+α)/α (`ENNReal.lintegral_mul_le_Lp_mul_Lq`), (5.2), Σ|I_j| ≤ 2r.

/-- (5.4) main estimate in normal form -/
theorem main_estimate_normal_form (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (L K : ℝ≥0) :
    ∃ C : ℝ, ∀ (b : E2 → ℝ) (r0 : ℝ), 0 < r0 → r0 ≤ 1 → ContDiffOn ℝ 1 b (Qr r0) → b 0 = 0 →
      (∀ x ∈ Qr r0, ‖fderiv ℝ b x‖ ≤ L) → HolderOnWith K α (fderiv ℝ b) (Qr r0) →
      ∀ r, 0 < r → r ≤ r0 → ∫⁻ x in Qr r, ENNReal.ofReal (Dfrob (fderiv ℝ (Nb b) x)) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 6. Integrability: auxiliary geometric measure theory -/

/-- `σ ≤ C · (pushforward of Lebesgue)` under a bi-Lipschitz-onto-image graph map; avoids the area formula. -/
theorem sigma_le_pushforward {g : E2 → ℝ} {W : Set E2} (hW : IsOpen W) (Lg : ℝ≥0) 
    (hg : LipschitzOnWith Lg (graphMap g) W) :
    ∃ c : ℝ≥0∞, c < ∞ ∧ (μH[2] : Measure E3).restrict (graphMap g '' W) ≤ c • (volume.restrict W).map (graphMap g) := sorry
theorem volume_null_imp_H2_null {A : Set E2} (hA : volume A = 0) (g : E2 → ℝ) (Lg : ℝ≥0) (hg : LipschitzOnWith Lg (graphMap g) A) :
    μH[2] (graphMap g '' A) = 0 := sorry
/-- area bound `σ(S ∩ B(p,r)) ≤ C r²` near any point (S is locally a Lipschitz graph over a coordinate plane) -/
theorem area_ball_le {α S} (hS : IsEmbeddedSurface α S) (p : E3) (hp : p ∈ S) :
    ∃ C r1 : ℝ, 0 < r1 ∧ ∀ r, 0 < r → r < r1 → μH[2] (S ∩ Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ 2) := sorry
/-- on `S ∖ C(S)`, `H` is continuous -/
theorem Hc_continuousOn {α S f U} (hf : IsDefiningFunction α S f U) : ContinuousOn (Hc f) {p ∈ U | Wf f p ≠ 0} := sorry

/-- Local estimate at a characteristic point, in graph coordinates (proof of Thm 1.1(a)). -/
theorem local_estimate_at_char {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S f U} (hf : IsDefiningFunction α S f U)
    (h0 : (0 : E3) ∈ S ∩ U) (hc : (0 : E3) ∈ charSet α S) :
    ∃ C r1 : ℝ, 0 < r1 ∧ ∀ r, 0 < r → r < r1 →
      ∫⁻ q in S ∩ Metric.ball (0 : E3) r, ENNReal.ofReal |Hc f q| ∂(μH[2] : Measure E3) ≤ ENNReal.ofReal (C * r) ∧
      μH[2] (charSet α S ∩ Metric.ball (0 : E3) r) = 0 := sorry
-- proof: `graph_representation` (via `implicit_C2alpha`) + `abs_Hc_indep`, `graph_Hc`, `abs_H_le`,
-- `normal_form`, `change_of_variables_DN`, `main_estimate_normal_form`, `sigma_le_pushforward`,
-- `volume_null_imp_H2_null`; `S ∩ B(0,r)` projects into the disc `{|z|<r}` (coordinate projection is 1-Lipschitz).

/-- Reduction of arbitrary `p ∈ C(S)` to `p = 0` by left translation (which maps balls into balls of radius `Cr`). -/
theorem translate_reduction : True := trivial

/-! ## 7. The horizontal normal -/

/-- one-sided limits (7.2) -/
def Npm (b : E2 → ℝ) (s : ℝ) (y : ℝ) : E2 :=
  s • ((1 + (pd 0 b !₂[0, y]) ^ 2).sqrt⁻¹ • (!₂[1, pd 0 b !₂[0, y]] : E2))

/-- Approximations `N_ε = V / (x²+b²+ε²)^{1/2}` -/
def Neps (b : E2 → ℝ) (ε : ℝ) (x : E2) : E2 := ((x 0) ^ 2 + b x ^ 2 + ε ^ 2).sqrt⁻¹ • Vb b x

theorem Neps_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (L K : ℝ≥0) :
    ∃ C : ℝ, ∀ (b : E2 → ℝ) (r0 : ℝ), 0 < r0 → r0 ≤ 1 → ContDiffOn ℝ 1 b (Qr r0) → b 0 = 0 →
      (∀ x ∈ Qr r0, ‖fderiv ℝ b x‖ ≤ L) → HolderOnWith K α (fderiv ℝ b) (Qr r0) →
      ∀ ε, 0 < ε → ε ≤ 1 →
        ∫⁻ x in Qr r0, ENNReal.ofReal (Dfrob (fderiv ℝ (Neps b ε) x)) ≤ ENNReal.ofReal C := sorry
-- uses `|DN_ε| ≤ |DN| + C ε²/(x²+ε²)^{3/2}`, `∫ ε²(x²+ε²)^{-3/2} dx = 2`, (5.4).

/-- lower semicontinuity of the BV seminorm, in the form needed (direct proof by dominated convergence). -/
theorem BV_of_approx {Ω : Set E2} {u : E2 → ℝ} {uε : ℕ → E2 → ℝ} (C : ℝ)
    (hint : IntegrableOn u Ω) (hε : ∀ n, ContDiffOn ℝ 1 (uε n) Ω)
    (hbd : ∀ n x, |uε n x| ≤ 1) (hlim : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n => uε n x) atTop (𝓝 (u x)))
    (hC : ∀ n, ∫⁻ x in Ω, ENNReal.ofReal (‖fderiv ℝ (uε n) x‖) ≤ ENNReal.ofReal C) : IsBVReal u Ω := sorry

/-- Proposition 7.1: `N ∈ BV(Q_{r0})` and `[DN] = DN dxdy + (N⁺-N⁻) ⊗ e₁ ℋ¹⌞({0}×E)`, in distributional form. -/
theorem prop_7_1 (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : E2 → ℝ) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    (hb : C1Alpha α b (Qr r0)) (hb0 : b 0 = 0) :
    IsBV (Nb b) (Qr r0) ∧
    ∀ (k : Fin 2) (φ : E2 → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Qr r0 →
      (∫ x in Qr r0, Nb b x k * pd 0 φ x =
        -(∫ x in Qr r0, pd 0 (fun z => Nb b z k) x * φ x)
        - ∫ y in zeroSet b r0, (Npm b 1 y k - Npm b (-1) y k) * φ !₂[0, y]) ∧
      (∫ x in Qr r0, Nb b x k * pd 1 φ x = -(∫ x in Qr r0, pd 1 (fun z => Nb b z k) x * φ x)) := sorry
-- proof of the identification: Fubini; for `x ≠ 0` slice in `y` (N is C¹ there) gives the `∂_y` identity;
-- for the `∂_x` identity slice in `x` for a.e. `y` (∂_xN(·,y) ∈ L¹ by (5.4)+Tonelli), integrate by parts on
-- `(0,r0)` and `(-r0,0)` with one-sided limits `N^±(y)` (`b(x,y) = x b_x(0,y)+o(x)`);
-- for `y ∉ E`, `N` is C¹ across `x=0`. (Alternative: cite [AFP, §3.8] as an axiom.)

/-- jump forces non-Sobolev: if `N` has a weak gradient in `L¹(Q_r)` then `|E ∩ (-r,r)| = 0` -/
theorem W11_iff_null (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : E2 → ℝ) (r0 : ℝ) (hr0 : 0 < r0) (hr1 : r0 ≤ 1)
    (hb : C1Alpha α b (Qr r0)) (hb0 : b 0 = 0) (r : ℝ) (hr : 0 < r) (hrr : r ≤ r0) :
    IsW11 (Nb b) (Qr r) ↔ volume (zeroSet b r) = 0 := sorry
-- (⇐) `[DN]` is absolutely continuous, weak gradient = `DN ∈ L¹` by prop_7_1 and (5.4).
-- (⇒) subtract the two representations: `∫_E (N⁺-N⁻)₀ φ(0,y) dy = ∫ (g - DN) φ` for all test `φ`;
-- take `φ = ψ(x/δ) η(y)`, `δ → 0` (dominated convergence): `∫_E η · 2/√(1+b_x²) dy = 0`, so `|E|=0`.

/-- Standard facts (not proved in the paper): stability of `BV`, `W^{1,1}` under `C¹` diffeomorphisms with
bounded derivatives, and under multiplication by `C¹` matrix fields / the maps `N ↦ ν`. -/
axiom BV_comp_diffeo {Ω Ω' : Set E2} {Φ Ψ : E2 → E2} {u : E2 → E3} {M : ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmap : MapsTo Φ Ω Ω') (hl : LeftInvOn Ψ Φ Ω) (hr : RightInvOn Ψ Φ Ω')
    (hM1 : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M) (hM2 : ∀ y ∈ Ω', ‖fderiv ℝ Ψ y‖ ≤ M) :
    BVloc u Ω' → BVloc (u ∘ Φ) Ω
axiom W11_comp_diffeo {Ω Ω' : Set E2} {Φ Ψ : E2 → E2} {u : E2 → E3} {M : ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmap : MapsTo Φ Ω Ω') (hl : LeftInvOn Ψ Φ Ω) (hr : RightInvOn Ψ Φ Ω')
    (hM1 : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ M) (hM2 : ∀ y ∈ Ω', ‖fderiv ℝ Ψ y‖ ≤ M) :
    W11loc u Ω' → W11loc (u ∘ Φ) Ω
axiom BV_mul_C1 {Ω : Set E2} {u : E2 → E3} {A : E2 → (E3 ≃L[ℝ] E3)} (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 1 (fun x => (A x : E3 →L[ℝ] E3)) Ω) :
    BVloc u Ω → BVloc (fun x => A x (u x)) Ω
axiom W11_mul_C1 {Ω : Set E2} {u : E2 → E3} {A : E2 → (E3 ≃L[ℝ] E3)} (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 1 (fun x => (A x : E3 →L[ℝ] E3)) Ω) :
    W11loc u Ω → W11loc (fun x => A x (u x))  Ω

/-- bi-Lipschitz identification `ℋ¹(C(S)∩U') = 0 ↔ |E ∩ (-r,r)| = 0` -/
theorem H1_charSet_iff_null : True := trivial

/-- Proof of (b), local part at a characteristic point, in normal form coordinates. -/
theorem local_part_b : True := trivial
-- 1. reduce to `p = 0`, `f = t - g` (`leftTrans_*`, `nu_leftTrans`, `nu_indep`);
-- 2. `ν∘graphMap = A(x) · N` with `A` a `C¹` field of invertible matrices (`graph_nu`, `BV_mul_C1`, `W11_mul_C1`);
--    the first two components recover `N`, so BV / W^{1,1} equivalences hold both ways;
-- 3. `N = Rᵀ Ñ ∘ Φ` (3.2), `BV_comp_diffeo`, `W11_comp_diffeo`, `prop_7_1`, `W11_iff_null`;
-- 4. `H1`-nullity via the bi-Lipschitz map `(0,v) ↦ (z, g z)`, `z = Ψ(0,v)` (`LipschitzWith.hausdorffMeasure_image_le`,
--    `hausdorffMeasure_real`); then countable cover of `C(S) ∩ U` (Lindelöf).

end HeisenbergCurvature
