import Mathlib
open MeasureTheory Set Metric Real NNReal Topology
noncomputable section
namespace Heis

/-! ## 0. Heisenberg group, horizontal calculus -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `X₁ = ∂x - (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` as vectors at `p`. -/
def Xvec (i : Fin 2) (p : E3) : E3 :=
  if i = 0 then !₂[1, 0, -p 1 / 2] else !₂[0, 1, p 0 / 2]

/-- `X_i f (p)` -/
def X (i : Fin 2) (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (Xvec i p)

def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X 0 f p ^ 2 + X 1 f p ^ 2)

/-- horizontal unit normal (1.2), as a vector of `ℝ³` -/
def nuH (f : E3 → ℝ) (p : E3) : E3 := (X 0 f p / W f p) • Xvec 0 p + (X 1 f p / W f p) • Xvec 1 p

/-- horizontal mean curvature (1.2) -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X 0 (fun q => X 0 f q / W f q) p + X 1 (fun q => X 1 f q / W f q) p

/-- `f` is `C^{2,α}` on `U`. -/
def IsC2Alpha (f : E3 → ℝ) (U : Set E3) (α : ℝ≥0) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) U

/-- Embedded `C^{2,α}` surface without boundary: locally a regular level set. -/
def IsC2AlphaSurface (S : Set E3) (α : ℝ≥0) : Prop :=
  ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2Alpha f U α ∧
    (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-- characteristic points: `T_pS = D_p`, i.e. `X₁f = X₂f = 0` for a defining function. -/
def CharSet (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Set E3 :=
  {p ∈ S ∩ U | X 0 f p = 0 ∧ X 1 f p = 0}

/-- Surface measure (Euclidean; a smooth Riemannian metric changes it by a
continuous positive density, which does not affect (a) — see remark). -/
def sigma (S : Set E3) : Measure E3 := (μH[2]).restrict S

/-! ## 0'. Planar calculus, BV, W^{1,1} (not in Mathlib: defined via test functions) -/
abbrev P := ℝ × ℝ
def px (u : P → ℝ) (z : P) : ℝ := fderiv ℝ u z (1, 0)
def py (u : P → ℝ) (z : P) : ℝ := fderiv ℝ u z (0, 1)
def Q (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r

/-- test functions supported in the compact `K ⊆ Ω` -/
def IsTest (K : Set P) (φ : P → ℝ) : Prop := ContDiff ℝ ⊤ φ ∧ tsupport φ ⊆ K

/-- `g` is the weak derivative of `u` in direction `d ∈ {x,y}` on the open set `Ω` -/
def HasWeakDeriv (Ω : Set P) (u : P → ℝ) (dir : P) (g : P → ℝ) : Prop :=
  ∀ φ, IsTest Ω φ → IsCompact (tsupport φ) →
    ∫ z, u z * fderiv ℝ φ z dir = - ∫ z, g z * φ z

def IsW11loc (Ω : Set P) (u : P → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ gx gy : P → ℝ, LocallyIntegrableOn gx Ω ∧ LocallyIntegrableOn gy Ω ∧
    HasWeakDeriv Ω u (1, 0) gx ∧ HasWeakDeriv Ω u (0, 1) gy

/-- local bounded variation: sup of `∫ u div φ` over `|φ| ≤ 1`, supp φ ⊆ K, is finite -/
def IsBVloc (Ω : Set P) (u : P → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ φ₁ φ₂ : P → ℝ,
    IsTest K φ₁ → IsTest K φ₂ → (∀ z, φ₁ z ^ 2 + φ₂ z ^ 2 ≤ 1) →
      |∫ z, u z * (px φ₁ z + py φ₂ z)| ≤ C

/-- BV / W^{1,1} on `S` for `F : E3 → ℝ³`, through local `C²` charts (axiomatised below
to be chart independent). -/
def SurfaceLoc (Prop' : Set P → (P → ℝ) → Prop) (S : Set E3) (F : E3 → E3) (p : E3) : Prop :=
  ∃ (Ω : Set P) (ψ : P → E3), IsOpen Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z) ∧ ψ z ∈ S) ∧ Set.InjOn ψ Ω ∧
    (∃ V : Set E3, IsOpen V ∧ p ∈ V ∧ S ∩ V ⊆ ψ '' Ω) ∧
    ∀ k : Fin 3, Prop' Ω (fun z => F (ψ z) k)

/-- chart independence + invariance under bi-Lipschitz `C¹` diffeomorphisms (AFP, standard) -/
axiom BV_W11_diffeo_invariant (Ω Ω' : Set P) (Φ : P → P) (u : P → ℝ)
  (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : Set.InjOn Φ Ω) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (himg : Φ '' Ω = Ω')
  (hinv : ∃ Ψ, ContDiffOn ℝ 1 Ψ Ω' ∧ ∀ z ∈ Ω, Ψ (Φ z) = z)
  (hb : ∃ C, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ C) (hb' : ∃ C, ∀ w ∈ Ω', ∃ Ψ : P → P, ‖fderiv ℝ Ψ w‖ ≤ C) :
  (IsBVloc Ω' u ↔ IsBVloc Ω (u ∘ Φ)) ∧ (IsW11loc Ω' u ↔ IsW11loc Ω (u ∘ Φ))

/-! ## 2. Reduction to a planar field -/

/-- left translation by `a` is an affine map -/
def leftTrans (a : E3) : E3 ≃ᵃ[ℝ] E3 := sorry

lemma leftTrans_Xvec (a p : E3) (i : Fin 2) :
    (leftTrans a).linear (Xvec i p) = Xvec i (leftTrans a p) := sorry

lemma leftTrans_X (a : E3) (f : E3 → ℝ) (i : Fin 2) (p : E3) :
    X i (f ∘ leftTrans a) p = X i f (leftTrans a p) := sorry

/-- `V = (X₁f, X₂f)` for `f = t - g(x,y)`; (2.1) -/
def V1 (g : P → ℝ) (z : P) : ℝ := - px g z - z.2 / 2
def V2 (g : P → ℝ) (z : P) : ℝ := - py g z + z.1 / 2

/-- (2.3) -/
lemma curl_V (g : P → ℝ) (hg : ContDiff ℝ 2 g) (z : P) :
    px (V2 g) z - py (V1 g) z = 1 := sorry

/-- `N = V/|V|` for a planar field `V=(V₁,V₂)` -/
def N1 (A B : P → ℝ) (z : P) : ℝ := A z / Real.sqrt (A z ^ 2 + B z ^ 2)
def N2 (A B : P → ℝ) (z : P) : ℝ := B z / Real.sqrt (A z ^ 2 + B z ^ 2)
/-- Frobenius norm `|DN|` -/
def DN (A B : P → ℝ) (z : P) : ℝ :=
  Real.sqrt (px (N1 A B) z ^ 2 + py (N1 A B) z ^ 2 + px (N2 A B) z ^ 2 + py (N2 A B) z ^ 2)

/-- (2.2): `ν = N₁X₁+N₂X₂` on the graph, `H = ∂x N₁ + ∂y N₂`, `|H|² ≤ 2|DN|²`. -/
lemma H_eq_div (g : P → ℝ) (hg : ContDiff ℝ 2 g) (z : P)
    (hz : (V1 g z, V2 g z) ≠ 0) :
    Hcurv (fun q : E3 => q 2 - g (q 0, q 1)) !₂[z.1, z.2, g z] =
      px (N1 (V1 g) (V2 g)) z + py (N2 (V1 g) (V2 g)) z := sorry

lemma H_sq_le (A B : P → ℝ) (z : P) :
    (px (N1 A B) z + py (N2 A B) z) ^ 2 ≤ 2 * DN A B z ^ 2 := sorry

/-! ## 3. Normal form -/

structure NormalForm (A B : P → ℝ) (α : ℝ≥0) where
  Ω : Set P
  Φ : P → P
  Ψ : P → P                  -- Φ⁻¹
  b : P → ℝ
  c : ℝ × ℝ × ℝ × ℝ          -- the rotation R ∈ O(2) as (r11,r12,r21,r22)
  hΩ : IsOpen Ω
  h0 : (0 : P) ∈ Ω
  hΦ : ContDiffOn ℝ 1 Φ Ω ∧ ContDiffOn ℝ 1 Ψ (Φ '' Ω)
  hΦα : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ Φ) Ω ∧ HolderOnWith K α (fderiv ℝ Ψ) (Φ '' Ω)
  hinv : ∀ z ∈ Ω, Ψ (Φ z) = z
  hΦ0 : Φ 0 = 0
  hbdd : ∃ C, (∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ C) ∧ (∀ w ∈ Φ '' Ω, ‖fderiv ℝ Ψ w‖ ≤ C)
  hb : ContDiffOn ℝ 1 b (Φ '' Ω)
  hbα : ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ b) (Φ '' Ω)
  hb0 : b 0 = 0
  -- R V(Φ⁻¹(u,v)) = (u, b(u,v))
  hform1 : ∀ w ∈ Φ '' Ω, c.1 * A (Ψ w) + c.2.1 * B (Ψ w) = w.1
  hform2 : ∀ w ∈ Φ '' Ω, c.2.2.1 * A (Ψ w) + c.2.2.2 * B (Ψ w) = b w
  horth : c.1 ^ 2 + c.2.1 ^ 2 = 1 ∧ c.2.2.1 ^ 2 + c.2.2.2 ^ 2 = 1 ∧ c.1 * c.2.2.1 + c.2.1 * c.2.2.2 = 0

/-- Lemma 3.1 -/
theorem lemma_3_1 (α : ℝ≥0) (g : P → ℝ) (hg : ContDiff ℝ 2 g) (h0 : g 0 = 0)
    (hdg : fderiv ℝ g 0 = 0) (hH : ∃ K : ℝ≥0, HolderWith K α (fderiv ℝ (fderiv ℝ g))) :
    Nonempty (NormalForm (V1 g) (V2 g) α) := sorry

/-- (3.3): comparison of `∫|DN|` under `Φ` -/
lemma change_of_variables (A B : P → ℝ) (α : ℝ≥0) (nf : NormalForm A B α) :
    ∃ C Λ r₁ : ℝ, 0 < C ∧ 0 < Λ ∧ 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ →
      ∫ z in ball (0:P) r, DN A B z ≤
        C * ∫ w in Q (Λ * r), DN (fun w => w.1) nf.b w := sorry

/-- the projection of `C(S)` is a Lebesgue-null set (end of §3) -/
lemma proj_char_null (α : ℝ≥0) (g : P → ℝ) (nf : NormalForm (V1 g) (V2 g) α) :
    volume {z ∈ nf.Ω | V1 g z = 0 ∧ V2 g z = 0} = 0 := sorry

/-! ## 4. Pointwise bound -/

/-- hypotheses of §4: `b ∈ C^{1,α}(Q r₀)`, `|∇b| ≤ L`, Hölder const `K` -/
structure Normal (b : P → ℝ) (α : ℝ≥0) (r₀ L K : ℝ) : Prop where
  r0_pos : 0 < r₀
  r0_le : r₀ ≤ 1
  smooth : ContDiff ℝ 1 b          -- (restriction to Q r₀ suffices; extension is harmless)
  grad : ∀ z ∈ Q r₀, ‖fderiv ℝ b z‖ ≤ L
  holder : ∀ z ∈ Q r₀, ∀ w ∈ Q r₀, |px b z - px b w| ≤ K * ‖z - w‖ ^ (α:ℝ) ∧
                                   |py b z - py b w| ≤ K * ‖z - w‖ ^ (α:ℝ)

def hh (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1 (4.1) -/
lemma pointwise_bound (b : P → ℝ) (α : ℝ≥0) (hα : 0 < α) (r₀ L K : ℝ)
    (hb : Normal b α r₀ L K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Q r₀, (z.1, b z) ≠ 0 →
      DN (fun w => w.1) b z ≤
        C * (|hh b z.2| + |z.1| ^ (1 + (α:ℝ)) + |z.1| * |deriv (hh b) z.2|) /
            (z.1 ^ 2 + hh b z.2 ^ 2) := sorry

/-- (4.3) -/
lemma integral_bound_4_3 (b : P → ℝ) (α : ℝ≥0) (hα : 0 < α) (r₀ L K : ℝ)
    (hb : Normal b α r₀ L K) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∫ z in Q r, DN (fun w => w.1) b z ≤
        C * (2 * π * r + 4 / α * r ^ (1 + (α:ℝ)) +
          ∫ y in Ioo (-r) r, |deriv (hh b) y| * Real.log (1 + r ^ 2 / hh b y ^ 2)) := sorry

/-! ## 5. Logarithmic integral -/

/-- Lemma 5.1 -/
lemma log_integral (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (h : ℝ → ℝ) (h1 : ContDiff ℝ 1 h) (K : ℝ≥0) (hK : HolderWith K α (deriv h)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in Ioo (-r) r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry

-- sub-steps of the proof of 5.1
/-- (5.2): scaling `‖F_r‖_{L^p(-Lr,Lr)} = c_p r^{1/p}` -/
lemma Fr_Lp_norm (L p : ℝ) (hL : 0 < L) (hp : 1 ≤ p) :
    ∃ c : ℝ, ∀ r, 0 < r →
      ∫ τ in Ioo (-L*r) (L*r), (Real.log (1 + r ^ 2 / τ ^ 2)) ^ p = c ^ p * r := sorry

/-- (5.3): change of variables on a monotone interval -/
lemma monotone_interval_subst (h : ℝ → ℝ) (a b : ℝ) (hh : ContDiff ℝ 1 h)
    (hmono : ∀ y ∈ Ioo a b, deriv h y ≠ 0) (F : ℝ → ℝ) :
    ∫ y in Ioo a b, |deriv h y| * F (h y) = ∫ τ in h '' Ioo a b, F τ := sorry

/-- (5.4) -/
theorem main_estimate (b : P → ℝ) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ L K : ℝ)
    (hb : Normal b α r₀ L K) (h0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ → ∫ z in Q r, DN (fun w => w.1) b z ≤ C * r := sorry

/-! ## 7. BV structure of N in the normal form -/

/-- one–sided limits (7.2) at `x = 0` over `y ∈ E` -/
def Npm (b : P → ℝ) (s : ℝ) (y : ℝ) : ℝ × ℝ :=
  (s / Real.sqrt (1 + px b (0, y) ^ 2), s * px b (0, y) / Real.sqrt (1 + px b (0, y) ^ 2))

def Eset (b : P → ℝ) (r₀ : ℝ) : Set ℝ := {y ∈ Ioo (-r₀) r₀ | hh b y = 0}

/-- standard BV facts, from Ambrosio–Fusco–Pallara (axioms) -/
axiom BV_lsc (Ω : Set P) (u : ℕ → P → ℝ) (v : P → ℝ) (C : ℝ)
  (hu : ∀ n, ContDiff ℝ 1 (u n))
  (hL1 : Filter.Tendsto (fun n => ∫ z in Ω, |u n z - v z|) Filter.atTop (nhds 0))
  (hbound : ∀ n, ∫ z in Ω, Real.sqrt (px (u n) z ^ 2 + py (u n) z ^ 2) ≤ C) :
  IsBVloc Ω v

/-- Proposition 7.1, in weak form (7.1): for each component `i` and test function `φ`
in `Q r₀`:  `∫ N_i ∂xφ = -∫ ∂xN_i φ - ∫_E (N_i⁺ - N_i⁻) φ(0,y) dy`, `∫ N_i ∂yφ = -∫ ∂yN_i φ`. -/
theorem prop_7_1 (b : P → ℝ) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ L K : ℝ)
    (hb : Normal b α r₀ L K) (h0 : b 0 = 0) :
    IsBVloc (Q r₀) (N1 (fun w => w.1) b) ∧ IsBVloc (Q r₀) (N2 (fun w => w.1) b) ∧
    ∀ φ, IsTest (Q r₀) φ → IsCompact (tsupport φ) →
      (∫ z, N1 (fun w => w.1) b z * px φ z =
        - (∫ z, px (N1 (fun w => w.1) b) z * φ z)
        - ∫ y in Eset b r₀, ((Npm b 1 y).1 - (Npm b (-1) y).1) * φ (0, y)) ∧
      (∫ z, N2 (fun w => w.1) b z * px φ z =
        - (∫ z, px (N2 (fun w => w.1) b) z * φ z)
        - ∫ y in Eset b r₀, ((Npm b 1 y).2 - (Npm b (-1) y).2) * φ (0, y)) ∧
      (∫ z, N1 (fun w => w.1) b z * py φ z = - ∫ z, py (N1 (fun w => w.1) b) z * φ z) ∧
      (∫ z, N2 (fun w => w.1) b z * py φ z = - ∫ z, py (N2 (fun w => w.1) b) z * φ z) := sorry

/-- the non-W^{1,1} criterion used in the proof of (b) -/
lemma N_W11_iff (b : P → ℝ) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ L K : ℝ)
    (hb : Normal b α r₀ L K) (h0 : b 0 = 0) (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) :
    (IsW11loc (Q r) (N1 (fun w => w.1) b) ∧ IsW11loc (Q r) (N2 (fun w => w.1) b)) ↔
      volume (Eset b r₀ ∩ Ioo (-r) r) = 0 := sorry

/-! ## 6, 7. The theorem -/

/-- Theorem 1.1(a) -/
theorem theorem_1_1a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsC2AlphaSurface S α) :
    sigma S {p | p ∈ S ∧ ∃ U f, IsOpen U ∧ p ∈ U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧
        S ∩ U = {q ∈ U | f q = 0} ∧ p ∈ CharSet S f U} = 0 ∧
    ∀ p ∈ S, ∃ C rp : ℝ, 0 < C ∧ 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∀ (U : Set E3) (f : E3 → ℝ), IsOpen U → p ∈ U → IsC2Alpha f U α →
        (∀ q ∈ U, fderiv ℝ f q ≠ 0) → S ∩ U = {q ∈ U | f q = 0} →
        ball p r ⊆ U →
        ∫⁻ q in (S ∩ ball p r) \ CharSet S f U, ENNReal.ofReal |Hcurv f q| ∂(μH[2] : Measure E3) ≤ ENNReal.ofReal (C * r) := sorry

/-- Theorem 1.1(b) -/
theorem theorem_1_1b (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsC2AlphaSurface S α) (U : Set E3) (hU : IsOpen U) (f : E3 → ℝ)
    (hf : IsC2Alpha f U α) (hf' : ∀ q ∈ U, fderiv ℝ f q ≠ 0) (hSU : S ∩ U = {q ∈ U | f q = 0}) :
    (∀ p ∈ S ∩ U, SurfaceLoc IsBVloc (S ∩ U) (nuH f) p) ∧
    ((∀ p ∈ S ∩ U, SurfaceLoc IsW11loc (S ∩ U) (nuH f) p) ↔ μH[1] (CharSet S f U) = 0) := sorry

/-! ## 8. Examples -/
def gEx (h : ℝ → ℝ) (z : P) : ℝ := -z.1 ^ 2 / 2 - z.1 * z.2 / 2 - ∫ s in (0:ℝ)..z.2, h s

lemma gEx_V (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (z : P) :
    V1 (gEx h) z = z.1 ∧ V2 (gEx h) z = z.1 + h z.2 := sorry

end Heis
