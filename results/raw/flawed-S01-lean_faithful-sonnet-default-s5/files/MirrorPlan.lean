import Mathlib
open Set MeasureTheory Polynomial

noncomputable section
namespace Mirror

/-! ## 0. Definitions -/

/-- monic polynomial with prescribed roots `x 0 < ... < x (n-1)`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `x` is an admissible root vector in `(-T,T)`. -/
def Admissible {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- `s`-th derivative of a polynomial, as a real function. -/
def dpoly (ω : ℝ[X]) (s : ℕ) : ℝ → ℝ := fun t => (derivative^[s] ω).eval t

/-- `Ω ∈ W^{n,1}(-T,T)` : `C^{n-1}` on `[-T,T]`, `Ω^{(n-1)}` absolutely continuous. -/
def InW1 (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- A mirror of `ω` on `[-T,T]` (Definition, (1.1) and (1.2)). -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem_W : InW1 n T Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) x * dpoly ω s x
  sign_zero : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) x * dpoly ω 0 x

/-- `u_+^k`, with the convention `u_+^0 = 1_{u>0}`. -/
def pospow (k : ℕ) (u : ℝ) : ℝ := if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- The space `S_ω` of (2.1). -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun t => t ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dpoly ω s c = 0 ∧ f = fun t => pospow (s - 1) (c - t)})

/-- certificate -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * ω.eval t

/-! ## 1. Section 2 -/

/-- Rolle: zeros of `ω^{(s)}` simple, in `(-T,T)`, count `n-s`, interlacing. -/
lemma rolle_structure {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) :
    ∀ s < n, ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, -T < z i ∧ z i < T) ∧
      (∀ t, dpoly (omega x) s t = 0 ↔ ∃ i, z i = t) ∧
      (∀ i, deriv (dpoly (omega x) s) (z i) ≠ 0) := by sorry

/-- Interlacing between zeros of `ω^{(s)}` and `ω^{(s+1)}` (stated via sign changes). -/
lemma rolle_interlace {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) (s : ℕ) (hs : s + 1 < n)
    (a b : ℝ) (ha : a = -T ∨ dpoly (omega x) (s+1) a = 0) (hb : b = T ∨ dpoly (omega x) (s+1) b = 0)
    (hab : a < b) (hno : ∀ c ∈ Ioo a b, dpoly (omega x) (s+1) c ≠ 0) :
    ∃! z, z ∈ Ioo a b ∧ dpoly (omega x) s z = 0 := by sorry

/-- Proposition 2.1 -/
theorem prop_2_1 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) {Ω : ℝ → ℝ}
    (hW : InW1 n T Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0) :
    IsMirror n T (omega x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-T) T)),
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) t * (omega x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-T) T, dpoly (omega x) s c = 0 →
         iteratedDerivWithin (n - s) Ω (Icc (-T) T) c = 0) := by sorry

/-- (2.2): Taylor formula with integral remainder (uses `Mathlib.Analysis.Calculus.Taylor`). -/
lemma taylor_identity {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hW : InW1 n T Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ t in (-T)..T, pospow (s - 1) (c - t) * iteratedDerivWithin n Ω (Icc (-T) T) t
      = (s - 1).factorial * iteratedDerivWithin (n - s) Ω (Icc (-T) T) c := by sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n T (omega x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S n (omega x)) :
    ∫ t in (-T)..T, Φ t * iteratedDerivWithin n Ω (Icc (-T) T) t = 0 := by sorry

/-- Corollary 2.3 -/
theorem cor_2_3 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible T x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n T (omega x) Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror n T (omega x) Ω) :
    ∀ t ∈ Icc (-T) T, Ω t = 0 := by sorry

/-- scaling: mirrors on `[-1,1]` ↔ mirrors on `[-T,T]` -/
lemma mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible 1 x) {Ω : ℝ → ℝ} :
    IsMirror n 1 (omega x) Ω ↔ IsMirror n T (omega (fun i => T * x i)) (fun t => Ω (t / T)) := by sorry

/-- reflection: mirror of `ω` ↦ mirror of `-ω(-x)` (roots `-x_{n-1-i}`). -/
lemma mirror_reflect {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror n T (omega x) Ω) :
    IsMirror n T (omega (fun i => - x (Fin.rev i))) (fun t => Ω (-t)) := by sorry

/-! ## 2. Section 3 : degrees 1,2,3 -/

/-- hat function `H_{a,b,c}` -/
def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ c ≤ t then 0 else if t ≤ b then (t - a) / (b - a) else (c - t) / (c - b)

lemma hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry
lemma hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

def NonzeroMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ Ω, IsMirror n T ω Ω ∧ ∃ t ∈ Icc (-T) T, Ω t ≠ 0

theorem deg_one {x : Fin 1 → ℝ} (hx : Admissible 1 x) : NonzeroMirror 1 1 (omega x) := by sorry
theorem deg_two {x : Fin 2 → ℝ} (hx : Admissible 1 x) : NonzeroMirror 2 1 (omega x) := by sorry

/-- The function `v = Ω''` of the degree three construction: abstract existence statement.
  `x1<m1<x2<m2<x3`, `m_i` zeros of `ω'`, `μ` mean, `x2 ≥ μ`. -/
structure Deg3Data (x1 x2 x3 m1 m2 μ : ℝ) : Prop where
  order : -1 < x1 ∧ x1 < m1 ∧ m1 < x2 ∧ x2 < m2 ∧ m2 < x3 ∧ x3 < 1
  mean : x1 + x2 + x3 = 3 * μ
  x2_ge : μ ≤ x2

/-- Key lemma of degree 3: existence of `v ≠ 0` Lipschitz with (3.3),(3.4) and the monotonicity. -/
lemma deg3_exists_v {x1 x2 x3 m1 m2 μ : ℝ} (h : Deg3Data x1 x2 x3 m1 m2 μ) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ t, v t ≠ 0) ∧
      v (-1) = 0 ∧ v m1 = 0 ∧ v m2 = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1:ℝ)..μ, v t) = 0 ∧ (∫ t in μ..1, v t) = 0 ∧ (∫ t in (-1:ℝ)..1, (t - μ) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) x1) ∧ AntitoneOn v (Icc x1 x2) ∧
      MonotoneOn v (Icc x2 x3) ∧ AntitoneOn v (Icc x3 1) := by sorry

/-- intermediate-value step: affine functional `M` on convex set `𝓑` taking both signs vanishes. -/
lemma affine_functional_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (𝓑 : Set E) (h𝓑 : Convex ℝ 𝓑)
    (M : E → ℝ) (hM : ∀ a ∈ 𝓑, ∀ b ∈ 𝓑, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        M (θ • a + (1 - θ) • b) = θ * M a + (1 - θ) * M b)
    {B' B'' : E} (h1 : B' ∈ 𝓑) (h2 : B'' ∈ 𝓑) (hp : 0 < M B') (hn : M B'' < 0) :
    ∃ B ∈ 𝓑, M B = 0 := by sorry

theorem deg_three {x : Fin 3 → ℝ} (hx : Admissible 1 x) : NonzeroMirror 3 1 (omega x) := by sorry

theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ} (hx : Admissible 1 x) :
    NonzeroMirror n 1 (omega x) := by sorry

/-! ## 3. Section 4 : the certificate -/

/-- (4.1) -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

lemma deriv3_formula (y : Fin 4 → ℝ) (t : ℝ) :
    dpoly (omega y) 3 t = 24 * (t - mu y) := by sorry
lemma deriv2_formula (y : Fin 4 → ℝ) (t : ℝ) :
    dpoly (omega y) 2 t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := by sorry

/-- (4.2): these three functions lie in `S_ω`. -/
lemma S_mem_quartic (y : Fin 4 → ℝ) (hσ : 0 < sigma y) :
    (fun t => pospow 1 (mu y + sigma y - t)) ∈ S 4 (omega y) ∧
    (fun t => pospow 1 (mu y - sigma y - t)) ∈ S 4 (omega y) ∧
    (fun t => pospow 2 (mu y - t)) ∈ S 4 (omega y) := by sorry

def tau : Fin 4 → ℝ := ![-61, 11, 15, 35]
lemma mu_tau : mu tau = 0 := by sorry
lemma sigma_tau : sigma tau = 21 := by sorry

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def kappa : ℝ := 171393 / 40

/-- general shape of the certificate, (5.1) -/
def Psi (m s : ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * pospow 1 (m + s - t) - kappa * pospow 1 (m - s - t) + 249 * pospow 2 (m - t)

def Phi0 : ℝ → ℝ := Psi 0 21

lemma Phi0_piecewise (t : ℝ) :
    (t ≤ -21 → Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (-21 ≤ t → t ≤ 0 → Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (0 ≤ t → t ≤ 21 → Phi0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (21 ≤ t → Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71)) := by sorry

/-- Proposition 4.1 -/
theorem prop_4_1 :
    Phi0 ∈ S 4 (omega tau) ∧
    ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Finset ℝ) → 0 < Phi0 t * (omega tau).eval t := by sorry

lemma derivs_at_roots :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧ deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 ∧
    dpoly (omega tau) 1 (-61) = -525312 ∧ dpoly (omega tau) 1 11 = 6912 ∧
    dpoly (omega tau) 1 15 = -6080 ∧ dpoly (omega tau) 1 35 = 46080 := by sorry

/-- Foucart's counterexample on `[-64,64]` -/
theorem foucart : ∀ Ω, IsMirror 4 64 (omega tau) Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := by sorry

/-! ## 4. Section 5 : stability -/

lemma mu_continuous : Continuous mu := by sorry
lemma sigma_continuous : Continuous sigma := by sorry
lemma Psi_tendsto_uniform :
    TendstoUniformlyOn (fun y : Fin 4 → ℝ => Psi (mu y) (sigma y)) Phi0 (nhds tau) (Icc (-64) 64) := by sorry
lemma omega_tendsto_uniform :
    TendstoUniformlyOn (fun y : Fin 4 → ℝ => fun t => (omega y).eval t) (fun t => (omega tau).eval t)
      (nhds tau) (Icc (-64) 64) := by sorry

/-- Local step: near a simple root `t_i`, `Ψ_y` and `ω_y` have the same sign pattern. -/
lemma local_same_sign (i : Fin 4) : ∃ δ > 0, ∀ᶠ y in nhds tau,
    ∃ F : Finset ℝ, ∀ t ∈ Icc (tau i - δ) (tau i + δ), t ∉ F →
      0 < Psi (mu y) (sigma y) t * (omega y).eval t := by sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - tau i| < ε) → Admissible 64 y ∧
    ∀ Ω, IsMirror 4 64 (omega y) Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := by sorry

/-- Theorem 1.1 (b) -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (∀ x ∈ U, Admissible 1 x) ∧
      (fun i => tau i / 64) ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (omega x) Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := by sorry

end Mirror
