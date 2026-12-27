import Mathlib

open MeasureTheory Set Polynomial Filter Topology

noncomputable section
namespace Mirror

/-! ## 0. Basic definitions -/

/-- monic polynomial with prescribed roots `x 0, …, x (n-1)` -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `n` distinct roots in the open interval `(-T,T)` -/
def RootsIn {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- the `s`-th derivative of a polynomial, as a real function -/
def dpoly (ω : ℝ[X]) (s : ℕ) (x : ℝ) : ℝ := (derivative^[s] ω).eval x

/-- `k`-th derivative of `Ω` on `[-T,T]` (one–sided at the endpoints) -/
def D (T : ℝ) (Ω : ℝ → ℝ) (k : ℕ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- **Definition (mirror).**  `Ω ∈ W^{n,1}(-T,T)` is encoded by: `C^{n-1}` on `[-T,T]`,
with absolutely continuous `(n-1)`-st derivative. -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T)
  absCont : AbsolutelyContinuousOnInterval (D T Ω (n - 1)) (-T) T
  bdry : ∀ j < n, D T Ω j (-T) = 0 ∧ D T Ω j T = 0                        -- (1.1)
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
      0 ≤ (-1 : ℝ) ^ (n - s) * D T Ω (n - s) x * dpoly ω s x               -- (1.2), s ≥ 1
  sign_ae : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
      0 ≤ (-1 : ℝ) ^ n * D T Ω n x * ω.eval x                              -- (1.2), s = 0

/-- `u_+^k` with the convention `u_+^0 = 1_{u>0}`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1). -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun x => x ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dpoly ω s c = 0 ∧ f = fun x => tpow (s - 1) (c - x)})

/-- certificate: `Φ ∈ S_ω` with `Φ ω > 0` on `[-T,T]` off a finite set. -/
def IsCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ {x ∈ Icc (-T) T | ¬ 0 < Φ x * ω.eval x}.Finite

/-- "the only mirror is 0" (a mirror lives on `[-T,T]`, so only values there matter) -/
def OnlyZeroMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Prop :=
  ∀ Ω, IsMirror T n ω Ω → ∀ t ∈ Icc (-T) T, Ω t = 0

/-! ## 1. Scaling and reflection -/

/-- `t ↦ T^n ω(t/T)` -/
def scaleP (T : ℝ) (n : ℕ) (ω : ℝ[X]) : ℝ[X] := C (T ^ n) * ω.comp (C T⁻¹ * X)
/-- `t ↦ (-1)^n ω(-t)` -/
def reflP (n : ℕ) (ω : ℝ[X]) : ℝ[X] := C ((-1) ^ n) * ω.comp (-X)

lemma scaleP_omega {n} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) :
    scaleP T n (omega x) = omega (fun i => T * x i) := sorry
lemma reflP_omega {n} (x : Fin n → ℝ) : reflP n (omega x) = omega (fun i => - x (Fin.rev i)) := sorry

lemma isMirror_scale {T : ℝ} (hT : 0 < T) {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} :
    IsMirror 1 n ω Ω ↔ IsMirror T n (scaleP T n ω) (fun t => Ω (t / T)) := sorry

lemma isMirror_refl {T : ℝ} {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (h : IsMirror T n ω Ω) :
    IsMirror T n (reflP n ω) (fun x => Ω (-x)) := sorry

lemma onlyZero_scale {T : ℝ} (hT : 0 < T) {n} {ω : ℝ[X]} :
    OnlyZeroMirror T n (scaleP T n ω) ↔ OnlyZeroMirror 1 n ω := sorry

/-! ## 2. Linear conditions and certificates -/

/-- Rolle: zeros of `ω^{(s)}` are simple, lie in `(-1,1)`, number `n-s`, and interlace. -/
lemma rolle_interlace {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn 1 x) (s : ℕ) (hs : s < n) :
    (derivative^[s] (omega x)).roots.Nodup ∧ (derivative^[s] (omega x)).roots.card = n - s ∧
    (∀ c ∈ (derivative^[s] (omega x)).roots, c ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ a b, a ∈ (derivative^[s] (omega x)).roots → b ∈ (derivative^[s] (omega x)).roots → a < b →
       ∃! c, c ∈ (derivative^[s+1] (omega x)).roots ∧ a < c ∧ c < b) := sorry   -- from Mathlib's Rolle for polynomials

/-- **Proposition 2.1.** -/
theorem prop_2_1 {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn 1 x) {Ω : ℝ → ℝ}
    (hC : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-1) 1))
    (hAC : AbsolutelyContinuousOnInterval (D 1 Ω (n - 1)) (-1) 1)
    (hb : ∀ j < n, D 1 Ω j (-1) = 0 ∧ D 1 Ω j 1 = 0) :
    IsMirror 1 n (omega x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), 0 ≤ (-1 : ℝ) ^ n * D 1 Ω n t * (omega x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1 : ℝ) 1, dpoly (omega x) s c = 0 → D 1 Ω (n - s) c = 0) := sorry

/-- (2.2): Taylor formula with integral remainder. -/
lemma taylor_moment {T : ℝ} (hT : 0 < T) {n : ℕ} {Ω : ℝ → ℝ}
    (hC : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T))
    (hAC : AbsolutelyContinuousOnInterval (D T Ω (n - 1)) (-T) T)
    (hb : ∀ j < n, D T Ω j (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ x in (-T)..T, tpow (s - 1) (c - x) * D T Ω n x = (s - 1).factorial * D T Ω (n - s) c := sorry

/-- **Lemma 2.2.** -/
theorem moment_zero {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn 1 x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror 1 n (omega x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S n (omega x)) :
    ∫ t in (-1 : ℝ)..1, Φ t * D 1 Ω n t = 0 := sorry

/-- **Corollary 2.3.**  (valid on `[-T,T]`) -/
theorem only_zero_of_certificate {T : ℝ} (hT : 0 < T) {n : ℕ} {ω : ℝ[X]} {Φ : ℝ → ℝ}
    (hω : ∃ x : Fin n → ℝ, RootsIn T x ∧ ω = omega x)
    (hΦ : IsCertificate T n ω Φ) : OnlyZeroMirror T n ω := sorry

/-! ## 3. Degrees 1, 2, 3 -/

/-- hat function `H_{a,b,c}` -/
def hat (a b c : ℝ) (x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

lemma integral_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) : ∫ x, hat a b c x = (c - a) / 2 := sorry
lemma integral_x_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry          -- (3.1)

theorem deg1 {x : Fin 1 → ℝ} (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 1 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry   -- Ω = hat (-1) x₁ 1

theorem deg2 {x : Fin 2 → ℝ} (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 1 2 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-- the analytic heart of degree 3: existence of `v = Ω''` (after reflection, `x₂ ≥ μ`) -/
theorem deg3_exists_v (x1 x2 x3 μ σ : ℝ) (hσ : 0 < σ)
    (hord : -1 < x1 ∧ x1 < μ - σ ∧ μ - σ < x2 ∧ x2 < μ + σ ∧ μ + σ < x3 ∧ x3 < 1)
    (hμ : 3 * μ = x1 + x2 + x3) (hx2 : μ ≤ x2) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ t, v t ≠ 0) ∧
      v (-1) = 0 ∧ v (μ - σ) = 0 ∧ v (μ + σ) = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..μ, v t) = 0 ∧ (∫ t in μ..1, v t) = 0 ∧ (∫ t in (-1 : ℝ)..1, (t - μ) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) x1) ∧ AntitoneOn v (Icc x1 x2) ∧
      MonotoneOn v (Icc x2 x3) ∧ AntitoneOn v (Icc x3 1) := sorry

theorem deg3 {x : Fin 3 → ℝ} (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 1 3 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-- **Theorem 1.1(a).** -/
theorem theorem_1_1_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 1 n (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-! ## 4. Certificate in degree four -/

def ω0 : ℝ[X] := omega ![(-61 : ℝ), 11, 15, 35]

def q0 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40
def Φ0 (t : ℝ) : ℝ := q0 t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

/-- mean and spread of the roots of a quartic -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sig (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

lemma continuous_mu : Continuous mu := sorry
lemma continuous_sig : Continuous sig := sorry
lemma mu_tau : mu ![(-61 : ℝ), 11, 15, 35] = 0 := sorry
lemma sig_tau : sig ![(-61 : ℝ), 11, 15, 35] = 21 := sorry

/-- (4.1) -/
lemma quartic_d3 (y : Fin 4 → ℝ) (t : ℝ) : dpoly (omega y) 3 t = 24 * (t - mu y) := sorry
lemma quartic_d2 (y : Fin 4 → ℝ) (t : ℝ) :
    dpoly (omega y) 2 t = 12 * ((t - mu y) ^ 2 - sig y ^ 2) := sorry

/-- (4.2): the three truncated powers lie in `S_ω` -/
lemma quartic_mem_S (y : Fin 4 → ℝ) :
    (fun t => tpow 1 (mu y + sig y - t)) ∈ S 4 (omega y) ∧
    (fun t => tpow 1 (mu y - sig y - t)) ∈ S 4 (omega y) ∧
    (fun t => tpow 2 (mu y - t)) ∈ S 4 (omega y) := sorry

/-- (4.4) piecewise formulas for `Φ0`  (checked symbolically) -/
lemma Φ0_piece1 {t : ℝ} (h : t ≤ -21) : Φ0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := sorry
lemma Φ0_piece2 {t : ℝ} (h1 : -21 ≤ t) (h2 : t ≤ 0) : Φ0 t = t^3 + 146*t^2 + 2167*t - 12705 := sorry
lemma Φ0_piece3 {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 21) : Φ0 t = (t - 11) * (t - 15) * (t - 77) := sorry
lemma Φ0_piece4 {t : ℝ} (h : 21 ≤ t) : Φ0 t = (t - 35) * ((t - 34) ^ 2 + 71) := sorry

/-- **Proposition 4.1.**  (each piece is an `nlinarith`/`positivity` exercise) -/
theorem prop_4_1 : Φ0 ∈ S 4 ω0 ∧
    ∀ t ∈ Icc (-64 : ℝ) 64, t ≠ -61 → t ≠ 11 → t ≠ 15 → t ≠ 35 → 0 < Φ0 t * ω0.eval t := sorry

/-- Foucart's counterexample, on `[-64,64]`. -/
theorem foucart : OnlyZeroMirror 64 4 ω0 := sorry

/-- (4.5) -/
lemma derivs_at_roots :
    deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 ∧
    (derivative ω0).eval (-61) = -525312 ∧ (derivative ω0).eval 11 = 6912 ∧
    (derivative ω0).eval 15 = -6080 ∧ (derivative ω0).eval 35 = 46080 := sorry

/-! ## 5. Stability -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- (5.1) -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q0 t + 1440 * tpow 1 (mu y + sig y - t) - κ * tpow 1 (mu y - sig y - t) + 249 * tpow 2 (mu y - t)

lemma Ψ_mem_S (y : Fin 4 → ℝ) : Ψ y ∈ S 4 (omega y) := sorry

/-- uniform convergence `Ψ_y → Φ0`, `ω_y → ω0` on `I` (and of derivatives on small neighbourhoods
of the roots, where `Ψ_y` is a cubic with continuously varying coefficients) -/
lemma Ψ_tendsto : TendstoUniformlyOn (fun y t => Ψ y t) Φ0 (𝓝 τ) (Icc (-64) 64) := sorry
lemma omega_tendsto :
    TendstoUniformlyOn (fun y t => (omega y).eval t) (ω0.eval) (𝓝 τ) (Icc (-64) 64) := sorry

/-- Near a root `τ i` (small `δ`): `Ψ_y` and `ω_y` are strictly monotone in the same direction
and both change sign, hence `Ψ_y ω_y > 0` off a finite set. -/
lemma sign_near_roots : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ y in 𝓝 τ, ∀ i,
    {t ∈ Icc (τ i - δ) (τ i + δ) | ¬ 0 < Ψ y t * (omega y).eval t}.Finite := sorry

/-- Away from the roots: compactness + uniform convergence. -/
lemma sign_away_from_roots {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∀ᶠ y in 𝓝 τ,
    ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, δ ≤ |t - τ i|) → 0 < Ψ y t * (omega y).eval t := sorry

/-- **Proposition 5.1.** -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    OnlyZeroMirror 64 4 (omega y) := sorry

/-- **Theorem 1.1(b).** -/
theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    (∀ x ∈ U, RootsIn 1 x) ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
    ∀ x ∈ U, OnlyZeroMirror 1 4 (omega x) := sorry

end Mirror
