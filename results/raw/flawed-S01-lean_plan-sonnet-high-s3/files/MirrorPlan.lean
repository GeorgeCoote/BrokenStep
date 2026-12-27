import Mathlib

open MeasureTheory Polynomial Set Finset

noncomputable section
namespace MirrorPoly

/-! ## 0. Basic definitions -/

/-- monic polynomial `∏ (X - xᵢ)` with prescribed roots -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- root vectors: strictly increasing, inside `(-T,T)` -/
def Admissible (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T}

/-- `k`-th derivative of `Ω` taken on the closed interval `[-T,T]`
(one-sided at the end points) -/
def D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- `Ω ∈ W^{n,1}(-T,T)` and `Ω^{(j)}(±T) = 0` for `j < n`  (the paper's (1.1)). -/
structure Reg (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T
  zero_left : ∀ j < n, D T j Ω (-T) = 0
  zero_right : ∀ j < n, D T j Ω T = 0

/-- **Mirror** (Definition in §1): regularity + the sign conditions (1.2). -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop extends Reg T n Ω where
  sign_ae : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * D T n Ω x * ω.eval x
  sign_all : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω x * (derivative^[s] ω).eval x

/-- truncated powers `(c - x)_+^k`, with the paper's convention `u_+^0 = 1_{u>0}` -/
def truncPow (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then (if x < c then 1 else 0) else (max (c - x) 0) ^ k

/-- The space `S_ω` of (2.1). -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.natDegree ≤ n - 1 ∧ f = fun x => p.eval x} ∪
     {f | ∃ (s : ℕ) (c : ℝ), 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).IsRoot c ∧
        f = truncPow c (s - 1)})

/-- A certificate for `ω` on `[-T,T]` (after Cor. 2.3). -/
def HasCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Prop :=
  ∃ Φ ∈ Sω n ω, {x ∈ Icc (-T) T | ¬ 0 < Φ x * ω.eval x}.Finite

/-! ## 1. Statement of Theorem 1.1 -/

theorem theorem_1_1a (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : x ∈ Admissible n 1) :
    ∃ Ω, IsMirror 1 n (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

theorem theorem_1_1b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ Admissible 4 1 ∧
      ![(-61/64 : ℝ), 11/64, 15/64, 35/64] ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 1 4 (rootPoly x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := sorry

/-! ## 2. Linear conditions and certificates -/

/-- Rolle structure: zeros of `ω^{(s)}` are simple, `n-s` many, lie in `(-T,T)`,
and interlace with those of `ω^{(s+1)}`. (Uses `Polynomial.card_roots_le_derivative`,
`Polynomial.Splits.iterate_derivative`, `exists_deriv_eq_zero`.) -/
theorem rolle_structure {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : x ∈ Admissible n T)
    {s : ℕ} (hs : s < n) :
    (derivative^[s] (rootPoly x)).roots.Nodup ∧
    (derivative^[s] (rootPoly x)).roots.card = n - s ∧
    (∀ c ∈ (derivative^[s] (rootPoly x)).roots, c ∈ Ioo (-T) T) := sorry

/-- between consecutive points of `{-T} ∪ roots ω^{(s+1)} ∪ {T}` there is exactly one root
of `ω^{(s)}` -/
theorem rolle_interlace {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : x ∈ Admissible n T)
    {s : ℕ} (hs : s + 1 < n + 1) (a b : ℝ)
    (ha : a = -T ∨ (derivative^[s+1] (rootPoly x)).IsRoot a)
    (hb : b = T ∨ (derivative^[s+1] (rootPoly x)).IsRoot b) (hab : a < b)
    (hcons : ∀ c ∈ Ioo a b, ¬ (derivative^[s+1] (rootPoly x)).IsRoot c) :
    ∃! z, z ∈ Ioo a b ∧ (derivative^[s] (rootPoly x)).IsRoot z := sorry

/-- **Proposition 2.1** -/
theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ Admissible n 1)
    {Ω : ℝ → ℝ} (hΩ : Reg 1 n Ω) :
    IsMirror 1 n (rootPoly x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1 : ℝ) ^ n * D 1 n Ω t * (rootPoly x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (rootPoly x)).IsRoot c →
          D 1 (n - s) Ω c = 0) := sorry

/-- Taylor identity (2.2); from `taylor_integral_remainder_of_absolutelyContinuous`. -/
theorem taylor_identity {n : ℕ} {Ω : ℝ → ℝ} (hΩ : Reg 1 n Ω) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..1, truncPow c (s - 1) t * D 1 n Ω t = ((s - 1).factorial : ℝ) * D 1 (n - s) Ω c := sorry

/-- **Lemma 2.2** -/
theorem lemma_2_2 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ Admissible n 1)
    {Ω : ℝ → ℝ} (hΩ : IsMirror 1 n (rootPoly x) Ω) {Φ : ℝ → ℝ}
    (hΦ : Φ ∈ Sω n (rootPoly x)) :
    ∫ t in (-1 : ℝ)..1, Φ t * D 1 n Ω t = 0 := sorry

/-- **Corollary 2.3** -/
theorem cor_2_3 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ Admissible n 1)
    (hc : HasCertificate 1 n (rootPoly x)) {Ω : ℝ → ℝ} (hΩ : IsMirror 1 n (rootPoly x) Ω) :
    ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := sorry

/-- scaling of certificates (avoids scaling mirrors). -/
theorem HasCertificate.scale {n : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ)
    (h : HasCertificate T n (rootPoly (T • x))) : HasCertificate 1 n (rootPoly x) := sorry

/-! ## 3. Degrees 1, 2, 3 -/

def hat (a b c : ℝ) (x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := sorry
theorem integral_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry

/-- reflection `x ↦ -x`; valid for every `n` since `ω̃(x) = (-1)^n ω(-x)` -/
theorem IsMirror.reflect {T : ℝ} {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror T n (rootPoly x) Ω) :
    IsMirror T n (rootPoly (fun i => - x i.rev)) (fun t => Ω (-t)) := sorry

theorem deg1 {x : Fin 1 → ℝ} (hx : x ∈ Admissible 1 1) :
    IsMirror 1 1 (rootPoly x) (hat (-1) (x 0) 1) := sorry

/-- degree two: `Ω(x) = ∫_{-1}^x u`, `u = 2/(μ+1) H_{-1,x₁,μ} - 2/(1-μ) H_{μ,x₂,1}` -/
theorem deg2 {x : Fin 2 → ℝ} (hx : x ∈ Admissible 2 1) :
    ∃ Ω, IsMirror 1 2 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-- Degree 3 data. `μ = (x₁+x₂+x₃)/3`; `ω' = 3((t-μ)²-σ²)` with `σ² = μ² - e₂/3`. -/
def mu3 (x : Fin 3 → ℝ) : ℝ := (x 0 + x 1 + x 2) / 3
def sigma3 (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (mu3 x ^ 2 - (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) / 3)

/-- Existence of the function `v = Ω''` of §3 (Lipschitz, with (3.3), (3.4), monotonicity),
assuming `x₂ ≥ μ`.  Proof: the convex set `𝓑`, functional `M`, IVT on a segment. -/
theorem deg3_exists_v {x : Fin 3 → ℝ} (hx : x ∈ Admissible 3 1) (h2 : mu3 x ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ t, v t ≠ 0) ∧
      v (-1) = 0 ∧ v (mu3 x - sigma3 x) = 0 ∧ v (mu3 x + sigma3 x) = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..mu3 x, v t) = 0 ∧ (∫ t in mu3 x..1, v t) = 0 ∧
      (∫ t in (-1 : ℝ)..1, (t - mu3 x) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) := sorry

/-- the sub-lemma of `deg3_exists_v`: affine functional `M` on `𝓑` takes both signs. -/
def Bset (m1 x2 m2 : ℝ) : Set (ℝ → ℝ) :=
  {B | (∃ K, LipschitzWith K B) ∧ (∀ t, 0 ≤ B t) ∧ (∀ t, t ∉ Ioo m1 m2 → B t = 0) ∧
    MonotoneOn B (Icc m1 x2) ∧ AntitoneOn B (Icc x2 m2) ∧ ∃ t, B t ≠ 0}

/-- from `v` to the mirror `Ω(x) = ∫_{-1}^x (x-y) v(y) dy` -/
theorem deg3_mirror_of_v {x : Fin 3 → ℝ} (hx : x ∈ Admissible 3 1) (h2 : mu3 x ≤ x 1)
    {v : ℝ → ℝ} (hv : ∃ K, LipschitzWith K v) (hv0 : ∃ t, v t ≠ 0)
    (h3 : v (-1) = 0 ∧ v (mu3 x - sigma3 x) = 0 ∧ v (mu3 x + sigma3 x) = 0 ∧ v 1 = 0)
    (h4 : (∫ t in (-1 : ℝ)..mu3 x, v t) = 0 ∧ (∫ t in mu3 x..1, v t) = 0 ∧
      (∫ t in (-1 : ℝ)..1, (t - mu3 x) * v t) = 0)
    (hm : MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1)) :
    ∃ Ω, IsMirror 1 3 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-! ## 4. The certificate in degree four (interval `[-64,64]`) -/

def q4 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40

/-- `Ψ_{μ,σ}` of (5.1) -/
def Psi (m s : ℝ) (t : ℝ) : ℝ :=
  q4 t + 1440 * truncPow (m + s) 1 t - κ * truncPow (m - s) 1 t + 249 * truncPow m 2 t

def Phi0 : ℝ → ℝ := Psi 0 21

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def ω0 : ℝ[X] := rootPoly τ

/-- (4.1) -/
def mu4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu4 y) ^ 2) / 12)

theorem quartic_deriv3 (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[3] (rootPoly y)).eval t = 24 * (t - mu4 y) := sorry
theorem quartic_deriv2 (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[2] (rootPoly y)).eval t = 12 * ((t - mu4 y) ^ 2 - sigma4 y ^ 2) := sorry

/-- membership (4.2): `Ψ_y ∈ S_{ω_y}` -/
theorem Psi_mem (y : Fin 4 → ℝ) : Psi (mu4 y) (sigma4 y) ∈ Sω 4 (rootPoly y) := sorry

theorem mu4_tau : mu4 τ = 0 := sorry
theorem sigma4_tau : sigma4 τ = 21 := sorry

/-- (4.4): explicit form on the four intervals -/
theorem Phi0_piece1 {t : ℝ} (h : t ∈ Icc (-64 : ℝ) (-21)) :
    Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := sorry
theorem Phi0_piece2 {t : ℝ} (h : t ∈ Icc (-21 : ℝ) 0) :
    Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := sorry
theorem Phi0_piece3 {t : ℝ} (h : t ∈ Icc (0 : ℝ) 21) :
    Phi0 t = (t - 11) * (t - 15) * (t - 77) := sorry
theorem Phi0_piece4 {t : ℝ} (h : t ∈ Icc (21 : ℝ) 64) : Phi0 t = q4 t := sorry

/-- **Proposition 4.1** (positivity; `nlinarith`/convexity on `[-21,0]`) -/
theorem prop_4_1 {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64) (h : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Phi0 t * ω0.eval t := sorry

/-- (4.5) derivative data, via `HasDerivAt` of the local polynomial pieces -/
theorem deriv_data :
    (∀ i, ∃ d : ℝ, HasDerivAt Phi0 d (τ i) ∧ d ≠ 0 ∧
        0 < d * (derivative ω0).eval (τ i)) := sorry

/-! ## 5. Stability -/

theorem Psi_uniform (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ m s : ℝ, |m| < ε → |s - 21| < ε → ∀ t ∈ Icc (-64 : ℝ) 64, |Psi m s t - Phi0 t| < η
    := sorry

theorem rootPoly_uniform (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
      ∀ t ∈ Icc (-64 : ℝ) 64, |(rootPoly y).eval t - ω0.eval t| < η := sorry

theorem mu_sigma_continuous : ContinuousAt (fun y => (mu4 y, sigma4 y)) τ := sorry

/-- local lemma: two strictly increasing (or two decreasing) functions, each changing sign
on `[a,b]`, have positive product off a finite set -/
theorem same_sign_finite {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictMonoOn f (Icc a b) ∧ f a < 0 ∧ 0 < f b ∨ StrictAntiOn f (Icc a b) ∧ 0 < f a ∧ f b < 0)
    (hg : StrictMonoOn g (Icc a b) ∧ g a < 0 ∧ 0 < g b ∨ StrictAntiOn g (Icc a b) ∧ 0 < g a ∧ g b < 0)
    (hsame : (StrictMonoOn f (Icc a b) ∧ StrictMonoOn g (Icc a b)) ∨
             (StrictAntiOn f (Icc a b) ∧ StrictAntiOn g (Icc a b))) :
    {t ∈ Icc a b | ¬ 0 < f t * g t}.Finite := sorry

/-- **Proposition 5.1** -/
theorem prop_5_1 :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) → HasCertificate 64 4 (rootPoly y) := sorry

end MirrorPoly
