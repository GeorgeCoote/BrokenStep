import Mathlib
open MeasureTheory Set Polynomial Finset
noncomputable section
namespace Mirror

/-! ## Definitions -/

/-- monic polynomial with roots `x 0 < … < x (n-1)` -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `ω^{(s)}(y)` -/
def domega {n : ℕ} (x : Fin n → ℝ) (s : ℕ) (y : ℝ) : ℝ := (derivative^[s] (omega x)).eval y

/-- admissible root vectors on `(-T,T)` -/
def Admissible {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `Ω^{(k)}` on `[-T,T]` (one-sided at the endpoints). -/
def D (T : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k f (Icc (-T) T)

/-- `W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]`, with `Ω^{(n-1)}` absolutely continuous. -/
def InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- mirror of `ω` on `[-T,T]`, conditions (1.1) and (1.2). -/
structure IsMirror {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : InW T n Ω
  zero_left : ∀ j < n, D T j Ω (-T) = 0
  zero_right : ∀ j < n, D T j Ω T = 0
  /-- (1.2) for `s ≥ 1`, everywhere -/
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω y * domega x s y
  /-- (1.2) for `s = 0`, a.e. -/
  sign_zero : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * D T n Ω y * (omega x).eval y

/-- truncated powers `(c - y)_+^k`, with `(c-y)_+^0 = 1_{y<c}`. -/
def tpow (c : ℝ) (k : ℕ) (y : ℝ) : ℝ := if y < c then (c - y) ^ k else 0

/-- the space `S_ω` of (2.1) (as functions on ℝ; only values on `[-T,T]` matter). -/
def S {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun y => y ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ domega x s c = 0 ∧ f = tpow c (s - 1)})

/-- certificate: `Φ ∈ S_ω`, `Φ ω > 0` off a finite set. -/
def IsCertificate {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S x ∧ ∃ F : Finset ℝ, ∀ y ∈ Icc (-T) T, y ∉ F → 0 < Φ y * (omega x).eval y

/-! ## Section 1: scaling -/

theorem scaling {n : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ)
    (h : IsMirror 1 x Ω) :
    IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) := sorry

/-! ## Section 2: linear conditions and certificates -/

theorem prop_2_1 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible T x)
    {Ω : ℝ → ℝ} (hΩ : InW T n Ω)
    (h1 : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0) :
    IsMirror T x Ω ↔
      (∀ᵐ y ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * D T n Ω y * (omega x).eval y) ∧
      ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, domega x s c = 0 → D T (n - s) Ω c = 0 :=
  sorry

/-- Taylor formula (2.2); in Mathlib via `taylor_mean_remainder_lagrange`-type lemmas
for AC remainders (`Analysis/Calculus/Taylor.lean`). -/
theorem taylor_22 {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hΩ : InW T n Ω)
    (h1 : ∀ j < n, D T j Ω (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ y in (-T)..T, tpow c (s - 1) y * D T n Ω y = (s - 1).factorial * D T (n - s) Ω c := sorry

theorem lemma_2_2 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible T x)
    {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x) :
    ∫ y in (-T)..T, Φ y * D T n Ω y = 0 := sorry

theorem cor_2_3 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible T x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate T x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) :
    ∀ y ∈ Icc (-T) T, Ω y = 0 := sorry

/-! ## Section 3: degrees ≤ 3 -/

/-- hat function `H_{a,b,c}` -/
def hat (a b c : ℝ) (y : ℝ) : ℝ :=
  max 0 (min ((y - a) / (b - a)) ((c - y) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ y, hat a b c y = (c - a) / 2 := sorry
theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ y, y * hat a b c y = (a + b + c) * (c - a) / 6 := sorry

theorem deg1 (x : Fin 1 → ℝ) (hx : Admissible 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry
theorem deg2 (x : Fin 2 → ℝ) (hx : Admissible 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- reflection: `Ω(-·)` is a mirror of the monic polynomial with roots `-x_i`. -/
theorem reflect {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun y => Ω (-y)) := sorry

/-- the key degree-3 existence statement, assuming (3.2): `μ ≤ x₂`. -/
theorem deg3_aux (x : Fin 3 → ℝ) (hx : Admissible 1 x) (h32 : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ y, v y ≠ 0) ∧
      -- (3.3), (3.4), monotonicity
      True := sorry  -- spell out (3.3)-(3.4) and the four monotonicity conditions

theorem deg3 (x : Fin 3 → ℝ) (hx : Admissible 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry

theorem theorem_1_1a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := by
  sorry -- interval_cases n; exact deg1/deg2/deg3

/-! ## Section 4: the certificate -/

/-- `ω₀ = (t+61)(t-11)(t-15)(t-35)` -/
def ω0 (t : ℝ) : ℝ := (t + 61) * (t - 11) * (t - 15) * (t - 35)
def tpt : Fin 4 → ℝ := ![-61, 11, 15, 35]
theorem omega_tpt : omega tpt = (X + C 61) * (X - C 11) * (X - C 15) * (X - C 35) := sorry

def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Φ0 (t : ℝ) : ℝ :=
  q t + 1440 * max (21 - t) 0 - κ * max (-21 - t) 0 + 249 * (max (-t) 0) ^ 2

/-- (4.1): for a monic quartic, `ω''' = 24 (t-μ)`, `ω'' = 12((t-μ)²-σ²)`. -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem omega_deriv3 (y : Fin 4 → ℝ) :
    (derivative^[3] (omega y)) = C 24 * (X - C (mu y)) := sorry
theorem omega_deriv2 (y : Fin 4 → ℝ) :
    (derivative^[2] (omega y)) = C 12 * ((X - C (mu y)) ^ 2 - C (sigma y ^ 2)) := sorry

/-- (4.2) -/
theorem mem_S_quartic {y : Fin 4 → ℝ} (hy : Admissible 64 y) (hσ : 0 < sigma y) :
    tpow (mu y + sigma y) 1 ∈ S y ∧ tpow (mu y - sigma y) 1 ∈ S y ∧ tpow (mu y) 2 ∈ S y ∧
    (fun t => t ^ 3) ∈ S y := sorry

theorem mu_sigma_tpt : mu tpt = 0 ∧ sigma tpt = 21 := sorry

theorem prop_4_1_piece1 : ∀ t ∈ Icc (-64 : ℝ) (-21), Φ0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := sorry
theorem prop_4_1_piece2 : ∀ t ∈ Icc (-21 : ℝ) 0, Φ0 t = t^3 + 146*t^2 + 2167*t - 12705 := sorry
theorem prop_4_1_piece3 : ∀ t ∈ Icc (0 : ℝ) 21, Φ0 t = (t - 11) * (t - 15) * (t - 77) := sorry
theorem prop_4_1_piece4 : ∀ t ∈ Icc (21 : ℝ) 64, Φ0 t = q t := sorry

theorem prop_4_1_mem : (fun t => q t + 1440 * tpow 21 1 t - κ * tpow (-21) 1 t + 249 * tpow 0 2 t)
    ∈ S tpt := sorry

theorem prop_4_1 : ∀ t ∈ Icc (-64 : ℝ) 64, t ≠ -61 → t ≠ 11 → t ≠ 15 → t ≠ 35 → 0 < Φ0 t * ω0 t :=
  sorry

theorem derivs_at_roots :
    deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 ∧
    deriv ω0 (-61) = -525312 ∧ deriv ω0 11 = 6912 ∧ deriv ω0 15 = -6080 ∧ deriv ω0 35 = 46080 := sorry

theorem only_zero_tpt : ∀ Ω, IsMirror 64 tpt Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := sorry

/-! ## Section 5: stability -/

/-- Ψ_y of (5.1) -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow (mu y + sigma y) 1 t - κ * tpow (mu y - sigma y) 1 t + 249 * tpow (mu y) 2 t

/-- Lagrange correction `p_y ∈ P_3` interpolating `Ψ_y` at the `y_i` -/
def corr (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate univ y (fun i => Ψ y (y i))

def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (corr y).eval t

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - tpt i| < ε) →
    Admissible 64 y ∧ IsCertificate 64 y (Φy y) := sorry
  -- sub-steps: Ψ_y → Φ0 uniformly; p_y → 0; sign of Φ_y' , ω_y' on J_i; compactness on I'

theorem prop_5_1' : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - tpt i| < ε) →
    Admissible 64 y ∧ ∀ Ω, IsMirror 64 y Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := sorry

theorem theorem_1_1b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (fun i => tpt i / 64) ∈ U ∧
    (∀ x ∈ U, Admissible 1 x ∧ ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0) := sorry

/-! ## Remarks -/
theorem remark_6_3 {n : ℕ} {x : Fin (n+1) → ℝ} {x' : Fin n → ℝ} (hx : Admissible 1 x)
    (h : (omega x).derivative = C ((n + 1 : ℝ)) * omega x')
    (hz : ∀ Ω, IsMirror 1 x' Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0) :
    ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := sorry

end Mirror
