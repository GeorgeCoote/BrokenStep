import Mathlib

/-!
Formalisation plan for Theorem 1.1 ("Mirroring the sign patterns of the derivatives of a
polynomial with real roots").  Everything is `sorry`-ed; the file is meant to typecheck
as a skeleton.  No axioms are needed: all ingredients are either in Mathlib or proved in the
paper (and then they must be proved, not assumed).
-/

open MeasureTheory Set Polynomial Filter Topology intervalIntegral

noncomputable section
namespace MirrorPlan

/-! ## 0. Definitions -/

/-- `∏ (X - x_i)`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `-T < x₁ < ⋯ < xₙ < T`. -/
def Admissible (n : ℕ) (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `j`-th derivative of `Ω` on `[-T,T]` (one-sided at the ends). -/
def D (T : ℝ) (j : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin j Ω (Icc (-T) T)

/-- `W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]` with absolutely continuous `(n-1)`-st derivative. -/
structure IsW1 (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- Mirror of the polynomial `w` on `[-T,T]` (conditions (1.1), (1.2) of the paper). -/
structure IsMirror (n : ℕ) (T : ℝ) (w : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem_W : IsW1 n T Ω
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0                              -- (1.1)
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω x * ((derivative^[s]) w).eval x      -- (1.2), s ≥ 1
  sign_zero : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * D T n Ω x * w.eval x                                      -- (1.2), s = 0

/-- `u₊^k` with the paper's convention `u₊^0 = 1_{u>0}`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1), as a subspace of `ℝ → ℝ` (restrict to `[-1,1]` when integrating). -/
def Sω (n : ℕ) (w : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ ((derivative^[s]) w).IsRoot c ∧
        f = fun t => tpow (s - 1) (c - t)})

/-- Certificate: `Φ ∈ S_ω`, and `Φ ω > 0` off a finite set. -/
def IsCertificate (n : ℕ) (T : ℝ) (w : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n w ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * w.eval t

/-! ## 1. Analytic preliminaries: FTC / Taylor formula for `W^{n,1}`

Only Mathlib's `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` is needed. -/

/-- FTC for all orders `j < n`:  `D^j Ω (b) - D^j Ω (a) = ∫_a^b D^{j+1} Ω`. -/
theorem W1_ftc {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hΩ : IsW1 n T Ω) (hn : 1 ≤ n) (hT : 0 < T)
    {j : ℕ} (hj : j < n) {a b : ℝ} (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) :
    D T j Ω b - D T j Ω a = ∫ x in a..b, D T (j + 1) Ω x := by
  sorry

/-- `D^n Ω` is integrable on `[-T,T]`. -/
theorem W1_integrable {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hΩ : IsW1 n T Ω) (hn : 1 ≤ n) :
    IntervalIntegrable (D T n Ω) volume (-T) T := by
  sorry

/-- Taylor formula (2.2): if `D^j Ω(-T) = 0` for `j < n`, then for `1 ≤ s ≤ n`, `c ∈ [-T,T]`,
`(s-1)! D^{n-s}Ω(c) = ∫_{-T}^{T} (c-x)₊^{s-1} D^nΩ(x) dx`. -/
theorem taylor_formula {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hΩ : IsW1 n T Ω) (hT : 0 < T)
    (h0 : ∀ j < n, D T j Ω (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ}
    (hc : c ∈ Icc (-T) T) :
    ((s - 1).factorial : ℝ) * D T (n - s) Ω c = ∫ x in -T..T, tpow (s - 1) (c - x) * D T n Ω x := by
  sorry

/-- Converse / construction: every `u ∈ L¹` is the `n`-th derivative of some `Ω ∈ W^{n,1}` with
`D^jΩ(-T)=0`; `D^{n-s}Ω(c) = ∫_{-T}^c (c-x)^{s-1}/(s-1)! u`. (Used in part (a).) -/
theorem exists_W1_of_integrable {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Icc (-T) T)) :
    ∃ Ω : ℝ → ℝ, IsW1 n T Ω ∧ (∀ j < n, D T j Ω (-T) = 0) ∧ D T n Ω =ᵐ[volume.restrict (Icc (-T) T)] u ∧
      ∀ s, 1 ≤ s → s ≤ n → ∀ c ∈ Icc (-T) T,
        D T (n - s) Ω c = ∫ x in -T..c, (c - x) ^ (s - 1) / ((s - 1).factorial : ℝ) * u x := by
  sorry

/-! ## 2. Rolle data for polynomials with distinct real roots -/

/-- Zeros of `ω^{(s)}` (`s < n`) lie in `(-T,T)` and are simple. -/
theorem deriv_roots_simple {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible n T x) {s : ℕ}
    (hs : s < n) {c : ℝ} (hc : ((derivative^[s]) (omega x)).IsRoot c) :
    c ∈ Ioo (-T) T ∧ ((derivative^[s + 1]) (omega x)).eval c ≠ 0 := by
  sorry

/-- Between two consecutive zeros of `ω^{(s+1)}` (or `±T`) there is exactly one zero of `ω^{(s)}`.
(Uses `Polynomial.card_roots_le_derivative`, `Polynomial.exists_deriv_eq_zero`/Rolle, simplicity.) -/
theorem rolle_interlace {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible n T x) {s : ℕ}
    (hs : s < n) {a b : ℝ} (hab : a < b)
    (ha : a = -T ∨ ((derivative^[s + 1]) (omega x)).IsRoot a)
    (hb : b = T ∨ ((derivative^[s + 1]) (omega x)).IsRoot b)
    (hno : ∀ c ∈ Ioo a b, ¬ ((derivative^[s + 1]) (omega x)).IsRoot c) :
    ∃! z, z ∈ Ioo a b ∧ ((derivative^[s]) (omega x)).IsRoot z := by
  sorry

/-! ## 3. Section 2: linear conditions and certificates -/

/-- Proposition 2.1. -/
theorem mirror_iff {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ}
    (hx : Admissible n T x) {Ω : ℝ → ℝ} (hΩ : IsW1 n T Ω) (h1 : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0) :
    IsMirror n T (omega x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * D T n Ω t * (omega x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, ((derivative^[s]) (omega x)).IsRoot c → D T (n - s) Ω c = 0) := by
  -- (→) sign change of a simple zero + continuity of `D (n-s) Ω`.
  -- (←) induction on `s` using `rolle_interlace`, `W1_ftc`, monotonicity on pieces.
  sorry

/-- Lemma 2.2. -/
theorem orthogonality {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ}
    (hx : Admissible n T x) {Ω : ℝ → ℝ} (hΩ : IsMirror n T (omega x) Ω) {Φ : ℝ → ℝ}
    (hΦ : Φ ∈ Sω n (omega x)) : ∫ t in -T..T, Φ t * D T n Ω t = 0 := by
  -- `Submodule.span_induction` + `taylor_formula` (c = T gives `P_{n-1}`) + `mirror_iff`.
  sorry

/-- Corollary 2.3. -/
theorem mirror_zero_of_certificate {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ}
    (hx : Admissible n T x) {Φ : ℝ → ℝ} (hΦ : IsCertificate n T (omega x) Φ)
    {Ω : ℝ → ℝ} (hΩ : IsMirror n T (omega x) Ω) : ∀ t ∈ Icc (-T) T, Ω t = 0 := by
  -- `Φ·D^nΩ` has a constant sign a.e. and integral 0 ⇒ `D^nΩ = 0` a.e. ⇒ (taylor_formula, s = n) `Ω = 0`.
  sorry

/-! ## 4. Scaling and reflection -/

theorem iter_derivative_omega_smul {n : ℕ} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (s : ℕ) (t : ℝ) :
    ((derivative^[s]) (omega (T • x))).eval t = T ^ (n - s) * ((derivative^[s]) (omega x)).eval (t / T) := by
  sorry

theorem mirror_scale {n : ℕ} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror n 1 (omega x) Ω → IsMirror n T (omega (T • x)) (fun t => Ω (t / T)) := by
  sorry

theorem mirror_reflect {n : ℕ} (T : ℝ) (w : ℝ[X]) (Ω : ℝ → ℝ) :
    IsMirror n T w Ω → IsMirror n T (C ((-1 : ℝ) ^ n) * w.comp (-X)) (fun t => Ω (-t)) := by
  sorry

/-! ## 5. Section 3: part (a) -/

/-- Hat function `H_{a,b,c}`. -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by sorry

theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry   -- (3.1)

theorem deg1 {x : Fin 1 → ℝ} (hx : Admissible 1 1 x) :
    ∃ Ω, IsMirror 1 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  -- `Ω = hat (-1) (x 0) 1`; `IsW1` by Lipschitz; (i) from signs; (ii) void.
  sorry

theorem deg2 {x : Fin 2 → ℝ} (hx : Admissible 2 1 x) :
    ∃ Ω, IsMirror 2 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  -- `u = 2/(μ+1) hat(-1,x₀,μ) - 2/(1-μ) hat(μ,x₁,1)`, `Ω = ∫ u`; use `mirror_iff`.
  sorry

/-- Degree 3 reduction: it suffices to treat `x₂ ≥ μ` (via `mirror_reflect`). -/
theorem deg3_of_case {x : Fin 3 → ℝ} (hx : Admissible 3 1 x)
    (H : ∀ y : Fin 3 → ℝ, Admissible 3 1 y → (y 0 + y 1 + y 2) / 3 ≤ y 1 →
      ∃ Ω, IsMirror 3 1 (omega y) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0) :
    ∃ Ω, IsMirror 3 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  sorry

/-- Key construction in degree 3: the Lipschitz function `v = Ω''` (3.3)-(3.4) with the monotonicity
pattern. Here `m₁ = μ-σ`, `m₂ = μ+σ` are the zeros of `ω'`. -/
theorem deg3_exists_v {x : Fin 3 → ℝ} (hx : Admissible 3 1 x) (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ (v : ℝ → ℝ) (K : NNReal), LipschitzWith K v ∧ (∃ t, v t ≠ 0) ∧
      let μ := (x 0 + x 1 + x 2) / 3
      let σ := Real.sqrt (((x 0 - μ) ^ 2 + (x 1 - μ) ^ 2 + (x 2 - μ) ^ 2) / 6)
      v (-1) = 0 ∧ v (μ - σ) = 0 ∧ v (μ + σ) = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..μ, v t) = 0 ∧ (∫ t in μ..1, v t) = 0 ∧ (∫ t in (-1 : ℝ)..1, (t - μ) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) := by
  -- B₁, B₃ hats; family `v_B = p B₁ - B + q B₃`; `M(B)=∫ k B` affine; IVT on segment `B' , B''`.
  sorry

theorem deg3 {x : Fin 3 → ℝ} (hx : Admissible 3 1 x) :
    ∃ Ω, IsMirror 3 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  sorry

/-- **Theorem 1.1(a)**. -/
theorem theorem_1_1_a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ} (hx : Admissible n 1 x) :
    ∃ Ω, IsMirror n 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  sorry  -- `interval_cases n`, `deg1`, `deg2`, `deg3`

/-! ## 6. Section 4: the certificate for `(-61, 11, 15, 35)` on `[-64,64]` -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

def κ : ℝ := 171393 / 40

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- (4.3) -/
def Φ0 (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

/-- barycentre and spread, (4.1). -/
def μ4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σ4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ4 y) ^ 2) / 12)

theorem omega_deriv_formulas (y : Fin 4 → ℝ) (t : ℝ) :
    ((derivative^[3]) (omega y)).eval t = 24 * (t - μ4 y) ∧
    ((derivative^[2]) (omega y)).eval t = 12 * ((t - μ4 y) ^ 2 - σ4 y ^ 2) := by
  -- `Fin.prod_univ_four`, `simp [iterate_derivative…]`, `Real.sq_sqrt`, `ring`.
  sorry

theorem μ4_σ4_τ : μ4 τ = 0 ∧ σ4 τ = 21 := by sorry   -- 5292/12·… : `12σ² = 5292`

/-- The `S_ω` membership of the three truncated powers (4.2) (and `P₃ ⊆ S_ω`). -/
theorem trunc_mem_S (y : Fin 4 → ℝ) :
    (fun t => tpow 1 (μ4 y + σ4 y - t)) ∈ Sω 4 (omega y) ∧
    (fun t => tpow 1 (μ4 y - σ4 y - t)) ∈ Sω 4 (omega y) ∧
    (fun t => tpow 2 (μ4 y - t)) ∈ Sω 4 (omega y) ∧
    (∀ p : ℝ[X], p.degree < 4 → (fun t => p.eval t) ∈ Sω 4 (omega y)) := by
  -- needs `σ4 y > 0` for the roots of ω'' to be `μ ± σ` (σ = 0 is excluded for distinct roots, or even
  -- not needed: IsRoot only requires `12((c-μ)²-σ²)=0`).
  sorry

/-- (4.4) on the four pieces. -/
theorem Φ0_pieces :
    (∀ t ∈ Icc (-64 : ℝ) (-21), Φ0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (∀ t ∈ Icc (-21 : ℝ) 0, Φ0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (∀ t ∈ Icc (0 : ℝ) 21, Φ0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t ∈ Icc (21 : ℝ) 64, Φ0 t = (t - 35) * ((t - 34) ^ 2 + 71)) := by
  -- unfold `tpow`, `split_ifs`, `norm_num [κ]`, `ring`.   (Checked with sympy: all four identities are correct.)
  sorry

/-- Proposition 4.1: `Φ0 · ω0 > 0` off the roots. -/
theorem Φ0_sign (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (h : ∀ i, t ≠ τ i) :
    0 < Φ0 t * (omega τ).eval t := by
  -- case split on the 4 pieces; piece 2: `nlinarith` using convexity, i.e. directly
  -- `t^3+146t²+2167t-12705 < 0` on [-21,0] since `t ≤ 0`, `t ≥ -21` (all monomials bounded).
  sorry

theorem Φ0_certificate : IsCertificate 4 64 (omega τ) Φ0 := by sorry

theorem Φ0_derivs :
    deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 ∧
    ((derivative (omega τ)).eval (-61) = -525312) ∧ ((derivative (omega τ)).eval 11 = 6912) ∧
    ((derivative (omega τ)).eval 15 = -6080) ∧ ((derivative (omega τ)).eval 35 = 46080) := by
  sorry

/-! ## 7. Section 5: stability

**Correction needed to the paper.**  In the proof of Prop. 5.1 the paper takes `Φ_y = Ψ_y`, but then
`Ψ_y` has a (unique) zero in `J_i` which in general is *not* `y_i`, so `Ψ_y ω_y < 0` between the two zeros.
Fix: add a cubic `p_y ∈ P₃ ⊆ S_{ω_y}` interpolating `-Ψ_y(y_i)` at the four nodes `y_i`, so that
`Φ_y := Ψ_y + p_y` vanishes at every `y_i`, and `p_y → 0` as `y → τ`
(since `Ψ_y(y_i) → Φ0(τ_i) = 0` and Lagrange interpolation is continuous in distinct nodes).
Then the argument of the paper goes through (`Φ_y' → Φ0'` uniformly on `J_i`, both functions strictly monotone
in the same direction with the *same* unique zero `y_i`). -/

/-- (5.1) -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (μ4 y + σ4 y - t) - κ * tpow 1 (μ4 y - σ4 y - t) + 249 * tpow 2 (μ4 y - t)

/-- Interpolating cubic correction: `p_y(y_i) = -Ψ_y(y_i)`. -/
def corr (y : Fin 4 → ℝ) : ℝ[X] :=
  ∑ i, C (-(Ψ y (y i))) * Lagrange.basis Finset.univ y i

/-- Corrected certificate. -/
def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t + (corr y).eval t

theorem corr_properties :
    (∀ y, Function.Injective y → (corr y).degree < 4) ∧
    (∀ y, Function.Injective y → ∀ i, Φy y (y i) = 0) ∧
    (∀ y, Function.Injective y → (fun t => Φy y t) ∈ Sω 4 (omega y)) := by
  sorry

theorem μ4_σ4_continuous : Continuous μ4 ∧ Continuous σ4 := by sorry

theorem Ψ_tendstoUniformly :
    TendstoUniformlyOn Ψ Φ0 (𝓝 τ) (Icc (-64) 64) := by
  -- `q` fixed; `(a - t)₊^k` is uniformly continuous in `a`, locally uniformly in `t`
  -- (`tpow 1 u = max u 0`; `tpow 2 u = (max u 0)^2`; compose with `μ4, σ4` continuous).
  sorry

theorem corr_tendsto : ∀ k : ℕ, Tendsto (fun y => (corr y).coeff k) (𝓝 τ) (𝓝 0) := by
  -- coefficients are continuous in `y` near `τ` (distinct nodes); `Ψ y (y i) → Φ0 (τ i) = 0`.
  sorry

theorem Φy_tendstoUniformly :
    TendstoUniformlyOn Φy Φ0 (𝓝 τ) (Icc (-64) 64) := by sorry

theorem Φy_deriv_tendstoUniformly (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (i : Fin 4) :
    TendstoUniformlyOn (fun y t => deriv (Φy y) t) (deriv Φ0) (𝓝 τ) (Icc (τ i - δ) (τ i + δ)) := by
  -- near `τ_i` (`i`-th interval avoids the moving breakpoints `μ, μ ± σ`), `Φy y` is a cubic polynomial
  -- with coefficients continuous in `y`.
  sorry

theorem ωy_deriv_tendstoUniformly (δ : ℝ) (i : Fin 4) :
    TendstoUniformlyOn (fun y t => (derivative (omega y)).eval t) (fun t => (derivative (omega τ)).eval t)
      (𝓝 τ) (Icc (τ i - δ) (τ i + δ)) := by sorry

/-- Local step near a root: if `f, g` are `C¹` with equal strict monotonic type on `J = [t-δ,t+δ]`
and both vanish at the same point `r ∈ J`, then `f g > 0` on `J \ {r}`. -/
theorem same_zero_same_sign {f g : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Icc a b)
    (hf : StrictMonoOn f (Icc a b) ∧ f r = 0 ∨ StrictAntiOn f (Icc a b) ∧ f r = 0)
    (hg : StrictMonoOn g (Icc a b) ∧ g r = 0 ∨ StrictAntiOn g (Icc a b) ∧ g r = 0)
    (hsame : (StrictMonoOn f (Icc a b) ∧ StrictMonoOn g (Icc a b)) ∨
             (StrictAntiOn f (Icc a b) ∧ StrictAntiOn g (Icc a b))) :
    ∀ t ∈ Icc a b, t ≠ r → 0 < f t * g t := by
  sorry

/-- Proposition 5.1. -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∀ Ω, IsMirror 4 64 (omega y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  -- (1) choose δ from `Φ0_derivs` (same sign of Φ0', ω0' at each τ_i, no zero on J_i);
  -- (2) near τ: monotone on J_i via uniform convergence of derivatives, `same_zero_same_sign`
  --     (using Φy y (y i) = 0 = ω_y (y i), `y i ∈ J_i`);
  -- (3) on compact `I' = I \ ⋃ int J_i`, `Φ0 ω0 ≥ m > 0` (`IsCompact.exists_isMinOn`, `Φ0_sign`)
  --     and uniform convergence ⇒ `Φy ωy > 0`;
  -- (4) `IsCertificate 4 64 (omega y) (Φy y)` and `mirror_zero_of_certificate`
  --     (need `Admissible 4 64 y` when ε ≤ 1).
  sorry

/-! ## 8. Theorem 1.1(b) and the main theorem -/

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, Admissible 4 1 x) ∧
      (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (omega x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  -- `U := {x | ∀ i, |64 * x i - τ i| < ε'}` with `ε' = min ε 1`; open as a finite intersection of
  -- preimages of open intervals under continuous coordinates; `mirror_scale` (T = 64), `omega (64 • x)`,
  -- `prop_5_1`; for `t ∈ [-1,1]`, evaluate the scaled mirror at `64 t`.
  sorry

theorem theorem_1_1 :
    (∀ n, 1 ≤ n → n ≤ 3 → ∀ x : Fin n → ℝ, Admissible n 1 x →
        ∃ Ω, IsMirror n 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0) ∧
    (∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, Admissible 4 1 x) ∧
      (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (omega x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0) :=
  ⟨fun _ h1 h3 _ hx => theorem_1_1_a h1 h3 hx, theorem_1_1_b⟩

end MirrorPlan
