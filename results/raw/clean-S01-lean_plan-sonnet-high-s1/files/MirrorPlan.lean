import Mathlib

/-!
# Plan: formalisation of "Mirroring the sign patterns of the derivatives of a polynomial
  with real roots" (Theorem 1.1)

All statements below compile (with `sorry`).  Nothing from the paper is an axiom; every
`sorry` is meant to be filled in.  Standard facts that Mathlib already has and that the plan uses:
* `AbsolutelyContinuousOnInterval`, FTC for AC functions
  (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`), integrability of the derivative,
  `LipschitzOnWith.absolutelyContinuousOnInterval`, `ContDiffOn.absolutelyContinuousOnInterval`;
* Lebesgue differentiation (`IntervalIntegrable.ae_hasDerivAt_integral`);
* `taylor_integral_remainder_of_absolutelyContinuous`;
* `Lagrange.interpolate`, `Polynomial.derivative`, Rolle for polynomials, tube lemma, MVT.
-/

open MeasureTheory Set Polynomial Finset
open scoped Nat

noncomputable section
namespace MirrorPoly

/-! ## 0. Definitions -/

/-- `x₀ < ... < x_{n-1}` all lie in `(-T, T)`. -/
def Admissible (n : ℕ) (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- The monic polynomial `ω(t) = ∏ (t - xᵢ)`. -/
def omega (n : ℕ) (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `Ω ∈ W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]` with absolutely continuous `(n-1)`-st derivative. -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- A mirror of `ω = omega n x` on `[-T,T]` (conditions (1.1) and (1.2)). -/
structure IsMirror (n : ℕ) (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  inW : InW n T Ω
  /-- (1.1) -/
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  /-- (1.2) for `s ≥ 1`: everywhere on `[-T,T]` -/
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) y *
        ((derivative^[s]) (omega n x)).eval y
  /-- (1.2) for `s = 0`: almost everywhere -/
  sign_ae : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) y * (omega n x).eval y

/-- `u₊^k` with the convention `u₊^0 = 1_{u>0}`. -/
def truncPow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1): `P_{n-1} + span {(c - x)₊^{s-1} : 1 ≤ s ≤ n-1, ω^{(s)}(c) = 0}`. -/
def Sω (n : ℕ) (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p ∈ degreeLT ℝ n, f = fun t => p.eval t} ∪
     {f | ∃ (s : ℕ) (c : ℝ), 1 ≤ s ∧ s ≤ n - 1 ∧ ((derivative^[s]) (omega n x)).IsRoot c ∧
           f = fun t => truncPow (s - 1) (c - t)})

/-- A certificate: `Φ ∈ S_ω` with the same strict sign as `ω` off a finite set. -/
def IsCertificate (n : ℕ) (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n x ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * (omega n x).eval t

/-! ## 1. Section 2: linear conditions and certificates -/

/-- Rolle: roots of `ω^{(s)}` (`0 ≤ s ≤ n-1`) are `n-s` simple points of `(-T,T)`, interlacing. -/
lemma rolle_roots {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible n T x) :
    ∀ s < n,
      let R : ℕ → Finset ℝ := fun s => ((derivative^[s]) (omega n x)).roots.toFinset
      (R s).card = n - s ∧ (↑(R s) : Set ℝ) ⊆ Ioo (-T) T ∧
      (∀ c ∈ R s, ((derivative^[s + 1]) (omega n x)).eval c ≠ 0) ∧   -- simple roots
      (∀ a ∈ R s, ∀ b ∈ R s, a < b → (∀ c ∈ R s, c ≤ a ∨ b ≤ c) →
          ∃! c, c ∈ R (s + 1) ∧ a < c ∧ c < b) := by
  sorry

/-- Monotonicity of AC functions from the sign of the a.e. derivative (FTC for AC functions). -/
lemma ac_monotoneOn {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (h : ∀ᵐ y, y ∈ Ioo a b → 0 ≤ deriv G y) : MonotoneOn G (Icc a b) := by
  sorry

/-- **Proposition 2.1.** -/
theorem prop_2_1 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible n T x) {Ω : ℝ → ℝ}
    (hΩ : InW n T Ω)
    (h1 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                   iteratedDerivWithin j Ω (Icc (-T) T) T = 0) :
    IsMirror n T x Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) y * (omega n x).eval y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, ((derivative^[s]) (omega n x)).IsRoot c →
          iteratedDerivWithin (n - s) Ω (Icc (-T) T) c = 0) := by
  sorry

/-- Eq. (2.2): Taylor with integral remainder at `-T`, using (1.1) at `-T`.
(from `taylor_integral_remainder_of_absolutelyContinuous`) -/
lemma taylor_moment {n : ℕ} {T : ℝ} (hT : 0 < T) {Ω : ℝ → ℝ} (hΩ : InW n T Ω)
    (h1 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ y in (-T)..T, truncPow (s - 1) (c - y) * iteratedDerivWithin n Ω (Icc (-T) T) y
      = ((s - 1)! : ℝ) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) c := by
  sorry

/-- **Lemma 2.2.**  Statement includes integrability, needed to run `Submodule.span_induction`. -/
theorem lemma_2_2 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible n T x)
    {Ω : ℝ → ℝ} (hΩ : IsMirror n T x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sω n x) :
    IntervalIntegrable (fun y => Φ y * iteratedDerivWithin n Ω (Icc (-T) T) y) volume (-T) T ∧
    ∫ y in (-T)..T, Φ y * iteratedDerivWithin n Ω (Icc (-T) T) y = 0 := by
  sorry

/-- **Corollary 2.3.** -/
theorem cor_2_3 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible n T x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate n T x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror n T x Ω) :
    ∀ t ∈ Icc (-T) T, Ω t = 0 := by
  sorry

/-- Scaling `t = T x`: mirrors on `[-T,T]` of the polynomial with roots `T xᵢ`
correspond to mirrors on `[-1,1]` of the polynomial with roots `xᵢ`.
(uses `iteratedDerivWithin_comp_const_smul`.) -/
lemma isMirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror n T (fun i => T * x i) Ω ↔ IsMirror n 1 x (fun u => Ω (T * u)) := by
  sorry

/-! ## 2. Section 3: degrees one, two, three -/

/-- hat function `H_{a,b,c}`. -/
def hat (a b c : ℝ) (t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

lemma integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry

lemma integral_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

/-- Antiderivative bridge: for bounded measurable `f`, `Ω = ∫ ⋯ ∫ f` ((n)-fold, base point `-T`). -/
def iterInt (T : ℝ) (m : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-T)..t, (t - y) ^ m / (m ! : ℝ) * f y

/-- Sufficient condition for a mirror from the top derivative `f = Ω^{(n)}`:
`Ω = iterInt (n-1) f` is a mirror as soon as (1.1) at `T` (moments), (ii) and (i) hold.
This packages `InW` (Lipschitz ⇒ AC), Lebesgue differentiation and Proposition 2.1. -/
theorem isMirror_of_integrand {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ}
    (hx : Admissible n T x) {f : ℝ → ℝ} (hfm : Measurable f)
    (hfb : ∃ K, ∀ y ∈ Icc (-T) T, |f y| ≤ K)
    (hmom : ∀ k < n, ∫ y in (-T)..T, (T - y) ^ k * f y = 0)
    (hroots : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, ((derivative^[s]) (omega n x)).IsRoot c →
        ∫ y in (-T)..c, (c - y) ^ (s - 1) * f y = 0)
    (hsign : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
        0 ≤ (-1 : ℝ) ^ n * f y * (omega n x).eval y) :
    IsMirror n T x (iterInt T (n - 1) f) := by
  sorry

/-- A function is non-zero somewhere on `[-T,T]` if `f` is not a.e. zero. -/
lemma iterInt_ne_zero {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ¬ (∀ᵐ y ∂(volume.restrict (Icc (-T) T)), f y = 0)) (hfm : Measurable f)
    (hfb : ∃ K, ∀ y ∈ Icc (-T) T, |f y| ≤ K) :
    ∃ t ∈ Icc (-T) T, iterInt T (n - 1) f t ≠ 0 := by
  sorry

/-- Reflection `Ω(t) ↦ Ω(-t)`, `ω ↦ (-1)^n ω(-t)`, roots `xᵢ ↦ -x_{n-1-i}`. -/
lemma isMirror_reflect {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror n T x Ω) : IsMirror n T (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := by
  sorry

theorem nonzero_mirror_deg1 {x : Fin 1 → ℝ} (hx : Admissible 1 1 x) :
    ∃ Ω, IsMirror 1 1 x Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  -- `Ω = hat (-1) (x 0) 1`, use `isMirror_of_integrand` with `f = ± 1/(x0+1), ∓ 1/(1-x0)`
  sorry

theorem nonzero_mirror_deg2 {x : Fin 2 → ℝ} (hx : Admissible 2 1 x) :
    ∃ Ω, IsMirror 2 1 x Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  -- `Ω' = u = 2(μ+1)⁻¹ H_{-1,x₁,μ} - 2(1-μ)⁻¹ H_{μ,x₂,1}`, `f = u'`
  sorry

/-- the quantity `σ` with `ω' = 3((t-μ)² - σ²)` for a cubic -/
def mu3 (x : Fin 3 → ℝ) : ℝ := (∑ i, x i) / 3
def sigma3 (x : Fin 3 → ℝ) : ℝ := Real.sqrt ((∑ i, (x i - mu3 x) ^ 2) / 6)

lemma deriv_omega3 (x : Fin 3 → ℝ) :
    derivative (omega 3 x) = 3 * ((X - C (mu3 x)) ^ 2 - C (sigma3 x ^ 2)) := by sorry

lemma interlace3 {x : Fin 3 → ℝ} (hx : StrictMono x) :
    x 0 < mu3 x - sigma3 x ∧ mu3 x - sigma3 x < x 1 ∧ x 1 < mu3 x + sigma3 x ∧
      mu3 x + sigma3 x < x 2 := by sorry

/-- **Key construction in degree 3** (the function `v = Ω''` of §3), under `x₁ ≥ μ` (middle root). -/
lemma deg3_core {x : Fin 3 → ℝ} (hx : Admissible 3 1 x) (hmid : mu3 x ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0) ∧
      v (-1) = 0 ∧ v (mu3 x - sigma3 x) = 0 ∧ v (mu3 x + sigma3 x) = 0 ∧ v 1 = 0 ∧
      (∫ y in (-1 : ℝ)..mu3 x, v y) = 0 ∧ (∫ y in mu3 x..1, v y) = 0 ∧
      (∫ y in (-1 : ℝ)..1, (y - mu3 x) * v y) = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ MonotoneOn v (Icc (x 1) (x 2)) ∧
      AntitoneOn v (Icc (x 0) (x 1)) ∧ AntitoneOn v (Icc (x 2) 1) := by
  -- B₁, B₃, the convex set 𝓑, the affine functional `M`, and the intermediate value theorem
  sorry

theorem nonzero_mirror_deg3 {x : Fin 3 → ℝ} (hx : Admissible 3 1 x) :
    ∃ Ω, IsMirror 3 1 x Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  -- WLOG `mu3 x ≤ x 1` by `isMirror_reflect`; then `f = deriv v`, `isMirror_of_integrand`
  sorry

/-- **Theorem 1.1 (a).** -/
theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : Admissible n 1 x) : ∃ Ω, IsMirror n 1 x Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  sorry

/-! ## 3. Section 4: the certificate in degree four -/

/-- `κ = 171393/40` -/
def κ : ℝ := 171393 / 40

/-- the roots `τ = (-61, 11, 15, 35)` -/
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

lemma deriv3_omega4 (y : Fin 4 → ℝ) :
    (derivative^[3]) (omega 4 y) = 24 * (X - C (mu y)) := by sorry
lemma deriv2_omega4 (y : Fin 4 → ℝ) :
    (derivative^[2]) (omega 4 y) = 12 * ((X - C (mu y)) ^ 2 - C (sigma y ^ 2)) := by sorry

lemma mu_tau : mu τ = 0 := by sorry
lemma sigma_tau : sigma τ = 21 := by sorry   -- 12σ² = 5292 = 12·441

/-- `Φ₀` of (4.3). -/
def Φ₀ (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * truncPow 1 (21 - t) - κ * truncPow 1 (-21 - t)
    + 249 * truncPow 2 (-t)

/-- The perturbed function `Ψ_y` of (5.1). -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * truncPow 1 (mu y + sigma y - t)
    - κ * truncPow 1 (mu y - sigma y - t) + 249 * truncPow 2 (mu y - t)

lemma Ψ_tau : Ψ τ = Φ₀ := by sorry   -- from `mu_tau`, `sigma_tau`

/-- Membership in `S_ω` (from (4.1)-(4.2)): needs `deriv2/deriv3_omega4` and `σ>0` is not needed. -/
lemma Ψ_mem_Sω (y : Fin 4 → ℝ) : Ψ y ∈ Sω 4 y := by sorry

/-- **Proposition 4.1** (piecewise polynomial inequalities on `[-64,-21]`, `[-21,0]`, `[0,21]`,
`[21,64]`; each by `nlinarith`/`positivity` after `truncPow` unfolding, or convexity on `[-21,0]`). -/
theorem prop_4_1 :
    Φ₀ ∈ Sω 4 τ ∧ ∀ t ∈ Icc (-64 : ℝ) 64, t ≠ -61 → t ≠ 11 → t ≠ 15 → t ≠ 35 →
      0 < Φ₀ t * (omega 4 τ).eval t := by
  sorry

/-- (4.5), checked numerically: `Φ₀' = (-7887/40, 264, -248, 72)`,
`ω₀' = (-525312, 6912, -6080, 46080)` at `t = -61,11,15,35`. -/
lemma derivs_at_roots :
    (deriv Φ₀ (-61) = -7887/40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72) ∧
    (((derivative (omega 4 τ)).eval (-61) = -525312) ∧ ((derivative (omega 4 τ)).eval 11 = 6912) ∧
      ((derivative (omega 4 τ)).eval 15 = -6080) ∧ ((derivative (omega 4 τ)).eval 35 = 46080)) := by
  sorry

/-- Zero-mirror at the Foucart point, on `[-64,64]`. -/
theorem foucart_point : ∀ Ω, IsMirror 4 64 τ Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-! ## 4. Section 5: stability -/

/-- Lagrange correction `p_y ∈ P₃` with `p_y(yᵢ) = Ψ_y(yᵢ)`. -/
def corr (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate univ y (fun i => Ψ y (y i))

/-- `Φ_y = Ψ_y - p_y`. -/
def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (corr y).eval t

lemma truncPow_continuous {k : ℕ} (hk : 1 ≤ k) : Continuous (truncPow k) := by sorry

lemma continuous_mu : Continuous mu := by sorry
lemma continuous_sigma : Continuous sigma := by sorry

/-- joint continuity of `(y,t) ↦ Ψ_y(t)` (exponents ≥ 1, `μ, σ` continuous). -/
lemma continuous_Ψ : Continuous (fun p : (Fin 4 → ℝ) × ℝ => Ψ p.1 p.2) := by sorry

/-- `corr τ = 0` (as `Φ₀(tᵢ) = 0`) and `(y,t) ↦ (corr y).eval t` is continuous near `τ`
(Lagrange formula, denominators `yᵢ - yⱼ ≠ 0` near `τ`). -/
lemma corr_tau : corr τ = 0 := by sorry
lemma continuousAt_corr (t : ℝ) : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => (corr p.1).eval p.2) (τ, t) := by
  sorry

lemma Φ_mem (y : Fin 4 → ℝ) : Φ y ∈ Sω 4 y := by
  -- `Ψ_mem_Sω`, and `corr y ∈ degreeLT 4` (`Lagrange.degree_interpolate_lt`)
  sorry

lemma Φ_root {y : Fin 4 → ℝ} (hy : StrictMono y) (i : Fin 4) : Φ y (y i) = 0 := by
  -- `Lagrange.eval_interpolate_at_node`
  sorry

/-- **Topological lemma 1 (compact part).**  Tube lemma. -/
lemma eventually_pos_on_compact {X : Type*} [TopologicalSpace X] {x₀ : X} {F W : X → ℝ → ℝ}
    (hF : ∀ t, ContinuousAt (fun p : X × ℝ => F p.1 p.2) (x₀, t))
    (hW : ∀ t, ContinuousAt (fun p : X × ℝ => W p.1 p.2) (x₀, t))
    {K : Set ℝ} (hK : IsCompact K) (h0 : ∀ t ∈ K, 0 < F x₀ t * W x₀ t) :
    ∀ᶠ x in nhds x₀, ∀ t ∈ K, 0 < F x t * W x t := by
  sorry

/-- **Topological lemma 2 (neighbourhoods of the roots).**  If `F x`, `W x` vanish at `r x`,
are differentiable on `J = [a,b] ∋ r x`, and their derivatives `F' , W'` are jointly continuous,
non-vanishing and of the same sign at `x₀`, then `F x t * W x t > 0` for `t ∈ J∖{r x}`
for `x` near `x₀` (continuity of the derivative + MVT in `t`). -/
lemma eventually_pos_near_root {X : Type*} [TopologicalSpace X] {x₀ : X} {a b : ℝ}
    {F W F' W' : X → ℝ → ℝ} {r : X → ℝ}
    (hF' : ∀ t ∈ Icc a b, ContinuousAt (fun p : X × ℝ => F' p.1 p.2) (x₀, t))
    (hW' : ∀ t ∈ Icc a b, ContinuousAt (fun p : X × ℝ => W' p.1 p.2) (x₀, t))
    (hr : ContinuousAt r x₀) (hr0 : r x₀ ∈ Ioo a b)
    (hFd : ∀ᶠ x in nhds x₀, ∀ t ∈ Icc a b, HasDerivAt (F x) (F' x t) t)
    (hWd : ∀ᶠ x in nhds x₀, ∀ t ∈ Icc a b, HasDerivAt (W x) (W' x t) t)
    (hFr : ∀ᶠ x in nhds x₀, F x (r x) = 0) (hWr : ∀ᶠ x in nhds x₀, W x (r x) = 0)
    (hsign : ∀ t ∈ Icc a b, 0 < F' x₀ t * W' x₀ t) :
    ∀ᶠ x in nhds x₀, ∀ t ∈ Icc a b, t ≠ r x → 0 < F x t * W x t := by
  sorry

/-- **Proposition 5.1.** -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    IsCertificate 4 64 y (Φ y) := by
  -- Ψ_y ∈ S_{ω_y}; Φ_y = Ψ_y - p_y; apply the two topological lemmas on
  -- `J_i = [tᵢ-δ, tᵢ+δ]` (cubic pieces: breakpoints `μ_y,μ_y±σ_y` stay away from `J_i`)
  -- and on the compact `I' = [-64,64] ∖ ⋃ (tᵢ-δ, tᵢ+δ)`; `F = {y₀,…,y₃}` for the exceptional set.
  sorry

/-! ## 5. Theorem 1.1 -/

/-- **Theorem 1.1 (b).** -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ {x | Admissible 4 1 x} ∧
      (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 x Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  -- `U = {x | ∀ i, |64 * x i - τ i| < min ε 1}`; `prop_5_1`, `cor_2_3` (T = 64),
  -- then `isMirror_scale`.
  sorry

end MirrorPoly
