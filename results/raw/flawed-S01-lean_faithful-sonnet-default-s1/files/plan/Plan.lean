import Mathlib

open MeasureTheory Set Polynomial

noncomputable section
namespace MirrorPlan

/-! ## Basic definitions -/

/-- `ω = (X - x₁)⋯(X - xₙ)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `n` distinct roots in `(-T,T)`, listed increasingly. -/
def ValidRoots (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `s`-th derivative of a polynomial, as a function. -/
def dpoly (ω : ℝ[X]) (s : ℕ) : ℝ → ℝ := fun t => (derivative^[s] ω).eval t

/-- `W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]` with absolutely continuous `(n-1)`-st derivative. -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- Mirror of `ω = rootPoly x` on `[-T,T]`: conditions (1.1) and (1.2). -/
structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem_W : InW n T Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0          -- (1.1)
  sign_zero : ∀ᵐ t ∂(volume.restrict (Icc (-T) T)),                    -- (1.2), s = 0, a.e.
    0 ≤ (-1) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) t * dpoly (rootPoly x) 0 t
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,                   -- (1.2), s ≥ 1
    0 ≤ (-1) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) t * dpoly (rootPoly x) s t

theorem rootPoly_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) (t : ℝ) :
    (rootPoly (fun i => T * x i)).eval t = T ^ n * (rootPoly x).eval (t / T) := by
  sorry

/-- Scaling remark of §1. -/
theorem isMirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {Ω : ℝ → ℝ} :
    IsMirror 1 x Ω ↔ IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) := by
  sorry

/-! ## Section 2 -/

/-- Rolle: for `s ≤ n-1`, `ω^{(s)}` has `n-s` simple zeros in `(-1,1)`, and consecutive zeros
of `ω^{(s)}` are separated by exactly one zero of `ω^{(s+1)}`. -/
theorem rolle_zeros {n : ℕ} {x : Fin n → ℝ} (hx : ValidRoots 1 x) (s : ℕ) (hs : s ≤ n - 1) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo (-1 : ℝ) 1) ∧
      {c | dpoly (rootPoly x) s c = 0} = range z ∧
      ∀ i, deriv (dpoly (rootPoly x) s) (z i) ≠ 0 := by
  sorry

theorem rolle_interlace {n : ℕ} {x : Fin n → ℝ} (hx : ValidRoots 1 x) (s : ℕ) (hs : s + 1 ≤ n - 1)
    {a b : ℝ} (hab : a < b) (ha : dpoly (rootPoly x) s a = 0) (hb : dpoly (rootPoly x) s b = 0)
    (hno : ∀ c ∈ Ioo a b, dpoly (rootPoly x) s c ≠ 0) :
    ∃! c, c ∈ Ioo a b ∧ dpoly (rootPoly x) (s + 1) c = 0 := by
  sorry

/-- Proposition 2.1 -/
theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ValidRoots 1 x) {Ω : ℝ → ℝ}
    (hW : InW n 1 Ω) (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                                      iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror 1 x Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) t * dpoly (rootPoly x) 0 t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1 : ℝ) 1, dpoly (rootPoly x) s c = 0 →
          iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := by
  sorry  -- (⇒) sign change at simple zero + continuity; (⇐) induction on s via monotonicity of G

/-- Truncated power: `u₊^k`, with `u₊^0 = 1` iff `u > 0`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- (2.1) -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun t => t ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dpoly ω s c = 0 ∧ f = fun t => tpow (s - 1) (c - t)})

/-- (2.2) -/
theorem taylor_identity {n : ℕ} {Ω : ℝ → ℝ} (hW : InW n 1 Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0) {s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..1, tpow (s - 1) (c - t) * iteratedDerivWithin n Ω (Icc (-1) 1) t
      = (s - 1).factorial * iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c := by
  sorry  -- Mathlib `Analysis/Calculus/Taylor` (integral remainder) + `AbsolutelyContinuousOnInterval`

/-- Lemma 2.2 -/
theorem lemma_2_2 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ValidRoots 1 x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror 1 x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sω n (rootPoly x)) :
    ∫ t in (-1 : ℝ)..1, Φ t * iteratedDerivWithin n Ω (Icc (-1) 1) t = 0 := by
  sorry  -- `Submodule.span_induction`; `x^k` for k<n are spanned by `(1-t)^(s-1)`, s ≤ n

/-- Certificate: `Φ ∈ Sω` with `Φ ω > 0` off a finite set. -/
def IsCertificate (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n (rootPoly x) ∧
  ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * (rootPoly x).eval t

/-- Corollary 2.3 on `[-1,1]`. -/
theorem cor_2_3 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ValidRoots 1 x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate 1 x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror 1 x Ω) :
    ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

/-- Corollary 2.3 on `[-T,T]` (same proof, or via `isMirror_scale`; needed with `T = 64`). -/
theorem cor_2_3_T {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : ValidRoots T x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate T x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) :
    ∀ t ∈ Icc (-T) T, Ω t = 0 := by
  sorry

/-! ## Section 3: degrees ≤ 3 -/

def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ c ≤ t then 0 else if t ≤ b then (t - a) / (b - a) else (c - t) / (c - b)

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry
theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :     -- (3.1)
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

def HasNonzeroMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ Ω, IsMirror T x Ω ∧ ∃ t ∈ Icc (-T) T, Ω t ≠ 0

theorem deg_one (x : Fin 1 → ℝ) (hx : ValidRoots 1 x) : HasNonzeroMirror 1 x := by
  sorry  -- Ω = hat (-1) (x 0) 1

theorem deg_two (x : Fin 2 → ℝ) (hx : ValidRoots 1 x) : HasNonzeroMirror 1 x := by
  sorry  -- μ = (x₀+x₁)/2, u = 2/(μ+1) H_{-1,x₀,μ} - 2/(1-μ) H_{μ,x₁,1}, Ω = ∫ u; use prop_2_1

/-- Reflection: `Ω(-·)` is a mirror of `-ω(-X)`, which is monic with roots `-x_{n-1-i}`. -/
theorem mirror_reflect {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x i.rev) (fun t => Ω (-t)) := by
  sorry

/-- Degree 3, the analytic core: if `x₂ ≥ μ`, there is a Lipschitz `v ≠ 0` (= `Ω''`) satisfying
(3.3), (3.4) and the stated monotonicity.  `m₁ = μ-σ`, `m₂ = μ+σ` are the zeros of `ω'`. -/
theorem deg3_exists_v (x₁ x₂ x₃ μ σ : ℝ) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (hI1 : -1 < x₁)
    (hI3 : x₃ < 1) (hμ : 3 * μ = x₁ + x₂ + x₃) (hx2 : μ ≤ x₂) (hσ : 0 < σ)
    (hm1 : x₁ < μ - σ) (hm12 : μ - σ < x₂) (hm22 : x₂ < μ + σ) (hm3 : μ + σ < x₃) :
    ∃ v : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K v) ∧ (∃ t, v t ≠ 0) ∧
      v (-1) = 0 ∧ v (μ - σ) = 0 ∧ v (μ + σ) = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..μ, v t) = 0 ∧ (∫ t in μ..1, v t) = 0 ∧
      (∫ t in (-1 : ℝ)..1, (t - μ) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) x₁) ∧ AntitoneOn v (Icc x₁ x₂) ∧
      MonotoneOn v (Icc x₂ x₃) ∧ AntitoneOn v (Icc x₃ 1) := by
  sorry  -- convexity argument with the functional M(B), intermediate value on a segment

theorem deg_three (x : Fin 3 → ℝ) (hx : ValidRoots 1 x) : HasNonzeroMirror 1 x := by
  sorry  -- WLOG x₂ ≥ μ via `mirror_reflect`; Ω = ∫ (t-y) v(y) dy; verify (1.1), prop_2_1 (i),(ii)

/-- Theorem 1.1 (a) -/
theorem theorem_1_1_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : ValidRoots 1 x) :
    HasNonzeroMirror 1 x := by
  interval_cases n
  · exact deg_one x hx
  · exact deg_two x hx
  · exact deg_three x hx

/-! ## Section 4: the certificate in degree 4 -/

/-- Mean and spread of a quartic's roots, (4.1). -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem deriv3_quartic (y : Fin 4 → ℝ) (t : ℝ) :
    dpoly (rootPoly y) 3 t = 24 * (t - mu y) := by sorry
theorem deriv2_quartic (y : Fin 4 → ℝ) (t : ℝ) :
    dpoly (rootPoly y) 2 t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := by sorry

/-- (4.2): `Sω` contains `(μ+σ-t)₊, (μ-σ-t)₊, (μ-t)₊²` (and `P₃`). -/
theorem tpow_mem_Sω (y : Fin 4 → ℝ) (hy : ValidRoots 64 y) :
    (fun t => tpow 1 (mu y + sigma y - t)) ∈ Sω 4 (rootPoly y) ∧
    (fun t => tpow 1 (mu y - sigma y - t)) ∈ Sω 4 (rootPoly y) ∧
    (fun t => tpow 2 (mu y - t)) ∈ Sω 4 (rootPoly y) ∧
    (∀ k < 4, (fun t : ℝ => t ^ k) ∈ Sω 4 (rootPoly y)) := by
  sorry  -- from `deriv2_quartic/deriv3_quartic` (roots of ω'' and ω''')

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

theorem mu_sigma_τ : mu τ = 0 ∧ sigma τ = 21 := by sorry

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40

/-- Generic form (5.1) of the certificate candidate. -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (mu y + sigma y - t) - κ * tpow 1 (mu y - sigma y - t)
      + 249 * tpow 2 (mu y - t)

/-- (4.3) -/
def Φ0 : ℝ → ℝ := Ψ τ

theorem Φ0_mem : Φ0 ∈ Sω 4 (rootPoly τ) := by sorry

theorem Φ0_formula (t : ℝ) :                                           -- (4.4)
    (t ∈ Icc (-64 : ℝ) (-21) → Φ0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (t ∈ Icc (-21 : ℝ) 0 → Φ0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (t ∈ Icc (0 : ℝ) 21 → Φ0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (t ∈ Icc (21 : ℝ) 64 → Φ0 t = (t - 35) * ((t - 34) ^ 2 + 71)) := by sorry  -- unfold tpow, `ring`

/-- Proposition 4.1 -/
theorem prop_4_1 : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ0 t * (rootPoly τ).eval t := by
  sorry  -- case split on 4 intervals; convexity on [-21,0]: `nlinarith`/ polynomial inequality

theorem τ_valid : ValidRoots 64 τ := by sorry

/-- Foucart's counterexample, via Corollary 2.3. -/
theorem foucart : ∀ Ω, IsMirror 64 τ Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry  -- `cor_2_3_T` with `Φ0_mem`, `prop_4_1` (F = {-61,11,15,35})

theorem derivs_at_roots :                                              -- (4.5)
    deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 ∧
    dpoly (rootPoly τ) 1 (-61) = -525312 ∧ dpoly (rootPoly τ) 1 11 = 6912 ∧
    dpoly (rootPoly τ) 1 15 = -6080 ∧ dpoly (rootPoly τ) 1 35 = 46080 := by sorry

/-! ## Section 5: stability -/

/-- Continuity of `μ`, `σ` and `y ↦ Ψ y t` uniform in `t ∈ [-64,64]` (using `ContinuousAt` of
`Real.sqrt`, and uniform continuity of `tpow` for `k ≥ 1`; `tpow 1,2` are continuous). -/
theorem Ψ_tendsto_uniform :
    ∀ η > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
      ∀ t ∈ Icc (-64 : ℝ) 64, |Ψ y t - Φ0 t| < η ∧
        |(rootPoly y).eval t - (rootPoly τ).eval t| < η := by sorry

/-- Derivatives converge uniformly on the intervals `J_i = [tᵢ-δ, tᵢ+δ]` where `Ψ y` is a
cubic (no breakpoints within distance 1 of the roots). -/
theorem deriv_tendsto_uniform :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ i, ∀ t ∈ Icc (τ i - δ) (τ i + δ), deriv Φ0 t ≠ 0 ∧
          0 < deriv Φ0 t * dpoly (rootPoly τ) 1 t) ∧
      ∀ η > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
        ∀ i, ∀ t ∈ Icc (τ i - δ) (τ i + δ),
          |deriv (Ψ y) t - deriv Φ0 t| < η ∧ |dpoly (rootPoly y) 1 t - dpoly (rootPoly τ) 1 t| < η := by
  sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) → ValidRoots 64 y →
    IsCertificate 64 y (Ψ y) := by
  sorry  -- on J_i: strictly monotone in the same sense + sign change (IVT); off J_i: compactness

theorem prop_5_1' : ∃ ε > 0, ε ≤ 1 ∧ ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ValidRoots 64 y ∧ ∀ Ω, IsMirror 64 y Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry  -- shrink ε ≤ 1 to get ValidRoots 64 y; then `cor_2_3_T` and `prop_5_1`

/-- Theorem 1.1 (b) -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (∀ y ∈ U, ValidRoots 1 y) ∧
      ![(-61 / 64 : ℝ), 11 / 64, 15 / 64, 35 / 64] ∈ U ∧
      ∀ y ∈ U, ∀ Ω, IsMirror 1 y Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry  -- U = {y | ∀ i, |64 y i - τ i| < ε}; `isMirror_scale` with T = 64

end MirrorPlan
