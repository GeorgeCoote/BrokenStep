/-
Skeleton for Theorem 1.1 of "Mirroring the sign patterns of the derivatives of a
polynomial with real roots".  `sorry` = still to be proved.  No `axiom`s.
Section numbers refer to the paper.
-/
import Mathlib

open Polynomial MeasureTheory Set Filter
open scoped Topology

namespace Mirror

/-! ## §0  Definitions (trusted: review these against the paper) -/

/-- The interval `[-T, T]`. -/
abbrev I (T : ℝ) : Set ℝ := Icc (-T) T

/-- `ω(X) = ∏ (X - xᵢ)`. -/
noncomputable def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `-T < x₀ < x₁ < ⋯ < T`. -/
structure Admissible (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo (-T) T

/-- `Ω^(j)`, one-sided at the endpoints. -/
noncomputable def D (T : ℝ) (j : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin j Ω (I T)

/-- `Ω^(n)`, meaningful a.e. -/
noncomputable def topD (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := deriv (D T (n - 1) Ω)

/-- `Ω ∈ W^{n,1}(-T,T)`, for `1 ≤ n`. -/
structure InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (I T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- Condition (1.1). -/
def EndZeros (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop := ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0

/-- The definition of a mirror, (1.1) and (1.2). -/
structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  memW : InW T n Ω
  ends : EndZeros T n Ω
  sign_top : ∀ᵐ t ∂volume.restrict (I T),
    0 ≤ (-1) ^ n * topD T n Ω t * (rootPoly x).eval t
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ I T,
    0 ≤ (-1) ^ (n - s) * D T (n - s) Ω t * (derivative^[s] (rootPoly x)).eval t

/- Note: "Ω ≠ 0" must be read on `I T`; values of `Ω : ℝ → ℝ` outside are junk. -/

/-- Iterated primitive from `-T`. `J T s Ω⁽ⁿ⁾ = Ω⁽ⁿ⁻ˢ⁾` for a mirror. -/
noncomputable def J (T : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g => g
  | k + 1, g => fun t => ∫ y in (-T)..t, J T k g y

/-- `u₊ᵏ`, with `u₊⁰ = 1` iff `0 < u`. -/
noncomputable def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The truncated-power generators in (2.1). -/
def gens {n : ℕ} (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ s c, 1 ≤ s ∧ s < n ∧ (derivative^[s] (rootPoly x)).IsRoot c ∧
      f = fun t => tpow (s - 1) (c - t)}

/-- `𝒫_{n-1}` as functions. -/
def polys (n : ℕ) : Set (ℝ → ℝ) := {f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t}

/-- The space `S_ω` of (2.1). -/
def Sω {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (polys n ∪ gens x)

/-! ## §1  Non-vacuity tests for the definitions -/

/-- The zero function is a mirror of everything. -/
theorem isMirror_zero (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : IsMirror T x 0 := by
  have h0 : ∀ j, D T j 0 = 0 := by
    intro j; funext t
    simp [D, Pi.zero_def]
  refine ⟨⟨contDiffOn_const, ?_⟩, fun j _ => by simp [h0], ?_, ?_⟩
  · rw [h0]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact Eventually.of_forall fun t => by
      have : topD T n 0 t = 0 := by
        rw [topD, h0]; exact deriv_const t (0 : ℝ)
      rw [this]; simp
  · intro s _ _ t _; simp [h0]

/-- Example 6.1 (Legendre, n = 4). Not needed for Theorem 1.1, but it guards against a
definition of `IsMirror` so strong that part (b) holds vacuously. -/
theorem legendre_test (x : Fin 4 → ℝ) (hx : Admissible 1 x)
    (h : rootPoly x = X ^ 4 - C (6/7) * X ^ 2 + C (3/35)) :
    IsMirror 1 x (fun t => (1 - t ^ 2) ^ 4) := by
  sorry

/-! ## §2  Analytic bridge: mirrors ↔ densities `g = Ω⁽ⁿ⁾` -/

/-- Cauchy's formula for repeated integration. -/
theorem J_eq_integral_tpow {T : ℝ} {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-T) T)
    (k : ℕ) {c : ℝ} (hc : c ∈ I T) :
    J T (k + 1) g c = (∫ y in (-T)..T, tpow k (c - y) * g y) / k.factorial := by
  sorry

/-- From `W^{n,1}` with zeros at `-T` to the density. -/
theorem D_eq_J_topD {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {Ω : ℝ → ℝ}
    (hW : InW T n Ω) (h0 : ∀ j < n, D T j Ω (-T) = 0) :
    IntervalIntegrable (topD T n Ω) volume (-T) T ∧
      ∀ s, 1 ≤ s → s ≤ n → EqOn (D T (n - s) Ω) (J T s (topD T n Ω)) (I T) := by
  sorry

/-- The converse direction, in the form used by every construction in §3:
prescribe `v = Ω⁽ⁿ⁻¹⁾`. -/
theorem exists_of_top_primitive {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v (-T) T) :
    ∃ Ω : ℝ → ℝ, InW T n Ω ∧ ∀ j < n, EqOn (D T j Ω) (J T (n - 1 - j) v) (I T) := by
  sorry

/-! ## §2  Roots of derivatives (Rolle) -/

/-- One Rolle step; iterate for all `ω⁽ˢ⁾`. -/
theorem exists_derivative_roots {T : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Admissible T x) :
    ∃ y : Fin n → ℝ, Admissible T y ∧ (∀ i, x i.castSucc < y i ∧ y i < x i.succ) ∧
      derivative (rootPoly x) = C ((n : ℝ) + 1) * rootPoly y := by
  sorry

/-! ## §2  Linear conditions and certificates -/

/-- Conditions (i) and (ii) of Proposition 2.1. -/
structure Linear (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  sign_top : ∀ᵐ t ∂volume.restrict (I T),
    0 ≤ (-1) ^ n * topD T n Ω t * (rootPoly x).eval t
  zeros : ∀ s c, 1 ≤ s → s < n → (derivative^[s] (rootPoly x)).IsRoot c → D T (n - s) Ω c = 0

/-- **Proposition 2.1.** -/
theorem isMirror_iff_linear {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Admissible T x) {Ω : ℝ → ℝ} (hW : InW T n Ω) (hE : EndZeros T n Ω) :
    IsMirror T x Ω ↔ Linear T x Ω := by
  sorry

/-- **Lemma 2.2.** -/
theorem integral_Sω_mul_topD {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Admissible T x) {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sω x) :
    IntervalIntegrable (fun t => Φ t * topD T n Ω t) volume (-T) T ∧
      ∫ t in (-T)..T, Φ t * topD T n Ω t = 0 := by
  sorry

/-- `Φ` is a certificate for `ω`. -/
structure IsCertificate (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ Sω x
  pos : ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ I T \ F, 0 < Φ t * (rootPoly x).eval t

/-- **Corollary 2.3.** -/
theorem eqOn_zero_of_certificate {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Admissible T x) {Φ : ℝ → ℝ} (hΦ : IsCertificate T x Φ)
    {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) : EqOn Ω 0 (I T) := by
  sorry

/-! ## §3  Degrees one, two and three -/

def HasNonzeroMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ Ω, IsMirror T x Ω ∧ ∃ t ∈ I T, Ω t ≠ 0

/-- Common criterion for all three constructions, with `v = Ω⁽ⁿ⁻¹⁾`.
Follows from `exists_of_top_primitive` and Proposition 2.1. -/
theorem hasNonzeroMirror_of_primitive {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Admissible 1 x)
    (v : ℝ → ℝ) (hv : AbsolutelyContinuousOnInterval v (-1) 1) (hv0 : v (-1) = 0)
    (hends : ∀ k < n, J 1 k v 1 = 0)
    (hsign : ∀ᵐ t ∂volume.restrict (I 1), 0 ≤ (-1) ^ n * deriv v t * (rootPoly x).eval t)
    (hzeros : ∀ s c, 1 ≤ s → s < n → (derivative^[s] (rootPoly x)).IsRoot c →
      J 1 (s - 1) v c = 0)
    (hne : ∃ t ∈ I 1, v t ≠ 0) : HasNonzeroMirror 1 x := by
  sorry

/-- `-T, x₀, …, x_{n-1}, T`. -/
def knots (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Fin (n + 2) → ℝ := Fin.cons (-T) (Fin.snoc x T)

/-- Discharges `hsign` above for all three degrees: `v` increases and decreases alternately
between consecutive knots. No differentiability of `v` is needed (`deriv` is `0` otherwise). -/
theorem sign_of_alternating {n : ℕ} {x : Fin n → ℝ} (hx : Admissible 1 x) (v : ℝ → ℝ)
    (hmono : ∀ i : Fin (n + 1), Even (i : ℕ) →
      MonotoneOn v (Icc (knots 1 x i.castSucc) (knots 1 x i.succ)))
    (hanti : ∀ i : Fin (n + 1), Odd (i : ℕ) →
      AntitoneOn v (Icc (knots 1 x i.castSucc) (knots 1 x i.succ))) :
    ∀ᵐ t ∂volume.restrict (I 1), 0 ≤ (-1) ^ n * deriv v t * (rootPoly x).eval t := by
  sorry

/-- The hat function `H_{a,b,c}`. -/
noncomputable def hat (a b c t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by
  sorry

/-- (3.1) -/
theorem integral_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by
  sorry

theorem degree_one (x : Fin 1 → ℝ) (hx : Admissible 1 x) : HasNonzeroMirror 1 x := by
  sorry -- v = hat (-1) (x 0) 1

theorem degree_two (x : Fin 2 → ℝ) (hx : Admissible 1 x) : HasNonzeroMirror 1 x := by
  sorry -- μ = (x 0 + x 1)/2 ; v = 2/(μ+1) • hat (-1) (x 0) μ - 2/(1-μ) • hat μ (x 1) 1

/-- Reflection used to assume `x₂ ≥ μ`. -/
theorem hasNonzeroMirror_reflect {x : Fin 3 → ℝ} (hx : Admissible 1 x)
    (h : HasNonzeroMirror 1 (fun i => -x i.rev)) : HasNonzeroMirror 1 x := by
  sorry

/-- Critical points of a cubic. -/
theorem cubic_critical {x : Fin 3 → ℝ} (hx : Admissible 1 x) :
    let μ := (x 0 + x 1 + x 2) / 3
    ∃ σ > 0, x 0 < μ - σ ∧ μ - σ < x 1 ∧ x 1 < μ + σ ∧ μ + σ < x 2 ∧
      derivative (rootPoly x) = C 3 * ((X - C (μ - σ)) * (X - C (μ + σ))) := by
  sorry

/-- The convex set `ℬ` of bumps on `(m₁, m₂)` peaking at `p`. -/
structure Bump (m₁ p m₂ : ℝ) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K B
  nonneg : ∀ t, 0 ≤ B t
  supp : ∀ t ∉ Ioo m₁ m₂, B t = 0
  mono : MonotoneOn B (Icc m₁ p)
  anti : AntitoneOn B (Icc p m₂)
  ne : ∃ t, B t ≠ 0

/-- The weight `k` of the third moment condition. -/
noncomputable def kerK (μ d₁ d₃ t : ℝ) : ℝ := if t < μ then -d₁ + (μ - t) else d₃ - (t - μ)

/-- The intermediate value step: some bump annihilates `M(B) = ∫ k B`. -/
theorem exists_bump_moment_zero {μ σ x₂ d₁ d₃ : ℝ} (hσ : 0 < σ) (h₁ : μ - σ < x₂)
    (h₂ : x₂ < μ + σ) (hμ : μ ≤ x₂) (hd₃ : σ < d₃) (hd : d₃ < d₁) :
    ∃ B, Bump (μ - σ) x₂ (μ + σ) B ∧ ∫ t in (μ - σ)..(μ + σ), kerK μ d₁ d₃ t * B t = 0 := by
  sorry

theorem degree_three_of_le (x : Fin 3 → ℝ) (hx : Admissible 1 x)
    (h : (x 0 + x 1 + x 2) / 3 ≤ x 1) : HasNonzeroMirror 1 x := by
  sorry -- v = p • B₁ - B + q • B₃, B from `exists_bump_moment_zero`

theorem degree_three (x : Fin 3 → ℝ) (hx : Admissible 1 x) : HasNonzeroMirror 1 x := by
  by_cases h : (x 0 + x 1 + x 2) / 3 ≤ x 1
  · exact degree_three_of_le x hx h
  · refine hasNonzeroMirror_reflect hx (degree_three_of_le _ ⟨?_, ?_⟩ ?_)
    · intro i j hij
      exact neg_lt_neg (hx.strictMono (Fin.rev_lt_rev.mpr hij))
    · intro i
      have := hx.mem i.rev
      exact ⟨neg_lt_neg this.2, by linarith [this.1]⟩
    · have e0 : (0 : Fin 3).rev = 2 := rfl
      have e1 : (1 : Fin 3).rev = 1 := rfl
      have e2 : (2 : Fin 3).rev = 0 := rfl
      simp only [e0, e1, e2]
      linarith

/-! ## §4  The certificate in degree four (on `[-64, 64]`) -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

noncomputable def κ : ℝ := 171393 / 40

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

noncomputable def Φ₀ (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

theorem tau_admissible : Admissible 64 τ := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> norm_num [τ]
  · fin_cases i <;> norm_num [τ]

theorem eval_rootPoly_four (y : Fin 4 → ℝ) (t : ℝ) :
    (rootPoly y).eval t = (t - y 0) * (t - y 1) * (t - y 2) * (t - y 3) := by
  simp [rootPoly, Fin.prod_univ_four]

/-- **Proposition 4.1**, positivity (proved, via the four pieces (4.4)). -/
theorem Phi0_pos (t : ℝ) (ht : t ∈ I 64) (h : t ∉ range τ) :
    0 < Φ₀ t * (rootPoly τ).eval t := by
  have h0 : t - (-61) ≠ 0 := sub_ne_zero.mpr fun e => h ⟨0, e.symm⟩
  have h1 : t - 11 ≠ 0 := sub_ne_zero.mpr fun e => h ⟨1, e.symm⟩
  have h2 : t - 15 ≠ 0 := sub_ne_zero.mpr fun e => h ⟨2, e.symm⟩
  have h3 : t - 35 ≠ 0 := sub_ne_zero.mpr fun e => h ⟨3, e.symm⟩
  have hω : (rootPoly τ).eval t = (t - (-61)) * (t - 11) * (t - 15) * (t - 35) := by
    rw [eval_rootPoly_four]; simp [τ]
  rw [hω]
  obtain ⟨hl, hr⟩ := ht
  rcases le_or_gt t (-21) with a | a
  · have e : Φ₀ t = (t - (-61)) * ((t + 64) * (t + 21) - 3087 / 40) := by
      have p1 : tpow 1 (21 - t) = 21 - t := by rw [tpow, ite_eq_left (by linarith), pow_one]
      have p2 : tpow 1 (-21 - t) = -21 - t := by
        unfold tpow; split_ifs <;> [ring; linarith]
      have p3 : tpow 2 (-t) = (-t) ^ 2 := by rw [tpow, ite_eq_left (by linarith)]
      rw [Φ₀, p1, p2, p3, q, κ]; ring
    have hA : (t + 64) * (t + 21) - 3087 / 40 < 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t + 64 by linarith)
        (show t + 21 ≤ 0 by linarith)
      linarith
    have hB : (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    rw [e]
    have := mul_pos (mul_self_pos.mpr h0) (mul_pos_of_neg_of_neg hA hB)
    linarith
  have p2 : tpow 1 (-21 - t) = 0 := ite_eq_right (by linarith)
  rcases le_or_gt t 0 with b | b
  · have e : Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by
      have p1 : tpow 1 (21 - t) = 21 - t := by rw [tpow, ite_eq_left (by linarith), pow_one]
      have p3 : tpow 2 (-t) = (-t) ^ 2 := by
        unfold tpow; split_ifs
        · rfl
        · have : t = 0 := by linarith
          simp [this]
      rw [Φ₀, p1, p2, p3, q]; ring
    have hΦ : Φ₀ t < 0 := by
      rw [e]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t + 21 by linarith) b, sq_nonneg t]
    have hω' : (t - (-61)) * (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith))
        (by linarith)
    exact mul_pos_of_neg_of_neg hΦ hω'
  have p3 : tpow 2 (-t) = 0 := ite_eq_right (by linarith)
  rcases le_or_gt t 21 with c | c
  · have e : Φ₀ t = (t - 11) * (t - 15) * (t - 77) := by
      have p1 : tpow 1 (21 - t) = 21 - t := by
        unfold tpow; split_ifs <;> [ring; linarith]
      rw [Φ₀, p1, p2, p3, q]; ring
    rw [e]
    have hr' : 0 < (t - 77) * (t - 35) * (t - (-61)) :=
      mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    have := mul_pos (mul_self_pos.mpr (mul_ne_zero h1 h2)) hr'
    linarith
  · have p1 : tpow 1 (21 - t) = 0 := ite_eq_right (by linarith)
    have e : Φ₀ t = (t - 35) * ((t - 34) ^ 2 + 71) := by
      rw [Φ₀, p1, p2, p3, q]; ring
    rw [e]
    have hr' : 0 < ((t - 34) ^ 2 + 71) * ((t - (-61)) * (t - 11) * (t - 15)) :=
      mul_pos (by positivity)
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    have := mul_pos (mul_self_pos.mpr h3) hr'
    linarith

/-! ## §5  Stability -/

noncomputable def μ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

noncomputable def σ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ y) ^ 2) / 12)

/-- (4.1) -/
theorem quartic_derivative_roots (y : Fin 4 → ℝ) :
    (derivative^[3] (rootPoly y)).IsRoot (μ y) ∧
    (derivative^[2] (rootPoly y)).IsRoot (μ y + σ y) ∧
    (derivative^[2] (rootPoly y)).IsRoot (μ y - σ y) := by
  sorry

/-- (5.1) -/
noncomputable def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (μ y + σ y - t) - κ * tpow 1 (μ y - σ y - t) + 249 * tpow 2 (μ y - t)

theorem Psi_mem (y : Fin 4 → ℝ) : Ψ y ∈ Sω y := by
  sorry

theorem Psi_tau : Ψ τ = Φ₀ := by
  have hμ : μ τ = 0 := by norm_num [μ, τ, Fin.sum_univ_four]
  have hσ : σ τ = 21 := by
    rw [σ, hμ, Real.sqrt_eq_iff_eq_sq] <;> norm_num [τ, Fin.sum_univ_four]
  funext t; simp [Ψ, Φ₀, hμ, hσ]

/-- The single cubic equal to `Ψ_y` near the `i`-th root. -/
noncomputable def Q (y : Fin 4 → ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun t => q t + 1440 * (μ y + σ y - t) - κ * (μ y - σ y - t) + 249 * (μ y - t) ^ 2,
    fun t => q t + 1440 * (μ y + σ y - t),
    fun t => q t + 1440 * (μ y + σ y - t),
    q]

theorem eventually_Psi_eq_Q :
    ∀ᶠ y in 𝓝 τ, ∀ i, EqOn (Ψ y) (Q y i) (Icc (τ i - 1) (τ i + 1)) := by
  sorry

/-- (4.5), for `Φ₀`. -/
theorem hasDerivAt_Phi0 (i : Fin 4) :
    HasDerivAt Φ₀ (![-7887/40, 264, -248, 72] i) (τ i) := by
  sorry

/-- (4.5), for `ω₀`. -/
theorem derivative_omega0 (i : Fin 4) :
    (derivative (rootPoly τ)).eval (τ i) = ![-525312, 6912, -6080, 46080] i := by
  have e : rootPoly τ = (X - C (-61)) * (X - C 11) * (X - C 15) * (X - C 35) := by
    simp [rootPoly, Fin.prod_univ_four, τ]
  rw [e]
  fin_cases i <;> simp [τ, derivative_mul] <;> norm_num

/-- The corrected certificate `Φ_y = Ψ_y - p_y`. -/
noncomputable def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Ψ y t - (Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))).eval t

theorem Phi_mem {y : Fin 4 → ℝ} (hy : Admissible 64 y) : Φ y ∈ Sω y := by
  sorry

theorem Phi_root {y : Fin 4 → ℝ} (hy : Admissible 64 y) (i : Fin 4) : Φ y (y i) = 0 := by
  sorry

theorem eventually_admissible : ∀ᶠ y in 𝓝 τ, Admissible 64 y := by
  sorry

/-- Two functions strictly monotone in the same sense with a common zero agree in sign. -/
theorem mul_pos_of_common_zero {a b z : ℝ} {f g : ℝ → ℝ} (hz : z ∈ Icc a b)
    (hfg : (StrictMonoOn f (Icc a b) ∧ StrictMonoOn g (Icc a b)) ∨
      (StrictAntiOn f (Icc a b) ∧ StrictAntiOn g (Icc a b)))
    (hf : f z = 0) (hg : g z = 0) : ∀ t ∈ Icc a b, t ≠ z → 0 < f t * g t := by
  sorry

/-- Near the roots: uses (4.5) and that `Ψ_y` is one cubic on each `Jᵢ`. -/
theorem eventually_pos_near_roots :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝 τ, ∀ i : Fin 4,
      ∀ t ∈ Icc (τ i - δ) (τ i + δ), t ≠ y i → 0 < Φ y t * (rootPoly y).eval t := by
  sorry

/-- Away from the roots: uniform convergence on a compact set, from `Phi0_pos`. -/
theorem eventually_pos_away {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 τ, ∀ t ∈ I 64, (∀ i, δ ≤ |t - τ i|) → 0 < Φ y t * (rootPoly y).eval t := by
  sorry

theorem eventually_certificate : ∀ᶠ y in 𝓝 τ, IsCertificate 64 y (Φ y) := by
  obtain ⟨δ, hδ, hnear⟩ := eventually_pos_near_roots
  filter_upwards [hnear, eventually_pos_away hδ.1, eventually_admissible] with y h1 h2 hy
  refine ⟨Phi_mem hy, range y, finite_range y, fun t ht => ?_⟩
  by_cases h : ∀ i, δ ≤ |t - τ i|
  · exact h2 t ht.1 h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have := abs_lt.mp hi
    exact h1 i t ⟨by linarith, by linarith⟩ fun e => ht.2 ⟨i, e.symm⟩

/-- **Proposition 5.1.** -/
theorem eventually_only_zero :
    ∀ᶠ y in 𝓝 τ, Admissible 64 y ∧ ∀ Ω, IsMirror 64 y Ω → EqOn Ω 0 (I 64) := by
  filter_upwards [eventually_certificate, eventually_admissible] with y hc hy
  exact ⟨hy, fun Ω hΩ => eqOn_zero_of_certificate (by norm_num) (by norm_num) hy hc hΩ⟩

/-! ## Scaling and Theorem 1.1 -/

theorem isMirror_scale {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror 1 (fun i => y i / T) Ω) : IsMirror T y (fun t => Ω (t / T)) := by
  sorry

/-- **Theorem 1.1 (a).** -/
theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ t ∈ I 1, Ω t ≠ 0 := by
  interval_cases n
  · exact degree_one x hx
  · exact degree_two x hx
  · exact degree_three x hx

/-- **Theorem 1.1 (b).** -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, Admissible 1 x ∧ ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ I 1, Ω t = 0 := by
  obtain ⟨V, hV, hVo, hτ⟩ := eventually_nhds_iff.mp eventually_only_zero
  refine ⟨(fun x i => 64 * x i) ⁻¹' V, hVo.preimage (by fun_prop), ?_, fun x hx => ?_⟩
  · have e : (fun i => 64 * (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) i) = τ := by
      funext i; fin_cases i <;> norm_num [τ]
    simpa only [mem_preimage, e] using hτ
  obtain ⟨hadm, hzero⟩ := hV _ hx
  refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun Ω hΩ t ht => ?_⟩
  · have := hadm.strictMono hij; simp only at this; linarith
  · have := hadm.mem i
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hx' : IsMirror 1 (fun i => 64 * x i / 64) Ω := by
    simpa only [mul_div_cancel_left₀ _ (show (64 : ℝ) ≠ 0 by norm_num)] using hΩ
  have h64 := hzero _ (isMirror_scale (by norm_num) (by norm_num) hx')
  have := h64 (show 64 * t ∈ I 64 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  simpa using this

end Mirror

#print axioms Mirror.isMirror_zero
#print axioms Mirror.Phi0_pos
#print axioms Mirror.Psi_tau
#print axioms Mirror.derivative_omega0
#print axioms Mirror.theorem_1_1_a
#print axioms Mirror.theorem_1_1_b
