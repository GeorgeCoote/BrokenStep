import Mathlib

/-!
Blueprint for Theorem 1.1 of "Mirroring the sign patterns of the derivatives of a
polynomial with real roots".  No `axiom`s are used.  `sorry` marks work to be done.
-/

open Polynomial MeasureTheory Set Filter Topology
open scoped Nat

namespace Mirror

/-! ## 0. Definitions -/

/-- `k`-th derivative relative to `[-T, T]` (one-sided at the endpoints). -/
noncomputable def D (T : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k f (Icc (-T) T)

/-- `Ω^(n)`, defined a.e. -/
noncomputable def topD (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : ℝ → ℝ := deriv (D T (n - 1) Ω)

/-- `Ω ∈ W^{n,1}(-T,T)`, for `n ≥ 1`. -/
structure IsSobolev (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- Condition (1.1). -/
def VanishesAtEnds (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0

/-- Condition (1.2) for `s = 0`. -/
def TopSign (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc (-T) T), 0 ≤ (-1 : ℝ) ^ n * topD n T Ω t * ω.eval t

structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  sob : IsSobolev n T Ω
  ends : VanishesAtEnds n T Ω
  top : TopSign n T ω Ω
  lower : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω t * (derivative^[s] ω).eval t

/-- Only the values on `[-T, T]` matter. -/
def HasNonzeroMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ Ω, IsMirror n T ω Ω ∧ ∃ t ∈ Icc (-T) T, Ω t ≠ 0

def OnlyZeroMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) : Prop :=
  ∀ Ω, IsMirror n T ω Ω → EqOn Ω 0 (Icc (-T) T)

def RootVector {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop := StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- The monic polynomial with roots `x`. -/
noncomputable abbrev om {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := Lagrange.nodal Finset.univ x

/-! ## 1. Analytic bridge: a mirror is an iterated primitive of an `L¹` function -/

/-- `s`-fold primitive based at `-T`, for `s ≥ 1`. -/
noncomputable def prim (s : ℕ) (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-T)..t, (t - y) ^ (s - 1) / ((s - 1)! : ℝ) * f y

structure Moments (n : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop where
  int : IntervalIntegrable f volume (-T) T
  zero : ∀ k < n, ∫ y in (-T)..T, y ^ k * f y = 0

theorem rep_of_sobolev {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (hΩ : IsSobolev n T Ω) (he : VanishesAtEnds n T Ω) :
    Moments n T (topD n T Ω) ∧
      ∀ s, 1 ≤ s → s ≤ n → EqOn (D T (n - s) Ω) (prim s T (topD n T Ω)) (Icc (-T) T) := by
  sorry

theorem sobolev_of_moments {n : ℕ} {T : ℝ} {f : ℝ → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (hf : Moments n T f) :
    IsSobolev n T (prim n T f) ∧ VanishesAtEnds n T (prim n T f) ∧
      (∀ s, 1 ≤ s → s ≤ n → EqOn (D T (n - s) (prim n T f)) (prim s T f) (Icc (-T) T)) ∧
      topD n T (prim n T f) =ᵐ[volume.restrict (Icc (-T) T)] f := by
  sorry

/-! ## 2. Rolle, the linear conditions, certificates -/

/-- `ω^(s)` has `n - s` simple zeros, all in `(-T, T)`. -/
theorem roots_derivative {n s : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : RootVector T x) (hs : s ≤ n) :
    ∃ c : Fin (n - s) → ℝ, RootVector T c ∧
      derivative^[s] (om x) = C (n.descFactorial s : ℝ) * om c := by
  sorry

/-- Interlacing of the zeros of `ω` and `ω'`; apply to every derivative. -/
theorem interlace {m : ℕ} {a : ℝ} {x : Fin (m + 1) → ℝ} {d : Fin m → ℝ} (hx : StrictMono x)
    (hd : StrictMono d) (h : derivative (om x) = C a * om d) (ha : a ≠ 0) (i : Fin m) :
    d i ∈ Ioo (x i.castSucc) (x i.succ) := by
  sorry

/-- The monotonicity step in the induction of Proposition 2.1. -/
theorem nonneg_of_up_down {G : ℝ → ℝ} {a z b : ℝ} (haz : a ≤ z) (hzb : z ≤ b)
    (hG : AbsolutelyContinuousOnInterval G a b) (ha : G a = 0) (hb : G b = 0)
    (hup : ∀ᵐ t, t ∈ Ioo a z → 0 ≤ deriv G t) (hdn : ∀ᵐ t, t ∈ Ioo z b → deriv G t ≤ 0) :
    ∀ t ∈ Icc a b, 0 ≤ G t := by
  sorry

/-- Condition (ii) of Proposition 2.1. -/
def Interior (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] ω).eval c = 0 → D T (n - s) Ω c = 0

theorem prop_2_1 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (hx : RootVector T x) (hΩ : IsSobolev n T Ω) (he : VanishesAtEnds n T Ω) :
    IsMirror n T (om x) Ω ↔ TopSign n T (om x) Ω ∧ Interior n T (om x) Ω := by
  sorry

/-- `u₊^k`, with `u₊^0` the indicator of `u > 0`. -/
noncomputable def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

lemma tpow_eq_max {k : ℕ} (hk : k ≠ 0) (u : ℝ) : tpow k u = max u 0 ^ k := by
  unfold tpow
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h), zero_pow hk]

/-- The space (2.1). -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({g | ∃ p : ℝ[X], p.degree < n ∧ g = fun t => p.eval t} ∪
     {g | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
        g = fun t => tpow (s - 1) (c - t)})

/-- (2.2). -/
theorem integral_tpow_mul {s : ℕ} {T c : ℝ} {f : ℝ → ℝ} (hs : 1 ≤ s) (hc : c ∈ Icc (-T) T)
    (hf : IntervalIntegrable f volume (-T) T) :
    ∫ t in (-T)..T, tpow (s - 1) (c - t) * f t = ((s - 1)! : ℝ) * prim s T f c := by
  sorry

/-- Lemma 2.2.  Integrability is part of the claim, because a non-integrable integral is `0`. -/
theorem lemma_2_2 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω Φ : ℝ → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (hx : RootVector T x) (hΩ : IsMirror n T (om x) Ω) (hΦ : Φ ∈ S n (om x)) :
    IntervalIntegrable (fun t => Φ t * topD n T Ω t) volume (-T) T ∧
      ∫ t in (-T)..T, Φ t * topD n T Ω t = 0 := by
  sorry

/-- A certificate for `ω`. -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ Icc (-T) T, t ∉ E → 0 < Φ t * ω.eval t

theorem cor_2_3 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Φ : ℝ → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (hx : RootVector T x) (hΦ : IsCertificate n T (om x) Φ) : OnlyZeroMirror n T (om x) := by
  sorry

/-! ## 3. Degrees one, two and three -/

/-- The criterion used to build mirrors: Proposition 2.1 (⇐) phrased on `f = Ω^(n)`. -/
theorem mirror_of_data {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {f : ℝ → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (hx : RootVector T x) (hf : Moments n T f)
    (hsign : ∀ᵐ t ∂volume.restrict (Icc (-T) T), 0 ≤ (-1 : ℝ) ^ n * f t * (om x).eval t)
    (hint : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (om x)).eval c = 0 → prim s T f c = 0)
    (hne : ¬ f =ᵐ[volume.restrict (Icc (-T) T)] 0) :
    HasNonzeroMirror n T (om x) := by
  sorry

noncomputable def hat (a b c t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

lemma integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) : ∫ t, hat a b c t = (c - a) / 2 := by
  sorry

/-- (3.1) -/
lemma integral_id_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by
  sorry

theorem degree_one {x : Fin 1 → ℝ} (hx : RootVector 1 x) : HasNonzeroMirror 1 1 (om x) := by
  sorry

theorem degree_two {x : Fin 2 → ℝ} (hx : RootVector 1 x) : HasNonzeroMirror 2 1 (om x) := by
  sorry

/-- Everything degree three needs from `v = Ω''`. -/
structure CubicData (x : Fin 3 → ℝ) (m₁ m₂ μ : ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K v
  zeros : v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0
  int_left : ∫ y in (-1)..μ, v y = 0
  int_right : ∫ y in μ..1, v y = 0
  int_moment : ∫ y in (-1)..1, (y - μ) * v y = 0
  mono₁ : MonotoneOn v (Icc (-1) (x 0))
  anti₁ : AntitoneOn v (Icc (x 0) (x 1))
  mono₂ : MonotoneOn v (Icc (x 1) (x 2))
  anti₂ : AntitoneOn v (Icc (x 2) 1)
  ne : ∃ y ∈ Icc (-1 : ℝ) 1, v y ≠ 0

/-- Location of the critical points of a cubic. -/
structure CubicShape (x : Fin 3 → ℝ) (m₁ m₂ μ : ℝ) : Prop where
  mean : μ = (x 0 + x 1 + x 2) / 3
  symm : m₁ + m₂ = 2 * μ
  order : x 0 < m₁ ∧ m₁ < x 1 ∧ x 1 < m₂ ∧ m₂ < x 2
  d1 : ∀ t, (derivative (om x)).eval t = 3 * (t - m₁) * (t - m₂)
  d2 : ∀ t, (derivative^[2] (om x)).eval t = 6 * (t - μ)

theorem cubic_shape {x : Fin 3 → ℝ} (hx : StrictMono x) : ∃ m₁ m₂ μ, CubicShape x m₁ m₂ μ := by
  sorry

theorem mirror_of_cubicData {x : Fin 3 → ℝ} {m₁ m₂ μ : ℝ} {v : ℝ → ℝ} (hx : RootVector 1 x)
    (hs : CubicShape x m₁ m₂ μ) (hv : CubicData x m₁ m₂ μ v) : HasNonzeroMirror 3 1 (om x) := by
  sorry

/-- The convex family `𝔅`. -/
structure InB (m₁ x₂ m₂ : ℝ) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K B
  nonneg : ∀ t, 0 ≤ B t
  supp : ∀ t ∉ Ioo m₁ m₂, B t = 0
  mono : MonotoneOn B (Icc m₁ x₂)
  anti : AntitoneOn B (Icc x₂ m₂)
  ne : ∃ t, B t ≠ 0

/-- The linear functional `M`. -/
noncomputable def Mfun (m₁ m₂ μ d₁ d₃ : ℝ) (B : ℝ → ℝ) : ℝ :=
  ∫ t in m₁..m₂, (if t < μ then -d₁ + (μ - t) else d₃ - (t - μ)) * B t

/-- Intermediate value argument: `M` vanishes somewhere on `𝔅`. -/
theorem exists_B_zero {m₁ x₂ m₂ μ d₁ d₃ : ℝ} (h₁ : m₁ < x₂) (h₂ : x₂ < m₂) (hμ : μ ≤ x₂)
    (hsym : m₁ + m₂ = 2 * μ) (hd : d₃ < d₁) (hσ : m₂ - μ < d₃) :
    ∃ B, InB m₁ x₂ m₂ B ∧ Mfun m₁ m₂ μ d₁ d₃ B = 0 := by
  sorry

/-- `v_B = p B₁ - B + q B₃`, including the construction of `B₁`, `B₃`, `η`. -/
theorem exists_cubicData {x : Fin 3 → ℝ} {m₁ m₂ μ : ℝ} (hx : RootVector 1 x)
    (hs : CubicShape x m₁ m₂ μ) (hμ : μ ≤ x 1) : ∃ v, CubicData x m₁ m₂ μ v := by
  sorry

/-- `Ω(x) ↦ Ω(-x)`. -/
theorem reflect_three {x : Fin 3 → ℝ}
    (h : HasNonzeroMirror 3 1 (om fun i => -x i.rev)) : HasNonzeroMirror 3 1 (om x) := by
  sorry

theorem degree_three {x : Fin 3 → ℝ} (hx : RootVector 1 x) : HasNonzeroMirror 3 1 (om x) := by
  obtain ⟨m₁, m₂, μ, hs⟩ := cubic_shape hx.1
  by_cases hμ : μ ≤ x 1
  · obtain ⟨v, hv⟩ := exists_cubicData hx hs hμ
    exact mirror_of_cubicData hx hs hv
  · apply reflect_three
    have hx' : RootVector 1 fun i : Fin 3 => -x i.rev := by
      refine ⟨fun i j h => neg_lt_neg (hx.1 (Fin.rev_lt_rev.2 h)), fun i => ?_⟩
      have := hx.2 i.rev
      exact ⟨neg_lt_neg this.2, by linarith [this.1]⟩
    obtain ⟨n₁, n₂, ν, hs'⟩ := cubic_shape hx'.1
    have hν : ν ≤ -x (Fin.rev 1) := by
      have h1 : (Fin.rev 1 : Fin 3) = 1 := by decide
      have h0 : (Fin.rev 0 : Fin 3) = 2 := by decide
      have h2 : (Fin.rev 2 : Fin 3) = 0 := by decide
      rw [hs'.mean, h0, h1, h2]
      linarith [hs.mean, not_le.1 hμ]
    obtain ⟨v, hv⟩ := exists_cubicData hx' hs' hν
    exact mirror_of_cubicData hx' hs' hv

/-! ## 4. The degree-four certificate on `[-64, 64]` -/

noncomputable def tau : Fin 4 → ℝ := ![-61, 11, 15, 35]
noncomputable def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sig (y : Fin 4 → ℝ) : ℝ := √((∑ i, (y i - mu y) ^ 2) / 12)
noncomputable def kap : ℝ := 171393 / 40
noncomputable def qP : ℝ[X] := (X - C 35) * ((X - C 34) ^ 2 + C 71)

/-- (5.1); `Psi tau` is the function `Φ₀` of (4.3). -/
noncomputable def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  qP.eval t + 1440 * max (mu y + sig y - t) 0 - kap * max (mu y - sig y - t) 0
    + 249 * max (mu y - t) 0 ^ 2

lemma mu_tau : mu tau = 0 := by
  simp [mu, tau, Fin.sum_univ_four]; norm_num

lemma sig_tau : sig tau = 21 := by
  have : (∑ i, (tau i - mu tau) ^ 2) / 12 = 21 ^ 2 := by
    rw [mu_tau]; simp [tau, Fin.sum_univ_four]; norm_num
  rw [sig, this, Real.sqrt_sq (by norm_num)]

lemma tau_root : RootVector 64 tau := by
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> norm_num [tau]
  · fin_cases i <;> norm_num [tau]

lemma eval_om4 (y : Fin 4 → ℝ) (t : ℝ) :
    (om y).eval t = (t - y 0) * (t - y 1) * (t - y 2) * (t - y 3) := by
  rw [Lagrange.eval_nodal, Fin.prod_univ_four]

/-- Proposition 4.1, positivity. -/
theorem prop_4_1 (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (hr : ∀ i, t ≠ tau i) :
    0 < Psi tau t * (om tau).eval t := by
  have h0 : t + 61 ≠ 0 := fun h => hr 0 (by simp [tau]; linarith)
  have h1 : t - 11 ≠ 0 := fun h => hr 1 (by simp [tau]; linarith)
  have h2 : t - 15 ≠ 0 := fun h => hr 2 (by simp [tau]; linarith)
  have h3 : t - 35 ≠ 0 := fun h => hr 3 (by simp [tau]; linarith)
  have hom : (om tau).eval t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
    rw [eval_om4]; simp [tau]
  have hq : qP.eval t = (t - 35) * ((t - 34) ^ 2 + 71) := by simp [qP]
  rw [hom, Psi, mu_tau, sig_tau, hq]
  obtain ⟨hlo, hhi⟩ := ht
  rcases le_or_gt t (-21) with a | a
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    have e : (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * (0 + 21 - t) - kap * (0 - 21 - t)
        + 249 * (0 - t) ^ 2 = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by
      unfold kap; ring
    rw [e]
    have : (t + 64) * (t + 21) - 3087 / 40 < 0 := by nlinarith
    have m : 0 < (t - 11) * (t - 15) := by nlinarith
    have : (t + 64) * (t + 21) - 3087 / 40 < 0 := this
    have p : 0 < ((t + 64) * (t + 21) - 3087 / 40) * (t - 35) :=
      mul_pos_of_neg_of_neg this (by linarith)
    have := mul_pos (mul_pos (mul_self_pos.2 h0) m) p
    nlinarith
  rcases le_or_gt t 0 with b | b
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    have neg : t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 < 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t + 21) b,
        mul_nonpos_of_nonpos_of_nonneg b (sq_nonneg (t + 21))]
    have e : (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * (0 + 21 - t) - kap * 0 + 249 * (0 - t) ^ 2
        = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by ring
    rw [e]
    refine mul_pos_of_neg_of_neg neg ?_
    have m : 0 < (t - 11) * (t - 15) := by nlinarith
    exact mul_neg_of_pos_of_neg
      (by rw [mul_assoc]; exact mul_pos (by linarith) m) (by linarith)
  rcases le_or_gt t 21 with c | c
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    have e : (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * (0 + 21 - t) - kap * 0 + 249 * (0 : ℝ) ^ 2
        = (t - 11) * (t - 15) * (t - 77) := by ring
    rw [e]
    have p : 0 < (t - 77) * (t - 35) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have := mul_pos (mul_pos (mul_pos (mul_self_pos.2 h1) (mul_self_pos.2 h2))
      (show 0 < t + 61 by linarith)) p
    nlinarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    have : 0 < (t - 34) ^ 2 + 71 := by positivity
    have := mul_pos (mul_pos (mul_pos (mul_pos (mul_self_pos.2 h3) this)
      (show 0 < t + 61 by linarith)) (show 0 < t - 11 by linarith)) (show 0 < t - 15 by linarith)
    nlinarith

/-! ## 5. Stability -/

@[fun_prop] lemma continuous_mu : Continuous mu := by unfold mu; fun_prop
@[fun_prop] lemma continuous_sig : Continuous sig := by unfold sig; fun_prop

lemma continuous_Psi : Continuous fun p : (Fin 4 → ℝ) × ℝ => Psi p.1 p.2 := by
  unfold Psi
  have := qP.continuous
  fun_prop

/-!
### The step in the paper that fails

Section 5 takes `Φ_y = Ψ_y` and claims `Ψ_y ω_y ≥ 0` near each root.  `Ψ_y` does not vanish at
the `y_i`, so this is false.  Translating all roots by `h` already gives a counterexample.
-/
theorem printed_certificate_fails {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    Psi (fun i => tau i + h) 11 * (om fun i => tau i + h).eval 11 < 0 := by
  have hmu : mu (fun i => tau i + h) = h := by
    simp [mu, tau, Fin.sum_univ_four]; ring
  have hsig : sig (fun i => tau i + h) = 21 := by
    have : (∑ i, (tau i + h - mu (fun i => tau i + h)) ^ 2) / 12 = 21 ^ 2 := by
      rw [hmu]; simp [tau, Fin.sum_univ_four]; norm_num
    rw [sig, this, Real.sqrt_sq (by norm_num)]
  have hP : Psi (fun i => tau i + h) 11 = 1440 * h := by
    rw [Psi, hmu, hsig, max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    simp [qP]; ring
  have hO : (om fun i => tau i + h).eval 11 = -((72 - h) * h * (4 + h) * (24 + h)) := by
    rw [eval_om4]; simp [tau]; ring
  rw [hP, hO]
  have : 0 < (72 - h) * h * (4 + h) * (24 + h) :=
    mul_pos (mul_pos (mul_pos (by linarith) h0) (by linarith)) (by linarith)
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- So `Ψ_y` is not a certificate: a finite exceptional set does not help. -/
theorem printed_certificate_not_certificate {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    ¬ IsCertificate 4 64 (om fun i => tau i + h) (Psi fun i => tau i + h) := by
  rintro ⟨-, E, hE, hpos⟩
  set y : Fin 4 → ℝ := fun i => tau i + h
  have hc : Continuous fun t => Psi y t * (om y).eval t :=
    (continuous_Psi.comp (continuous_const.prodMk continuous_id)).mul (om y).continuous
  have hneg : ∀ᶠ t in 𝓝 (11 : ℝ), Psi y t * (om y).eval t < 0 ∧ t ∈ Icc (-64 : ℝ) 64 :=
    (hc.continuousAt.eventually_lt continuousAt_const (printed_certificate_fails h0 h1)).and
      (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hneg
  obtain ⟨t, ht, htE⟩ := ((Ioo_infinite (hlu.1.trans hlu.2)).sdiff hE).nonempty
  exact lt_asymm (hsub ht).1 (hpos t (hsub ht).2 htE)

/-! ### Repair: subtract the cubic interpolating `Ψ_y` at the roots (`P₃ ⊆ S_ω`). -/

noncomputable def corr (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ y fun i => Psi y (y i)

noncomputable def Phi (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Psi y t - (corr y).eval t

lemma Phi_node {y : Fin 4 → ℝ} (hy : Function.Injective y) (i : Fin 4) : Phi y (y i) = 0 := by
  rw [Phi, corr, Lagrange.eval_interpolate_at_node _ hy.injOn (Finset.mem_univ i), sub_self]

lemma Psi_tau_node (i : Fin 4) : Psi tau (tau i) = 0 := by
  fin_cases i <;> rw [Psi, mu_tau, sig_tau] <;> norm_num [tau, qP, kap]

lemma corr_tau : corr tau = 0 := by
  have : (fun i => Psi tau (tau i)) = 0 := funext Psi_tau_node
  rw [corr, this, map_zero]

/-- (4.1), (4.2): the breakpoints of `Ψ_y` are zeros of `ω''` and `ω'''`. -/
lemma Psi_mem (y : Fin 4 → ℝ) : Psi y ∈ S 4 (om y) := by
  have hom : om y = (X - C (y 0)) * (X - C (y 1)) * (X - C (y 2)) * (X - C (y 3)) := by
    rw [om, Lagrange.nodal_eq, Fin.prod_univ_four]
  have hsq : sig y ^ 2 = (∑ i, (y i - mu y) ^ 2) / 12 :=
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num))
  have d2 : ∀ c, (c - mu y) ^ 2 = sig y ^ 2 → (derivative^[2] (om y)).eval c = 0 := by
    intro c hc
    rw [hsq] at hc
    simp only [mu, Fin.sum_univ_four] at hc
    rw [hom, Function.iterate_succ_apply', Function.iterate_one]
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, one_mul, derivative_one, derivative_zero, add_zero, zero_add, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero, mul_zero, zero_mul]
    linear_combination 12 * hc
  have d3 : (derivative^[3] (om y)).eval (mu y) = 0 := by
    rw [hom, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, one_mul, derivative_one, derivative_zero, add_zero, zero_add, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero, mul_zero, zero_mul]
    simp only [mu, Fin.sum_univ_four]
    ring
  have gen : ∀ s c, 1 ≤ s → s ≤ 3 → (derivative^[s] (om y)).eval c = 0 →
      (fun t => tpow (s - 1) (c - t)) ∈ S 4 (om y) := fun s c h1 h2 h =>
    Submodule.subset_span (Or.inr ⟨s, c, h1, h2, h, rfl⟩)
  have hq : (fun t => qP.eval t) ∈ S 4 (om y) := by
    refine Submodule.subset_span (Or.inl ⟨qP, ?_, rfl⟩)
    have h : qP.natDegree ≤ 3 := by unfold qP; compute_degree
    exact lt_of_le_of_lt (degree_le_of_natDegree_le h) (WithBot.coe_lt_coe.2 (Nat.lt_succ_self 3))
  have a := gen 2 (mu y + sig y) (by norm_num) (by norm_num) (d2 _ (by ring))
  have b := gen 2 (mu y - sig y) (by norm_num) (by norm_num) (d2 _ (by ring))
  have c := gen 3 (mu y) (by norm_num) (by norm_num) d3
  have : Psi y = (fun t => qP.eval t)
      + (1440 : ℝ) • (fun t => tpow (2 - 1) (mu y + sig y - t))
      - kap • (fun t => tpow (2 - 1) (mu y - sig y - t))
      + (249 : ℝ) • (fun t => tpow (3 - 1) (mu y - t)) := by
    funext t
    simp [Psi, tpow_eq_max]
  rw [this]
  exact add_mem (sub_mem (add_mem hq (Submodule.smul_mem _ _ a)) (Submodule.smul_mem _ _ b))
    (Submodule.smul_mem _ _ c)

lemma Phi_mem {y : Fin 4 → ℝ} (hy : Function.Injective y) : Phi y ∈ S 4 (om y) := by
  have : (fun t => (corr y).eval t) ∈ S 4 (om y) := by
    refine Submodule.subset_span (Or.inl ⟨corr y, ?_, rfl⟩)
    exact lt_of_lt_of_eq (Lagrange.degree_interpolate_lt (fun i => Psi y (y i))
      (s := Finset.univ) hy.injOn) (by simp)
  exact sub_mem (Psi_mem y) this

/-! Continuity in the roots. -/

/-- All coefficients of the family `p` are continuous at `a`. -/
def CoeffCont {α : Type*} [TopologicalSpace α] (p : α → ℝ[X]) (a : α) : Prop :=
  ∀ k, ContinuousAt (fun y => (p y).coeff k) a

namespace CoeffCont
variable {α : Type*} [TopologicalSpace α] {p q : α → ℝ[X]} {a : α}

lemma const (r : ℝ[X]) : CoeffCont (fun _ : α => r) a := fun _ => continuousAt_const
lemma C' {f : α → ℝ} (h : ContinuousAt f a) : CoeffCont (fun y => C (f y)) a := by
  intro k
  simp only [coeff_C]
  split_ifs
  exacts [h, continuousAt_const]
lemma add (hp : CoeffCont p a) (hq : CoeffCont q a) : CoeffCont (fun y => p y + q y) a :=
  fun k => by simp only [coeff_add]; exact (hp k).add (hq k)
lemma sub (hp : CoeffCont p a) (hq : CoeffCont q a) : CoeffCont (fun y => p y - q y) a :=
  fun k => by simp only [coeff_sub]; exact (hp k).sub (hq k)
lemma mul (hp : CoeffCont p a) (hq : CoeffCont q a) : CoeffCont (fun y => p y * q y) a :=
  fun k => by
    simp only [coeff_mul]
    exact tendsto_finsetSum _ fun i _ => (hp i.1).mul (hq i.2)
lemma pow (hp : CoeffCont p a) (n : ℕ) : CoeffCont (fun y => p y ^ n) a := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul hp
lemma sum {ι : Type*} (s : Finset ι) {p : ι → α → ℝ[X]} (h : ∀ i ∈ s, CoeffCont (p i) a) :
    CoeffCont (fun y => ∑ i ∈ s, p i y) a :=
  fun k => by
    simp only [finsetSum_coeff]
    exact tendsto_finsetSum _ fun i hi => h i hi k
lemma prod {ι : Type*} (s : Finset ι) {p : ι → α → ℝ[X]} (h : ∀ i ∈ s, CoeffCont (p i) a) :
    CoeffCont (fun y => ∏ i ∈ s, p i y) a := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
end CoeffCont

/-- Divided difference of a polynomial of degree `< 4`. -/
noncomputable def dd (p : ℝ[X]) (r s : ℝ) : ℝ :=
  p.coeff 1 + p.coeff 2 * (s + r) + p.coeff 3 * (s ^ 2 + s * r + r ^ 2)

lemma dd_spec {p : ℝ[X]} (hp : p.natDegree < 4) (r s : ℝ) :
    p.eval s - p.eval r = (s - r) * dd p r s := by
  simp [eval_eq_sum_range' hp, Finset.sum_range_succ, dd]; ring

lemma coeffCont_corr : CoeffCont corr tau := by
  unfold corr
  simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor]
  have hc : ∀ i, ContinuousAt (fun y : Fin 4 → ℝ => y i) tau := fun i =>
    (continuous_apply i).continuousAt
  refine CoeffCont.sum _ fun i _ => (CoeffCont.C' ?_).mul (CoeffCont.prod _ fun j hj => ?_)
  · exact continuous_Psi.continuousAt.comp (f := fun y : Fin 4 → ℝ => (y, y i))
      (continuousAt_id.prodMk (hc i))
  · refine (CoeffCont.C' (((hc i).sub (hc j)).inv₀ ?_)).mul
      ((CoeffCont.const X).sub (CoeffCont.C' (hc j)))
    exact sub_ne_zero.2 (tau_root.1.injective.ne (Finset.ne_of_mem_erase hj).symm)

lemma continuousAt_Phi (t : ℝ) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => Phi p.1 p.2) (tau, t) := by
  have hdeg : ∀ᶠ y in 𝓝 tau, (corr y).natDegree < 4 := by
    have hinj : ∀ᶠ y : Fin 4 → ℝ in 𝓝 tau, Function.Injective y := by
      have : ∀ᶠ y : Fin 4 → ℝ in 𝓝 tau, ∀ i j, i ≠ j → y i ≠ y j := by
        simp only [eventually_all]
        intro i j h
        have : ContinuousAt (fun y : Fin 4 → ℝ => y i - y j) tau := by fun_prop
        filter_upwards [this.eventually_ne (sub_ne_zero.2 (tau_root.1.injective.ne h))] with y hy
        exact sub_ne_zero.1 hy
      filter_upwards [this] with y hy i j h
      by_contra hij
      exact hy i j hij h
    filter_upwards [hinj] with y hy
    have h := Lagrange.degree_interpolate_lt (fun i => Psi y (y i)) (s := Finset.univ) hy.injOn
    by_cases h0 : corr y = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).2 (by simpa [corr] using h)
  have key : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ =>
      ∑ k ∈ Finset.range 4, (corr p.1).coeff k * p.2 ^ k) (tau, t) := by
    refine tendsto_finsetSum _ fun k _ => Tendsto.mul ?_ (by
      exact (continuous_snd.pow k).continuousAt)
    exact (show ContinuousAt (fun y => (corr y).coeff k) (Prod.fst (tau, t)) from
      coeffCont_corr k).comp continuousAt_fst
  refine continuous_Psi.continuousAt.sub (key.congr ?_)
  filter_upwards [continuousAt_fst.eventually hdeg] with p hp
  exact (eval_eq_sum_range' hp p.2).symm

/-- The polynomial that `Ψ_y` coincides with near the `i`-th root. -/
noncomputable def branch (y : Fin 4 → ℝ) : Fin 4 → ℝ[X] :=
  ![qP + C 1440 * (C (mu y + sig y) - X) - C kap * (C (mu y - sig y) - X)
      + C 249 * (C (mu y) - X) ^ 2,
    qP + C 1440 * (C (mu y + sig y) - X),
    qP + C 1440 * (C (mu y + sig y) - X),
    qP]

lemma branch_deg (y : Fin 4 → ℝ) (i : Fin 4) : (branch y i).natDegree < 4 := by
  have : ∀ p : ℝ[X], p.natDegree ≤ 3 → p.natDegree < 4 := fun p h => by omega
  apply this
  fin_cases i <;> simp [branch, qP] <;> compute_degree

lemma coeffCont_branch (i : Fin 4) : CoeffCont (fun y => branch y i) tau := by
  have h1 : CoeffCont (fun y => C (mu y + sig y) - X) tau :=
    (CoeffCont.C' (by fun_prop)).sub (CoeffCont.const X)
  have h2 : CoeffCont (fun y => C (mu y - sig y) - X) tau :=
    (CoeffCont.C' (by fun_prop)).sub (CoeffCont.const X)
  have h3 : CoeffCont (fun y => C (mu y) - X) tau :=
    (CoeffCont.C' (by fun_prop)).sub (CoeffCont.const X)
  have h4 := (CoeffCont.const (a := tau) qP).add ((CoeffCont.const (C 1440)).mul h1)
  fin_cases i
  · exact (h4.sub ((CoeffCont.const (C kap)).mul h2)).add ((CoeffCont.const (C 249)).mul (h3.pow 2))
  · exact h4
  · exact h4
  · exact CoeffCont.const qP

lemma Psi_eq_branch (i : Fin 4) :
    ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (tau, tau i),
      Psi p.1 p.2 = (branch p.1 i).eval p.2 ∧ Psi p.1 (p.1 i) = (branch p.1 i).eval (p.1 i) := by
  have key : ∀ g : (Fin 4 → ℝ) × ℝ → ℝ, Continuous g → 0 < g (tau, tau i) →
      ∀ᶠ p in 𝓝 (tau, tau i), 0 < g p := fun g hg h =>
    continuousAt_const.eventually_lt hg.continuousAt h
  have hn : ∀ i, Continuous fun p : (Fin 4 → ℝ) × ℝ => p.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  fin_cases i
  · filter_upwards [key (fun p => mu p.1 - sig p.1 - p.2) (by fun_prop)
        (by rw [mu_tau, sig_tau]; norm_num [tau]),
      key (fun p => mu p.1 - sig p.1 - p.1 0) (by have := hn 0; fun_prop)
        (by rw [mu_tau, sig_tau]; norm_num [tau])] with p a b
    have hs : 0 ≤ sig p.1 := Real.sqrt_nonneg _
    have e : ∀ t, 0 < mu p.1 - sig p.1 - t → Psi p.1 t = (branch p.1 0).eval t := by
      intro t ht
      rw [Psi, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      simp [branch]
    exact ⟨e _ a, e _ b⟩
  all_goals
    first
    | (have mid : ∀ j : Fin 4, 0 < tau j - 0 → 0 < 21 - tau j →
          ∀ᶠ p in 𝓝 (tau, tau j), 0 < p.2 - mu p.1 ∧ 0 < mu p.1 + sig p.1 - p.2 ∧
            0 < p.1 j - mu p.1 ∧ 0 < mu p.1 + sig p.1 - p.1 j := by
        intro j a b
        have c1 : ∀ g : (Fin 4 → ℝ) × ℝ → ℝ, Continuous g → 0 < g (tau, tau j) →
            ∀ᶠ p in 𝓝 (tau, tau j), 0 < g p := fun g hg h =>
          continuousAt_const.eventually_lt hg.continuousAt h
        have := hn j
        refine (c1 _ (by fun_prop) ?_).and ((c1 _ (by fun_prop) ?_).and
          ((c1 _ (by fun_prop) ?_).and (c1 _ (by fun_prop) ?_))) <;>
          simp only [mu_tau, sig_tau] <;> linarith
       have e : ∀ (y : Fin 4 → ℝ) t, 0 < t - mu y → 0 < mu y + sig y - t →
          Psi y t = (qP + C 1440 * (C (mu y + sig y) - X)).eval t := by
        intro y t h1 h2
        have hs : 0 ≤ sig y := Real.sqrt_nonneg _
        rw [Psi, max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        simp
       filter_upwards [mid _ (by norm_num [tau]) (by norm_num [tau])] with p h
       exact ⟨e _ _ h.1 h.2.1, e _ _ h.2.2.1 h.2.2.2⟩)
    | (filter_upwards [key (fun p => p.2 - mu p.1 - sig p.1) (by fun_prop)
            (by rw [mu_tau, sig_tau]; norm_num [tau]),
          key (fun p => p.1 3 - mu p.1 - sig p.1) (by have := hn 3; fun_prop)
            (by rw [mu_tau, sig_tau]; norm_num [tau])] with p a b
       have hs : 0 ≤ sig p.1 := Real.sqrt_nonneg _
       have e : ∀ t, 0 < t - mu p.1 - sig p.1 → Psi p.1 t = (branch p.1 3).eval t := by
         intro t ht
         rw [Psi, max_eq_right (by linarith), max_eq_right (by linarith),
           max_eq_right (by linarith)]
         simp [branch]
       exact ⟨e _ a, e _ b⟩)

lemma dd_cubic (b c d r s : ℝ) :
    dd (X ^ 3 + C b * X ^ 2 + C c * X + C d) r s
      = c + b * (s + r) + (s ^ 2 + s * r + r ^ 2) := by
  simp [dd, coeff_X, coeff_C, coeff_X_pow]

/-- The expansions (4.4) together with the sign agreement (4.5) at the four roots. -/
lemma branch_tau (i : Fin 4) : ∃ b c d : ℝ, branch tau i = X ^ 3 + C b * X ^ 2 + C c * X + C d ∧
    0 < (c + b * (tau i + tau i) + (tau i ^ 2 + tau i * tau i + tau i ^ 2)) *
      ((if 0 ≠ i then tau i - tau 0 else 1) * (if 1 ≠ i then tau i - tau 1 else 1)
        * (if 2 ≠ i then tau i - tau 2 else 1) * (if 3 ≠ i then tau i - tau 3 else 1)) := by
  fin_cases i
  · refine ⟨146, 2167 + kap, -12705 + 21 * kap, Polynomial.funext fun x => ?_, ?_⟩
    · simp [branch, qP, mu_tau, sig_tau]; ring
    · norm_num [tau, kap, Fin.ext_iff]
  · refine ⟨-103, 2167, -12705, Polynomial.funext fun x => ?_, ?_⟩
    · simp [branch, qP, mu_tau, sig_tau]; ring
    · norm_num [tau, Fin.ext_iff]
  · refine ⟨-103, 2167, -12705, Polynomial.funext fun x => ?_, ?_⟩
    · simp [branch, qP, mu_tau, sig_tau]; ring
    · norm_num [tau, Fin.ext_iff]
  · refine ⟨-103, 3607, -42945, Polynomial.funext fun x => ?_, ?_⟩
    · simp [branch, qP]; ring
    · norm_num [tau, Fin.ext_iff]

/-- The only local statement needed for stability. -/
theorem local_pos (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) :
    ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (tau, t),
      (∀ i, p.2 ≠ p.1 i) → 0 < Phi p.1 p.2 * (om p.1).eval p.2 := by
  by_cases hr : ∀ i, t ≠ tau i
  · have hc : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => Phi p.1 p.2 * (om p.1).eval p.2)
        (tau, t) := by
      refine (continuousAt_Phi t).mul (Continuous.continuousAt ?_)
      simp only [eval_om4]
      fun_prop
    have h0 : 0 < Phi tau t * (om tau).eval t := by
      simpa [Phi, corr_tau] using prop_4_1 t ht hr
    filter_upwards [continuousAt_const.eventually_lt hc h0] with p hp _ using hp
  · push Not at hr
    obtain ⟨i, rfl⟩ := hr
    let F : (Fin 4 → ℝ) → ℝ[X] := fun y => branch y i - corr y
    have hF : CoeffCont F tau := (coeffCont_branch i).sub coeffCont_corr
    let G : (Fin 4 → ℝ) × ℝ → ℝ := fun p =>
      dd (F p.1) (p.1 i) p.2 * ∏ j ∈ Finset.univ.erase i, (p.2 - p.1 j)
    have hG : ContinuousAt G (tau, tau i) := by
      have hc : ∀ k, ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => (F p.1).coeff k) (tau, tau i) :=
        fun k => (show ContinuousAt (fun y => (F y).coeff k) (Prod.fst (tau, tau i)) from
          hF k).comp continuousAt_fst
      have hn : ∀ j, ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => p.1 j) (tau, tau i) := fun j =>
        ((continuous_apply j).comp continuous_fst).continuousAt
      have hs : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => p.2) (tau, tau i) := continuousAt_snd
      have hp : Continuous fun p : (Fin 4 → ℝ) × ℝ =>
          ∏ j ∈ Finset.univ.erase i, (p.2 - p.1 j) := by fun_prop
      have hd : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => dd (F p.1) (p.1 i) p.2) (tau, tau i) := by
        unfold dd
        exact ((hc 1).add ((hc 2).mul (hs.add (hn i)))).add
          ((hc 3).mul (((hs.pow 2).add (hs.mul (hn i))).add ((hn i).pow 2)))
      exact hd.mul hp.continuousAt
    have G0 : 0 < G (tau, tau i) := by
      obtain ⟨b, c, d, e, h⟩ := branch_tau i
      have hF0 : F tau = X ^ 3 + C b * X ^ 2 + C c * X + C d := by
        simp only [F, corr_tau, sub_zero, e]
      simp only [G, hF0, dd_cubic]
      rw [show (Finset.univ.erase i : Finset (Fin 4)) = Finset.univ.filter (· ≠ i) by
        ext; simp, Finset.prod_filter, Fin.prod_univ_four]
      exact h
    have hdeg : ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (tau, tau i), Function.Injective p.1 := by
      have : ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (tau, tau i), ∀ a b, a ≠ b → p.1 a ≠ p.1 b := by
        simp only [eventually_all]
        intro a b h
        have : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => p.1 a - p.1 b) (tau, tau i) := by
          fun_prop
        filter_upwards [this.eventually_ne (sub_ne_zero.2 (tau_root.1.injective.ne h))] with p hp
        exact sub_ne_zero.1 hp
      filter_upwards [this] with p hp a b h
      by_contra hab
      exact hp a b hab h
    filter_upwards [continuousAt_const.eventually_lt hG G0, Psi_eq_branch i, hdeg]
      with p hpos hb hinj hne
    have hcd : (corr p.1).natDegree < 4 := by
      by_cases h0 : corr p.1 = 0
      · simp [h0]
      · refine (natDegree_lt_iff_degree_lt h0).2 ?_
        simpa [corr] using Lagrange.degree_interpolate_lt (fun j => Psi p.1 (p.1 j))
          (s := Finset.univ) hinj.injOn
    have hFd : (F p.1).natDegree < 4 :=
      lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (branch_deg _ _) hcd)
    have hF0 : (F p.1).eval (p.1 i) = 0 := by
      have := Phi_node hinj i
      rw [Phi, hb.2] at this
      simpa [F] using this
    have hΦ : Phi p.1 p.2 = (p.2 - p.1 i) * dd (F p.1) (p.1 i) p.2 := by
      rw [← dd_spec hFd, hF0, sub_zero, Phi, hb.1]
      simp [F]
    have hω : (om p.1).eval p.2 = (p.2 - p.1 i) * ∏ j ∈ Finset.univ.erase i, (p.2 - p.1 j) := by
      rw [Lagrange.eval_nodal, Finset.mul_prod_erase _ (fun j => p.2 - p.1 j) (Finset.mem_univ i)]
    rw [hΦ, hω]
    have := mul_pos (mul_self_pos.2 (sub_ne_zero.2 (hne i))) hpos
    simp only [G] at this
    linear_combination this

lemma eventually_root : ∀ᶠ y in 𝓝 tau, RootVector 64 y := by
  have lt : ∀ f g : (Fin 4 → ℝ) → ℝ, Continuous f → Continuous g → f tau < g tau →
      ∀ᶠ y in 𝓝 tau, f y < g y := fun f g hf hg h =>
    hf.continuousAt.eventually_lt hg.continuousAt h
  have mono : ∀ᶠ y in 𝓝 tau, ∀ i : Fin 3, y i.castSucc < y i.succ :=
    eventually_all.2 fun i => lt _ _ (continuous_apply _) (continuous_apply _)
      (tau_root.1 i.castSucc_lt_succ)
  have mem : ∀ᶠ y in 𝓝 tau, ∀ i : Fin 4, -64 < y i ∧ y i < 64 :=
    eventually_all.2 fun i =>
      (lt _ _ continuous_const (continuous_apply i) (tau_root.2 i).1).and
        (lt _ _ (continuous_apply i) continuous_const (tau_root.2 i).2)
  filter_upwards [mono, mem] with y h1 h2
  exact ⟨Fin.strictMono_iff_lt_succ.2 h1, h2⟩

/-- Proposition 5.1, with the repaired certificate. -/
theorem prop_5_1 : ∀ᶠ y in 𝓝 tau, RootVector 64 y ∧ OnlyZeroMirror 4 64 (om y) := by
  have h : ∀ᶠ y in 𝓝 tau, ∀ t ∈ Icc (-64 : ℝ) 64,
      (∀ i, t ≠ y i) → 0 < Phi y t * (om y).eval t :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => local_pos t ht
  filter_upwards [h, eventually_root] with y hy hr
  refine ⟨hr, cor_2_3 (by norm_num) (by norm_num) hr
    ⟨Phi_mem hr.1.injective, range y, finite_range y, fun t ht hn => hy t ht fun i hi => ?_⟩⟩
  exact hn ⟨i, hi.symm⟩

/-! ## 6. Scaling and the theorem -/

/-- Mirrors on `[-T,T]` and `[-aT,aT]` correspond. -/
theorem isMirror_scale {n : ℕ} {T a : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (ha : 0 < a) (h : IsMirror n T (om x) Ω) :
    IsMirror n (a * T) (om fun i => a * x i) (fun t => Ω (t / a)) := by
  sorry

theorem onlyZero_of_scale {n : ℕ} {T a : ℝ} {x : Fin n → ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (ha : 0 < a) (h : OnlyZeroMirror n (a * T) (om fun i => a * x i)) :
    OnlyZeroMirror n T (om x) := by
  intro Ω hΩ t ht
  have hm : a * t ∈ Icc (-(a * T)) (a * T) := by
    rw [← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left ht.1 ha.le, mul_le_mul_of_nonneg_left ht.2 ha.le⟩
  have := h _ (isMirror_scale hn hT ha hΩ) hm
  simpa [mul_div_cancel_left₀ t ha.ne'] using this

theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : RootVector 1 x) :
    HasNonzeroMirror n 1 (om x) := by
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  exacts [degree_one hx, degree_two hx, degree_three hx]

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧
      ∀ x ∈ U, RootVector 1 x ∧ OnlyZeroMirror 4 1 (om x) := by
  obtain ⟨V, hV, hVo, hτ⟩ := _root_.eventually_nhds_iff.1 prop_5_1
  refine ⟨(fun x i => 64 * x i) ⁻¹' V, hVo.preimage (by fun_prop), ?_, fun x hx => ?_⟩
  · have : (fun i => 64 * (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) i) = tau := by
      funext i; fin_cases i <;> norm_num [tau]
    simpa only [mem_preimage, this] using hτ
  obtain ⟨hr, hz⟩ := hV _ hx
  refine ⟨⟨fun i j h => ?_, fun i => ?_⟩,
    onlyZero_of_scale (a := 64) (by norm_num) one_pos (by norm_num) (by rwa [mul_one])⟩
  · exact lt_of_mul_lt_mul_left (hr.1 h) (by norm_num)
  · have := hr.2 i
    constructor <;> linarith [this.1, this.2]

end Mirror
