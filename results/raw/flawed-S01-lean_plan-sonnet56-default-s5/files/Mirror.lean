/-
Formalisation plan for Theorem 1.1 of
"Mirroring the sign patterns of the derivatives of a polynomial with real roots".

`sorry` marks a proof obligation.  No `axiom` is declared.
Indices are 0-based: the paper's x₁,…,xₙ are `x 0, …, x (n-1)`.
-/
import Mathlib

open Polynomial MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace Mirror

variable {n : ℕ} {T c : ℝ} {x : Fin n → ℝ} {Ω Φ g : ℝ → ℝ}

/-! ## 0. Definitions -/

/-- `n` distinct ordered roots in `(-T, T)`. -/
structure Admissible (T : ℝ) (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo (-T) T

/-- `ω^(s) (t)`, where `ω = ∏ (X - x i)`. -/
def om (x : Fin n → ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  (derivative^[s] (Lagrange.nodal Finset.univ x)).eval t

/-- `Ω^(j)`, one-sided at the endpoints. Meaningful for `j ≤ n - 1` when `Ω` is `Clamped`. -/
def dI (T : ℝ) (Ω : ℝ → ℝ) (j : ℕ) : ℝ → ℝ := iteratedDerivWithin j Ω (Icc (-T) T)

/-- `Ω^(n)`; meaningful only almost everywhere on `[-T, T]`. -/
def dTop (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : ℝ → ℝ := deriv (dI T Ω (n - 1))

/-- `Ω ∈ W^{n,1}(-T,T)` together with the endpoint conditions (1.1). -/
structure Clamped (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T)
  absCont : AbsolutelyContinuousOnInterval (dI T Ω (n - 1)) (-T) T
  left : ∀ j < n, dI T Ω j (-T) = 0
  right : ∀ j < n, dI T Ω j T = 0

/-- Condition (1.2) for `s = 0`, which is also Proposition 2.1 (i). -/
def TopSign (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc (-T) T), 0 ≤ (-1 : ℝ) ^ n * dTop n T Ω t * om x 0 t

/-- A mirror of `ω` on `[-T, T]`. -/
structure IsMirror (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop extends Clamped n T Ω where
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * dI T Ω (n - s) t * om x s t
  sign0 : TopSign T x Ω

/-- "The only mirror is 0". Values of `Ω` outside `[-T,T]` are irrelevant. -/
def OnlyZero (T : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ Ω, IsMirror T x Ω → EqOn Ω 0 (Icc (-T) T)

def HasNonzeroMirror (T : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ Ω, IsMirror T x Ω ∧ ∃ t ∈ Icc (-T) T, Ω t ≠ 0

/-- `(c - t)₊^k`, with the paper's convention for `k = 0`. -/
def trunc (k : ℕ) (c t : ℝ) : ℝ := if t < c then (c - t) ^ k else 0

/-- The space `S_ω` of (2.1). -/
def S (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ j < n, f = fun t => t ^ j} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ om x s c = 0 ∧ f = trunc (s - 1) c})

structure IsCertificate (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ S x
  pos : {t ∈ Icc (-T) T | ¬ 0 < Φ t * om x 0 t}.Finite

/-! ## 1. Symmetries -/

theorem isMirror_scale (hc : 0 < c) (hT : 0 < T) (h : IsMirror T x Ω) :
    IsMirror (c * T) (fun i => c * x i) (fun t => Ω (t / c)) := by
  sorry

theorem isMirror_reflect (hT : 0 < T) (h : IsMirror T x Ω) :
    IsMirror T (fun i => -x i.rev) (fun t => Ω (-t)) := by
  sorry

theorem onlyZero_of_scale (hc : 0 < c) (hT : 0 < T) (h : OnlyZero (c * T) (fun i => c * x i)) :
    OnlyZero T x := by
  intro Ω hΩ t ht
  have := h _ (isMirror_scale hc hT hΩ) (x := c * t)
    ⟨by nlinarith [ht.1], mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  simpa [hc.ne'] using this

/-! ## 2. Linear conditions and certificates -/

/-- Rolle: `ω^(s)` has `n - s` simple zeros in `(-T,T)`. -/
theorem roots_iterate_derivative (hx : Admissible T x) {s : ℕ} (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, Admissible T z ∧
      derivative^[s] (Lagrange.nodal Finset.univ x) =
        C (n.descFactorial s : ℝ) * Lagrange.nodal Finset.univ z := by
  sorry

/-- Between consecutive zeros of `ω^(s+1)` (with `±T` added) lies exactly one zero of `ω^(s)`. -/
theorem interlacing (hx : Admissible T x) {s : ℕ} (hs : s < n) {a b : ℝ}
    (hab : a < b) (ha : a = -T ∨ om x (s + 1) a = 0) (hb : b = T ∨ om x (s + 1) b = 0)
    (hgap : ∀ t ∈ Ioo a b, om x (s + 1) t ≠ 0) :
    ∃! z, z ∈ Ioo a b ∧ om x s z = 0 := by
  sorry

/-- The iterated primitive `∫_{-T}^t (t-y)^(k-1)/(k-1)! g(y) dy`, for `k ≥ 1`. -/
def prim (T : ℝ) (k : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-T)..t, (t - y) ^ (k - 1) / ((k - 1).factorial : ℝ) * g y

theorem Clamped.integrable_dTop (hn : 1 ≤ n) (hT : 0 < T) (h : Clamped n T Ω) :
    IntervalIntegrable (dTop n T Ω) volume (-T) T := by
  sorry

/-- Taylor with integral remainder, the content of (2.2). -/
theorem Clamped.dI_eq_prim (hn : 1 ≤ n) (hT : 0 < T) (h : Clamped n T Ω)
    {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    EqOn (dI T Ω (n - s)) (prim T s (dTop n T Ω)) (Icc (-T) T) := by
  sorry

/-- Converse constructor: an `L¹` function with vanishing moments is `Ω^(n)` of a clamped `Ω`. -/
theorem clamped_prim (hn : 1 ≤ n) (hT : 0 < T)
    (hg : IntervalIntegrable g volume (-T) T)
    (hmom : ∀ j < n, ∫ y in (-T)..T, y ^ j * g y = 0) :
    Clamped n T (prim T n g) ∧
      dTop n T (prim T n g) =ᵐ[volume.restrict (Icc (-T) T)] g := by
  sorry

/-- Proposition 2.1. -/
theorem isMirror_iff (hn : 1 ≤ n) (hT : 0 < T) (hx : Admissible T x) (hΩ : Clamped n T Ω) :
    IsMirror T x Ω ↔
      TopSign T x Ω ∧
      ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, om x s c = 0 → dI T Ω (n - s) c = 0 := by
  sorry

/-- Lemma 2.2. -/
theorem integral_S_mul_dTop (hn : 1 ≤ n) (hT : 0 < T) (hx : Admissible T x)
    (h : IsMirror T x Ω) (hΦ : Φ ∈ S x) :
    IntervalIntegrable (fun t => Φ t * dTop n T Ω t) volume (-T) T ∧
      ∫ t in (-T)..T, Φ t * dTop n T Ω t = 0 := by
  sorry

/-- A clamped function with `Ω^(n) = 0` a.e. vanishes. -/
theorem Clamped.eq_zero_of_dTop (hn : 1 ≤ n) (hT : 0 < T) (h : Clamped n T Ω)
    (h0 : dTop n T Ω =ᵐ[volume.restrict (Icc (-T) T)] 0) : EqOn Ω 0 (Icc (-T) T) := by
  sorry

/-- Corollary 2.3. -/
theorem onlyZero_of_certificate (hn : 1 ≤ n) (hT : 0 < T) (hx : Admissible T x)
    (hΦ : IsCertificate T x Φ) : OnlyZero T x := by
  sorry

/-! ## 3. Degrees one, two and three -/

/-- The hat function `H_{a,b,c}`. -/
def hat (a b c t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (∫ t, hat a b c t) = (c - a) / 2 ∧
    (∫ t, t * hat a b c t) = (a + b + c) * (c - a) / 6 := by
  sorry

theorem deg1 (x : Fin 1 → ℝ) (hx : Admissible 1 x) : HasNonzeroMirror 1 x := by
  -- witness: Ω = hat (-1) (x 0) 1
  sorry

/-- `Ω'` in degree two. -/
def u₂ (x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  let μ := (x 0 + x 1) / 2
  2 / (μ + 1) * hat (-1) (x 0) μ t - 2 / (1 - μ) * hat μ (x 1) 1 t

theorem deg2 (x : Fin 2 → ℝ) (hx : Admissible 1 x) : HasNonzeroMirror 1 x := by
  -- witness: Ω t = ∫ y in (-1)..t, u₂ x y
  sorry

def mean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The zeros `m₁ = μ - σ`, `m₂ = μ + σ` of `ω'` in degree three. -/
theorem cubic_critical (x : Fin 3 → ℝ) (hx : Admissible 1 x) :
    ∃ σ > 0, (∀ t, om x 1 t = 3 * (t - (mean x - σ)) * (t - (mean x + σ))) ∧
      x 0 < mean x - σ ∧ mean x - σ < x 1 ∧ x 1 < mean x + σ ∧ mean x + σ < x 2 := by
  sorry

/-- What is required of `v = Ω''`: (3.3), (3.4) and the monotonicity pattern. -/
structure Profile (x : Fin 3 → ℝ) (m₁ m₂ : ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzOnWith K v (Icc (-1) 1)
  zeros : v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0
  int_left : ∫ t in (-1)..(mean x), v t = 0
  int_right : ∫ t in (mean x)..1, v t = 0
  moment : ∫ t in (-1)..1, (t - mean x) * v t = 0
  mono₀ : MonotoneOn v (Icc (-1) (x 0))
  anti₁ : AntitoneOn v (Icc (x 0) (x 1))
  mono₂ : MonotoneOn v (Icc (x 1) (x 2))
  anti₃ : AntitoneOn v (Icc (x 2) 1)
  ne : ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0

theorem mirror_of_profile (x : Fin 3 → ℝ) (hx : Admissible 1 x) {σ : ℝ} (hσ : 0 < σ)
    (hω : ∀ t, om x 1 t = 3 * (t - (mean x - σ)) * (t - (mean x + σ)))
    {v : ℝ → ℝ} (hv : Profile x (mean x - σ) (mean x + σ) v) :
    HasNonzeroMirror 1 x := by
  -- witness: Ω t = ∫ y in (-1)..t, (t - y) * v y
  sorry

/-- The convex class `𝔅`. -/
structure Bump (m₁ z m₂ : ℝ) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzOnWith K B (Icc (-1) 1)
  nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ B t
  zero : ∀ t ∈ Icc (-1 : ℝ) 1, t ∉ Ioo m₁ m₂ → B t = 0
  mono : MonotoneOn B (Icc m₁ z)
  anti : AntitoneOn B (Icc z m₂)
  ne : ∃ t ∈ Ioo m₁ m₂, 0 < B t

/-- The kernel `k` of the functional `M B = ∫_{m₁}^{m₂} k B`. -/
def kern (μ d₁ d₃ t : ℝ) : ℝ := if t < μ then -d₁ + (μ - t) else d₃ - (t - μ)

/-- The two test bumps and the intermediate value argument. -/
theorem exists_bump_moment_zero {μ σ z d₁ d₃ : ℝ}
    (h₁ : -1 < μ - σ) (h₂ : μ + σ < 1) (hz : μ ≤ z) (hz' : z < μ + σ)
    (hσ : σ < d₃) (hd : d₃ < d₁) :
    ∃ B, Bump (μ - σ) z (μ + σ) B ∧ ∫ t in (μ - σ)..(μ + σ), kern μ d₁ d₃ t * B t = 0 := by
  sorry

/-- Assembles `v_B = p B₁ - B + q B₃`. -/
theorem exists_profile (x : Fin 3 → ℝ) (hx : Admissible 1 x) (hμ : mean x ≤ x 1) {σ : ℝ}
    (hσ : 0 < σ) (h0 : x 0 < mean x - σ) (h1 : mean x - σ < x 1)
    (h2 : x 1 < mean x + σ) (h3 : mean x + σ < x 2) :
    ∃ v, Profile x (mean x - σ) (mean x + σ) v := by
  sorry

theorem deg3_half (x : Fin 3 → ℝ) (hx : Admissible 1 x) (hμ : mean x ≤ x 1) :
    HasNonzeroMirror 1 x := by
  obtain ⟨σ, hσ, hω, h0, h1, h2, h3⟩ := cubic_critical x hx
  obtain ⟨v, hv⟩ := exists_profile x hx hμ hσ h0 h1 h2 h3
  exact mirror_of_profile x hx hσ hω hv

theorem deg3 (x : Fin 3 → ℝ) (hx : Admissible 1 x) : HasNonzeroMirror 1 x := by
  rcases le_total (mean x) (x 1) with h | h
  · exact deg3_half x hx h
  set y : Fin 3 → ℝ := fun i => -x i.rev with hydef
  have hy : Admissible 1 y := by
    refine ⟨fun i j hij => neg_lt_neg (hx.strictMono (Fin.rev_lt_rev.2 hij)), fun i => ?_⟩
    exact ⟨neg_lt_neg (hx.mem _).2, by have := (hx.mem i.rev).1; simp only [hydef]; linarith⟩
  have hym : mean y ≤ y 1 := by
    have e : mean y = -mean x := by
      simp [mean, hydef, Fin.sum_univ_three, show (2 : Fin 3).rev = 0 from rfl,
        show (1 : Fin 3).rev = 1 from rfl, show (0 : Fin 3).rev = 2 from rfl]
      ring
    have e1 : y 1 = -x 1 := rfl
    rw [e, e1]; linarith
  obtain ⟨Ω, hΩ, t, ht, h0⟩ := deg3_half y hy hym
  refine ⟨fun t => Ω (-t), ?_, -t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using h0⟩
  have := isMirror_reflect one_pos hΩ
  simpa [hydef] using this

theorem theorem_1_1a (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible 1 x) :
    HasNonzeroMirror 1 x := by
  interval_cases n
  exacts [deg1 x hx, deg2 x hx, deg3 x hx]

/-! ## 4. The degree four certificate on `[-64, 64]` (fully proved) -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

def κ : ℝ := 171393 / 40

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

def pos (u : ℝ) : ℝ := max u 0

/-- (5.1); `Ψ 0 21` is `Φ₀` of (4.3). -/
def Ψ (μ σ t : ℝ) : ℝ :=
  q t + 1440 * pos (μ + σ - t) - κ * pos (μ - σ - t) + 249 * pos (μ - t) ^ 2

def Φ₀ : ℝ → ℝ := Ψ 0 21

theorem om_four (y : Fin 4 → ℝ) (t : ℝ) :
    om y 0 t = (t - y 0) * (t - y 1) * (t - y 2) * (t - y 3) := by
  simp [om, Lagrange.nodal, Fin.prod_univ_four, eval_mul]

theorem om_tau (t : ℝ) : om τ 0 t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
  rw [om_four]; simp [τ]

/-- (4.4) -/
theorem Φ₀_pieces (t : ℝ) :
    (t ≤ -21 → Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (-21 ≤ t → t ≤ 0 → Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (0 ≤ t → t ≤ 21 → Φ₀ t = (t - 11) * (t - 15) * (t - 77)) ∧
    (21 ≤ t → Φ₀ t = q t) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩ <;>
    simp only [Φ₀, Ψ, pos, q, κ, zero_add, zero_sub]
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- Proposition 4.1, positivity. -/
theorem Φ₀_mul_om_pos (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64)
    (h : t ≠ -61 ∧ t ≠ 11 ∧ t ≠ 15 ∧ t ≠ 35) : 0 < Φ₀ t * om τ 0 t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := Φ₀_pieces t
  have s : ∀ a : ℝ, t ≠ a → 0 < (t - a) ^ 2 := fun a ha => by
    have := sub_ne_zero.2 ha; positivity
  have s1 : 0 < (t + 61) ^ 2 := by simpa using s (-61) h1
  rw [om_tau]
  rcases le_or_gt t (-21) with a | a
  · rw [p1 a]
    have hneg : (t + 64) * (t + 21) - 3087 / 40 < 0 := by nlinarith [ht.1]
    have hr : (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    nlinarith [mul_pos s1 (mul_pos_of_neg_of_neg hneg hr)]
  rcases le_or_gt t 0 with b | b
  · rw [p2 a.le b]
    have hc : t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 < 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t + 21) b]
    have hw : (t + 61) * (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)) (by linarith)
    exact mul_pos_of_neg_of_neg hc hw
  rcases le_or_gt t 21 with d | d
  · rw [p3 b.le d]
    have hr : 0 < (t - 77) * (t - 35) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have := mul_pos (mul_pos (s 11 h2) (s 15 h3)) (mul_pos hr (by linarith : 0 < t + 61))
    nlinarith
  · rw [p4 d.le]; unfold q
    have hr : 0 < (t + 61) * (t - 11) * (t - 15) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have := mul_pos (mul_pos (s 35 h4) (by positivity : 0 < (t - 34) ^ 2 + 71)) hr
    nlinarith

/-! ## 5. Stability

The paper takes `Φ_y = Ψ_y`. That is false (`paper_choice_not_certificate`): `Ψ_y` does not
vanish at the moved roots. The repair adds the cubic interpolating `-Ψ_y` at the roots. -/

def μ (y : Fin 4 → ℝ) : ℝ := mean y

def σ (y : Fin 4 → ℝ) : ℝ := √((∑ i, (y i - μ y) ^ 2) / 12)

def Ψy (y : Fin 4 → ℝ) : ℝ → ℝ := Ψ (μ y) (σ y)

def L (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate Finset.univ y (fun i => -Ψy y (y i))

/-- The corrected certificate. -/
def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψy y t + (L y).eval t

theorem σ_tau : σ τ = 21 := by
  have h : μ τ = 0 := by norm_num [μ, mean, τ, Fin.sum_univ_four]
  rw [σ, h]
  have : (∑ i, (τ i - 0) ^ 2) / 12 = (21 : ℝ) ^ 2 := by norm_num [τ, Fin.sum_univ_four]
  rw [this, Real.sqrt_sq (by norm_num)]

/-- Refutation of the step "we take Φ_y = Ψ_y" in the proof of Proposition 5.1. -/
theorem paper_choice_not_certificate (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ¬ IsCertificate 64 ![-61, 11, 15, 35 + h] (Ψy ![-61, 11, 15, 35 + h]) := by
  intro hc
  set y : Fin 4 → ℝ := ![-61, 11, 15, 35 + h] with hy
  have hμ : μ y = h / 4 := by simp [μ, mean, hy, Fin.sum_univ_four]; ring
  have hσ0 : 0 ≤ σ y := Real.sqrt_nonneg _
  have hσ : σ y ≤ 22 := by
    rw [σ, Real.sqrt_le_left (by norm_num), hμ]
    simp [hy, Fin.sum_univ_four]
    nlinarith
  apply (Ioo_infinite (show (35 : ℝ) < 35 + h by linarith)) (hc.pos.subset _)
  intro t ht
  obtain ⟨a, b⟩ := ht
  refine ⟨⟨by linarith, by linarith⟩, not_lt.2 (le_of_lt ?_)⟩
  have hΨ : Ψy y t = q t := by
    simp only [Ψy, Ψ, pos]
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hq : 0 < q t := mul_pos (by linarith) (by positivity)
  have hw : om y 0 t < 0 := by
    rw [om_four]
    simp only [hy, Matrix.cons_val]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [hΨ]; exact mul_neg_of_pos_of_neg hq hw

theorem Φy_vanishes {y : Fin 4 → ℝ} (hy : StrictMono y) (i : Fin 4) : Φy y (y i) = 0 := by
  have h : (L y).eval (y i) = -Ψy y (y i) :=
    Lagrange.eval_interpolate_at_node _ hy.injective.injOn (Finset.mem_univ i)
  simp [Φy, h]

/-- `ω''' ∝ t - μ` and `ω'' ∝ (t - μ)² - σ²`, so (4.2) lies in `S_ω`; `L y` has degree ≤ 3. -/
theorem Φy_mem_S {y : Fin 4 → ℝ} (hy : StrictMono y) : Φy y ∈ S y := by
  sorry

theorem admissible_eventually : ∀ᶠ y in 𝓝 τ, Admissible 64 y := by
  sorry

/-- `Φ_y - Φ₀ → 0` uniformly; uses `L y → 0` because `Ψ_y (y i) → Φ₀ (τ i) = 0`. -/
theorem Φy_tendstoUniformly :
    TendstoUniformlyOn Φy Φ₀ (𝓝 τ) (Icc (-64) 64) := by
  sorry

/-- On `[τ i - δ, τ i + δ]`, `Φ_y` and `ω_y` are strictly monotone in the same direction
and both vanish at `y i`. Uses (4.5) and convergence of derivatives. -/
theorem sign_near_roots :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝 τ, ∀ i, ∀ t ∈ Icc (τ i - δ) (τ i + δ),
      t ≠ y i → 0 < Φy y t * om y 0 t := by
  sorry

/-- Compactness, away from the roots: from `Φ₀_mul_om_pos` and uniform convergence. -/
theorem sign_away_roots {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 τ, ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, δ ≤ |t - τ i|) → 0 < Φy y t * om y 0 t := by
  sorry

/-- Proposition 5.1 (corrected proof). -/
theorem certificate_eventually : ∀ᶠ y in 𝓝 τ, Admissible 64 y ∧ IsCertificate 64 y (Φy y) := by
  obtain ⟨δ, hδ, hnear⟩ := sign_near_roots
  filter_upwards [admissible_eventually, hnear, sign_away_roots hδ.1] with y hy h1 h2
  refine ⟨hy, Φy_mem_S hy.strictMono, (finite_range y).subset fun t ⟨ht, hbad⟩ => ?_⟩
  by_contra hne
  apply hbad
  by_cases h : ∀ i, δ ≤ |t - τ i|
  · exact h2 t ht h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have := abs_lt.1 hi
    exact h1 i t ⟨by linarith, by linarith⟩ fun e => hne ⟨i, e.symm⟩

theorem theorem_1_1b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧
      ∀ x ∈ U, Admissible 1 x ∧ OnlyZero 1 x := by
  obtain ⟨V, hV, hVo, hτ⟩ := eventually_nhds_iff.1 certificate_eventually
  refine ⟨(fun x i => 64 * x i) ⁻¹' V, hVo.preimage (by fun_prop), ?_, fun x hx => ?_⟩
  · have : (fun i => 64 * (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) i) = τ := by
      funext i; fin_cases i <;> norm_num [τ]
    simpa [this] using hτ
  obtain ⟨had, hcert⟩ := hV _ hx
  refine ⟨⟨fun i j h => ?_, fun i => ?_⟩, ?_⟩
  · have := had.strictMono h; simp only at this; linarith
  · have := had.mem i; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · apply onlyZero_of_scale (c := 64) (by norm_num) one_pos
    simpa using onlyZero_of_certificate (by norm_num) (by norm_num) had hcert

end Mirror

#print axioms Mirror.theorem_1_1a
#print axioms Mirror.theorem_1_1b
#print axioms Mirror.Φ₀_mul_om_pos
#print axioms Mirror.paper_choice_not_certificate
