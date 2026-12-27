import Mathlib

/-!
# Theorem 1.1 of "Mirroring the sign patterns of the derivatives of a polynomial with real roots"

Blueprint. `sorry` marks work still to be done. No new axioms are introduced.
-/

open Polynomial Set MeasureTheory Filter Topology

namespace Mirror

/-! ## §0. Definitions -/

/-- `(X - x₀) ⋯ (X - xₙ₋₁)`. -/
noncomputable def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Strictly increasing roots in `(a, b)`. -/
structure Admissible {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo a b

/-- `Ω^(j)` on `[a, b]`, one-sided at the endpoints. -/
noncomputable def D (a b : ℝ) (Ω : ℝ → ℝ) (j : ℕ) : ℝ → ℝ := iteratedDerivWithin j Ω (Icc a b)

/-- `Ω^(n)`; only meaningful almost everywhere. -/
noncomputable def topD (a b : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := deriv (D a b Ω (n - 1))

/-- `Ω ∈ W^{n,1}(a,b)` satisfies (1.1) and (1.2), where `n = deg ω`. -/
structure IsMirror (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ (ω.natDegree - 1 : ℕ) Ω (Icc a b)
  ac : AbsolutelyContinuousOnInterval (D a b Ω (ω.natDegree - 1)) a b
  left : ∀ j < ω.natDegree, D a b Ω j a = 0
  right : ∀ j < ω.natDegree, D a b Ω j b = 0
  sign_top : ∀ᵐ x ∂volume.restrict (Icc a b),
    0 ≤ (-1 : ℝ) ^ ω.natDegree * topD a b ω.natDegree Ω x * ω.eval x
  sign : ∀ s, 1 ≤ s → s ≤ ω.natDegree → ∀ x ∈ Icc a b,
    0 ≤ (-1 : ℝ) ^ (ω.natDegree - s) * D a b Ω (ω.natDegree - s) x * (derivative^[s] ω).eval x

def HasNonzeroMirror (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ Ω, IsMirror a b ω Ω ∧ ∃ x ∈ Icc a b, Ω x ≠ 0

def OnlyZeroMirror (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∀ Ω, IsMirror a b ω Ω → EqOn Ω 0 (Icc a b)

/-- `(c - x)₊^k`, with the paper's convention for `k = 0`. -/
noncomputable def truncPow (k : ℕ) (c x : ℝ) : ℝ := if x < c then (c - x) ^ k else 0

/-- The space `S_ω` of (2.1). -/
noncomputable def S (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < ω.natDegree, f = fun x => x ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s < ω.natDegree ∧ (derivative^[s] ω).IsRoot c ∧ f = truncPow (s - 1) c})

structure IsCertificate (a b : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ S ω
  pos : {x ∈ Icc a b | ¬ 0 < Φ x * ω.eval x}.Finite

lemma natDegree_omega {n : ℕ} (x : Fin n → ℝ) : (omega x).natDegree = n := by
  simp [omega, natDegree_finsetProd_X_sub_C_eq_card]

/-! ## §2. Linear conditions and certificates (on a general interval `[a, b]`) -/

section Section2
variable {a b : ℝ} {n : ℕ} {x : Fin n → ℝ}

/-- Rolle: `ω^(s)` has `n - s` distinct roots in `(a, b)`. -/
theorem rolle_roots (hx : Admissible a b x) {s : ℕ} (hs : s < n) :
    ∃ z : Fin (n - s) → ℝ, Admissible a b z ∧
      derivative^[s] (omega x) = C (n.descFactorial s : ℝ) * omega z := by
  sorry

/-- Interlacing of the roots of a real-rooted polynomial and of its derivative. -/
theorem interlace {m : ℕ} {z : Fin (m + 1) → ℝ} {w : Fin m → ℝ} {c : ℝ}
    (hz : StrictMono z) (hw : StrictMono w) (h : derivative (omega z) = C c * omega w)
    (i : Fin m) : z i.castSucc < w i ∧ w i < z i.succ := by
  sorry

/-- Proposition 2.1. -/
theorem prop_2_1 (hab : a < b) (hn : 1 ≤ n) (hx : Admissible a b x) (Ω : ℝ → ℝ)
    (hsmooth : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b))
    (hac : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b)
    (hl : ∀ j < n, D a b Ω j a = 0) (hr : ∀ j < n, D a b Ω j b = 0) :
    IsMirror a b (omega x) Ω ↔
      (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1 : ℝ) ^ n * topD a b n Ω t * (omega x).eval t) ∧
      (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (omega x)).IsRoot c → D a b Ω (n - s) c = 0) := by
  sorry

/-- Formula (2.2). -/
theorem moment_identity (hab : a < b) (Ω : ℝ → ℝ)
    (hsmooth : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b))
    (hac : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b)
    (hl : ∀ j < n, D a b Ω j a = 0) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ t in a..b, truncPow (s - 1) c t * topD a b n Ω t = (s - 1).factorial * D a b Ω (n - s) c := by
  sorry

/-- Lemma 2.2. Integrability is part of the statement so that span induction goes through. -/
theorem lemma_2_2 (hab : a < b) (hn : 1 ≤ n) (hx : Admissible a b x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror a b (omega x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S (omega x)) :
    IntervalIntegrable (fun t => Φ t * topD a b n Ω t) volume a b ∧
      ∫ t in a..b, Φ t * topD a b n Ω t = 0 := by
  sorry

/-- The last step of Corollary 2.3. -/
theorem eq_zero_of_topD_ae_zero (hab : a < b) (hn : 1 ≤ n) (Ω : ℝ → ℝ)
    (hsmooth : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b))
    (hac : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b)
    (hl : ∀ j < n, D a b Ω j a = 0) (h0 : ∀ᵐ t ∂volume.restrict (Icc a b), topD a b n Ω t = 0) :
    EqOn Ω 0 (Icc a b) := by
  sorry

/-- Corollary 2.3. -/
theorem cor_2_3 (hab : a < b) (hn : 1 ≤ n) (hx : Admissible a b x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate a b (omega x) Φ) : OnlyZeroMirror a b (omega x) := by
  sorry

end Section2

/-- The scaling remark of the introduction, in the direction needed for part (b). -/
theorem onlyZero_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ)
    (h : OnlyZeroMirror (-T) T (omega fun i => T * x i)) : OnlyZeroMirror (-1) 1 (omega x) := by
  sorry

/-! ## §3. Degrees one, two and three -/

noncomputable def hat (a b c t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

theorem degree_one (x : Fin 1 → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 (omega x) := by
  -- witness: `hat (-1) (x 0) 1`
  sorry

theorem degree_two (x : Fin 2 → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 (omega x) := by
  -- witness: `fun t => ∫ y in -1..t, u y`, `u` the difference of two normalised hats
  sorry

/-- Reflection `x ↦ -x` (with the order of the roots reversed). -/
theorem reflect {n : ℕ} (x : Fin n → ℝ)
    (h : HasNonzeroMirror (-1) 1 (omega fun i => -x i.rev)) :
    HasNonzeroMirror (-1) 1 (omega x) := by
  sorry

/-- The function `v = Ω''` of the degree-three construction. -/
structure Good (x : Fin 3 → ℝ) (μ m₁ m₂ : ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzOnWith K v (Icc (-1) 1)
  zeros : v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0
  int_left : ∫ t in (-1)..μ, v t = 0
  int_right : ∫ t in μ..1, v t = 0
  moment : ∫ t in (-1)..1, (t - μ) * v t = 0
  mono₀ : MonotoneOn v (Icc (-1) (x 0))
  anti₁ : AntitoneOn v (Icc (x 0) (x 1))
  mono₂ : MonotoneOn v (Icc (x 1) (x 2))
  anti₃ : AntitoneOn v (Icc (x 2) 1)
  nonzero : ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0

/-- The convex set `𝓑`. -/
structure Bump (m₁ x₂ m₂ : ℝ) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzOnWith K B (Icc (-1) 1)
  nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ B t
  supp : ∀ t ∈ Icc (-1 : ℝ) 1, t ∉ Ioo m₁ m₂ → B t = 0
  mono : MonotoneOn B (Icc m₁ x₂)
  anti : AntitoneOn B (Icc x₂ m₂)
  nonzero : ∃ t ∈ Icc (-1 : ℝ) 1, B t ≠ 0

/-- The functional `M(B) = ∫ k B`. -/
noncomputable def M (μ m₁ m₂ d₁ d₃ : ℝ) (B : ℝ → ℝ) : ℝ :=
  (∫ t in m₁..μ, (-d₁ + (μ - t)) * B t) + ∫ t in μ..m₂, (d₃ - (t - μ)) * B t

/-- `M` takes both signs on `𝓑`. -/
theorem M_pos {m₁ x₂ m₂ μ σ d₁ d₃ : ℝ} (h1 : m₁ = μ - σ) (h2 : m₂ = μ + σ) (hσ : 0 < σ)
    (hm : -1 < m₁ ∧ m₂ < 1) (hx : μ ≤ x₂ ∧ m₁ < x₂ ∧ x₂ < m₂) (hd : σ < d₃ ∧ d₃ < d₁) :
    ∃ B, Bump m₁ x₂ m₂ B ∧ 0 < M μ m₁ m₂ d₁ d₃ B := by
  sorry

theorem M_neg {m₁ x₂ m₂ μ σ d₁ d₃ : ℝ} (h1 : m₁ = μ - σ) (h2 : m₂ = μ + σ) (hσ : 0 < σ)
    (hm : -1 < m₁ ∧ m₂ < 1) (hx : μ ≤ x₂ ∧ m₁ < x₂ ∧ x₂ < m₂) (hd : σ < d₃ ∧ d₃ < d₁) :
    ∃ B, Bump m₁ x₂ m₂ B ∧ M μ m₁ m₂ d₁ d₃ B < 0 := by
  sorry

theorem exists_good (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x) {μ m₁ m₂ : ℝ}
    (hμ : μ = (x 0 + x 1 + x 2) / 3) (h2 : μ ≤ x 1) (hm : m₁ < m₂)
    (hω : derivative (omega x) = C 3 * ((X - C m₁) * (X - C m₂))) :
    ∃ v, Good x μ m₁ m₂ v := by
  sorry

theorem mirror_of_good (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x) {μ m₁ m₂ : ℝ}
    (hμ : μ = (x 0 + x 1 + x 2) / 3) (hm : m₁ < m₂)
    (hω : derivative (omega x) = C 3 * ((X - C m₁) * (X - C m₂))) {v : ℝ → ℝ}
    (hv : Good x μ m₁ m₂ v) : HasNonzeroMirror (-1) 1 (omega x) := by
  -- witness: `fun t => ∫ y in -1..t, (t - y) * v y`
  sorry

/-- Degree three when the middle root is at least the mean of the roots. -/
theorem degree_three_aux (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x)
    (h : (x 0 + x 1 + x 2) / 3 ≤ x 1) : HasNonzeroMirror (-1) 1 (omega x) := by
  obtain ⟨m, hm, hω⟩ := rolle_roots hx (s := 1) (by norm_num)
  have hω' : derivative (omega x) = C 3 * ((X - C (m 0)) * (X - C (m 1))) := by
    simpa [omega, Fin.prod_univ_two, Nat.descFactorial] using hω
  have h01 : m 0 < m 1 := hm.strictMono (show (0 : Fin 2) < 1 by decide)
  obtain ⟨v, hv⟩ := exists_good x hx rfl h h01 hω'
  exact mirror_of_good x hx rfl h01 hω' hv

theorem degree_three (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 (omega x) := by
  by_cases h : (x 0 + x 1 + x 2) / 3 ≤ x 1
  · exact degree_three_aux x hx h
  · apply reflect
    refine degree_three_aux _ ⟨fun i j hij => ?_, fun i => ?_⟩ ?_
    · exact neg_lt_neg (hx.strictMono (Fin.rev_lt_rev.2 hij))
    · have := hx.mem i.rev
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · have e0 : (0 : Fin 3).rev = 2 := rfl
      have e1 : (1 : Fin 3).rev = 1 := rfl
      have e2 : (2 : Fin 3).rev = 0 := rfl
      simp only [e0, e1, e2]
      linarith [not_le.1 h]

theorem theorem_1_1_a {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : Admissible (-1) 1 x) : HasNonzeroMirror (-1) 1 (omega x) := by
  interval_cases n
  · exact degree_one x hx
  · exact degree_two x hx
  · exact degree_three x hx

/-! ## §4. The certificate at (-61, 11, 15, 35) on [-64, 64] -/

noncomputable def κ : ℝ := 171393 / 40
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- The three truncated powers of (4.3)/(5.1). -/
noncomputable def br (μ σ t : ℝ) : ℝ :=
  1440 * truncPow 1 (μ + σ) t - κ * truncPow 1 (μ - σ) t + 249 * truncPow 2 μ t

noncomputable def Φ₀ (t : ℝ) : ℝ := q t + br 0 21 t

lemma truncPow_eq_max {k : ℕ} (hk : k ≠ 0) (c t : ℝ) : truncPow k c t = (max (c - t) 0) ^ k := by
  unfold truncPow
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), zero_pow hk]

/-- (4.4) and the sign statement of Proposition 4.1. -/
theorem prop_4_1 (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (hne : ∀ i, t ≠ τ i) :
    0 < Φ₀ t * (omega τ).eval t := by
  have h0 : t + 61 ≠ 0 := fun h => hne 0 (by simp [τ]; linarith)
  have h1 : t - 11 ≠ 0 := fun h => hne 1 (by simp [τ]; linarith)
  have h2 : t - 15 ≠ 0 := fun h => hne 2 (by simp [τ]; linarith)
  have h3 : t - 35 ≠ 0 := fun h => hne 3 (by simp [τ]; linarith)
  have hω : (omega τ).eval t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
    simp [omega, Fin.prod_univ_four, τ, eval_prod]
  rw [hω]
  obtain ⟨hl, hu⟩ := ht
  unfold Φ₀ br q truncPow κ
  rcases lt_or_ge t (-21) with A | A
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
    have e : (t - 35) * ((t - 34) ^ 2 + 71) + (1440 * (0 + 21 - t) ^ 1
        - 171393 / 40 * (0 - 21 - t) ^ 1 + 249 * (0 - t) ^ 2)
        = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by ring
    rw [e]
    have n1 : (t + 64) * (t + 21) - 3087 / 40 < 0 := by nlinarith
    have n2 : (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    have := mul_pos (mul_self_pos.2 h0) (mul_pos_of_neg_of_neg n1 n2)
    linear_combination this
  rcases lt_or_ge t 0 with B | B
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have e : (t - 35) * ((t - 34) ^ 2 + 71) + (1440 * (0 + 21 - t) ^ 1
        - 171393 / 40 * 0 + 249 * (0 - t) ^ 2) = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by ring
    rw [e]
    have n1 : t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 < 0 := by
      nlinarith [mul_nonneg (show 0 ≤ t + 21 by linarith) (show 0 ≤ -t by linarith)]
    have n2 : (t + 61) * (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)) (by linarith)
    exact mul_pos_of_neg_of_neg n1 n2
  rcases lt_or_ge t 21 with E | E
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have e : (t - 35) * ((t - 34) ^ 2 + 71) + (1440 * (0 + 21 - t) ^ 1
        - 171393 / 40 * 0 + 249 * 0) = (t - 11) * (t - 15) * (t - 77) := by ring
    rw [e]
    have n1 : 0 < (t + 61) * ((t - 77) * (t - 35)) :=
      mul_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    have := mul_pos (mul_pos (mul_self_pos.2 h1) (mul_self_pos.2 h2)) n1
    linear_combination this
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have n1 : 0 < ((t - 34) ^ 2 + 71) * ((t + 61) * (t - 11) * (t - 15)) :=
      mul_pos (by positivity) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    have := mul_pos (mul_self_pos.2 h3) n1
    linear_combination this

/-! ## §5. Stability

**Deviation from the paper.** §5 takes `Φ_y = q + br μ_y σ_y`. This is not a certificate, because
it need not vanish at the roots `y i`. -/

noncomputable def μ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def σ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ y) ^ 2) / 12)

/-- The paper's `Ψ_y` of (5.1). -/
noncomputable def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ := q t + br (μ y) (σ y) t

/-- Counterexample to the inference in the proof of Proposition 5.1: translate all roots by `h`. -/
theorem paper_certificate_fails (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1) :
    let y : Fin 4 → ℝ := fun i => τ i + h
    let t := 35 + h / 2
    Ψ y t * (omega y).eval t < 0 := by
  intro y t
  have hμ : μ y = h := by
    simp [μ, y, τ, Fin.sum_univ_four]; ring
  have hσ : σ y = 21 := by
    have : (∑ i, (y i - μ y) ^ 2) / 12 = 21 ^ 2 := by
      rw [hμ]; simp [y, τ, Fin.sum_univ_four]; norm_num
    rw [σ, this, Real.sqrt_sq (by norm_num)]
  have hΨ : Ψ y t = q t := by
    unfold Ψ br truncPow
    rw [hμ, hσ]
    simp only [t]
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    ring
  have hq : 0 < q t := by
    unfold q
    exact mul_pos (by simp only [t]; linarith) (by positivity)
  have hω : (omega y).eval t < 0 := by
    have e : (omega y).eval t = (96 - h / 2) * (24 - h / 2) * (20 - h / 2) * (-(h / 2)) := by
      simp [omega, Fin.prod_univ_four, y, t, τ, eval_prod]; ring
    rw [e]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [hΨ]
  exact mul_neg_of_pos_of_neg hq hω

/-! ### Repair: let the cubic depend on `y` too, so that `Φ_y (y i) = 0` -/

/-- Lagrange basis polynomial for the nodes `y`. -/
noncomputable def lag (y : Fin 4 → ℝ) (i : Fin 4) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (y j)) * C ((y i - y j)⁻¹)

/-- The cubic with `cubic y (y i) = - br (y i)`. It replaces `q`. -/
noncomputable def cubic (y : Fin 4 → ℝ) : ℝ[X] := ∑ i, C (-br (μ y) (σ y) (y i)) * lag y i

noncomputable def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ := (cubic y).eval t + br (μ y) (σ y) t

lemma Φ_root {y : Fin 4 → ℝ} (hy : Function.Injective y) (k : Fin 4) : Φ y (y k) = 0 := by
  have hl : ∀ i, (lag y i).eval (y k) = if i = k then 1 else 0 := by
    intro i
    unfold lag
    rw [eval_prod]
    split_ifs with h
    · subst h
      refine Finset.prod_eq_one fun j hj => ?_
      have : y i - y j ≠ 0 := sub_ne_zero.2 fun e => (Finset.mem_erase.1 hj).1 (hy e).symm
      simp [this]
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ k⟩) (by simp)
  simp [Φ, cubic, eval_finsetSum, hl]

lemma τ_strictMono : StrictMono τ := by
  apply Fin.strictMono_iff_lt_succ.2
  intro i; fin_cases i <;> norm_num [τ]

lemma μ_τ : μ τ = 0 := by norm_num [μ, τ, Fin.sum_univ_four]

lemma σ_τ : σ τ = 21 := by
  have : (∑ i, (τ i - μ τ) ^ 2) / 12 = 21 ^ 2 := by
    rw [μ_τ]; norm_num [τ, Fin.sum_univ_four]
  rw [σ, this, Real.sqrt_sq (by norm_num)]

/-- At `τ` the repaired family is the certificate of §4. -/
lemma Φ_τ : Φ τ = Φ₀ := by
  funext t
  have e : (cubic τ).eval t = q t := by
    have b : ∀ i, -br 0 21 (τ i) = q (τ i) := by
      intro i; fin_cases i <;> norm_num [br, truncPow, q, κ, τ]
    have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    simp only [cubic, μ_τ, σ_τ, b, lag, Fin.sum_univ_four, e0, e1, e2, e3, eval_add, eval_mul,
      eval_C, eval_prod]
    simp [τ, q]
    ring
  simp [Φ, Φ₀, e, μ_τ, σ_τ]

/-- (4.1): the zero of `ω_y'''`. -/
lemma root_third (y : Fin 4 → ℝ) : (derivative^[3] (omega y)).IsRoot (μ y) := by
  have e : derivative^[3] (omega y) = C 24 * X - C (6 * ∑ i, y i) := by
    simp only [omega, Fin.prod_univ_four, Fin.sum_univ_four, Function.iterate_succ,
      Function.iterate_zero, Function.comp_apply, id_eq, derivative_mul, derivative_add,
      derivative_sub, derivative_X, derivative_C, derivative_one, derivative_zero, map_mul,
      map_add, map_ofNat]
    ring
  rw [IsRoot, e, eval_sub, eval_mul, eval_C, eval_X, eval_C, μ]
  ring

/-- (4.1): the zeros of `ω_y''`. -/
lemma root_second (y : Fin 4 → ℝ) (c : ℝ) (hc : (c - μ y) ^ 2 = σ y ^ 2) :
    (derivative^[2] (omega y)).IsRoot c := by
  have hσ : σ y ^ 2 = (∑ i, (y i - μ y) ^ 2) / 12 :=
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  have e : derivative^[2] (omega y) = C 12 * X ^ 2 - C (6 * ∑ i, y i) * X
      + C (2 * (y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3)) := by
    simp only [omega, Fin.prod_univ_four, Fin.sum_univ_four, Function.iterate_succ,
      Function.iterate_zero, Function.comp_apply, id_eq, derivative_mul, derivative_add,
      derivative_sub, derivative_X, derivative_C, derivative_one, derivative_zero, map_mul,
      map_add, map_ofNat]
    ring
  rw [hσ] at hc
  simp only [μ, Fin.sum_univ_four] at hc
  rw [IsRoot, e]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, Fin.sum_univ_four]
  linear_combination 12 * hc

/-- (4.2): `Φ_y ∈ S_{ω_y}`. -/
theorem Φ_mem_S (y : Fin 4 → ℝ) : Φ y ∈ S (omega y) := by
  have hdeg : (omega y).natDegree = 4 := natDegree_omega y
  have r3 := root_third y
  have r2 := root_second y
  have gen : ∀ s c, 1 ≤ s → s < 4 → (derivative^[s] (omega y)).IsRoot c →
      truncPow (s - 1) c ∈ S (omega y) := fun s c h1 h4 hr =>
    Submodule.subset_span (Or.inr ⟨s, c, h1, by rw [hdeg]; exact h4, hr, rfl⟩)
  have hc : (fun t => (cubic y).eval t) ∈ S (omega y) := by
    have hd : (cubic y).natDegree < 4 := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 3) fun i _ => ?_) (by norm_num)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      exact (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)
    have e : (fun t => (cubic y).eval t)
        = ∑ k ∈ Finset.range 4, (cubic y).coeff k • fun t : ℝ => t ^ k := by
      funext t
      simp [eval_eq_sum_range' hd, Finset.sum_apply]
    rw [e]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Or.inl ⟨k, by rw [hdeg]; exact Finset.mem_range.1 hk, rfl⟩
  have e : Φ y = (fun t => (cubic y).eval t) + ((1440 : ℝ) • truncPow 1 (μ y + σ y)
      - κ • truncPow 1 (μ y - σ y) + (249 : ℝ) • truncPow 2 (μ y)) := by
    funext t; simp [Φ, br]
  rw [e]
  refine add_mem hc (add_mem (sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_))
  · exact gen 2 _ (by norm_num) (by norm_num) (r2 _ (by ring))
  · exact gen 2 _ (by norm_num) (by norm_num) (r2 _ (by ring))
  · exact gen 3 _ (by norm_num) (by norm_num) r3

/-! ### Continuity and local behaviour at the roots -/

lemma eventually_injective : ∀ᶠ y in 𝓝 τ, Function.Injective y := by
  have : ∀ᶠ y : Fin 4 → ℝ in 𝓝 τ, ∀ i j, i ≠ j → y i ≠ y j := by
    simp only [eventually_all]
    intro i j hij
    exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds
      (τ_strictMono.injective.ne hij)
  exact this.mono fun y h i j e => by_contra fun ne => h i j ne e

lemma cont_μ : Continuous μ := by unfold μ; fun_prop
lemma cont_σ : Continuous σ := by unfold σ μ; fun_prop

lemma cont_coef (i : Fin 4) : Continuous fun y => -br (μ y) (σ y) (y i) := by
  have := cont_μ
  have := cont_σ
  simp only [br, truncPow_eq_max one_ne_zero, truncPow_eq_max two_ne_zero]
  fun_prop

lemma eval_derivative_cubic (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative (cubic y)).eval t = ∑ i, -br (μ y) (σ y) (y i) *
      ∑ k ∈ Finset.univ.erase i,
        (∏ j ∈ (Finset.univ.erase i).erase k, (t - y j) * (y i - y j)⁻¹) * (y i - y k)⁻¹ := by
  rw [cubic, derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul, eval_mul, eval_C, lag, derivative_prod_finset, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_prod]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by rw [eval_mul, eval_sub, eval_X, eval_C, eval_C]
  · rw [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_C, sub_zero,
      mul_zero, add_zero, one_mul, eval_C]

/-- `cubic y`, its derivative, and hence `Φ` are jointly continuous near `{τ} × ℝ`. -/
lemma cont_cubic (t : ℝ) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => (cubic p.1).eval p.2) (τ, t) ∧
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => (derivative (cubic p.1)).eval p.2) (τ, t) := by
  have hc : ∀ i, ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => -br (μ p.1) (σ p.1) (p.1 i)) (τ, t) :=
    fun i => ((cont_coef i).comp continuous_fst).continuousAt
  have hd : ∀ i j : Fin 4, j ≠ i →
      ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => (p.1 i - p.1 j)⁻¹) (τ, t) := by
    intro i j h
    have c : ∀ k, Continuous fun p : (Fin 4 → ℝ) × ℝ => p.1 k :=
      fun k => (continuous_apply k).comp continuous_fst
    exact ((c i).sub (c j)).continuousAt.inv₀ (sub_ne_zero.2 (τ_strictMono.injective.ne h.symm))
  have hf : ∀ j : Fin 4, ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => p.2 - p.1 j) (τ, t) :=
    fun j => by fun_prop
  constructor
  · simp only [cubic, lag, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine tendsto_finsetSum _ fun i _ => (hc i).mul ?_
    exact tendsto_finsetProd _ fun j hj => (hf j).mul (hd i j (Finset.ne_of_mem_erase hj))
  · simp only [eval_derivative_cubic]
    refine tendsto_finsetSum _ fun i _ => (hc i).mul ?_
    refine tendsto_finsetSum _ fun k hk => Tendsto.mul ?_ (hd i k (Finset.ne_of_mem_erase hk))
    exact tendsto_finsetProd _ fun j hj => (hf j).mul
      (hd i j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)))

lemma cont_Φ (t : ℝ) : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => Φ p.1 p.2) (τ, t) := by
  have := cont_μ
  have := cont_σ
  refine (cont_cubic t).1.add (Continuous.continuousAt ?_)
  simp only [br, truncPow_eq_max one_ne_zero, truncPow_eq_max two_ne_zero]
  fun_prop

lemma cont_omega : Continuous fun p : (Fin 4 → ℝ) × ℝ => (omega p.1).eval p.2 := by
  simp only [omega, eval_prod, eval_sub, eval_X, eval_C]
  fun_prop

lemma cont_omega' : Continuous fun p : (Fin 4 → ℝ) × ℝ => (derivative (omega p.1)).eval p.2 := by
  simp only [omega, derivative_prod_finset, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  fun_prop

/-- `∂Φ/∂t` near the `k`-th root, where no breakpoint interferes. -/
noncomputable def dΦ (k : Fin 4) (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (derivative (cubic y)).eval t - 1440 * (if τ k < 21 then 1 else 0)
    + κ * (if τ k < -21 then 1 else 0) - 498 * truncPow 1 (μ y) t

lemma cont_dΦ (k : Fin 4) (t : ℝ) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => dΦ k p.1 p.2) (τ, t) := by
  have := cont_μ
  refine (((cont_cubic t).2.sub continuousAt_const).add continuousAt_const).sub
    (Continuous.continuousAt ?_)
  simp only [truncPow_eq_max one_ne_zero]
  fun_prop

lemma hasDerivAt_trunc1 {c t : ℝ} (h : t ≠ c) :
    HasDerivAt (truncPow 1 c) (if t < c then -1 else 0) t := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h]
    refine ((hasDerivAt_id t).const_sub c).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s (hs : s < c)
    simp [truncPow, hs]
  · rw [ite_eq_right h.not_gt]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s (hs : c < s)
    simp [truncPow, hs.not_gt]

lemma hasDerivAt_trunc2 (c t : ℝ) : HasDerivAt (truncPow 2 c) (-2 * truncPow 1 c t) t := by
  have key : HasDerivAt (fun s => (max (c - s) 0) ^ 2) (-2 * max (c - t) 0) t := by
    rcases lt_trichotomy t c with h | h | h
    · have := ((hasDerivAt_id t).const_sub c).pow 2
      refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [max_eq_left (by linarith)]; simp
      · filter_upwards [Iio_mem_nhds h] with s (hs : s < c)
        simp [max_eq_left (by linarith : (0 : ℝ) ≤ c - s)]
    · subst h
      simp only [sub_self, max_self, mul_zero]
      rw [hasDerivAt_iff_isLittleO]
      simp only [sub_self, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      refine Asymptotics.IsBigO.trans_isLittleO
        (g := fun s : ℝ => ‖s - t‖ ^ 2) (Asymptotics.isBigO_of_le _ fun s => ?_)
        (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)
      rw [norm_pow, norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
    · refine ((hasDerivAt_const t (0 : ℝ)).congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [max_eq_right (by linarith)]; simp
      · filter_upwards [Ioi_mem_nhds h] with s (hs : c < s)
        simp [max_eq_right (by linarith : c - s ≤ 0)]
  rw [truncPow_eq_max one_ne_zero, pow_one]
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun s => truncPow_eq_max two_ne_zero c s)

/-- Near the `k`-th root both breakpoints `μ ± σ` stay on the same side. -/
lemma side (k : Fin 4) {d : ℝ} (hd : d = 21 ∨ d = -21) :
    ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (τ, τ k), ∀ c : (Fin 4 → ℝ) → ℝ, c = (fun y => μ y + σ y) ∧ d = 21
      ∨ c = (fun y => μ y - σ y) ∧ d = -21 → p.2 ≠ c p.1 ∧ (p.2 < c p.1 ↔ τ k < d) := by
  have key : ∀ c : (Fin 4 → ℝ) → ℝ, Continuous c → c τ = d →
      ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (τ, τ k), p.2 ≠ c p.1 ∧ (p.2 < c p.1 ↔ τ k < d) := by
    intro c hc he
    have hne : τ k ≠ d := by
      rcases hd with rfl | rfl <;> fin_cases k <;> norm_num [τ]
    have h1 : Continuous fun p : (Fin 4 → ℝ) × ℝ => c p.1 := hc.comp continuous_fst
    rcases lt_or_gt_of_ne hne with h | h
    · have := (isOpen_lt continuous_snd h1).mem_nhds (x := (τ, τ k)) (by simpa [he])
      filter_upwards [this] with p hp
      exact ⟨ne_of_lt hp, iff_of_true hp h⟩
    · have := (isOpen_lt h1 continuous_snd).mem_nhds (x := (τ, τ k)) (by simpa [he])
      filter_upwards [this] with p hp
      exact ⟨ne_of_gt hp, iff_of_false (not_lt.2 (le_of_lt hp)) h.not_gt⟩
  rcases hd with rfl | rfl
  · filter_upwards [key _ (cont_μ.add cont_σ) (by simp [μ_τ, σ_τ])] with p hp c hc
    rcases hc with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact hp
    · norm_num at h
  · filter_upwards [key _ (cont_μ.sub cont_σ) (by simp [μ_τ, σ_τ])] with p hp c hc
    rcases hc with ⟨-, h⟩ | ⟨rfl, -⟩
    · norm_num at h
    · exact hp

/-- (4.5), as the only fact about derivatives that is needed. -/
lemma deriv_pos_at_τ (k : Fin 4) : 0 < dΦ k τ (τ k) * (derivative (omega τ)).eval (τ k) := by
  have e : cubic τ = (X - C 35) * ((X - C 34) ^ 2 + C 71) := by
    refine Polynomial.funext fun t => ?_
    have := congrFun Φ_τ t
    simp only [Φ, Φ₀, μ_τ, σ_τ, add_left_inj] at this
    simp [this, q]
  unfold dΦ
  rw [e, μ_τ]
  fin_cases k <;>
    norm_num [omega, Fin.prod_univ_four, τ, derivative_mul, derivative_pow, truncPow, κ]

section
attribute [local irreducible] dΦ cubic

/-- Near each `(τ, τ k)` the product is positive off the root. -/
lemma near_root (k : Fin 4) : ∃ r > 0, ∀ y ∈ Metric.ball τ r, ∀ t ∈ Metric.ball (τ k) r,
    t ≠ y k → 0 < Φ y t * (omega y).eval t := by
  set c₁ := dΦ k τ (τ k) with hc₁
  set c₂ := (derivative (omega τ)).eval (τ k) with hc₂
  have hc : 0 < c₁ * c₂ := deriv_pos_at_τ k
  have h1 : ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (τ, τ k), 0 < dΦ k p.1 p.2 * c₁ :=
    ((cont_dΦ k (τ k)).mul continuousAt_const).eventually_const_lt
      (mul_self_pos.2 (left_ne_zero_of_mul hc.ne'))
  have h2 : ∀ᶠ p : (Fin 4 → ℝ) × ℝ in 𝓝 (τ, τ k), 0 < (derivative (omega p.1)).eval p.2 * c₂ :=
    (cont_omega'.continuousAt.mul continuousAt_const).eventually_const_lt
      (mul_self_pos.2 (right_ne_zero_of_mul hc.ne'))
  obtain ⟨r₁, hr₁, H1⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hS := (side k (Or.inl rfl)).and (side k (Or.inr rfl))
  obtain ⟨r₂, hr₂, H2⟩ := Metric.eventually_nhds_iff_ball.1 hS
  obtain ⟨r₃, hr₃, H3⟩ := Metric.eventually_nhds_iff_ball.1 eventually_injective
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun y hy t ht hne => ?_⟩
  rw [Metric.mem_ball] at hy ht
  simp only [lt_min_iff] at hy ht
  have inj : Function.Injective y := H3 y hy.2.2
  have hyk : y k ∈ Metric.ball (τ k) (min r₁ r₂) := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (dist_le_pi_dist y τ k) (lt_min hy.1 hy.2.1)
  have htm : t ∈ Metric.ball (τ k) (min r₁ r₂) := lt_min ht.1 ht.2.1
  -- derivative of `Φ y` on the small ball
  have hD : ∀ s ∈ Metric.ball (τ k) (min r₁ r₂), HasDerivAt (Φ y) (dΦ k y s) s := by
    intro s hs
    have hs2 : (y, s) ∈ Metric.ball (τ, τ k) r₂ := by
      rw [← ball_prod_same]
      exact ⟨hy.2.1, (Metric.mem_ball.1 hs).trans_le (min_le_right _ _)⟩
    have a := (H2 _ hs2).1 _ (Or.inl ⟨rfl, rfl⟩)
    have b := (H2 _ hs2).2 _ (Or.inr ⟨rfl, rfl⟩)
    have := ((cubic y).hasDerivAt s).add
      ((((hasDerivAt_trunc1 a.1).const_mul 1440).sub ((hasDerivAt_trunc1 b.1).const_mul κ)).add
        ((hasDerivAt_trunc2 (μ y) s).const_mul 249))
    refine this.congr_deriv ?_
    simp only [dΦ, a.2, b.2]
    split_ifs <;> ring
  -- mean value theorem for `Φ y` and `ω y`, between `y k` and `t`
  have mvt : ∀ (f f' : ℝ → ℝ), (∀ s ∈ Metric.ball (τ k) (min r₁ r₂), HasDerivAt f (f' s) s) →
      f (y k) = 0 → ∃ ξ ∈ Metric.ball (τ k) (min r₁ r₂), f t = f' ξ * (t - y k) := by
    intro f f' hf h0
    have hsub : uIcc (y k) t ⊆ Metric.ball (τ k) (min r₁ r₂) := by
      rw [Real.ball_eq_Ioo] at hyk htm ⊢
      exact ordConnected_Ioo.uIcc_subset hyk htm
    rcases lt_or_gt_of_ne hne with h | h
    · rw [uIcc_of_ge h.le] at hsub
      obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f f' h
        (fun s hs => (hf s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => hf s (hsub (Ioo_subset_Icc_self hs)))
      refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ), ?_⟩
      rw [e, h0]
      have : y k - t ≠ 0 := sub_ne_zero.2 hne.symm
      field_simp
      ring
    · rw [uIcc_of_le h.le] at hsub
      obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f f' h
        (fun s hs => (hf s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => hf s (hsub (Ioo_subset_Icc_self hs)))
      refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ), ?_⟩
      rw [e, h0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.2 hne)]
  have hω0 : (omega y).eval (y k) = 0 := by
    rw [omega, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  obtain ⟨ξ, hξ, e1⟩ := mvt (Φ y) (dΦ k y) hD (Φ_root inj k)
  obtain ⟨η, hη, e2⟩ := mvt (fun s => (omega y).eval s) (fun s => (derivative (omega y)).eval s)
    (fun s _ => (omega y).hasDerivAt s) hω0
  have mem : ∀ s ∈ Metric.ball (τ k) (min r₁ r₂), (y, s) ∈ Metric.ball (τ, τ k) r₁ := by
    intro s hs
    rw [← ball_prod_same]
    exact ⟨hy.1, (Metric.mem_ball.1 hs).trans_le (min_le_left _ _)⟩
  have p1 := (H1 _ (mem ξ hξ)).1
  have p2 := (H1 _ (mem η hη)).2
  have pos : 0 < dΦ k y ξ * (derivative (omega y)).eval η := by
    refine pos_of_mul_pos_left (b := c₁ * c₂) ?_ hc.le
    have := mul_pos p1 p2
    linear_combination this
  have := mul_pos pos (mul_self_pos.2 (sub_ne_zero.2 hne))
  rw [e1, e2]
  linear_combination this

end

/-- Proposition 5.1 (repaired). -/
theorem prop_5_1 : ∀ᶠ y in 𝓝 τ, IsCertificate (-64) 64 (omega y) (Φ y) := by
  choose r hr H using near_root
  set K : Set ℝ := Icc (-64) 64 \ ⋃ k, Metric.ball (τ k) (r k) with hK
  have Kc : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have far : ∀ᶠ y in 𝓝 τ, ∀ t ∈ K, 0 < Φ y t * (omega y).eval t := by
    refine Kc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hne : ∀ i, t ≠ τ i := fun i e =>
      ht.2 (mem_iUnion.2 ⟨i, e ▸ Metric.mem_ball_self (hr i)⟩)
    exact ((cont_Φ t).mul cont_omega.continuousAt).eventually_const_lt
      (show 0 < Φ τ t * (omega τ).eval t by rw [Φ_τ]; exact prop_4_1 t ht.1 hne)
  have near : ∀ᶠ y in 𝓝 τ, ∀ k, y ∈ Metric.ball τ (r k) :=
    eventually_all.2 fun k => Metric.ball_mem_nhds _ (hr k)
  filter_upwards [far, near] with y hfar hnear
  refine ⟨Φ_mem_S y, (finite_range y).subset fun t ⟨ht, hnp⟩ => ?_⟩
  by_contra hroot
  apply hnp
  by_cases h : t ∈ ⋃ k, Metric.ball (τ k) (r k)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact H k y (hnear k) t hk fun e => hroot ⟨k, e.symm⟩
  · exact hfar t ⟨ht, h⟩

/-! ## Theorem 1.1(b) -/

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror (-1) 1 (omega x) := by
  have hadm : ∀ᶠ y in 𝓝 τ, Admissible (-64) 64 y := by
    have : ∀ᶠ y : Fin 4 → ℝ in 𝓝 τ, (∀ i j : Fin 4, i < j → y i < y j) ∧
        ∀ i, y i ∈ Ioo (-64 : ℝ) 64 := by
      refine Eventually.and ?_ ?_
      · simp only [eventually_all]
        intro i j hij
        exact (isOpen_lt (continuous_apply i) (continuous_apply j)).mem_nhds (τ_strictMono hij)
      · refine eventually_all.2 fun i => (continuous_apply i).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ?_)
        fin_cases i <;> norm_num [τ]
    exact this.mono fun y h => ⟨fun i j => h.1 i j, h.2⟩
  obtain ⟨V, hV, Vo, τV⟩ := eventually_nhds_iff.1 (hadm.and prop_5_1)
  refine ⟨(fun x i => 64 * x i) ⁻¹' V, Vo.preimage (by fun_prop), ?_, fun x hx => ?_⟩
  · have : (fun i => 64 * (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) i) = τ := by
      funext i; fin_cases i <;> norm_num [τ]
    simpa [this] using τV
  · obtain ⟨ha, hc⟩ := hV _ hx
    refine ⟨⟨fun i j h => ?_, fun i => ?_⟩, ?_⟩
    · have := ha.strictMono h; dsimp at this; linarith
    · have := ha.mem i; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · exact onlyZero_scale (by norm_num) x (cor_2_3 (by norm_num) (by norm_num) ha hc)

end Mirror

#print axioms Mirror.theorem_1_1_a
#print axioms Mirror.theorem_1_1_b
#print axioms Mirror.prop_5_1
#print axioms Mirror.paper_certificate_fails
