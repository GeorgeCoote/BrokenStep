/-
Blueprint for Theorem 1.1 of "Mirroring the sign patterns of the derivatives of a
polynomial with real roots".  Every `sorry` is an obligation of the formalisation;
none of them is an axiom we intend to keep.  `main_a` and `main_b` at the bottom are
proved from the sorried lemmas, so the statements are known to fit together.
-/
import Mathlib

open Polynomial MeasureTheory Set Filter
open scoped Topology Nat

namespace Mirror

noncomputable section

/-! ## 0. Definitions -/

/-- `(X - x₀) ⋯ (X - x_{n-1})` -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Strictly increasing roots inside `(a, b)`. -/
structure Admissible {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo a b

/-- `j`-th derivative on `[a, b]`, one-sided at the endpoints. -/
def D (a b : ℝ) (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin j f (Icc a b)

/-- The `n`-th derivative, meaningful a.e. on `(a, b)`. -/
def topD (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := deriv (D a b (n - 1) f)

/-- `Ω ∈ W^{n,1}(a,b)` together with the boundary conditions (1.1).  Use only with `1 ≤ n`. -/
structure InW0 (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc a b)
  ac : AbsolutelyContinuousOnInterval (D a b (n - 1) Ω) a b
  left : ∀ j < n, D a b j Ω a = 0
  right : ∀ j < n, D a b j Ω b = 0

/-- (1.2) for `s = 0`. -/
def TopSign (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ (-1) ^ n * topD n a b Ω x * ω.eval x

/-- (1.2) for `1 ≤ s ≤ n`. -/
def LowerSigns (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc a b,
    0 ≤ (-1) ^ (n - s) * D a b (n - s) Ω x * (derivative^[s] ω).eval x

/-- Condition (ii) of Proposition 2.1. -/
def LinearConditions (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc a b,
    (derivative^[s] ω).IsRoot c → D a b (n - s) Ω c = 0

structure IsMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : InW0 n a b Ω
  top : TopSign n a b ω Ω
  lower : LowerSigns n a b ω Ω

def HasNonzeroMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ Ω, IsMirror n a b ω Ω ∧ ∃ x ∈ Icc a b, Ω x ≠ 0

def OnlyZeroMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∀ Ω, IsMirror n a b ω Ω → EqOn Ω 0 (Icc a b)

/-- Truncated power `u₊ᵏ`, with `u₊⁰` the indicator of `u > 0`. -/
def tp (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1). -/
def Sspace (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    (range (fun k : Fin n => fun x : ℝ => x ^ (k : ℕ)) ∪
     {f | ∃ s, 1 ≤ s ∧ s ≤ n - 1 ∧ ∃ c ∈ Icc a b,
        (derivative^[s] ω).IsRoot c ∧ f = fun x => tp (s - 1) (c - x)})

def IsCertificate (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sspace n a b ω ∧ {x ∈ Icc a b | ¬ 0 < Φ x * ω.eval x}.Finite

/-! ## 1. Rolle: zeros of the derivatives -/

theorem derivative_rootPoly {n s : ℕ} (hs : s < n) {a b : ℝ} {x : Fin n → ℝ}
    (hx : Admissible a b x) :
    ∃ c : Fin (n - s) → ℝ, Admissible a b c ∧
      derivative^[s] (rootPoly x) = C (n.descFactorial s : ℝ) * rootPoly c := by
  sorry

theorem interlacing {m : ℕ} {a b k : ℝ} (hk : k ≠ 0) {c : Fin (m + 1) → ℝ} {d : Fin m → ℝ}
    (hc : Admissible a b c) (hd : Admissible a b d)
    (h : derivative (rootPoly c) = C k * rootPoly d) (i : Fin m) :
    c i.castSucc < d i ∧ d i < c i.succ := by
  sorry

/-! ## 2. Linear conditions and certificates -/

/-- The induction step in the converse half of Proposition 2.1. -/
theorem nonneg_of_up_down {G : ℝ → ℝ} {l z r : ℝ} (hlz : l ≤ z) (hzr : z ≤ r)
    (hG : AbsolutelyContinuousOnInterval G l r) (hl : G l = 0) (hr : G r = 0)
    (up : ∀ᵐ x ∂volume.restrict (Ioo l z), 0 ≤ deriv G x)
    (down : ∀ᵐ x ∂volume.restrict (Ioo z r), deriv G x ≤ 0) :
    ∀ x ∈ Icc l r, 0 ≤ G x := by
  sorry

/-- **Proposition 2.1** -/
theorem lowerSigns_iff_linear {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {x : Fin n → ℝ} (hx : Admissible a b x) {Ω : ℝ → ℝ} (hΩ : InW0 n a b Ω)
    (htop : TopSign n a b (rootPoly x) Ω) :
    LowerSigns n a b (rootPoly x) Ω ↔ LinearConditions n a b (rootPoly x) Ω := by
  sorry

/-- Identity (2.2). -/
theorem integral_tp_mul_topD {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) {Ω : ℝ → ℝ} (hΩ : InW0 n a b Ω) :
    ∫ x in a..b, tp (s - 1) (c - x) * topD n a b Ω x = (s - 1)! * D a b (n - s) Ω c := by
  sorry

/-- **Lemma 2.2** -/
theorem integral_eq_zero_of_mem_Sspace {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {x : Fin n → ℝ} (hx : Admissible a b x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n a b (rootPoly x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sspace n a b (rootPoly x)) :
    IntervalIntegrable (fun t => Φ t * topD n a b Ω t) volume a b ∧
      ∫ t in a..b, Φ t * topD n a b Ω t = 0 := by
  sorry

theorem eqOn_zero_of_topD_ae_zero {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {Ω : ℝ → ℝ}
    (hΩ : InW0 n a b Ω) (h : ∀ᵐ x ∂volume.restrict (Ioo a b), topD n a b Ω x = 0) :
    EqOn Ω 0 (Icc a b) := by
  sorry

/-- **Corollary 2.3** -/
theorem onlyZero_of_certificate {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {x : Fin n → ℝ} (hx : Admissible a b x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n a b (rootPoly x) Φ) :
    OnlyZeroMirror n a b (rootPoly x) := by
  sorry

/-! ## 3. Degrees one, two, three -/

/-- `prim a k w` is the `k`-fold primitive of `w` based at `a`. -/
def prim (a : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, w => w
  | k + 1, w => fun x => ∫ y in a..x, (x - y) ^ k / k ! * w y

theorem D_prim {a b : ℝ} (hab : a < b) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (k : ℕ) :
    ContDiffOn ℝ k (prim a k w) (Icc a b) ∧
      ∀ j ≤ k, EqOn (D a b j (prim a k w)) (prim a (k - j) w) (Icc a b) := by
  sorry

/-- Dual of Lemma 2.2: how to build a mirror from `w = Ω^(n-1)`.  Used in all of part (a). -/
theorem hasNonzeroMirror_of_primitive {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {x : Fin n → ℝ} (hx : Admissible a b x) (w : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w a b) (ha : w a = 0) (hb : w b = 0)
    (moments : ∀ j, j + 1 < n → ∫ y in a..b, (b - y) ^ j * w y = 0)
    (top : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ (-1) ^ n * deriv w t * (rootPoly x).eval t)
    (lin : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc a b,
      (derivative^[s] (rootPoly x)).IsRoot c → prim a (s - 1) w c = 0)
    (ne : ∃ t ∈ Icc a b, w t ≠ 0) :
    HasNonzeroMirror n a b (rootPoly x) := by
  sorry

/-- The hat function `H_{a,b,c}`. -/
def hat (a b c x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by
  sorry

/-- (3.1) -/
theorem integral_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by
  sorry

theorem degree_one (x : Fin 1 → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror 1 (-1) 1 (rootPoly x) := by
  sorry -- w = hat (-1) (x 0) 1

theorem degree_two (x : Fin 2 → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror 2 (-1) 1 (rootPoly x) := by
  sorry -- μ = (x 0 + x 1)/2
        -- w = 2/(μ+1) * hat (-1) (x 0) μ - 2/(1-μ) * hat μ (x 1) 1

/-- Reflection `t ↦ Ω(-t)`. -/
theorem hasNonzeroMirror_reflect {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    HasNonzeroMirror n (-1) 1 (rootPoly x) →
      HasNonzeroMirror n (-1) 1 (rootPoly fun i => -x i.rev) := by
  sorry

/-- The class `𝓑`. -/
structure ClassB (m₁ z m₂ : ℝ) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K B
  nonneg : ∀ t, 0 ≤ B t
  supp : ∀ t ∉ Ioo m₁ m₂, B t = 0
  mono : MonotoneOn B (Icc m₁ z)
  anti : AntitoneOn B (Icc z m₂)
  ne : ∃ t, B t ≠ 0

/-- The kernel `k` of the third moment equation. -/
def kern (μ d₁ d₃ t : ℝ) : ℝ := if t < μ then -d₁ + (μ - t) else d₃ - (t - μ)

/-- The intermediate value argument: `M(B) = 0` for some `B ∈ 𝓑`. -/
theorem exists_classB_moment_zero {μ σ z d₁ d₃ : ℝ} (hσ : 0 < σ) (hz : μ ≤ z)
    (hz' : z < μ + σ) (h3 : σ < d₃) (h13 : d₃ < d₁) :
    ∃ B, ClassB (μ - σ) z (μ + σ) B ∧
      ∫ t in (μ - σ)..(μ + σ), kern μ d₁ d₃ t * B t = 0 := by
  sorry

theorem degree_three_of_mean_le (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x)
    (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    HasNonzeroMirror 3 (-1) 1 (rootPoly x) := by
  sorry -- w = p * B₁ - B + q * B₃

theorem degree_three (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror 3 (-1) 1 (rootPoly x) := by
  rcases le_total ((x 0 + x 1 + x 2) / 3) (x 1) with h | h
  · exact degree_three_of_mean_le x hx h
  have hy : Admissible (-1) 1 (fun i => -x i.rev) :=
    ⟨fun i j hij => neg_lt_neg (hx.strictMono (Fin.rev_lt_rev.mpr hij)),
     fun i => ⟨neg_lt_neg (hx.mem _).2, by simpa using neg_lt_neg (hx.mem i.rev).1⟩⟩
  have h' := degree_three_of_mean_le _ hy (by
    have e0 : (0 : Fin 3).rev = 2 := rfl
    have e1 : (1 : Fin 3).rev = 1 := rfl
    have e2 : (2 : Fin 3).rev = 0 := rfl
    simp only [e0, e1, e2]; linarith)
  simpa using hasNonzeroMirror_reflect (by norm_num) _ h'

/-! ## 4. The certificate in degree four, on `[-64, 64]` -/

/-- The point (1.3), scaled by 64. -/
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- (5.1); `Ψ 0 21` is `Φ₀` of (4.3). -/
def Ψ (μ σ t : ℝ) : ℝ :=
  q t + 1440 * tp 1 (μ + σ - t) - 171393 / 40 * tp 1 (μ - σ - t) + 249 * tp 2 (μ - t)

def mean (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

def spread (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mean y) ^ 2) / 12)

/-- (4.2): `Ψ_y ∈ S_{ω_y}`.  Checks.lean proves this assuming `μ_y, μ_y ± σ_y ∈ [-64, 64]`;
removing that assumption needs `derivative_rootPoly`. -/
theorem Ψ_mem_Sspace {y : Fin 4 → ℝ} (hy : Admissible (-64) 64 y) :
    Ψ (mean y) (spread y) ∈ Sspace 4 (-64) 64 (rootPoly y) := by
  sorry

/-- **Proposition 4.1** -/
theorem prop41 : IsCertificate 4 (-64) 64 (rootPoly τ) (Ψ 0 21) := by
  sorry -- proved in Checks.lean

/-! ## 5. Stability (REPAIRED: see PLAN.md) -/

/-- The cubic interpolating `f` at the nodes `y`. -/
def cubic (y : Fin 4 → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, f (y i) * ∏ j ∈ Finset.univ.erase i, (t - y j) / (y i - y j)

/-- The corrected certificate: `Ψ_y` minus its interpolant at the roots. -/
def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Ψ (mean y) (spread y) t - cubic y (Ψ (mean y) (spread y)) t

/-- The paper's choice `Φ_y = Ψ_y` is not a certificate for arbitrarily small perturbations. -/
theorem paper_choice_fails : ∀ ε > 0, ∃ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) ∧
    ¬ IsCertificate 4 (-64) 64 (rootPoly y) (Ψ (mean y) (spread y)) := by
  sorry -- proved in Checks.lean

/-- **Proposition 5.1**, strengthened to say which certificate works. -/
theorem eventually_certificate :
    ∀ᶠ y in 𝓝 τ, IsCertificate 4 (-64) 64 (rootPoly y) (Φ y) := by
  sorry -- proved in Checks.lean

theorem onlyZero_scale {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ)
    (h : OnlyZeroMirror n (-T) T (rootPoly fun i => T * x i)) :
    OnlyZeroMirror n (-1) 1 (rootPoly x) := by
  sorry

/-! ## 6. Theorem 1.1 (assembly is complete) -/

theorem main_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror n (-1) 1 (rootPoly x) := by
  interval_cases n
  · exact degree_one x hx
  · exact degree_two x hx
  · exact degree_three x hx

theorem eventually_admissible :
    ∀ᶠ y in 𝓝 τ, Admissible (-64) 64 y := by
  have mem : ∀ᶠ y in 𝓝 τ, ∀ i, y i ∈ Ioo (-64 : ℝ) 64 := by
    refine eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_mem ?_
    apply Ioo_mem_nhds <;> fin_cases i <;> norm_num [τ]
  have lt : ∀ᶠ y in 𝓝 τ, ∀ i j : Fin 4, i < j → y i < y j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i < j
    · have : τ i < τ j := by
        revert h; fin_cases i <;> fin_cases j <;> simp [τ] <;> norm_num
      exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt this).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [mem, lt] with y h1 h2
  exact ⟨fun i j => h2 i j, h1⟩

theorem main_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ {x | Admissible (-1) 1 x} ∧
    ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧ ∀ x ∈ U, OnlyZeroMirror 4 (-1) 1 (rootPoly x) := by
  obtain ⟨V, hV, hVo, hτV⟩ :=
    eventually_nhds_iff.1 (eventually_certificate.and eventually_admissible)
  refine ⟨(fun x i => 64 * x i) ⁻¹' V, hVo.preimage (by fun_prop), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨-, h⟩ := hV _ hx
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := h.strictMono hij; dsimp at this; linarith
    · have := h.mem i; simp only [mem_Ioo] at this ⊢; constructor <;> linarith [this.1, this.2]
  · have : (fun i => 64 * (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) i) = τ := by
      funext i; fin_cases i <;> simp [τ] <;> ring
    simpa only [mem_preimage, this] using hτV
  · intro x hx
    obtain ⟨hc, ha⟩ := hV _ hx
    exact onlyZero_scale (by norm_num) (by norm_num : (0:ℝ) < 64) x
      (onlyZero_of_certificate (by norm_num) (by norm_num) ha hc)

end

end Mirror
