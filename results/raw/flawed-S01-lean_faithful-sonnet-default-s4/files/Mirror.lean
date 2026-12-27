import Mathlib
open MeasureTheory Set Polynomial

namespace Mirror

/-! ## Basic definitions -/

/-- `ω = ∏ (X - xᵢ)`. -/
noncomputable def rootsPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Admissible root vectors: strictly increasing, inside `(-T,T)`. -/
def Admissible {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `k`-th derivative on `[-T,T]` (one-sided at the endpoints). -/
noncomputable def D (T : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k f (Icc (-T) T)

/-- `W^{n,1}(-T,T)`: `C^{n-1}` with absolutely continuous `(n-1)`-st derivative. -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- A mirror of `ω` on `[-T,T]` (Definition in §1; (1.1) and (1.2)). -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem_W : InW n T Ω
  zero_left  : ∀ j < n, D T j Ω (-T) = 0
  zero_right : ∀ j < n, D T j Ω T = 0
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1) ^ (n - s) * D T (n - s) Ω x * (derivative^[s] ω).eval x
  sign_zero : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1) ^ n * D T n Ω x * ω.eval x

/-- truncated power `u₊^k` (with `u₊^0 = 1_{u>0}`). -/
noncomputable def tp (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1). -/
noncomputable def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun x => x ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
            f = fun x => tp (s - 1) (c - x)})

/-- A certificate for `ω` (after Cor. 2.3). -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ x ∈ Icc (-T) T \ F, 0 < Φ x * ω.eval x

/-! ## §1 scaling and reflection -/

theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror n 1 (rootsPoly x) Ω ↔
      IsMirror n T (rootsPoly (fun i => T * x i)) (fun t => Ω (t / T)) := sorry

/-- Reflection used in degree 3 (the polynomial is `(-1)^n ω(-x)`, monic; positive
constants are irrelevant for (1.2)). -/
theorem mirror_reflect {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror n T (rootsPoly x) Ω) :
    IsMirror n T (rootsPoly (fun i => - x (Fin.rev i))) (fun t => Ω (-t)) := sorry

/-! ## §2 linear conditions and certificates -/

/-- Rolle: zeros of `ω^{(s)}` are `n-s` simple zeros in `(-T,T)`, interlacing those of
`ω^{(s+1)}`. -/
theorem rolle_structure {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) (s : ℕ) (hs : s < n) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo (-T) T) ∧
      (derivative^[s] (rootsPoly x)).roots = Multiset.map z Finset.univ.val ∧
      ∀ i, (derivative^[s+1] (rootsPoly x)).eval (z i) ≠ 0 := sorry
-- (add interlacing: z' i ∈ Ioo (z i) (z (i+1)) for the zeros z' of ω^{(s+1)})

/-- Proposition 2.1. -/
theorem prop_2_1 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) (Ω : ℝ → ℝ)
    (hW : InW n T Ω)
    (h0 : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0) :
    IsMirror n T (rootsPoly x) Ω ↔
      (∀ᵐ t ∂(volume.restrict (Icc (-T) T)),
          0 ≤ (-1) ^ n * D T n Ω t * (rootsPoly x).eval t) ∧
      ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (rootsPoly x)).eval c = 0 →
          D T (n - s) Ω c = 0 := sorry

/-- Taylor formula (2.2). -/
theorem taylor_identity {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hW : InW n T Ω)
    (h0 : ∀ j < n, D T j Ω (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ}
    (hc : c ∈ Icc (-T) T) :
    ∫ x in (-T)..T, tp (s - 1) (c - x) * D T n Ω x
      = (Nat.factorial (s - 1) : ℝ) * D T (n - s) Ω c := sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n T (rootsPoly x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S n (rootsPoly x)) :
    ∫ t in (-T)..T, Φ t * D T n Ω t = 0 := sorry

/-- Corollary 2.3. -/
theorem cor_2_3 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : Admissible T x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n T (rootsPoly x) Φ) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n T (rootsPoly x) Ω) : ∀ t ∈ Icc (-T) T, Ω t = 0 := sorry

/-! ## §3 degrees ≤ 3 -/

/-- hat function `H_{a,b,c}`. -/
noncomputable def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

theorem hat_integral {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := sorry

theorem hat_first_moment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry

theorem exists_mirror_one {x : Fin 1 → ℝ} (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 1 (rootsPoly x) Ω ∧ ∃ t ∈ Icc (-1:ℝ) 1, Ω t ≠ 0 := sorry

theorem exists_mirror_two {x : Fin 2 → ℝ} (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 2 1 (rootsPoly x) Ω ∧ ∃ t ∈ Icc (-1:ℝ) 1, Ω t ≠ 0 := sorry

/-- Degree three, core step: Lipschitz `v = Ω''` with (3.3)–(3.4) and the monotonicity
pattern; `x 1 ≥ μ` (WLOG by reflection), `m₁ < m₂` the zeros of `ω'`. -/
theorem exists_v_degree_three {x : Fin 3 → ℝ} (hx : Admissible 1 x)
    (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) {m₁ m₂ : ℝ} (hm : m₁ < m₂)
    (hm₁ : (derivative (rootsPoly x)).eval m₁ = 0) (hm₂ : (derivative (rootsPoly x)).eval m₂ = 0) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ t, v t ≠ 0) ∧
      v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1:ℝ)..((x 0 + x 1 + x 2) / 3), v t) = 0 ∧
      (∫ t in ((x 0 + x 1 + x 2) / 3)..1, v t) = 0 ∧
      (∫ t in (-1:ℝ)..1, (t - (x 0 + x 1 + x 2) / 3) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) := sorry

theorem exists_mirror_three {x : Fin 3 → ℝ} (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 3 1 (rootsPoly x) Ω ∧ ∃ t ∈ Icc (-1:ℝ) 1, Ω t ≠ 0 := sorry

/-! ## §4 the certificate in degree four -/

noncomputable def ω₀ : ℝ[X] := (X + C 61) * (X - C 11) * (X - C 15) * (X - C 35)

theorem ω₀_eq : ω₀ = rootsPoly ![(-61:ℝ), 11, 15, 35] := sorry

/-- (4.1) -/
theorem quartic_derivs (y : Fin 4 → ℝ) :
    (derivative^[3] (rootsPoly y)).eval = (fun t => 24 * (t - (∑ i, y i) / 4)) ∧
    (derivative^[2] (rootsPoly y)).eval =
      (fun t => 12 * ((t - (∑ i, y i) / 4) ^ 2 - (∑ i, (y i - (∑ j, y j) / 4) ^ 2) / 12)) := sorry

/-- (4.2) -/
theorem truncated_mem_S (y : Fin 4 → ℝ) (hy : StrictMono y) (σ : ℝ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 = (∑ i, (y i - (∑ j, y j) / 4) ^ 2) / 12) :
    (fun t => tp 1 ((∑ i, y i) / 4 + σ - t)) ∈ S 4 (rootsPoly y) ∧
    (fun t => tp 1 ((∑ i, y i) / 4 - σ - t)) ∈ S 4 (rootsPoly y) ∧
    (fun t => tp 2 ((∑ i, y i) / 4 - t)) ∈ S 4 (rootsPoly y) := sorry

noncomputable def κ : ℝ := 171393 / 40

noncomputable def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- (4.3) -/
noncomputable def Φ₀ (t : ℝ) : ℝ :=
  q t + 1440 * tp 1 (21 - t) - κ * tp 1 (-21 - t) + 249 * tp 2 (-t)

/-- (4.4) -/
theorem Φ₀_piece1 {t : ℝ} (h : t ≤ -21) :
    Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := sorry
theorem Φ₀_piece2 {t : ℝ} (h1 : -21 ≤ t) (h2 : t ≤ 0) :
    Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := sorry
theorem Φ₀_piece3 {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 21) :
    Φ₀ t = (t - 11) * (t - 15) * (t - 77) := sorry
theorem Φ₀_piece4 {t : ℝ} (h : 21 ≤ t) : Φ₀ t = q t := sorry

/-- Proposition 4.1. -/
theorem prop_4_1 :
    Φ₀ ∈ S 4 ω₀ ∧
    ∀ t ∈ Icc (-64:ℝ) 64, t ≠ -61 → t ≠ 11 → t ≠ 15 → t ≠ 35 →
      0 < Φ₀ t * ω₀.eval t := sorry

/-- Foucart's counterexample, reproved. -/
theorem foucart_counterexample {Ω : ℝ → ℝ} (h : IsMirror 4 64 ω₀ Ω) :
    ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

/-- (4.5) -/
theorem derivs_at_roots :
    (deriv Φ₀ (-61) = -7887 / 40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72) ∧
    ((derivative ω₀).eval (-61) = -525312 ∧ (derivative ω₀).eval 11 = 6912 ∧
     (derivative ω₀).eval 15 = -6080 ∧ (derivative ω₀).eval 35 = 46080) := sorry

/-! ## §5 stability -/

noncomputable def μ_ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def σ_ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ_ y) ^ 2) / 12)

/-- (5.1) -/
noncomputable def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tp 1 (μ_ y + σ_ y - t) - κ * tp 1 (μ_ y - σ_ y - t) + 249 * tp 2 (μ_ y - t)

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

theorem μ_τ : μ_ τ = 0 := sorry
theorem σ_τ : σ_ τ = 21 := sorry
theorem Ψ_mem_S {y : Fin 4 → ℝ} (hy : StrictMono y) : Ψ y ∈ S 4 (rootsPoly y) := sorry
theorem continuous_μσ : Continuous μ_ ∧ Continuous σ_ := sorry

theorem uniform_conv :
    ∀ η > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
      ∀ t ∈ Icc (-64:ℝ) 64, |Ψ y t - Φ₀ t| < η ∧ |(rootsPoly y).eval t - ω₀.eval t| < η := sorry

theorem uniform_conv_deriv {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ η > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) → ∀ i,
      ∀ t ∈ Icc (τ i - δ) (τ i + δ),
      |deriv (Ψ y) t - deriv Φ₀ t| < η ∧
      |(derivative (rootsPoly y)).eval t - (derivative ω₀).eval t| < η := sorry

/-- Same-sign monotone crossing lemma used on each `J_i`. -/
theorem same_sign_of_monotone {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hm : (StrictMonoOn f (Icc a b) ∧ StrictMonoOn g (Icc a b)) ∨
           (StrictAntiOn f (Icc a b) ∧ StrictAntiOn g (Icc a b)))
    (hfa : f a * f b < 0) (hga : g a * g b < 0) (hsame : f a * g a > 0) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ x ∈ Icc a b \ F, 0 < f x * g x := sorry

/-- Proposition 5.1. -/
theorem prop_5_1 :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
      IsCertificate 4 64 (rootsPoly y) (Ψ y) := sorry

/-! ## Theorem 1.1 -/

theorem theorem_1_1_a (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : Admissible 1 x) :
    ∃ Ω, IsMirror n 1 (rootsPoly x) Ω ∧ ∃ t ∈ Icc (-1:ℝ) 1, Ω t ≠ 0 := sorry

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (fun i => (τ i) / 64) ∈ U ∧
      (∀ x ∈ U, Admissible 1 x) ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (rootsPoly x) Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry

end Mirror
