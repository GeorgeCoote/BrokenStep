import Mathlib
open Set MeasureTheory Polynomial intervalIntegral

noncomputable section
namespace MirrorPoly

/-! ## 0. Definitions -/

/-- `[-1,1]` -/
abbrev I : Set ℝ := Icc (-1) 1

/-- The monic polynomial `ω = ∏ (X - xᵢ)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `-1 < x₁ < ⋯ < xₙ < 1`. -/
def Admissible {n : ℕ} (x : Fin n → ℝ) : Prop := StrictMono x ∧ ∀ i, x i ∈ Ioo (-1 : ℝ) 1

/-- `Ω ∈ W^{n,1}(-1,1)`: `C^{n-1}` on `[-1,1]`, with absolutely continuous `(n-1)`-st derivative.
(`n ≥ 1` throughout.) -/
def IsW (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω I ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω I) (-1) 1

/-- The a.e.-defined `Ω^{(n)}`. -/
def topDeriv (n : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := deriv (iteratedDerivWithin (n - 1) Ω I)

/-- Mirror of `ω = rootPoly x` (conditions (1.1), (1.2)). -/
structure IsMirror {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem_W : IsW n Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω I (-1) = 0 ∧ iteratedDerivWithin j Ω I 1 = 0
  sign_zero : ∀ᵐ t ∂(volume.restrict I),
    0 ≤ (-1 : ℝ) ^ n * topDeriv n Ω t * (rootPoly x).eval t
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ I,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω I t *
        ((derivative^[s]) (rootPoly x)).eval t

/-- truncated powers `u₊^k` (with `u₊^0 = 1_{u>0}`) -/
def plusPow (k : ℕ) (u : ℝ) : ℝ := if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- The space `S_ω` of (2.1). -/
def Somega {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.natDegree < n ∧ f = fun t => p.eval t} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ ((derivative^[s]) (rootPoly x)).eval c = 0 ∧
          f = fun t => plusPow (s - 1) (c - t)})

/-- `Φ` is a certificate for `ω`. -/
def IsCertificate {n : ℕ} (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Somega x ∧ ∃ F : Finset ℝ, ∀ t ∈ I, t ∉ F → 0 < Φ t * (rootPoly x).eval t

/-! ## 1. Real-rootedness (Rolle); uses `Polynomial.card_roots_le_derivative` -/

lemma rootPoly_deriv_simple {n : ℕ} {x : Fin n → ℝ} (hx : Admissible x) {s : ℕ} (hs : s < n)
    {c : ℝ} (hc : ((derivative^[s]) (rootPoly x)).eval c = 0) :
    c ∈ Ioo (-1 : ℝ) 1 ∧ ((derivative^[s + 1]) (rootPoly x)).eval c ≠ 0 := sorry

/-- exactly `n-s` roots; interlacing (paper §2, first paragraph) -/
lemma rootPoly_deriv_interlace {n : ℕ} {x : Fin n → ℝ} (hx : Admissible x) {s : ℕ} (hs : s < n)
    {a b : ℝ} (hab : a < b) (ha : a = -1 ∨ ((derivative^[s + 1]) (rootPoly x)).eval a = 0)
    (hb : b = 1 ∨ ((derivative^[s + 1]) (rootPoly x)).eval b = 0)
    (hno : ∀ c ∈ Ioo a b, ((derivative^[s + 1]) (rootPoly x)).eval c ≠ 0) :
    ∃! z, z ∈ Ioo a b ∧ ((derivative^[s]) (rootPoly x)).eval z = 0 := sorry

/-! ## 2. Linear conditions and certificates -/

/-- Proposition 2.1 -/
theorem isMirror_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible x) {Ω : ℝ → ℝ}
    (hW : IsW n Ω) (hb : ∀ j < n, iteratedDerivWithin j Ω I (-1) = 0 ∧ iteratedDerivWithin j Ω I 1 = 0) :
    IsMirror x Ω ↔
      ((∀ᵐ t ∂(volume.restrict I), 0 ≤ (-1 : ℝ) ^ n * topDeriv n Ω t * (rootPoly x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, ((derivative^[s]) (rootPoly x)).eval c = 0 →
         iteratedDerivWithin (n - s) Ω I c = 0) := sorry

/-- Taylor formula (2.2); from `taylor_integral_remainder` / FTC for AC functions. -/
lemma taylor_formula {n : ℕ} (hn : 1 ≤ n) {Ω : ℝ → ℝ} (hW : IsW n Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω I (-1) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    {c : ℝ} (hc : c ∈ I) :
    ∫ t in (-1 : ℝ)..1, plusPow (s - 1) (c - t) * topDeriv n Ω t =
      (s - 1).factorial * iteratedDerivWithin (n - s) Ω I c := sorry

/-- Lemma 2.2 -/
lemma mirror_orthogonal {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Somega x) :
    ∫ t in (-1 : ℝ)..1, Φ t * topDeriv n Ω t = 0 := sorry

/-- Corollary 2.3 -/
theorem eq_zero_of_certificate {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror x Ω) :
    ∀ t ∈ I, Ω t = 0 := sorry

/-! ## 3. Degrees ≤ 3 -/

/-- `Ω(x) = ∫_{-1}^x (x-y)^{n-1}/(n-1)! g(y) dy` -/
def iterIntegral (n : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..t, (t - y) ^ (n - 1) / (n - 1).factorial * g y

lemma iterIntegral_isW {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-1) 1) :
    IsW n (iterIntegral n g) := sorry
lemma iterIntegral_topDeriv {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-1) 1) :
    ∀ᵐ t ∂(volume.restrict I), topDeriv n (iterIntegral n g) t = g t := sorry
lemma iterIntegral_deriv {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-1) 1)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) {c : ℝ} (hc : c ∈ I) :
    iteratedDerivWithin (n - s) (iterIntegral n g) I c =
      ∫ y in (-1 : ℝ)..c, (c - y) ^ (s - 1) / (s - 1).factorial * g y := sorry

/-- hat function `H_{a,b,c}` -/
def hat (a b c : ℝ) (t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))
lemma integral_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) : ∫ t, hat a b c t = (c - a) / 2 := sorry
lemma integral_id_mul_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := sorry

/-- reflection `Ω ↦ Ω(-·)` sends mirrors of `ω` to mirrors of `-ω(-·)`. Stated on root vectors:
    roots `-x_{n-1-i}`, monic polynomial `(-1)^n ω(-X)`. -/
lemma isMirror_reflect {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (h : IsMirror x Ω) :
    IsMirror (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := sorry
-- (the paper's `-ω(-x)` is for n = 3; in general `(-1)^n ω(-x)` = rootPoly of the negated roots.)

/-- Degree 1 and 2: explicit mirrors. -/
lemma exists_mirror_one {x : Fin 1 → ℝ} (hx : Admissible x) :
    ∃ Ω, IsMirror x Ω ∧ ∃ t ∈ I, Ω t ≠ 0 := sorry
lemma exists_mirror_two {x : Fin 2 → ℝ} (hx : Admissible x) :
    ∃ Ω, IsMirror x Ω ∧ ∃ t ∈ I, Ω t ≠ 0 := sorry

/-- Degree 3, key analytic lemma: the function `v = Ω''`.  `m₁ m₂` are the zeros of `ω'`,
`μ = (x₁+x₂+x₃)/3`, and `x₂ ≥ μ` (wlog by reflection). -/
lemma exists_v_deg3 {x1 x2 x3 m1 m2 : ℝ} (h1 : -1 < x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (h3 : x3 < 1) (hm1 : x1 < m1) (hm12 : m1 < x2) (hm2 : x2 < m2) (hm23 : m2 < x3)
    (hμ : (x1 + x2 + x3) / 3 ≤ x2) (hm : m1 + m2 = 2 * ((x1 + x2 + x3) / 3)) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ v (-1) = 0 ∧ v m1 = 0 ∧ v m2 = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..((x1 + x2 + x3) / 3), v t = 0) ∧
      (∫ t in ((x1 + x2 + x3) / 3)..1, v t = 0) ∧
      (∫ t in (-1 : ℝ)..1, (t - (x1 + x2 + x3) / 3) * v t = 0) ∧
      MonotoneOn v (Icc (-1) x1) ∧ AntitoneOn v (Icc x1 x2) ∧
      MonotoneOn v (Icc x2 x3) ∧ AntitoneOn v (Icc x3 1) ∧ ∃ t, v t ≠ 0 := sorry
-- Proof: convex set `𝓑` of bump functions, affine functional `M`, two test bumps `B', B''`,
-- IVT along the segment `(1-λ)B' + λB''`.

lemma exists_mirror_three {x : Fin 3 → ℝ} (hx : Admissible x) :
    ∃ Ω, IsMirror x Ω ∧ ∃ t ∈ I, Ω t ≠ 0 := sorry   -- uses isMirror_iff (converse), exists_v_deg3, reflection

/-- Theorem 1.1 (a) -/
theorem part_a (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible x) :
    ∃ Ω, IsMirror x Ω ∧ ∃ t ∈ I, Ω t ≠ 0 := sorry

/-! ## 4. The degree-four certificate (in the variable `t ∈ [-64,64]`) -/

def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def ω0 (t : ℝ) : ℝ := (t + 61) * (t - 11) * (t - 15) * (t - 35)
def Φ0 (t : ℝ) : ℝ :=
  q t + 1440 * max (21 - t) 0 - κ * max (-21 - t) 0 + 249 * (max (-t) 0) ^ 2

/-- Proposition 4.1 (positivity part; *verified* in Lean, see `Cert.lean`, ≈50 lines of
`nlinarith`/`ring` per interval). -/
theorem Φ0_mul_ω0_pos (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64)
    (h1 : t ≠ -61) (h2 : t ≠ 11) (h3 : t ≠ 15) (h4 : t ≠ 35) : 0 < Φ0 t * ω0 t := sorry

def mu4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu4 y) ^ 2) / 12)

/-- (4.1) -/
lemma deriv3_eval (y : Fin 4 → ℝ) (t : ℝ) :
    ((derivative^[3]) (rootPoly y)).eval t = 24 * (t - mu4 y) := sorry
lemma deriv2_eval (y : Fin 4 → ℝ) (t : ℝ) :
    ((derivative^[2]) (rootPoly y)).eval t = 12 * ((t - mu4 y) ^ 2 - sigma4 y ^ 2) := sorry

/-- general-`y` version of the truncated-power combination (5.1) -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * max (mu4 y + sigma4 y - t) 0 - κ * max (mu4 y - sigma4 y - t) 0 +
    249 * (max (mu4 y - t) 0) ^ 2

/-- Lagrange correction `p_y(t) = ∑ᵢ Ψ_y(yᵢ) ∏_{j≠i} (t - yⱼ)/(yᵢ - yⱼ)`; `Φ_y = Ψ_y - p_y`. -/
def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Ψ y t - ∑ i, Ψ y (y i) * ∏ j ∈ Finset.univ.erase i, (t - y j) / (y i - y j)

lemma Φy_root (y : Fin 4 → ℝ) (hy : StrictMono y) (i : Fin 4) : Φy y (y i) = 0 := sorry
lemma Φy_eq_Φ0 : Φy ![-61, 11, 15, 35] = Φ0 := sorry
lemma Φy_cubic_correction (y : Fin 4 → ℝ) (hy : StrictMono y) :
    ∃ p : ℝ[X], p.natDegree < 4 ∧ ∀ t, Φy y t = Ψ y t - p.eval t := sorry

/-- Joint continuity near `τ` (all `max`es continuous; Lagrange denominators nonzero). -/
lemma Φy_continuousOn :
    ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => Φy p.1 p.2) {p | StrictMono p.1} := sorry

/-- same-sign lemma on a monotone piece (§5, interval `Jᵢ`) -/
lemma pos_mul_of_deriv {f g f' g' : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Icc a b, 0 < f' t * g' t) (hf0 : f c = 0) (hg0 : g c = 0) :
    ∀ t ∈ Icc a b, t ≠ c → 0 < f t * g t := sorry

/-- Proposition 5.1.  Proof: `IsCompact.eventually_forall_of_forall_eventually` (tube lemma)
on `{τ} × I'` for `Φy·ωy`, and on `{τ} × Jᵢ` for `∂ₜΦy · ωy'` (positive by (4.5)), then
`pos_mul_of_deriv`. -/
theorem stability :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - ![-61, 11, 15, 35] i| < ε) →
      ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, t ≠ y i) → 0 < Φy y t * (rootPoly y).eval t := sorry

/-- scaling `t = 64 u`: certificate in the variable `u ∈ [-1,1]` -/
lemma Φy_scaled_mem_Somega (x : Fin 4 → ℝ) (hx : StrictMono x) :
    (fun u => Φy (64 • x) (64 * u)) ∈ Somega x := sorry
lemma rootPoly_scale (x : Fin 4 → ℝ) (u : ℝ) :
    (rootPoly (64 • x)).eval (64 * u) = 64 ^ 4 * (rootPoly x).eval u := sorry

/-- Theorem 1.1 (b) -/
theorem part_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧
      (∀ x ∈ U, Admissible x) ∧
      ∀ x ∈ U, ∀ Ω, IsMirror x Ω → ∀ t ∈ I, Ω t = 0 := sorry

end MirrorPoly
