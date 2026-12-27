import Mathlib

open Polynomial Set MeasureTheory Filter Topology
open scoped intervalIntegral

noncomputable section
namespace MirrorPoly

/-! ## 0. Definitions -/

/-- The monic polynomial `∏ (X - xᵢ)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `n` distinct roots in `(-1,1)`. -/
def Admissible {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -1 < x i ∧ x i < 1

/-- `Ω^{(j)}` as a derivative within `[-1,1]`. -/
def Iw (Ω : ℝ → ℝ) (j : ℕ) : ℝ → ℝ := iteratedDerivWithin j Ω (Icc (-1) 1)

/-- `Ω ∈ W^{n,1}(-1,1)` : `C^{n-1}` on `[-1,1]` with absolutely continuous `Ω^{(n-1)}`. -/
structure IsW1 (n : ℕ) (Ω : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-1) 1)
  ac : AbsolutelyContinuousOnInterval (Iw Ω (n - 1)) (-1) 1

/-- A mirror of `ω` (Definition in §1), for `n ≥ 1`.  Conditions (1.1) and (1.2); the
`s = 0` case of (1.2) is a.e. and uses `Ω^{(n)} = deriv (Ω^{(n-1)})`. -/
structure IsMirror (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  w1 : IsW1 n Ω
  bdry : ∀ j < n, Iw Ω j (-1) = 0 ∧ Iw Ω j 1 = 0                               -- (1.1)
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
    0 ≤ (-1 : ℝ) ^ (n - s) * Iw Ω (n - s) x * (derivative^[s] ω).eval x         -- (1.2), s ≥ 1
  sign_zero : ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
    0 ≤ (-1 : ℝ) ^ n * deriv (Iw Ω (n - 1)) x * ω.eval x                         -- (1.2), s = 0

/-- `u₊^k` with the paper's convention `u₊^0 = 1_{u>0}`. -/
def tp (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1). -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ j < n, f = fun x => x ^ j} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).IsRoot c ∧ f = fun x => tp (s - 1) (c - x)})

/-- Certificate: `Φ ∈ S_ω` with `Φ ω > 0` on `[-1,1]` off a finite set. -/
def IsCertificateOn (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n ω ∧ {x ∈ Icc (-T) T | ¬ 0 < Φ x * ω.eval x}.Finite

abbrev IsCertificate := IsCertificateOn 1

/-! ## 2. Linear conditions and certificates -/

/-- Rolle/interlacing: for `s < n`, `a < b` consecutive points of `{±1} ∪ zeros(ω^{(s+1)})`,
there is exactly one zero of `ω^{(s)}` in `(a,b)`, and it is simple. -/
lemma rolle_interlace {n : ℕ} {x : Fin n → ℝ} (hx : Admissible x) {s : ℕ} (hs : s < n)
    {a b : ℝ} (hab : a < b) (ha : a = -1 ∨ (derivative^[s + 1] (rootPoly x)).IsRoot a)
    (hb : b = 1 ∨ (derivative^[s + 1] (rootPoly x)).IsRoot b)
    (hno : ∀ c ∈ Ioo a b, ¬ (derivative^[s + 1] (rootPoly x)).IsRoot c) :
    ∃! z, z ∈ Ioo a b ∧ (derivative^[s] (rootPoly x)).IsRoot z := sorry

/-- zeros of `ω^{(s)}` (`s ≤ n-1`) are simple, lie in `(-1,1)`, and there are `n - s` of them. -/
lemma zeros_simple {n : ℕ} {x : Fin n → ℝ} (hx : Admissible x) {s : ℕ} (hs : s < n) :
    (derivative^[s] (rootPoly x)).roots.toFinset.card = n - s ∧
    (∀ c, (derivative^[s] (rootPoly x)).IsRoot c →
        -1 < c ∧ c < 1 ∧ (derivative^[s + 1] (rootPoly x)).eval c ≠ 0)
  := sorry

/-- Prop 2.1 -/
theorem prop2_1 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible x) {Ω : ℝ → ℝ}
    (hΩ : IsW1 n Ω) (h11 : ∀ j < n, Iw Ω j (-1) = 0 ∧ Iw Ω j 1 = 0) :
    IsMirror n (rootPoly x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1 : ℝ) ^ n * deriv (Iw Ω (n - 1)) t * (rootPoly x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (rootPoly x)).IsRoot c →
          Iw Ω (n - s) c = 0) := sorry

/-- Taylor formula with integral remainder (2.2) (Fubini / induction on `s`). -/
lemma taylor_integral {n : ℕ} {Ω : ℝ → ℝ} (hΩ : IsW1 n Ω)
    (h11 : ∀ j < n, Iw Ω j (-1) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ y in (-1 : ℝ)..1, tp (s - 1) (c - y) * deriv (Iw Ω (n - 1)) y
      = ((s - 1).factorial : ℝ) * Iw Ω (n - s) c := sorry

/-- Elements of `S_ω` are bounded and measurable on `[-1,1]`. -/
lemma Sω_bdd_meas {n : ℕ} {ω : ℝ[X]} {Φ : ℝ → ℝ} (h : Φ ∈ Sω n ω) :
    Measurable Φ ∧ ∃ C, ∀ x ∈ Icc (-1 : ℝ) 1, |Φ x| ≤ C := sorry

/-- Lemma 2.2 -/
theorem lemma2_2 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n (rootPoly x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sω n (rootPoly x)) :
    ∫ y in (-1 : ℝ)..1, Φ y * deriv (Iw Ω (n - 1)) y = 0 := sorry

/-- Cor 2.3 -/
theorem cor2_3 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n (rootPoly x) Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror n (rootPoly x) Ω) :
    ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := sorry

/-! ## 3. Degrees 1, 2, 3 -/

/-- hat function `H_{a,b,c}`. -/
def hat (a b c : ℝ) (x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

lemma hat_integral {a b c : ℝ} (hab : a < b) (hbc : b < c) : ∫ x in a..c, hat a b c x = (c - a) / 2 := sorry
lemma hat_moment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x in a..c, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry   -- (3.1)

/-- Reflection: `Ω ↦ Ω(-·)` sends mirrors of `ω` to mirrors of `-ω(-·)`. -/
lemma mirror_reflect {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (h : IsMirror n ω Ω) :
    IsMirror n (((-1 : ℝ) ^ n) • ω.comp (-X)) (fun t => Ω (-t)) := sorry
-- (for n = 3, `((-1)^n) • ω.comp (-X) = rootPoly (fun i => - x i.rev)`; need a lemma for it)

/-- Degree 1 and 2: explicit mirrors. -/
lemma exists_mirror_one {x : Fin 1 → ℝ} (hx : Admissible x) :
    ∃ Ω, IsMirror 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry
lemma exists_mirror_two {x : Fin 2 → ℝ} (hx : Admissible x) :
    ∃ Ω, IsMirror 2 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-- Degree 3, the core: assuming `x₂ ≥ μ`, a Lipschitz `v` with the listed properties. -/
lemma exists_v {x : Fin 3 → ℝ} (hx : Admissible x) (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v : ℝ → ℝ, ∃ (m₁ m₂ μ : ℝ),
      μ = (x 0 + x 1 + x 2) / 3 ∧
      (derivative (rootPoly x)).IsRoot m₁ ∧ (derivative (rootPoly x)).IsRoot m₂ ∧ m₁ < m₂ ∧
      (∃ K, LipschitzWith K v) ∧
      v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..μ, v t) = 0 ∧ (∫ t in μ..1, v t) = 0 ∧ (∫ t in (-1 : ℝ)..1, (t - μ) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) ∧
      ∃ t, v t ≠ 0 := sorry

/-- Degree 3, assembling `exists_v` (+ reflection to get `x₂ ≥ μ`). -/
lemma exists_mirror_three {x : Fin 3 → ℝ} (hx : Admissible x) :
    ∃ Ω, IsMirror 3 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-- **Theorem 1.1(a)** -/
theorem theorem1_1a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ} (hx : Admissible x) :
    ∃ Ω, IsMirror n (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-! ## 4. The certificate in degree four (on `[-64,64]`) -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Φ₀ (t : ℝ) : ℝ := q t + 1440 * tp 1 (21 - t) - κ * tp 1 (-21 - t) + 249 * tp 2 (-t)

/-- (4.1) -/
def μ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ y) ^ 2) / 12)

lemma quartic_derivs (y : Fin 4 → ℝ) :
    derivative^[3] (rootPoly y) = C 24 * (X - C (μ y)) ∧
    derivative^[2] (rootPoly y) = C 12 * ((X - C (μ y)) ^ 2 - C (σ y ^ 2)) := sorry

lemma σ_τ : σ τ = 21 := sorry
lemma μ_τ : μ τ = 0 := sorry

/-- (4.2): the three truncated powers lie in `S_ω` (any `y`, `σ y ≥ 0`). -/
lemma tp_mem_S (y : Fin 4 → ℝ) :
    (fun t => tp 1 (μ y + σ y - t)) ∈ Sω 4 (rootPoly y) ∧
    (fun t => tp 1 (μ y - σ y - t)) ∈ Sω 4 (rootPoly y) ∧
    (fun t => tp 2 (μ y - t)) ∈ Sω 4 (rootPoly y) := sorry

lemma Φ₀_mem : Φ₀ ∈ Sω 4 (rootPoly τ) := sorry

/-- Prop 4.1 (pure real arithmetic; four cases on `t ≤ -21`, `t ≤ 0`, `t ≤ 21`, `t ≥ 21`;
on `[-21,0]` use `p(t) = chord(t) + t (t+21)(t+125)`). -/
theorem prop4_1 : ∀ t ∈ Icc (-64 : ℝ) 64, t ≠ -61 → t ≠ 11 → t ≠ 15 → t ≠ 35 →
    0 < Φ₀ t * (rootPoly τ).eval t := sorry

/-- corollary: certificate on `[-64,64]`, hence (by `cor2_3` + scaling) the result of [3]. -/
lemma Φ₀_certificate : IsCertificateOn 64 4 (rootPoly τ) Φ₀ := sorry

/-- Transfer certificates from `[-T,T]` to `[-1,1]` by `t = T x` (purely algebraic; no calculus). -/
lemma certificate_scale {T : ℝ} (hT : 0 < T) {y : Fin 4 → ℝ} {Φ : ℝ → ℝ}
    (h : IsCertificateOn T 4 (rootPoly y) Φ) :
    IsCertificate 4 (rootPoly (fun i => y i / T)) (fun x => Φ (T * x)) := sorry

/-! ## 5. Stability -/

/-- the derivatives at the roots (4.5) -/
lemma Φ₀_deriv_at_roots :
    deriv Φ₀ (-61) = -7887 / 40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 := sorry
lemma ω₀_deriv_at_roots :
    (derivative (rootPoly τ)).eval (-61) = -525312 ∧ (derivative (rootPoly τ)).eval 11 = 6912 ∧
    (derivative (rootPoly τ)).eval 15 = -6080 ∧ (derivative (rootPoly τ)).eval 35 = 46080 := sorry

/-- (5.1) -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tp 1 (μ y + σ y - t) - κ * tp 1 (μ y - σ y - t) + 249 * tp 2 (μ y - t)

/-- CORRECTION NEEDED: the paper's `Φ_y = Ψ_y` does not vanish at `y_i`.  Subtract the cubic
Lagrange interpolant of the values `Ψ_y(y_i)`, which tend to `Φ₀(t_i) = 0`. -/
def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Ψ y t - (Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))).eval t

lemma Φy_mem (y : Fin 4 → ℝ) (hy : Function.Injective y) : Φy y ∈ Sω 4 (rootPoly y) := sorry
lemma Φy_root (y : Fin 4 → ℝ) (hy : Function.Injective y) (i : Fin 4) : Φy y (y i) = 0 := sorry

/-- tube lemma (from `IsCompact.eventually_forall_of_forall_eventually`) -/
lemma eventually_pos_on_compact {F : (Fin 4 → ℝ) → ℝ → ℝ} {τ' : Fin 4 → ℝ} {K : Set ℝ}
    (hF : ∀ t ∈ K, ContinuousAt (Function.uncurry F) (τ', t)) (hK : IsCompact K)
    (h : ∀ t ∈ K, 0 < F τ' t) : ∀ᶠ y in 𝓝 τ', ∀ t ∈ K, 0 < F y t := sorry

/-- one-variable lemma (mean value theorem). -/
lemma pos_near_simple_root {p r : ℝ → ℝ} {a b z : ℝ} (hz : z ∈ Icc a b)
    (hp : Differentiable ℝ p) (hr : Differentiable ℝ r) (hpz : p z = 0) (hrz : r z = 0)
    (hd : ∀ t ∈ Icc a b, 0 < deriv p t * deriv r t) :
    ∀ t ∈ Icc a b, t ≠ z → 0 < p t * r t := sorry

/-- Prop 5.1: certificate for all `y` near `τ` -/
theorem prop5_1 : ∀ᶠ y in 𝓝 τ, StrictMono y ∧ (∀ i, -64 < y i ∧ y i < 64) ∧
    IsCertificateOn 64 4 (rootPoly y) (Φy y) := sorry

/-- **Theorem 1.1(b)** -/
theorem theorem1_1b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
    (∀ x ∈ U, Admissible x ∧ ∀ Ω, IsMirror 4 (rootPoly x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0) := sorry

end MirrorPoly
