import Mathlib

/-! Skeleton for Theorem 1.1. Every `sorry` is a proof obligation; there are no axioms. -/

open Polynomial MeasureTheory Set Filter
open scoped Topology Nat

namespace Mirror

/-! ## 0. Definitions -/

/-- `Ω^(j)` on `[a,b]`, one-sided at the endpoints. -/
noncomputable def D (a b : ℝ) (Ω : ℝ → ℝ) (j : ℕ) : ℝ → ℝ :=
  iteratedDerivWithin j Ω (Icc a b)

/-- `Ω^(n)`, meaningful almost everywhere on `[a,b]`. -/
noncomputable def topD (a b : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ :=
  deriv (D a b Ω (n - 1))

/-- `Ω ∈ W^{n,1}(a,b)`, for `n ≥ 1`. -/
structure IsSobolev (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞) Ω (Icc a b)
  ac : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b

/-- (1.1) -/
def ZeroEnds (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ j < n, D a b Ω j a = 0 ∧ D a b Ω j b = 0

/-- `Ω` is a mirror of `ω` on `[a,b]`: (1.1) and (1.2). -/
structure IsMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  sobolev : IsSobolev n a b Ω
  ends : ZeroEnds n a b Ω
  sign_top : ∀ᵐ x ∂volume.restrict (Icc a b),
    0 ≤ (-1 : ℝ) ^ n * topD a b n Ω x * ω.eval x
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc a b,
    0 ≤ (-1 : ℝ) ^ (n - s) * D a b Ω (n - s) x * (derivative^[s] ω).eval x

def OnlyZeroMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∀ Ω, IsMirror n a b ω Ω → EqOn Ω 0 (Icc a b)

def HasNonzeroMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ Ω, IsMirror n a b ω Ω ∧ ∃ x ∈ Icc a b, Ω x ≠ 0

/-- The monic polynomial with roots `y i`. -/
noncomputable def rootPoly {n : ℕ} (y : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (y i))

/-- `a < y₀ < ⋯ < y_{n-1} < b`. -/
def Admissible {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) : Prop :=
  StrictMono y ∧ ∀ i, y i ∈ Ioo a b

/-- `ω` is monic of degree `n` with `n` distinct roots in `(a,b)`. -/
def GoodPoly (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ y : Fin n → ℝ, Admissible a b y ∧ ω = rootPoly y

/-! ## Main theorem (targets) -/

def PartA : Prop :=
  ∀ n, 1 ≤ n → n ≤ 3 → ∀ ω, GoodPoly n (-1) 1 ω → HasNonzeroMirror n (-1) 1 ω

/-- The point (1.3). -/
noncomputable def pt : Fin 4 → ℝ := ![-61/64, 11/64, 15/64, 35/64]

def PartB : Prop :=
  ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ pt ∈ U ∧
    ∀ y ∈ U, Admissible (-1) 1 y ∧ OnlyZeroMirror 4 (-1) 1 (rootPoly y)

/-! ## 1. Roots of derivatives (Rolle) -/

/-- `ω^(s)` has `n - s` simple zeros in `(a,b)`. -/
theorem goodPoly_derivative {n s : ℕ} {a b : ℝ} {ω : ℝ[X]} (h : GoodPoly n a b ω) (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, Admissible a b z ∧
      derivative^[s] ω = C (n.descFactorial s : ℝ) * rootPoly z := by
  sorry

/-- Interlacing: between consecutive points of `a`, zeros of `ω^(s+1)`, `b` there is exactly
one zero of `ω^(s)`. -/
theorem interlace {n s : ℕ} {a b l r : ℝ} {ω : ℝ[X]} (h : GoodPoly n a b ω) (hs : s < n)
    (hlr : l < r)
    (hl : l = a ∨ (derivative^[s+1] ω).IsRoot l)
    (hr : r = b ∨ (derivative^[s+1] ω).IsRoot r)
    (hno : ∀ x ∈ Ioo l r, ¬ (derivative^[s+1] ω).IsRoot x) :
    ∃! z, z ∈ Ioo l r ∧ (derivative^[s] ω).IsRoot z := by
  sorry

/-! ## 2. Linear conditions and certificates -/

/-- `u_+^k`; for `k = 0` this is the indicator of `u > 0`. -/
noncomputable def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- Generators of (2.1): `x^k` (`k < n`) and `(c - x)_+^{s-1}` with `ω^(s)(c) = 0`. -/
def sGens (n : ℕ) (ω : ℝ[X]) : Set (ℝ → ℝ) :=
  {f | ∃ k < n, f = fun x => x ^ k} ∪
  {f | ∃ s c, 1 ≤ s ∧ s < n ∧ (derivative^[s] ω).IsRoot c ∧ f = fun x => tpow (s - 1) (c - x)}

def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (sGens n ω)

/-- Proposition 2.1. -/
theorem isMirror_iff {n : ℕ} {a b : ℝ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b)
    (hω : GoodPoly n a b ω) (hW : IsSobolev n a b Ω) (h0 : ZeroEnds n a b Ω) :
    IsMirror n a b ω Ω ↔
      (∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ (-1 : ℝ) ^ n * topD a b n Ω x * ω.eval x) ∧
      (∀ s, 1 ≤ s → s < n → ∀ c, (derivative^[s] ω).IsRoot c → D a b Ω (n - s) c = 0) := by
  sorry

/-- (2.2) -/
theorem integral_tpow_topD {n s : ℕ} {a b c : ℝ} {Ω : ℝ → ℝ} (hab : a < b)
    (hW : IsSobolev n a b Ω) (h0 : ZeroEnds n a b Ω) (hs : 1 ≤ s) (hsn : s ≤ n)
    (hc : c ∈ Icc a b) :
    ∫ x in a..b, tpow (s - 1) (c - x) * topD a b n Ω x = (s - 1)! * D a b Ω (n - s) c := by
  sorry

/-- Lemma 2.2. -/
theorem integral_S_topD {n : ℕ} {a b : ℝ} {ω : ℝ[X]} {Ω Φ : ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b)
    (hω : GoodPoly n a b ω) (hΩ : IsMirror n a b ω Ω) (hΦ : Φ ∈ S n ω) :
    ∫ x in a..b, Φ x * topD a b n Ω x = 0 := by
  sorry

/-- A function whose `n`-th derivative vanishes a.e. and satisfies (1.1) at `a` is zero. -/
theorem eqOn_zero_of_topD {n : ℕ} {a b : ℝ} {Ω : ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b)
    (hW : IsSobolev n a b Ω) (h0 : ZeroEnds n a b Ω)
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), topD a b n Ω x = 0) : EqOn Ω 0 (Icc a b) := by
  sorry

structure IsCertificate (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ S n ω
  pos : {x ∈ Icc a b | ¬ 0 < Φ x * ω.eval x}.Finite

/-- Corollary 2.3. -/
theorem onlyZeroMirror_of_certificate {n : ℕ} {a b : ℝ} {ω : ℝ[X]} {Φ : ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hω : GoodPoly n a b ω) (hΦ : IsCertificate n a b ω Φ) :
    OnlyZeroMirror n a b ω := by
  sorry

/-! ## 3. Degrees one, two and three -/

/-- `H_{a,b,c}` -/
noncomputable def hat (a b c x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by sorry

/-- (3.1) -/
theorem integral_id_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry

theorem degree_one {x₁ : ℝ} (h : x₁ ∈ Ioo (-1 : ℝ) 1) :
    IsMirror 1 (-1) 1 (X - C x₁) (hat (-1) x₁ 1) ∧ hat (-1) x₁ 1 x₁ ≠ 0 := by sorry

/-- `u = Ω'` in degree two. -/
noncomputable def u₂ (x₁ x₂ x : ℝ) : ℝ :=
  let μ := (x₁ + x₂) / 2
  2 * (μ + 1)⁻¹ * hat (-1) x₁ μ x - 2 * (1 - μ)⁻¹ * hat μ x₂ 1 x

theorem degree_two {x₁ x₂ : ℝ} (h₁ : -1 < x₁) (h₁₂ : x₁ < x₂) (h₂ : x₂ < 1) :
    let Ω := fun x => ∫ y in (-1 : ℝ)..x, u₂ x₁ x₂ y
    IsMirror 2 (-1) 1 ((X - C x₁) * (X - C x₂)) Ω ∧ Ω ((x₁ + x₂) / 2) ≠ 0 := by sorry

/-- Reflection `x ↦ -x` (used in degree three). -/
theorem IsMirror.reflect {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (hn : 1 ≤ n)
    (h : IsMirror n (-1) 1 ω Ω) :
    IsMirror n (-1) 1 (C ((-1 : ℝ) ^ n) * ω.comp (-X)) (fun x => Ω (-x)) := by sorry

/-- Data of the degree three case after the reduction (3.2). `m₁ = μ - σ`, `m₂ = μ + σ`. -/
structure Cubic where
  (x₁ x₂ x₃ σ η : ℝ)
  σ_pos : 0 < σ
  η_pos : 0 < η
  h₀ : -1 < x₁ - η
  h₁ : x₁ + η < (x₁ + x₂ + x₃) / 3 - σ
  h₁₂ : (x₁ + x₂ + x₃) / 3 - σ < x₂
  h₂₃ : x₂ < (x₁ + x₂ + x₃) / 3 + σ
  h₃ : (x₁ + x₂ + x₃) / 3 + σ < x₃ - η
  h₄ : x₃ + η < 1
  refl : (x₁ + x₂ + x₃) / 3 ≤ x₂

namespace Cubic
variable (c : Cubic)

noncomputable def μ : ℝ := (c.x₁ + c.x₂ + c.x₃) / 3
noncomputable def m₁ : ℝ := c.μ - c.σ
noncomputable def m₂ : ℝ := c.μ + c.σ
noncomputable def ω : ℝ[X] := (X - C c.x₁) * (X - C c.x₂) * (X - C c.x₃)

/-- (3.3), (3.4), the monotonicity conditions and `v ≠ 0`. -/
structure Good (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzOnWith K v (Icc (-1) 1)
  zeros : v (-1) = 0 ∧ v c.m₁ = 0 ∧ v c.m₂ = 0 ∧ v 1 = 0
  int_left : ∫ x in (-1 : ℝ)..c.μ, v x = 0
  int_right : ∫ x in c.μ..1, v x = 0
  moment : ∫ x in (-1 : ℝ)..1, (x - c.μ) * v x = 0
  mono₁ : MonotoneOn v (Icc (-1) c.x₁)
  anti₁ : AntitoneOn v (Icc c.x₁ c.x₂)
  mono₂ : MonotoneOn v (Icc c.x₂ c.x₃)
  anti₂ : AntitoneOn v (Icc c.x₃ 1)
  ne : ∃ x ∈ Icc (-1 : ℝ) 1, v x ≠ 0

theorem mirror_of_good {v : ℝ → ℝ} (hv : c.Good v)
    (hω : (derivative c.ω).IsRoot c.m₁ ∧ (derivative c.ω).IsRoot c.m₂) :
    let Ω := fun x => ∫ y in (-1 : ℝ)..x, (x - y) * v y
    IsMirror 3 (-1) 1 c.ω Ω ∧ ∃ x ∈ Icc (-1 : ℝ) 1, Ω x ≠ 0 := by sorry

/-- The class of bumps. -/
structure Bump (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K B
  nonneg : ∀ x, 0 ≤ B x
  supp : ∀ x ∉ Ioo c.m₁ c.m₂, B x = 0
  mono : MonotoneOn B (Icc c.m₁ c.x₂)
  anti : AntitoneOn B (Icc c.x₂ c.m₂)
  ne : ∃ x, B x ≠ 0

noncomputable def B₁ (x : ℝ) : ℝ := c.η⁻¹ * hat (c.x₁ - c.η) c.x₁ (c.x₁ + c.η) x
noncomputable def B₃ (x : ℝ) : ℝ := 4 / 3 * c.η⁻¹ * hat (c.x₃ - c.η) c.x₃ (c.x₃ + c.η / 2) x

noncomputable def vB (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in c.m₁..c.μ, B y) * c.B₁ x - B x + (∫ y in c.μ..c.m₂, B y) * c.B₃ x

noncomputable def d₁ : ℝ := c.μ - c.x₁
noncomputable def d₃ : ℝ := c.x₃ - c.μ - c.η / 6
noncomputable def k (x : ℝ) : ℝ := if x < c.μ then -c.d₁ + (c.μ - x) else c.d₃ - (x - c.μ)
noncomputable def M (B : ℝ → ℝ) : ℝ := ∫ x in c.m₁..c.m₂, c.k x * B x

theorem d_ineq : c.σ < c.d₃ ∧ c.d₃ < c.d₁ := by sorry

/-- `v_B` is good as soon as `M B = 0`. -/
theorem good_vB {B : ℝ → ℝ} (hB : c.Bump B) (hM : c.M B = 0) : c.Good (c.vB B) := by sorry

/-- `B' = H_{x₂-δ, x₂, m₂}` -/
theorem exists_M_pos : ∃ B, c.Bump B ∧ 0 < c.M B := by sorry

/-- `B''`: trapezoids tending to the indicator of `(m₁, m₂)`. -/
theorem exists_M_neg : ∃ B, c.Bump B ∧ c.M B < 0 := by sorry

/-- Convexity of the class and linearity of `M` (no intermediate value theorem needed). -/
theorem exists_M_zero : ∃ B, c.Bump B ∧ c.M B = 0 := by sorry

end Cubic

/-- A cubic satisfying (3.2) yields the data of `Cubic`. -/
theorem exists_cubic {x₁ x₂ x₃ : ℝ} (h₁ : -1 < x₁) (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) (h₃ : x₃ < 1)
    (h : (x₁ + x₂ + x₃) / 3 ≤ x₂) :
    ∃ c : Cubic, c.x₁ = x₁ ∧ c.x₂ = x₂ ∧ c.x₃ = x₃ ∧
      (derivative c.ω).IsRoot c.m₁ ∧ (derivative c.ω).IsRoot c.m₂ := by sorry

theorem partA : PartA := by sorry

/-! ## 4. The certificate in degree four (interval `[-64,64]`) -/

noncomputable def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
noncomputable def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
noncomputable def κ : ℝ := 171393 / 40
noncomputable def μ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def σ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ y) ^ 2) / 12)

/-- (5.1) -/
noncomputable def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (μ y + σ y - t) - κ * tpow 1 (μ y - σ y - t) + 249 * tpow 2 (μ y - t)

/-- (4.3) -/
noncomputable def Φ₀ (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

theorem μ_τ : μ τ = 0 := by sorry
theorem σ_τ : σ τ = 21 := by sorry
theorem Ψ_τ : Ψ τ = Φ₀ := by sorry

/-- (4.1): the zeros of `ω''` and `ω'''`, with `σ > 0`. -/
theorem roots_derivatives {y : Fin 4 → ℝ} (hy : StrictMono y) :
    0 < σ y ∧ (derivative^[2] (rootPoly y)).IsRoot (μ y + σ y) ∧
      (derivative^[2] (rootPoly y)).IsRoot (μ y - σ y) ∧
      (derivative^[3] (rootPoly y)).IsRoot (μ y) := by sorry

/-- (4.2) -/
theorem Ψ_mem {y : Fin 4 → ℝ} (hy : StrictMono y) : Ψ y ∈ S 4 (rootPoly y) := by sorry

/-- (4.4) -/
theorem Φ₀_piece₁ {t : ℝ} (h : t ≤ -21) : Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by
  sorry
theorem Φ₀_piece₂ {t : ℝ} (h : -21 ≤ t) (h' : t ≤ 0) :
    Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by sorry
theorem Φ₀_piece₃ {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 21) : Φ₀ t = (t - 11) * (t - 15) * (t - 77) := by
  sorry
theorem Φ₀_piece₄ {t : ℝ} (h : 21 ≤ t) : Φ₀ t = q t := by sorry

/-- (4.5) -/
theorem deriv_Φ₀_roots :
    deriv Φ₀ (-61) = -7887 / 40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 := by
  sorry
theorem derivative_ω₀_roots :
    (derivative (rootPoly τ)).eval (-61) = -525312 ∧ (derivative (rootPoly τ)).eval 11 = 6912 ∧
    (derivative (rootPoly τ)).eval 15 = -6080 ∧ (derivative (rootPoly τ)).eval 35 = 46080 := by
  sorry

/-- Proposition 4.1 (sign part). -/
theorem Φ₀_mul_pos {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64) (h : ∀ i, t ≠ τ i) :
    0 < Φ₀ t * (rootPoly τ).eval t := by sorry

theorem certificate_τ : IsCertificate 4 (-64) 64 (rootPoly τ) Φ₀ := by sorry

/-! ## 5. Stability

The paper takes `Φ_y = Ψ_y`. That is false (`paper_Ψ_not_certificate`): the zeros of `Ψ_y` move
away from the roots of `ω_y`. The repair subtracts the cubic interpolating `Ψ_y` at the roots. -/

theorem paper_Ψ_not_certificate : ∀ ε > 0, ∃ y : Fin 4 → ℝ, dist y τ < ε ∧
    ∃ t ∈ Ioo (-64 : ℝ) 64, Ψ y t * (rootPoly y).eval t < 0 := by
  intro ε hε
  -- move only the fourth root, from 35 to 35 + h
  set h : ℝ := min (ε / 2) 1 with hh
  have h0 : 0 < h := lt_min (by positivity) one_pos
  have h1 : h ≤ 1 := min_le_right _ _
  set y : Fin 4 → ℝ := ![-61, 11, 15, 35 + h] with hy
  refine ⟨y, ?_, ?_⟩
  · refine (dist_pi_lt_iff hε).2 fun i => ?_
    have h2 : h < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    fin_cases i <;> simp [hy, τ, abs_of_pos h0, hε, h2]
  have hμ : μ y = h / 4 := by
    simp [μ, hy, Fin.sum_univ_four]; ring
  have hσ : 21 ≤ σ y := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hμ]; simp [hy, Fin.sum_univ_four]; nlinarith
  -- the paper's Ψ_y does not vanish at the root 11
  have h11 : 0 < Ψ y 11 := by
    have a : 0 < μ y + σ y - 11 := by rw [hμ]; linarith
    have b : ¬ 0 < μ y - σ y - 11 := by rw [hμ]; linarith
    have c : ¬ 0 < μ y - 11 := by rw [hμ]; linarith
    simp only [Ψ, tpow, ite_eq_left a, ite_eq_right b, ite_eq_right c, q]
    rw [hμ]; linarith
  have htp : ∀ k, 1 ≤ k → tpow k = fun u => (max u 0) ^ k := by
    intro k hk; funext u
    unfold tpow
    split_ifs with hu
    · rw [max_eq_left hu.le]
    · rw [max_eq_right (not_lt.1 hu), zero_pow (by omega)]
  have hc : Continuous (Ψ y) := by
    unfold Ψ q
    rw [htp 1 le_rfl, htp 2 one_le_two]
    fun_prop
  have e1 : ∀ᶠ t in 𝓝[<] (11 : ℝ), 0 < Ψ y t :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds h11))
  have e2 : ∀ᶠ t in 𝓝[<] (11 : ℝ), t ∈ Ioo (10 : ℝ) 11 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨t, ht1, ht2⟩ := (e1.and e2).exists
  refine ⟨t, ⟨by linarith [ht2.1], by linarith [ht2.2]⟩, mul_neg_of_pos_of_neg ht1 ?_⟩
  have : (rootPoly y).eval t = (t + 61) * (t - 11) * (t - 15) * (t - (35 + h)) := by
    simp [rootPoly, hy, Fin.prod_univ_four, eval_mul]
  rw [this]
  have p1 : 0 < t + 61 := by linarith [ht2.1]
  have p2 : t - 11 < 0 := by linarith [ht2.2]
  have p3 : t - 15 < 0 := by linarith [ht2.2]
  have p4 : t - (35 + h) < 0 := by linarith [ht2.2]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg p1 p2) p3) p4

/-- Coefficients of the interpolating cubic. -/
noncomputable def coeffs (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (Matrix.vandermonde y)⁻¹.mulVec (fun i => Ψ y (y i))

noncomputable def corr (y : Fin 4 → ℝ) (t : ℝ) : ℝ := ∑ k : Fin 4, coeffs y k * t ^ (k : ℕ)

/-- The corrected certificate. -/
noncomputable def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - corr y t

theorem corr_interp {y : Fin 4 → ℝ} (hy : StrictMono y) (i : Fin 4) :
    corr y (y i) = Ψ y (y i) := by sorry

theorem Φ_mem {y : Fin 4 → ℝ} (hy : StrictMono y) : Φ y ∈ S 4 (rootPoly y) := by sorry

theorem continuous_Ψ : Continuous (fun p : (Fin 4 → ℝ) × ℝ => Ψ p.1 p.2) := by sorry

theorem tendsto_coeffs : Tendsto coeffs (𝓝 τ) (𝓝 0) := by sorry

/-- The polynomial that equals `Ψ_y` near the root `i`. -/
noncomputable def branch (y : Fin 4 → ℝ) : Fin 4 → ℝ[X] :=
  let Q : ℝ[X] := (X - C 35) * ((X - C 34) ^ 2 + C 71)
  let A := C 1440 * (C (μ y + σ y) - X)
  ![Q + A - C κ * (C (μ y - σ y) - X) + C 249 * (C (μ y) - X) ^ 2, Q + A, Q + A, Q]

theorem Ψ_eq_branch (i : Fin 4) : ∀ᶠ y in 𝓝 τ, ∀ t ∈ Icc (τ i - 1) (τ i + 1),
    Ψ y t = (branch y i).eval t := by sorry

/-- Near each root the derivatives of `Φ_y` and `ω_y` have the same constant sign `e`. -/
theorem deriv_sign (i : Fin 4) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ e : ℝ, ∀ᶠ y in 𝓝 τ,
    ∀ t ∈ Icc (τ i - δ) (τ i + δ),
      0 < e * deriv (Φ y) t ∧ 0 < e * (derivative (rootPoly y)).eval t := by sorry

/-- Two functions with a common zero and derivatives of the same constant sign. -/
theorem mul_pos_of_common_zero {f g : ℝ → ℝ} {l r z e t : ℝ}
    (hf : ∀ x ∈ Icc l r, DifferentiableAt ℝ f x) (hg : ∀ x ∈ Icc l r, DifferentiableAt ℝ g x)
    (hd : ∀ x ∈ Icc l r, 0 < e * deriv f x ∧ 0 < e * deriv g x)
    (hz : z ∈ Icc l r) (hfz : f z = 0) (hgz : g z = 0) (ht : t ∈ Icc l r) (htz : t ≠ z) :
    0 < f t * g t := by sorry

/-- Away from the roots positivity persists (compactness). -/
theorem pos_away {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ y in 𝓝 τ, ∀ t ∈ Icc (-64 : ℝ) 64,
    (∀ i, δ ≤ |t - τ i|) → 0 < Φ y t * (rootPoly y).eval t := by sorry

/-- Proposition 5.1. -/
theorem eventually_certificate : ∀ᶠ y in 𝓝 τ,
    Admissible (-64) 64 y ∧ IsCertificate 4 (-64) 64 (rootPoly y) (Φ y) := by sorry

/-- Scaling `t = T x`. -/
theorem onlyZeroMirror_scale {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 0 < T) {y : Fin n → ℝ}
    (h : OnlyZeroMirror n (-T) T (rootPoly (fun i => T * y i))) :
    OnlyZeroMirror n (-1) 1 (rootPoly y) := by sorry

theorem partB : PartB := by sorry

theorem theorem_1_1 : PartA ∧ PartB := ⟨partA, partB⟩

end Mirror
