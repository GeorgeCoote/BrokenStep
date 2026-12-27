import Mathlib
open Set MeasureTheory Polynomial

noncomputable section
namespace Mirror

/-- the interval [-T,T] -/
abbrev I (T : ℝ) : Set ℝ := Icc (-T) T

/-- k-th derivative on [-T,T] -/
def D (T : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k f (I T)

/-- W^{n,1}(-T,T): C^{n-1} with absolutely continuous (n-1)st derivative. -/
def InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (I T) ∧
  AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- ω = ∏ (X - x_i), monic with roots x : Fin n → ℝ. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- strictly increasing root vector inside (-T,T) -/
def Roots {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ (∀ i, -T < x i ∧ x i < T)

/-- Definition (mirror) -/
structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : InW T n Ω
  vanish : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign_zero : ∀ᵐ t ∂(volume.restrict (I T)),
    0 ≤ (-1) ^ n * D T n Ω t * (rootPoly x).eval t
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ I T,
    0 ≤ (-1) ^ (n - s) * D T (n - s) Ω t * (derivative^[s] (rootPoly x)).eval t

/-- scaling (§1) -/
theorem isMirror_scale {n : ℕ} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror 1 (fun i => x i / T) (fun t => Ω (T * t)) ↔ IsMirror T x Ω := by sorry

/-! ## §2 -/

/-- truncated powers u_+^k, with u_+^0 = 1_{u>0} -/
def tp (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- zeros of ω^{(s)} -/
def Sω {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ p : ℝ[X], p.natDegree < n ∧ f = fun t => p.eval t} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] (rootPoly x)).eval c = 0 ∧
        f = fun t => tp (s - 1) (c - t)})

theorem prop_2_1 {n : ℕ} (x : Fin n → ℝ) (hx : Roots 1 x) (Ω : ℝ → ℝ)
    (hΩ : InW 1 n Ω) (h1 : ∀ j < n, D 1 j Ω (-1) = 0 ∧ D 1 j Ω 1 = 0) :
    IsMirror 1 x Ω ↔
      (∀ᵐ t ∂(volume.restrict (I 1)), 0 ≤ (-1) ^ n * D 1 n Ω t * (rootPoly x).eval t) ∧
      ∀ s c, 1 ≤ s → s ≤ n - 1 → (derivative^[s] (rootPoly x)).eval c = 0 →
        D 1 (n - s) Ω c = 0 := by sorry

/-- Rolle: ω^{(s)} has n-s simple zeros in (-1,1) interlacing (needed for 2.1) -/
theorem rolle_zeros {n : ℕ} (x : Fin n → ℝ) (hx : Roots 1 x) (s : ℕ) (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, Roots 1 z ∧
      derivative^[s] (rootPoly x) = (n.descFactorial s : ℝ) • rootPoly z := by sorry

theorem taylor_identity {n : ℕ} (Ω : ℝ → ℝ) (hΩ : InW 1 n Ω)
    (h1 : ∀ j < n, D 1 j Ω (-1) = 0) (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ n) (c : ℝ) (hc : c ∈ I 1) :
    ∫ t in (-1:ℝ)..1, tp (s - 1) (c - t) * D 1 n Ω t = (s - 1).factorial * D 1 (n - s) Ω c := by sorry

theorem lemma_2_2 {n : ℕ} (x : Fin n → ℝ) (hx : Roots 1 x) (Ω : ℝ → ℝ)
    (hΩ : IsMirror 1 x Ω) (Φ : ℝ → ℝ) (hΦ : Φ ∈ Sω x) :
    ∫ t in (-1:ℝ)..1, Φ t * D 1 n Ω t = 0 := by sorry

def IsCertificate {n : ℕ} (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω x ∧ ∃ F : Finset ℝ, ∀ t ∈ I 1, t ∉ F → 0 < Φ t * (rootPoly x).eval t

theorem cor_2_3 {n : ℕ} (x : Fin n → ℝ) (hx : Roots 1 x) (Φ : ℝ → ℝ)
    (hΦ : IsCertificate x Φ) (Ω : ℝ → ℝ) (hΩ : IsMirror 1 x Ω) :
    ∀ t ∈ I 1, Ω t = 0 := by sorry

/-! ## §3 : n ≤ 3 -/

/-- hat function -/
def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

theorem hat_integral {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry
theorem hat_moment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

theorem degree_one (x : Fin 1 → ℝ) (hx : Roots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := by sorry
theorem degree_two (x : Fin 2 → ℝ) (hx : Roots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

/-- reflection: n = 3 -/
theorem reflect_mirror (x : Fin 3 → ℝ) (Ω : ℝ → ℝ) (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := by sorry

/-- Key lemma in degree 3: existence of v = Ω'' (the set 𝔅, functional M, IVT on a segment) -/
theorem degree_three_v (x1 x2 x3 : ℝ) (h : -1 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < 1)
    (hμ : (x1 + x2 + x3) / 3 ≤ x2) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ (∃ t, v t ≠ 0) ∧
      let μ := (x1 + x2 + x3) / 3
      let σ := Real.sqrt (((x1-μ)^2 + (x2-μ)^2 + (x3-μ)^2) / 6)   -- ω'=3((t-μ)²-σ²)
      v (-1) = 0 ∧ v (μ - σ) = 0 ∧ v (μ + σ) = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1:ℝ)..μ, v t) = 0 ∧ (∫ t in μ..1, v t) = 0 ∧ (∫ t in (-1:ℝ)..1, (t - μ) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) x1) ∧ MonotoneOn v (Icc x2 x3) ∧
      AntitoneOn v (Icc x1 x2) ∧ AntitoneOn v (Icc x3 1) := by sorry

theorem part_a (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Roots 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

/-! ## §4–5 : n = 4 -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Φ₀ (t : ℝ) : ℝ := q t + 1440 * tp 1 (21 - t) - κ * tp 1 (-21 - t) + 249 * tp 2 (-t)

/-- (4.1): mean and σ of the roots -/
def μ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ y) ^ 2) / 12)

theorem deriv_formulas (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[3] (rootPoly y)).eval t = 24 * (t - μ y) ∧
    (derivative^[2] (rootPoly y)).eval t = 12 * ((t - μ y) ^ 2 - σ y ^ 2) := by sorry

theorem σ_τ : σ τ = 21 ∧ μ τ = 0 := by sorry

theorem Φ₀_mem : Φ₀ ∈ Sω τ := by sorry

/-- (4.4) piecewise formulas, and Prop 4.1 (pure real arithmetic; nlinarith/polyrith per piece) -/
theorem prop_4_1 (t : ℝ) (ht : t ∈ Icc (-64:ℝ) 64) (hr : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Φ₀ t * (rootPoly τ).eval t := by sorry

def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tp 1 (μ y + σ y - t) - κ * tp 1 (μ y - σ y - t) + 249 * tp 2 (μ y - t)

theorem Ψ_mem (y : Fin 4 → ℝ) : Ψ y ∈ Sω y := by sorry

/-- continuity of μ, σ, Lagrange correction, perturbation: Prop 5.1 -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∀ Ω, IsMirror 64 y Ω → ∀ t ∈ I 64, Ω t = 0 := by sorry

theorem part_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (fun i => τ i / 64) ∈ U ∧
    (∀ x ∈ U, Roots 1 x) ∧ ∀ x ∈ U, ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ I 1, Ω t = 0 := by sorry

end Mirror
