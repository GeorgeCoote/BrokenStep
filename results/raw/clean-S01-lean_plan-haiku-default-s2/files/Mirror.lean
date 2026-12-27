import Mathlib

/-!
# Formalisation plan for Theorem 1.1 (mirrors of polynomials with real roots)

This file contains the *statements* of the definitions and of the intermediate
results of the paper (`paper.pdf`). Proofs are `sorry` placeholders; see `PLAN.md`
for the proof strategy and the status of each item.

Conventions
* Everything is stated on `[-T, T]` with `T > 0`; the paper's `[-1, 1]` is `T = 1`.
* `x : Fin n → ℝ` is a root vector; `rootPoly x = ∏ (X - x i)`.
* No axioms are used: all literature inputs that the proof needs (Rolle's theorem
  for real polynomials, Taylor's formula with integral remainder for absolutely
  continuous functions, Lagrange interpolation, the intermediate value theorem)
  are in Mathlib.
-/

open Polynomial MeasureTheory Set intervalIntegral Filter Topology
open scoped Interval

noncomputable section

namespace Mirror

/-! ## §0. Basic objects -/

/-- The monic polynomial with prescribed roots `x 0, …, x (n-1)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Root vectors on `(-T, T)`: strictly increasing and inside `(-T, T)`. -/
def IsRootVec {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `s`-th formal derivative of a polynomial. -/
def pderiv (s : ℕ) (p : ℝ[X]) : ℝ[X] := derivative^[s] p

/-- The truncated power `(c - x)_+^k` of the paper, with `u^0_+ = 1` iff `u > 0`. -/
def tpow (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then (if x < c then 1 else 0) else (max (c - x) 0) ^ k

/-- `W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]`, with `(n-1)`-st derivative absolutely
continuous. The `n`-th derivative is `iteratedDerivWithin n Ω`, defined a.e. -/
def IsW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- Boundary conditions (1.1): `Ω^{(j)}(±T) = 0` for `0 ≤ j ≤ n-1`. -/
def BdryZero (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
    iteratedDerivWithin j Ω (Icc (-T) T) T = 0

/-- A mirror of `ω` on `[-T, T]` (Definition in §1, conditions (1.1)–(1.2)).
`sign_s0` is the `s = 0` case of (1.2), which only needs to hold a.e.;
`sign_s` is the case `1 ≤ s ≤ n`, which must hold at every point of `[-T, T]`. -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem_W : IsW T n Ω
  bdry : BdryZero T n Ω
  sign_s0 : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) x * (pderiv 0 ω).eval x
  sign_s : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) x *
      (pderiv s ω).eval x

/-- "Non-zero": `Ω` is not identically zero on `[-T, T]`. -/
def NonzeroOn (T : ℝ) (Ω : ℝ → ℝ) : Prop := ∃ t ∈ Icc (-T) T, Ω t ≠ 0

/-- The space `S_ω` of (2.1): `P_{n-1}` plus the truncated powers `(c-x)_+^{s-1}`
for `1 ≤ s ≤ n-1` and zeros `c ∈ (-T,T)` of `ω^{(s)}`. -/
def Sgen (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.natDegree < n ∧ f = fun x => p.eval x} ∪
     {f | ∃ (s : ℕ) (c : ℝ), 1 ≤ s ∧ s ≤ n - 1 ∧ c ∈ Ioo (-T) T ∧
        (pderiv s ω).eval c = 0 ∧ f = tpow c (s - 1)})

/-- A certificate (Corollary 2.3): `Φ ∈ S_ω` with `Φ ω > 0` off a finite set. -/
def IsCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sgen T n ω ∧ {x ∈ Icc (-T) T | Φ x * ω.eval x ≤ 0}.Finite

/-- Condition (i) of Proposition 2.1. -/
def CondI (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) x * (pderiv 0 ω).eval x

/-- Condition (ii) of Proposition 2.1. -/
def CondII (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Ioo (-T) T, (pderiv s ω).eval c = 0 →
    iteratedDerivWithin (n - s) Ω (Icc (-T) T) c = 0

/-- The hat function of §3: `1` at `b`, `0` outside `(a, c)`, affine on `[a,b]` and `[b,c]`. -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

/-! ## §2. Linear conditions and certificates -/

/-- Rolle structure (preamble of §2): for `s < n`, `ω^{(s)}` has exactly `n - s`
simple zeros, all in `(-T, T)`. -/
theorem roots_pderiv {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsRootVec T x) :
    ∀ s < n, ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo (-T) T) ∧
      (pderiv s (rootPoly x)).roots = Finset.univ.val.map z := by
  sorry

/-- Interlacing (preamble of §2): between consecutive zeros `c < c'` of `ω^{(s+1)}`
(with `±T` as sentinels) there is exactly one zero of `ω^{(s)}`. -/
theorem interlace {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : IsRootVec T x) :
    ∀ s, s + 1 < n → ∀ c c' : ℝ, -T ≤ c → c < c' → c' ≤ T →
      (∀ y ∈ Ioo c c', (pderiv (s + 1) (rootPoly x)).eval y ≠ 0) →
      (c = -T ∨ (pderiv (s + 1) (rootPoly x)).eval c = 0) →
      (c' = T ∨ (pderiv (s + 1) (rootPoly x)).eval c' = 0) →
      ∃! z, z ∈ Ioo c c' ∧ (pderiv s (rootPoly x)).eval z = 0 := by
  sorry

/-- Proposition 2.1: for `ω = rootPoly x`, a function satisfying (1.1) and `W^{n,1}`
is a mirror iff (i) and (ii) hold. -/
theorem prop21 {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : IsRootVec T x) {Ω : ℝ → ℝ} (hW : IsW T n Ω) (hb : BdryZero T n Ω) :
    IsMirror T n (rootPoly x) Ω ↔
      (CondI T n (rootPoly x) Ω ∧ CondII T n (rootPoly x) Ω) := by
  sorry

/-- Taylor moment identity (2.2), with `(c - x)_+^{s-1}` for `1 ≤ s ≤ n` and `c ∈ [-T,T]`.
Proof: Mathlib's `taylor_integral_remainder_of_absolutelyContinuous` at `-T`, using (1.1). -/
theorem taylor_moment {T : ℝ} {n : ℕ} {Ω : ℝ → ℝ} (hW : IsW T n Ω) (hb : BdryZero T n Ω)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ x in (-T)..T, tpow c (s - 1) x * iteratedDerivWithin n Ω (Icc (-T) T) x =
      ((s - 1).factorial : ℝ) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) c := by
  sorry

/-- Lemma 2.2: every mirror is orthogonal to `S_ω` against `Ω^{(n)}`. -/
theorem orth_S {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : IsRootVec T x) {Ω : ℝ → ℝ} (hΩ : IsMirror T n (rootPoly x) Ω)
    {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sgen T n (rootPoly x)) :
    ∫ t in (-T)..T, Φ t * iteratedDerivWithin n Ω (Icc (-T) T) t = 0 := by
  sorry

/-- Corollary 2.3: a certificate forces the zero function to be the only mirror. -/
theorem cor23 {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : IsRootVec T x) {Φ : ℝ → ℝ} (hcert : IsCertificate T n (rootPoly x) Φ)
    {Ω : ℝ → ℝ} (hΩ : IsMirror T n (rootPoly x) Ω) :
    ∀ t ∈ Icc (-T) T, Ω t = 0 := by
  sorry

/-! ## §3. Degrees one, two and three -/

/-- (3.1): integral and first moment of a hat function. -/
theorem hat_integral {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 ∧ ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by
  sorry

/-- Degree one: `Ω = H_{-1, x1, 1}`. -/
theorem thmA_deg1 {x1 : ℝ} (hx : x1 ∈ Ioo (-1 : ℝ) 1) :
    IsMirror 1 1 (rootPoly (fun _ : Fin 1 => x1)) (hat (-1) x1 1) := by
  sorry

/-- Degree two: `Ω(x) = ∫_{-1}^x u`, with `u` the combination of two hat functions. -/
def deg2u (x1 x2 : ℝ) (t : ℝ) : ℝ :=
  2 / ((x1 + x2) / 2 + 1) * hat (-1) x1 ((x1 + x2) / 2) t
    - 2 / (1 - (x1 + x2) / 2) * hat ((x1 + x2) / 2) x2 1 t

def deg2Ω (x1 x2 : ℝ) (t : ℝ) : ℝ := ∫ y in (-1 : ℝ)..t, deg2u x1 x2 y

theorem thmA_deg2 {x1 x2 : ℝ} (h : -1 < x1 ∧ x1 < x2 ∧ x2 < 1) :
    IsMirror 1 2 (rootPoly ![x1, x2]) (deg2Ω x1 x2) := by
  sorry

/-- The reflection `ω ↦ (-1)^n ω(-X)` of §3 (the paper's `-ω(-x)` for odd `n`). -/
def reflPoly (n : ℕ) (ω : ℝ[X]) : ℝ[X] := C ((-1 : ℝ) ^ n) * ω.comp (-X)

/-- Reflection invariance of mirrors (§3, "if Ω is a mirror of ω then Ω(-·) is a mirror
of reflPoly ω"). -/
theorem mirror_reflect {T : ℝ} {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ}
    (h : IsMirror T n ω Ω) : IsMirror T n (reflPoly n ω) (fun t => Ω (-t)) := by
  sorry

/-- The Lipschitz function `v = Ω''` for degree three (3.3)–(3.4) and the monotonicity
pattern of §3; `v ≠ 0`. Here `μ, m1, m2` are the zeros of `ω''`, `ω'` (`m1 = μ-σ`,
`m2 = μ+σ`). -/
theorem deg3_v_exists {x1 x2 x3 μ σ : ℝ} (hσ : 0 < σ)
    (hord : -1 < x1 ∧ x1 < μ - σ ∧ μ - σ < x2 ∧ x2 < μ + σ ∧ μ + σ < x3 ∧ x3 < 1)
    (hμ : x1 + x2 + x3 = 3 * μ) (hmid : μ ≤ x2) :
    ∃ v : ℝ → ℝ,
      ∃ K : NNReal, LipschitzOnWith K v (Icc (-1) 1) ∧
      v (-1) = 0 ∧ v (μ - σ) = 0 ∧ v (μ + σ) = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..μ, v t = 0) ∧ (∫ t in μ..1, v t = 0) ∧
      (∫ t in (-1 : ℝ)..1, (t - μ) * v t = 0) ∧
      MonotoneOn v (Icc (-1) x1) ∧ AntitoneOn v (Icc x1 x2) ∧
      MonotoneOn v (Icc x2 x3) ∧ AntitoneOn v (Icc x3 1) ∧
      (∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0) := by
  sorry

/-- The admissible class `𝓑` of the paper (convex; §3 degree three). -/
def admB (m1 m2 x2 : ℝ) : Set (ℝ → ℝ) :=
  {B | (∀ t, 0 ≤ B t) ∧ ∃ K : NNReal, LipschitzOnWith K B (Icc (-1) 1) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, t ∉ Ioo m1 m2 → B t = 0) ∧
    MonotoneOn B (Icc m1 x2) ∧ AntitoneOn B (Icc x2 m2) ∧ (∃ t, B t ≠ 0)}

/-- The admissible class is convex (the set is closed under convex combinations). -/
theorem admB_convex (m1 m2 x2 : ℝ) : Convex ℝ (admB m1 m2 x2) := by
  sorry

/-- The affine functional `M(B) = ∫_{m1}^{m2} k(x) B(x) dx` with
`k(x) = -d1 + (μ-x)` for `x < μ` and `k(x) = d3 - (x-μ)` for `x ≥ μ`. -/
def deg3k (μ d1 d3 : ℝ) (x : ℝ) : ℝ := if x < μ then -d1 + (μ - x) else d3 - (x - μ)

def deg3M (μ m1 m2 d1 d3 : ℝ) (B : ℝ → ℝ) : ℝ :=
  ∫ x in m1..m2, deg3k μ d1 d3 x * B x

/-- Trapezoid `B''` of the paper: `1` on `[a+δ, b-δ]`, `0` outside `(a,b)`, affine on the
two remaining pieces. -/
def plateau (a b δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ b ≤ t then 0 else if t ≤ a + δ then (t - a) / δ
  else if t ≥ b - δ then (b - t) / δ else 1

/-- The two test functions `B'` (hat) and `B''` (trapezoid) lie in `𝓑` and give
`M(B') > 0 > M(B'')` for small `δ`. Uses `d3 > σ`, `d3 < d1`, `M(B'') → σ (d3 - d1)`,
where `d1 = μ - x1` and `d3 = x3 - μ - η/6` as in (3.5). -/
theorem deg3_test_functions {x1 x2 x3 μ σ η : ℝ} (hσ : 0 < σ)
    (hord : -1 < x1 ∧ x1 < μ - σ ∧ μ - σ < x2 ∧ x2 < μ + σ ∧ μ + σ < x3 ∧ x3 < 1)
    (hμ : x1 + x2 + x3 = 3 * μ) (hmid : μ ≤ x2) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      hat (x2 - δ) x2 (μ + σ) ∈ admB (μ - σ) (μ + σ) x2 ∧
      plateau (μ - σ) (μ + σ) δ ∈ admB (μ - σ) (μ + σ) x2 ∧
      0 < deg3M μ (μ - σ) (μ + σ) (μ - x1) ((x3 - μ) - η / 6)
          (hat (x2 - δ) x2 (μ + σ)) ∧
      deg3M μ (μ - σ) (μ + σ) (μ - x1) ((x3 - μ) - η / 6)
          (plateau (μ - σ) (μ + σ) δ) < 0 := by
  sorry

/-- Intermediate value step: the segment from `B'` to `B''` lies in `𝓑` (convexity) and
`M` is affine along it, so some point of the segment has `M = 0`. -/
theorem deg3_ivt {μ m1 m2 x2 d1 d3 : ℝ} {B₁ B₂ : ℝ → ℝ}
    (hB₁ : B₁ ∈ admB m1 m2 x2) (hB₂ : B₂ ∈ admB m1 m2 x2)
    (h₁ : 0 < deg3M μ m1 m2 d1 d3 B₁) (h₂ : deg3M μ m1 m2 d1 d3 B₂ < 0) :
    ∃ B ∈ admB m1 m2 x2, deg3M μ m1 m2 d1 d3 B = 0 := by
  sorry

/-- Degree three: `Ω(t) = ∫_{-1}^t (t - y) v(y) dy` is a mirror, and it is non-zero. -/
theorem thmA_deg3 {x : Fin 3 → ℝ} (hx : IsRootVec 1 x) :
    ∃ Ω, IsMirror 1 3 (rootPoly x) Ω ∧ NonzeroOn 1 Ω := by
  sorry

/-! ## §4. A certificate in degree four -/

/-- The root vector `τ = (-61, 11, 15, 35)` of (1.3) (in the scale `I = [-64,64]`). -/
def tau : Fin 4 → ℝ := ![-61, 11, 15, 35]

def kappa : ℝ := 171393 / 40

def q4 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- The certificate `Φ0` of (4.3). -/
def Phi0 (t : ℝ) : ℝ :=
  q4 t + 1440 * tpow 21 1 t - kappa * tpow (-21) 1 t + 249 * tpow 0 2 t

/-- (4.1): for a monic quartic with roots `y`, `ω'' = 12((t-μ)^2 - σ^2)`, `ω''' = 24(t-μ)`. -/
def mu4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

def sigma4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu4 y) ^ 2) / 12)

theorem quartic_formula (y : Fin 4 → ℝ) :
    pderiv 2 (rootPoly y) = C 12 * ((X - C (mu4 y)) ^ 2 - C (sigma4 y ^ 2)) ∧
    pderiv 3 (rootPoly y) = C 24 * (X - C (mu4 y)) := by
  sorry

/-- Membership `Φ0 ∈ S_{ω0}` (via (4.2) with `μ = 0`, `σ = 21`). -/
theorem prop41_mem : Phi0 ∈ Sgen 64 4 (rootPoly tau) := by
  sorry

/-- Proposition 4.1 (positivity): `Φ0 ω0 > 0` on `I \ {roots}`. -/
theorem prop41_pos : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Phi0 t * (rootPoly tau).eval t := by
  sorry

/-- Consequence: `Φ0` is a certificate for `ω0` on `I`. -/
theorem prop41_cert : IsCertificate 64 4 (rootPoly tau) Phi0 := by
  sorry

/-- (4.5): the derivative values at the roots (certified by polynomial identities on the
piece containing each root; `ω0` values are `norm_num` checks). -/
theorem prop41_derivs :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧
    deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 ∧
    (pderiv 1 (rootPoly tau)).eval (-61) = -525312 ∧
    (pderiv 1 (rootPoly tau)).eval 11 = 6912 ∧
    (pderiv 1 (rootPoly tau)).eval 15 = -6080 ∧
    (pderiv 1 (rootPoly tau)).eval 35 = 46080 := by
  sorry

/-! ## §5. Stability -/

/-- The perturbed certificate `Ψ_y` of (5.1). -/
def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q4 t + 1440 * tpow (mu4 y + sigma4 y) 1 t - kappa * tpow (mu4 y - sigma4 y) 1 t +
    249 * tpow (mu4 y) 2 t

/-- `Ψ_y ∈ S_{ω_y}` whenever the three breakpoints lie in `(-64, 64)` and `σ_y > 0`. -/
theorem stab_mem {y : Fin 4 → ℝ} (hy : IsRootVec 64 y) (hσ : 0 < sigma4 y)
    (h₁ : mu4 y + sigma4 y ∈ Ioo (-64 : ℝ) 64) (h₂ : mu4 y - sigma4 y ∈ Ioo (-64 : ℝ) 64)
    (h₃ : mu4 y ∈ Ioo (-64 : ℝ) 64) :
    Psi y ∈ Sgen 64 4 (rootPoly y) := by
  sorry

/-- The cubic correction `p_y` interpolating `Ψ_y` at the roots `y_i` (Lagrange). -/
def corr (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ y (fun i => Psi y (y i))

/-- The correction tends to `0` uniformly on `I`. -/
theorem corr_tendsto :
    TendstoUniformlyOn (fun y t => (corr y).eval t) (fun _ : ℝ => (0 : ℝ))
      (𝓝 tau) (Icc (-64 : ℝ) 64) := by
  sorry

/-- Local sign lemma (pure analysis): if `f, g` vanish at `c ∈ J` and have derivatives of
the same strict sign on the interval `J`, then `f g > 0` on `J \ {c}`. -/
theorem local_sign {f g : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Icc a b)
    (hf : DifferentiableOn ℝ f (Icc a b)) (hg : DifferentiableOn ℝ g (Icc a b))
    (hfc : f c = 0) (hgc : g c = 0)
    (hsign : (∀ x ∈ Icc a b, 0 < deriv f x ∧ 0 < deriv g x) ∨
      (∀ x ∈ Icc a b, deriv f x < 0 ∧ deriv g x < 0)) :
    ∀ x ∈ Icc a b, x ≠ c → 0 < f x * g x := by
  sorry

/-- Proposition 5.1 (stability): for `y` near `τ`, `ω_y` has only the zero mirror on `I`. -/
theorem prop51 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - tau i| < ε) →
    IsRootVec 64 y → ∀ Ω, IsMirror 64 4 (rootPoly y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-! ## §1 (scaling) and proof of Theorem 1.1 -/

/-- Scaling (§1): mirrors on `[-1,1]` and on `[-T,T]` correspond. -/
theorem scaling {T : ℝ} (hT : 0 < T) {n : ℕ} (x : Fin n → ℝ) (Ω' : ℝ → ℝ) :
    IsMirror 1 n (rootPoly (fun i => x i / T)) Ω' ↔
      IsMirror T n (rootPoly x) (fun t => Ω' (t / T)) := by
  sorry

/-- **Theorem 1.1(a).** -/
theorem thmA {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ} (hx : IsRootVec 1 x) :
    ∃ Ω, IsMirror 1 n (rootPoly x) Ω ∧ NonzeroOn 1 Ω := by
  sorry

/-- **Theorem 1.1(b).** There is a non-empty open `U` of root vectors in `(-1,1)`
containing `(-61/64, 11/64, 15/64, 35/64)` such that the only mirror of every
`ω` with root vector in `U` is `0`. -/
theorem thmB : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧
    U ⊆ {x | IsRootVec 1 x} ∧
    (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
    ∀ x ∈ U, ∀ Ω, IsMirror 1 4 (rootPoly x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

end Mirror
