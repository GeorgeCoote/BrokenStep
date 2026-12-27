import Mathlib

/-!
# Lean statements for the paper "Mirroring the sign patterns of the derivatives
# of a polynomial with real roots" (Theorem 1.1)

This file contains *statements only*: every theorem is proved by `sorry`, and the only
`axiom` is a standard result from the literature that is not in Mathlib (Taylor's formula
with integral remainder for W^{n,1} functions).  No result proved in the paper is axiomatised.

Conventions
* Functions are `ℝ → ℝ`; the interval is `[-T, T]` (the paper uses `T = 1` and `T = 64`).
* A root vector is `x : Fin n → ℝ`, and `ω = omegaOf x = ∏ i, (t - x i)` is monic.
* Ω^{(n)} is represented by a function `g` (the a.e. derivative of Ω^{(n-1)}).
* Derivatives of order < n of Ω are classical on `[-T,T]` (`iteratedDerivWithin`).
-/

open Set MeasureTheory Polynomial
open scoped Interval

noncomputable section

namespace Mirror

/-! ## §0. Basic objects -/

/-- The monic polynomial ω(t) = ∏ᵢ (t - xᵢ), as a function. -/
def omegaOf {n : ℕ} (x : Fin n → ℝ) : ℝ → ℝ := fun t => ∏ i, (t - x i)

/-- Admissible root vector on `[-T,T]`: strictly increasing with entries in `(-T,T)`. -/
def GoodRoots {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- The truncated power `u₊^k`: equals `u^k` if `u > 0` and `0` otherwise.
For `k = 0` this is the indicator of `(0, ∞)`, matching the paper's convention `u₊⁰`. -/
def truncPow (u : ℝ) (k : ℕ) : ℝ := if 0 < u then u ^ k else 0

/-- The classical `s`-th derivative of `Ω` on `[-T,T]`. -/
def dOn (T : ℝ) (Ω : ℝ → ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  iteratedDerivWithin s Ω (Icc (-T) T) t

/-- `Ω ∈ W^{n,1}(-T,T)` with `Ω^{(n)} = g`.  Integral form of the usual definition:
`Ω ∈ C^{n-1}[-T,T]`, and `Ω^{(n-1)}` is absolutely continuous with a.e. derivative
`g ∈ L¹`, i.e. `Ω^{(n-1)}(t) = Ω^{(n-1)}(-T) + ∫_{-T}^t g`. -/
def IsW1 (T : ℝ) (n : ℕ) (Ω g : ℝ → ℝ) : Prop :=
  1 ≤ n ∧
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
  IntegrableOn g (Icc (-T) T) ∧
  ∀ t ∈ Icc (-T) T, dOn T Ω (n - 1) t = dOn T Ω (n - 1) (-T) + ∫ u in (-T)..t, g u

/-- **Definition (mirror)**, on `[-T,T]`, with `Ω^{(n)} = g`.
Conditions (1.1) (vanishing at both ends), and (1.2) for `s = 0` (a.e.) and `1 ≤ s ≤ n`
(everywhere on `[-T,T]`). -/
def IsMirror (T : ℝ) (n : ℕ) (x : Fin n → ℝ) (Ω g : ℝ → ℝ) : Prop :=
  IsW1 T n Ω g ∧
  (∀ j < n, dOn T Ω j (-T) = 0 ∧ dOn T Ω j T = 0) ∧                              -- (1.1)
  (∀ᵐ t ∂(volume.restrict (Icc (-T) T)), (-1 : ℝ) ^ n * g t * omegaOf x t ≥ 0) ∧  -- (1.2), s = 0
  (∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
      (-1 : ℝ) ^ (n - s) * dOn T Ω (n - s) t * iteratedDeriv s (omegaOf x) t ≥ 0)  -- (1.2), s ≥ 1

/-- `Ω` vanishes identically on `[-T,T]`. -/
def IsZeroOn (T : ℝ) (Ω : ℝ → ℝ) : Prop := ∀ t ∈ Icc (-T) T, Ω t = 0

/-- **The space S_ω** of (2.1):
`P_{n-1} + span{ (c - x)_+^{s-1} : 1 ≤ s ≤ n-1, ω^{(s)}(c) = 0 }`. -/
def InSpaceS (T : ℝ) (n : ℕ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∃ (p : ℝ[X]) (m : ℕ) (c : Fin m → ℝ) (s : Fin m → ℕ) (a : Fin m → ℝ),
    p.natDegree ≤ n - 1 ∧
    (∀ k, 1 ≤ s k ∧ s k ≤ n - 1 ∧ c k ∈ Icc (-T) T ∧
        iteratedDeriv (s k) (omegaOf x) (c k) = 0) ∧
    ∀ t, Φ t = p.eval t + ∑ k, a k * truncPow (c k - t) (s k - 1)

/-- **Certificate** (after Corollary 2.3): `Φ ∈ S_ω` and `Φ ω > 0` off a finite set. -/
def IsCertificate (T : ℝ) (n : ℕ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  InSpaceS T n x Φ ∧
  ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * omegaOf x t

/-- Hat function `H_{a,b,c}`: zero outside `(a,c)`, equal to `1` at `b`, affine on `[a,b]`, `[b,c]`. -/
def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ c ≤ t then 0
  else if t ≤ b then (t - a) / (b - a)
  else (c - t) / (c - b)

/-! ## Axiom (the only one): standard result not in Mathlib -/

/-- **AXIOM (standard).** Taylor's formula with integral remainder for `W^{n,1}`:
if `Ω^{(j)}(-T) = 0` for `j < n` and `1 ≤ s ≤ n`, then for `c ∈ [-T,T]`
`Ω^{(n-s)}(c) = (1/(s-1)!) ∫_{-T}^{c} (c-t)^{s-1} Ω^{(n)}(t) dt`.
Written with `truncPow`, the integral over `[-T,T]` is the same integral. -/
axiom taylor_integral_remainder {T : ℝ} {n : ℕ} {Ω g : ℝ → ℝ} (hW : IsW1 T n Ω g)
    (hbc : ∀ j < n, dOn T Ω j (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc (-T) T) :
    dOn T Ω (n - s) c =
      (1 / ((s - 1).factorial : ℝ)) * ∫ t in (-T)..T, truncPow (c - t) (s - 1) * g t

/-! ## §1. Scaling -/

/-- Scaling: a mirror of the monic `ω` with roots `x/T` on `[-1,1]` is the same as a mirror
of the monic `ω` with roots `x` on `[-T,T]`, via `Ω ↦ Ω(·/T)` and `g ↦ g(·/T)/T^n`.
(Paper, §1: the derivatives are only multiplied by positive constants.) -/
theorem mirror_scaling {n : ℕ} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (Ω g : ℝ → ℝ) :
    IsMirror 1 n (fun i => x i / T) Ω g ↔
      IsMirror T n x (fun t => Ω (t / T)) (fun t => g (t / T) / T ^ n) := by
  sorry

/-! ## §2. Linear conditions and certificates -/

/-- Rolle count (§2, first paragraph): for `s < n`, `ω^{(s)}` has exactly `n - s` zeros in
`(-T,T)`, and they are simple. -/
theorem deriv_zeros {T : ℝ} {n : ℕ} (hT : 0 < T) (x : Fin n → ℝ) (hx : GoodRoots T x)
    (s : ℕ) (hs : s < n) :
    Set.ncard {t | t ∈ Ioo (-T) T ∧ iteratedDeriv s (omegaOf x) t = 0} = n - s ∧
    ∀ t ∈ Ioo (-T) T, iteratedDeriv s (omegaOf x) t = 0 →
      deriv (iteratedDeriv s (omegaOf x)) t ≠ 0 := by
  sorry

/-- **Proposition 2.1.** For `Ω ∈ W^{n,1}` satisfying (1.1), `Ω` is a mirror iff
(i) `(-1)^n Ω^{(n)} ω ≥ 0` a.e., and (ii) `Ω^{(n-s)}(c) = 0` whenever `1 ≤ s ≤ n-1`
and `ω^{(s)}(c) = 0`. -/
theorem mirror_iff_linear {T : ℝ} (hT : 0 < T) {n : ℕ} (x : Fin n → ℝ) (hx : GoodRoots T x)
    (Ω g : ℝ → ℝ) (hW : IsW1 T n Ω g)
    (hbc : ∀ j < n, dOn T Ω j (-T) = 0 ∧ dOn T Ω j T = 0) :
    IsMirror T n x Ω g ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-T) T)), (-1 : ℝ) ^ n * g t * omegaOf x t ≥ 0) ∧
       (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-T) T,
          iteratedDeriv s (omegaOf x) c = 0 → dOn T Ω (n - s) c = 0)) := by
  sorry

/-- **Lemma 2.2.** If `Ω` is a mirror, then `∫ Φ Ω^{(n)} = 0` for every `Φ ∈ S_ω`. -/
theorem orthogonality_of_mirror {T : ℝ} {n : ℕ} (x : Fin n → ℝ) (Ω g : ℝ → ℝ)
    (hM : IsMirror T n x Ω g) (Φ : ℝ → ℝ) (hΦ : InSpaceS T n x Φ) :
    ∫ t in (-T)..T, Φ t * g t = 0 := by
  sorry

/-- **Corollary 2.3.** If a certificate exists for `ω`, the only mirror of `ω` is `0`. -/
theorem zero_mirror_of_certificate {T : ℝ} (hT : 0 < T) {n : ℕ} (x : Fin n → ℝ)
    (Φ : ℝ → ℝ) (hcert : IsCertificate T n x Φ)
    (Ω g : ℝ → ℝ) (hM : IsMirror T n x Ω g) :
    IsZeroOn T Ω := by
  sorry

/-! ## §3. Degrees one, two and three -/

/-- (3.1) The hat function has integral `(c-a)/2`. -/
theorem hat_integral {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t in a..c, hat a b c t = (c - a) / 2 := by
  sorry

/-- (3.1) First moment of the hat function. -/
theorem hat_moment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t in a..c, t * hat a b c t = (a + b + c) * (c - a) / 6 := by
  sorry

/-- Degree one: `Ω = H_{-1,x₁,1}` is a non-zero mirror. -/
theorem deg1_mirror {T : ℝ} (hT : 0 < T) (x : Fin 1 → ℝ) (hx : GoodRoots T x) :
    ∃ Ω g : ℝ → ℝ, IsMirror T 1 x Ω g ∧ ¬ IsZeroOn T Ω := by
  sorry

/-- Degree two: `Ω(x) = ∫_{-1}^x u` with `u = 2(µ+1)⁻¹H_{-1,x₁,µ} - 2(1-µ)⁻¹H_{µ,x₂,1}`,
`µ = (x₁+x₂)/2`, is a non-zero mirror. -/
theorem deg2_mirror {T : ℝ} (hT : 0 < T) (x : Fin 2 → ℝ) (hx : GoodRoots T x) :
    ∃ Ω g : ℝ → ℝ, IsMirror T 2 x Ω g ∧ ¬ IsZeroOn T Ω := by
  sorry

/-- Reflection (§3): for odd `n`, `t ↦ Ω(-t)` is a mirror of the monic `-ω(-t)`.
NOTE: the sign of the reflected condition is `(-1)^{n+1}`, so this needs `n` odd.
The paper's justification (factors `(-1)^{n-s}`, `(-1)^{n+s}`) is terse; the sign works
out for odd `n` only.  Only `n = 3` is used. -/
theorem mirror_reflect_odd {T : ℝ} {n : ℕ} (hn : Odd n) (x : Fin n → ℝ) (Ω g : ℝ → ℝ)
    (hM : IsMirror T n x Ω g) :
    IsMirror T n (fun i => -x (Fin.rev i)) (fun t => Ω (-t)) (fun t => -g (-t)) := by
  sorry

/-- The auxiliary conditions on `v` in the degree-three construction (§3), with
`µ = (x₁+x₂+x₃)/3` and `m₁, m₂` the zeros of `ω'`:
* (3.3) `v(-1) = v(m₁) = v(m₂) = v(1) = 0`;
* (3.4) `∫_{-1}^{µ} v = 0`, `∫_{µ}^{1} v = 0`, `∫_{-1}^{1} (t-µ) v = 0`;
* `v` non-decreasing on `[-1,x₁]` and `[x₂,x₃]`, non-increasing on `[x₁,x₂]` and `[x₃,1]`;
* `v` Lipschitz on `[-1,1]` and `v ≠ 0`. -/
def Aux3 (x : Fin 3 → ℝ) (m₁ m₂ : ℝ) (v : ℝ → ℝ) : Prop :=
  (∃ K : NNReal, LipschitzOnWith K v (Icc (-1) 1)) ∧
  v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
  (∫ t in (-1)..((x 0 + x 1 + x 2) / 3), v t) = 0 ∧
  (∫ t in ((x 0 + x 1 + x 2) / 3)..1, v t) = 0 ∧
  (∫ t in (-1)..1, (t - (x 0 + x 1 + x 2) / 3) * v t) = 0 ∧
  MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
  MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) ∧
  (∃ t ∈ Icc (-1:ℝ) 1, v t ≠ 0)

/-- Degree three, key lemma (§3): for a cubic with roots `x₁<x₂<x₃` in `(-1,1)` with
`µ ≤ x₂`, and `m₁ < m₂` the zeros of `ω'`, there is `v` satisfying `Aux3`.
Proof: convex-combination argument on the convex set `𝓑` of admissible `B`, with
`M(B') > 0 > M(B'')` and `M` affine. -/
theorem deg3_v_exists (x : Fin 3 → ℝ) (hx : GoodRoots 1 x)
    (hmid : (x 0 + x 1 + x 2) / 3 ≤ x 1) (m₁ m₂ : ℝ)
    (hm : ∀ t, iteratedDeriv 1 (omegaOf x) t = 3 * ((t - m₁) * (t - m₂))) :
    ∃ v : ℝ → ℝ, Aux3 x m₁ m₂ v := by
  sorry

/-- (3.5) With `B₁ = η⁻¹ H_{x₁-η,x₁,x₁+η}` (integral 1):
`∫ (µ - t) B₁ dt = µ - x₁`, where `µ = (x₁+x₂+x₃)/3`. -/
theorem d1_formula {x₁ x₂ x₃ η : ℝ} (hη : 0 < η) :
    ∫ t in (x₁ - η)..(x₁ + η), ((x₁ + x₂ + x₃) / 3 - t) * (η⁻¹ * hat (x₁ - η) x₁ (x₁ + η) t)
      = (x₁ + x₂ + x₃) / 3 - x₁ := by
  sorry

/-- (3.5) Identity `µ - x₁ = (x₂-µ)+(x₃-µ)` used in the paper (pure algebra). -/
theorem d1_identity (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ + x₃) / 3 - x₁ = ((x₂ - (x₁ + x₂ + x₃) / 3) + (x₃ - (x₁ + x₂ + x₃) / 3)) := by
  ring

/-- (3.5) With `B₃ = (4/3) η⁻¹ H_{x₃-η,x₃,x₃+η/2}`: `∫ (t - µ) B₃ = (x₃ - µ) - η/6`. -/
theorem d3_formula {x₁ x₂ x₃ η : ℝ} (hη : 0 < η) :
    ∫ t in (x₃ - η)..(x₃ + η / 2),
        (t - (x₁ + x₂ + x₃) / 3) * ((4 / 3) * η⁻¹ * hat (x₃ - η) x₃ (x₃ + η / 2) t)
      = (x₃ - (x₁ + x₂ + x₃) / 3) - η / 6 := by
  sorry

/-- The mirror built from `v` (the paper's `Ω(t) = ∫_{-1}^t (t-y) v(y) dy`, so `Ω'' = v`)
is a mirror of the cubic `ω`, with `Ω^{(3)} = v'` a.e.  Hence a non-zero mirror exists
(`Ω ≠ 0` because `v ≠ 0` and `Ω'' = v`). -/
theorem deg3_mirror_of_v (x : Fin 3 → ℝ) (hx : GoodRoots 1 x) (m₁ m₂ : ℝ)
    (hm : ∀ t, iteratedDeriv 1 (omegaOf x) t = 3 * ((t - m₁) * (t - m₂)))
    (v : ℝ → ℝ) (hA : Aux3 x m₁ m₂ v) :
    IsMirror 1 3 x (fun t => ∫ y in (-1)..t, (t - y) * v y) (fun t => deriv v t) ∧
    ¬ IsZeroOn 1 (fun t => ∫ y in (-1)..t, (t - y) * v y) := by
  sorry

/-- **Theorem 1.1(a).** For `1 ≤ n ≤ 3`, every admissible `ω` has a non-zero mirror. -/
theorem thm_1_1_a (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : GoodRoots 1 x) :
    ∃ Ω g : ℝ → ℝ, IsMirror 1 n x Ω g ∧ ¬ IsZeroOn 1 Ω := by
  sorry

/-! ## §4. A certificate in degree four -/

/-- `µ = (y₁+…+y₄)/4`. -/
def mu4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

/-- `σ² = (1/12) ∑ (yᵢ-µ)²` (paper (4.1)); `σ = √(sigSq4 y)`. -/
def sigSq4 (y : Fin 4 → ℝ) : ℝ := (∑ i, (y i - mu4 y) ^ 2) / 12

/-- (4.1) For a monic quartic with roots `y`: `ω''' = 24(t-µ)` and `ω'' = 12((t-µ)² - σ²)`. -/
theorem quartic_derivs (y : Fin 4 → ℝ) (t : ℝ) :
    iteratedDeriv 3 (omegaOf y) t = 24 * (t - mu4 y) ∧
    iteratedDeriv 2 (omegaOf y) t = 12 * ((t - mu4 y) ^ 2 - sigSq4 y) := by
  sorry

/-- (4.2) The plus-function generators `(µ+σ-t)_+, (µ-σ-t)_+, (µ-t)²_+` lie in `S_ω`
(since `ω'' = 12((t-µ)²-σ²)` vanishes at `µ±σ` and `ω''' = 24(t-µ)` vanishes at `µ`).
The zeros `µ±σ` lie in the convex hull of the roots, hence in `(-T,T)`. -/
theorem plus_generators_in_S {T : ℝ} (y : Fin 4 → ℝ) (hy : GoodRoots T y) (a b c : ℝ) :
    InSpaceS T 4 y (fun t =>
      a * truncPow (mu4 y + Real.sqrt (sigSq4 y) - t) 1
      + b * truncPow (mu4 y - Real.sqrt (sigSq4 y) - t) 1
      + c * truncPow (mu4 y - t) 2) := by
  sorry

/-- The distinguished root vector `τ = (-61, 11, 15, 35)`. -/
def τ4 : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- The certificate `Φ₀` of (4.3). -/
def Phi0 (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71)
  + 1440 * truncPow (21 - t) 1
  - (171393 / 40) * truncPow (-21 - t) 1
  + 249 * truncPow (-t) 2

/-- Explicit form on `[-64,-21]` (4.4). -/
theorem Phi0_piece_A {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) (-21)) :
    Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by
  sorry

/-- Explicit form on `[-21,0]` (4.4). -/
theorem Phi0_piece_B {t : ℝ} (ht : t ∈ Icc (-21 : ℝ) 0) :
    Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by
  sorry

/-- Explicit form on `[0,21]` (4.4). -/
theorem Phi0_piece_C {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 21) :
    Phi0 t = (t - 11) * (t - 15) * (t - 77) := by
  sorry

/-- Explicit form on `[21,64]` (4.4). -/
theorem Phi0_piece_D {t : ℝ} (ht : t ∈ Icc (21 : ℝ) 64) :
    Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71) := by
  sorry

/-- (4.3) `Φ₀ ∈ S_{ω₀}` for `ω₀ = ∏(t - τᵢ)`. -/
theorem Phi0_mem : InSpaceS 64 4 τ4 Phi0 := by
  sorry

/-- **Proposition 4.1 (sign).** `Φ₀ ω₀ > 0` on `I \ {-61, 11, 15, 35}`, `I = [-64,64]`. -/
theorem Phi0_sign : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Phi0 t * omegaOf τ4 t := by
  sorry

/-- (4.5) Derivative values at the roots (certificate side). -/
theorem Phi0_deriv_values :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧
    deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 := by
  sorry

/-- (4.5) Derivative values at the roots (polynomial side). -/
theorem omega0_deriv_values :
    iteratedDeriv 1 (omegaOf τ4) (-61) = -525312 ∧
    iteratedDeriv 1 (omegaOf τ4) 11 = 6912 ∧
    iteratedDeriv 1 (omegaOf τ4) 15 = -6080 ∧
    iteratedDeriv 1 (omegaOf τ4) 35 = 46080 := by
  sorry

/-- The point `τ` has only the zero mirror on `I = [-64,64]` (the result of Foucart [3]). -/
theorem tau_only_zero_mirror (Ω g : ℝ → ℝ) (hM : IsMirror 64 4 τ4 Ω g) :
    IsZeroOn 64 Ω := by
  sorry

/-! ## §5. Stability -/

/-- `κ = 171393/40`. -/
def kappa : ℝ := 171393 / 40

/-- The perturbed certificate `Ψ_y` of (5.1), with `q(t) = (t-35)((t-34)²+71)`. -/
def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71)
  + 1440 * truncPow (mu4 y + Real.sqrt (sigSq4 y) - t) 1
  - kappa * truncPow (mu4 y - Real.sqrt (sigSq4 y) - t) 1
  + 249 * truncPow (mu4 y - t) 2

/-- `Ψ_y ∈ S_{ω_y}` for `y` ordered in `(-64,64)`. -/
theorem Psi_mem (y : Fin 4 → ℝ) (hy : GoodRoots 64 y) : InSpaceS 64 4 y (Psi y) := by
  sorry

/-- Uniform approximation (proof of Prop 5.1): `Ψ_y → Φ₀` and `ω_y → ω₀` uniformly on `I`. -/
theorem uniform_approx : ∀ η > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ4 i| < ε) →
    ∀ t ∈ Icc (-64 : ℝ) 64,
      |Psi y t - Phi0 t| < η ∧ |omegaOf y t - omegaOf τ4 t| < η := by
  sorry

/-- Sign on the intervals `J_i` around the roots (proof of Prop 5.1): for `y` near `τ`,
`Ψ_y ω_y > 0` on `J_i` except finitely many points. -/
theorem sign_near_roots : ∃ δ > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ4 i| < ε) →
    ∀ i, ∃ F : Finset ℝ, ∀ t ∈ Icc (τ4 i - δ) (τ4 i + δ), t ∉ F →
      0 < Psi y t * omegaOf y t := by
  sorry

/-- **Proposition 5.1 (stability).** There is `ε > 0` such that for every strictly increasing
`y` with `|yᵢ - τᵢ| < ε`, the only mirror of `ω_y` on `I = [-64,64]` is `0`. -/
theorem stability : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ4 i| < ε) →
    StrictMono y → ∀ Ω g : ℝ → ℝ, IsMirror 64 4 y Ω g → IsZeroOn 64 Ω := by
  sorry

/-! ## §6. Remark 6.3 (monotonicity in degree) -/

/-- Remark 6.3: if `ω₁' = (n+1) ω`, then every mirror of `ω₁` is a mirror of `ω`. -/
theorem remark_6_3 {T : ℝ} (hT : 0 < T) {n : ℕ} (x : Fin n → ℝ) (x₁ : Fin (n + 1) → ℝ)
    (hx : GoodRoots T x) (hx₁ : GoodRoots T x₁)
    (hd : ∀ t, iteratedDeriv 1 (omegaOf x₁) t = ((n : ℝ) + 1) * omegaOf x t)
    (Ω g : ℝ → ℝ) (hM : IsMirror T (n + 1) x₁ Ω g) :
    IsMirror T n x Ω g := by
  sorry

/-! ## Main theorem -/

/-- **Theorem 1.1(b).** There is a non-empty open `U` of ordered root vectors in `(-1,1)⁴`,
containing `(-61/64, 11/64, 15/64, 35/64)`, such that for every `v ∈ U` the only mirror is `0`.
Proof plan: take `U = {v : |64 vᵢ - τᵢ| < ε}` with `ε` from `stability`, then
`mirror_scaling` (with `T = 64`) and `stability`. -/
theorem thm_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
    (∀ v ∈ U, GoodRoots 1 v) ∧
    ∀ v ∈ U, ∀ Ω g : ℝ → ℝ, IsMirror 1 4 v Ω g → IsZeroOn 1 Ω := by
  sorry

end Mirror
