import Mathlib

/-!
# Formalisation plan skeleton: mirrors of monic polynomials with real roots

Formalises Theorem 1.1 of "Mirroring the sign patterns of the derivatives of a
polynomial with real roots".  Section numbers refer to the paper.

Conventions
* `sorry` marks a proof still to be written (the planned statement is final).
* `axiom` marks a standard result that is not in Mathlib (see the list at the end).
* Everything else is a definition or a lemma that the paper proves.
-/

open Polynomial MeasureTheory Set intervalIntegral

noncomputable section

namespace Mirror

/-! ## 0. Definitions -/

/-- `ω(t) = ∏ᵢ (t - xᵢ)`: the monic polynomial with roots `x`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ → ℝ := fun t => ∏ i, (t - x i)

/-- Root vector for the interval `(a, b)`: strictly increasing, all roots in `(a, b)`. -/
def IsRootVector {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo a b

/-- `u₊ᵏ` with the paper's convention `u₊⁰ = 1` if `u > 0`, else `0`. -/
def plusPow (u : ℝ) : ℕ → ℝ
  | 0 => if 0 < u then 1 else 0
  | k + 1 => max u 0 ^ (k + 1)

/-- `f⁽ᵏ⁾` on `[a, b]` (one-sided at the endpoints). -/
def D (k : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ := iteratedDerivWithin k f (Icc a b)

/-- `W^{n,1}(a, b)`: `C^{n-1}` on `[a, b]`, with `f^{(n-1)}` absolutely continuous. -/
def IsW (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) f (Icc a b) ∧
    AbsolutelyContinuousOnInterval (D (n - 1) f a b) a b

/-- A mirror of `ω` on `[a, b]` (paper, Definition in §1). -/
structure IsMirror (n : ℕ) (a b : ℝ) (ω Ω : ℝ → ℝ) : Prop where
  mem : IsW n a b Ω
  /-- (1.1) -/
  bc : ∀ j < n, D j Ω a b a = 0 ∧ D j Ω a b b = 0
  /-- (1.2) for `s ≥ 1`: holds for every `x ∈ [a, b]`. -/
  pos : ∀ x ∈ Icc a b, ∀ s, 1 ≤ s → s ≤ n →
    0 ≤ (-1 : ℝ) ^ (n - s) * D (n - s) Ω a b x * iteratedDeriv s ω x
  /-- (1.2) for `s = 0`: holds almost everywhere. -/
  pos0 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 0 ≤ (-1 : ℝ) ^ n * D n Ω a b x * ω x

/-- Polynomials of degree `< n`, as functions `ℝ → ℝ`. -/
def polySpace (n : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ p : ℝ[X], p.natDegree < n ∧ ∀ x, f x = p.eval x}

/-- `x ↦ (c - x)₊ˢ⁻¹`. -/
def truncPow (c : ℝ) (s : ℕ) : ℝ → ℝ := fun x => plusPow (c - x) (s - 1)

/-- The space `S_ω` of (2.1): `P_{n-1} + span{(c - x)₊ˢ⁻¹ : 1 ≤ s ≤ n-1, ω⁽ˢ⁾(c) = 0}`.
(The paper restricts `c` to `[-1, 1]`; zeros of `ω⁽ˢ⁾` lie in the root hull anyway.) -/
def Somega (n : ℕ) (ω : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (polySpace n ∪
    {f | ∃ c : ℝ, ∃ s : ℕ, 1 ≤ s ∧ s ≤ n - 1 ∧ iteratedDeriv s ω c = 0 ∧ f = truncPow c s})

/-- A certificate (paper, after Cor. 2.3): `Φ ∈ S_ω` and `Φ ω > 0` on `[a, b]`
except at finitely many points. -/
def IsCertificate (n : ℕ) (ω Φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  Φ ∈ Somega n ω ∧ {x | x ∈ Icc a b ∧ Φ x * ω x ≤ 0}.Finite

/-- Hat function `H_{a,b,c}`: `1` at `b`, `0` outside `(a, c)`, affine on `[a,b]` and `[b,c]`. -/
def hat (a b c : ℝ) : ℝ → ℝ := fun x =>
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

/-! ## 0'. Standard results not in Mathlib (axioms) -/

/-- Taylor's formula with integral remainder for `W^{n,1}` functions, at the left endpoint:
if `f⁽ʲ⁾(a) = 0` for `j < n` then `∫ₐᵇ (c - x)₊ˢ⁻¹ f⁽ⁿ⁾(x) dx = (s-1)! f⁽ⁿ⁻ˢ⁾(c)`.
Standard: follows from the FTC for absolutely continuous functions
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`) by induction on `s`. -/
axiom taylor_integral_W (n : ℕ) (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : IsW n a b f)
    (hbc : ∀ j < n, D j f a b a = 0) (s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n) (c : ℝ) (hc : c ∈ Icc a b) :
    ∫ x in a..b, plusPow (c - x) (s - 1) * D n f a b x = ((s - 1).factorial : ℝ) * D (n - s) f a b c

/-! ## 1. Zeros of derivatives (Rolle) -/

/-- Rolle / interlacing (paper §2, first paragraph). Zeros of `ω⁽ˢ⁾`, `0 ≤ s < n`, are
`n - s` simple points of `(a, b)`; `ω⁽ˢ⁺¹⁾` has exactly one zero between consecutive ones. -/
theorem zeros_of_derivative {n : ℕ} (x : Fin n → ℝ) (hx : IsRootVector (-1) 1 x)
    (s : ℕ) (hs : s < n) :
    ∃ z : Finset ℝ, z.card = n - s ∧
      (∀ c, c ∈ z ↔ (c ∈ Ioo (-1 : ℝ) 1 ∧ iteratedDeriv s (omega x) c = 0)) ∧
      (∀ c ∈ z, iteratedDeriv (s + 1) (omega x) c ≠ 0) := by
  sorry

/-! ## 2. Linear conditions and certificates (general interval `[a, b]`) -/

/-- Proposition 2.1: a mirror is characterised by the sign condition (i) and the
linear conditions (ii). -/
theorem mirror_iff_conditions {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (hab : a < b)
    (x : Fin n → ℝ) (hx : IsRootVector a b x) (Ω : ℝ → ℝ) (hΩ : IsW n a b Ω)
    (hbc : ∀ j < n, D j Ω a b a = 0 ∧ D j Ω a b b = 0) :
    IsMirror n a b (omega x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ (-1 : ℝ) ^ n * D n Ω a b t * omega x t) ∧
       (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc a b,
          iteratedDeriv s (omega x) c = 0 → D (n - s) Ω a b c = 0)) := by
  sorry

/-- Lemma 2.2: `∫ Φ Ω⁽ⁿ⁾ = 0` for every `Φ ∈ S_ω` and every mirror `Ω`. -/
theorem orthogonality_Somega {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (hab : a < b)
    (ω Ω Φ : ℝ → ℝ) (hM : IsMirror n a b ω Ω) (hΦ : Φ ∈ Somega n ω) :
    ∫ t in a..b, Φ t * D n Ω a b t = 0 := by
  sorry

/-- Corollary 2.3: a certificate forces every mirror to vanish on `[a, b]`. -/
theorem certificate_forces_zero {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (hab : a < b)
    (ω Φ : ℝ → ℝ) (hΦ : IsCertificate n ω Φ a b) (Ω : ℝ → ℝ) (hM : IsMirror n a b ω Ω) :
    ∀ t ∈ Icc a b, Ω t = 0 := by
  sorry

/-! ## 3. Degrees one, two and three (Theorem 1.1(a)) -/

/-- Reflection `Ω ↦ Ω(-·)` maps mirrors of `ω` to mirrors of `(-1)ⁿ ω(-·)` (on `[-1,1]`). -/
theorem mirror_reflect {n : ℕ} (ω Ω : ℝ → ℝ) (h : IsMirror n (-1) 1 ω Ω) :
    IsMirror n (-1) 1 (fun t => (-1 : ℝ) ^ n * ω (-t)) (fun t => Ω (-t)) := by
  sorry

/-- The hat-function identities (3.1). -/
theorem hat_integral (a b c : ℝ) (hab : a < b) (hbc : b < c) :
    ∫ x in a..c, hat a b c x = (c - a) / 2 ∧
    ∫ x in a..c, x * hat a b c x = (a + b + c) * (c - a) / 6 := by
  sorry

/-- Construction of the auxiliary function `v = Ω''` in degree 3 (§3, last part).
Hypotheses are exactly (3.3), (3.4) and the monotonicity conditions. -/
theorem deg3_v_exists (x1 x2 x3 mu σ : ℝ)
    (hord : -1 < x1 ∧ x1 < mu - σ ∧ mu - σ < x2 ∧ x2 < mu + σ ∧ mu + σ < x3 ∧ x3 < 1)
    (hsum : x1 + x2 + x3 = 3 * mu) (hmid : mu ≤ x2) (hσ : 0 < σ) :
    ∃ v : ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K v (Icc (-1) 1)) ∧
      v (-1) = 0 ∧ v (mu - σ) = 0 ∧ v (mu + σ) = 0 ∧ v 1 = 0 ∧
      (∫ y in (-1 : ℝ)..mu, v y) = 0 ∧ (∫ y in mu..1, v y) = 0 ∧
      (∫ y in (-1 : ℝ)..1, (y - mu) * v y) = 0 ∧
      MonotoneOn v (Icc (-1) x1) ∧ AntitoneOn v (Icc x1 x2) ∧
      MonotoneOn v (Icc x2 x3) ∧ AntitoneOn v (Icc x3 1) ∧
      ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0 := by
  sorry

/-- From `v` to a mirror in degree 3: `Ω(x) = ∫_{-1}^{x} (x - y) v(y) dy`. -/
theorem deg3_mirror_of_v (x : Fin 3 → ℝ) (hx : IsRootVector (-1) 1 x) (mu σ : ℝ)
    (hmu : mu = (x 0 + x 1 + x 2) / 3) (hσ : 0 < σ) (v : ℝ → ℝ)
    (hv : (∃ K : NNReal, LipschitzOnWith K v (Icc (-1) 1)) ∧
      v (-1) = 0 ∧ v (mu - σ) = 0 ∧ v (mu + σ) = 0 ∧ v 1 = 0 ∧
      (∫ y in (-1 : ℝ)..mu, v y) = 0 ∧ (∫ y in mu..1, v y) = 0 ∧
      (∫ y in (-1 : ℝ)..1, (y - mu) * v y) = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1)) :
    IsMirror 3 (-1) 1 (omega x) (fun t => ∫ y in (-1 : ℝ)..t, (t - y) * v y) := by
  sorry

/-- Theorem 1.1(a): for `n ≤ 3` every monic polynomial with `n` distinct roots in `(-1,1)`
has a non-zero mirror on `[-1, 1]`. -/
theorem theorem_1_1_a :
    (∀ x : Fin 1 → ℝ, IsRootVector (-1) 1 x →
      ∃ Ω, IsMirror 1 (-1) 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0) ∧
    (∀ x : Fin 2 → ℝ, IsRootVector (-1) 1 x →
      ∃ Ω, IsMirror 2 (-1) 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0) ∧
    (∀ x : Fin 3 → ℝ, IsRootVector (-1) 1 x →
      ∃ Ω, IsMirror 3 (-1) 1 (omega x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0) := by
  sorry

/-! ## 4. A certificate in degree four -/

/-- The four roots `(-61, 11, 15, 35)` (the point (1.3) rescaled to `[-64, 64]`). -/
def t0 : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- `q(t) = (t - 35)((t - 34)² + 71)`. -/
def q4 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- `κ = 171393/40`. -/
def kappa : ℝ := 171393 / 40

/-- The certificate `Φ₀` of (4.3). -/
def Phi0 (t : ℝ) : ℝ :=
  q4 t + 1440 * plusPow (21 - t) 1 - kappa * plusPow (-21 - t) 1 + 249 * plusPow (-t) 2

/-- `ω₀` for the point (1.3). -/
def omega0 : ℝ → ℝ := omega t0

/-- `Φ₀ ∈ S_{ω₀}` (from (4.2)). -/
theorem Phi0_mem : Phi0 ∈ Somega 4 omega0 := by
  sorry

lemma plusPow_one (u : ℝ) : plusPow u 1 = max u 0 := by simp [plusPow]
lemma plusPow_two (u : ℝ) : plusPow u 2 = max u 0 ^ 2 := by simp [plusPow]

/-- The four-piece formula (4.4). (Proved: pure algebra after resolving the `max`s.) -/
theorem Phi0_piecewise :
    (∀ t ∈ Icc (-64 : ℝ) (-21), Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (∀ t ∈ Icc (-21 : ℝ) 0, Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (∀ t ∈ Icc (0 : ℝ) 21, Phi0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t ∈ Icc (21 : ℝ) 64, Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := ht
    simp only [Phi0, plusPow_one, plusPow_two, q4, kappa]
    rw [max_eq_left (by linarith : (0:ℝ) ≤ 21 - t), max_eq_left (by linarith : (0:ℝ) ≤ -21 - t),
      max_eq_left (by linarith : (0:ℝ) ≤ -t)]
    ring
  · obtain ⟨h1, h2⟩ := ht
    simp only [Phi0, plusPow_one, plusPow_two, q4, kappa]
    rw [max_eq_left (by linarith : (0:ℝ) ≤ 21 - t), max_eq_right (by linarith : -21 - t ≤ (0:ℝ)),
      max_eq_left (by linarith : (0:ℝ) ≤ -t)]
    ring
  · obtain ⟨h1, h2⟩ := ht
    simp only [Phi0, plusPow_one, plusPow_two, q4, kappa]
    rw [max_eq_left (by linarith : (0:ℝ) ≤ 21 - t), max_eq_right (by linarith : -21 - t ≤ (0:ℝ)),
      max_eq_right (by linarith : -t ≤ (0:ℝ))]
    ring
  · obtain ⟨h1, h2⟩ := ht
    simp only [Phi0, plusPow_one, plusPow_two, q4, kappa]
    rw [max_eq_right (by linarith : 21 - t ≤ (0:ℝ)), max_eq_right (by linarith : -21 - t ≤ (0:ℝ)),
      max_eq_right (by linarith : -t ≤ (0:ℝ))]
    ring

/-- Proposition 4.1 (sign part): `Φ₀ ω₀ > 0` off the four roots in `[-64, 64]`. -/
theorem Phi0_sign : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Phi0 t * omega0 t := by
  sorry

/-- The certificate for `ω₀` on `[-64, 64]`. -/
theorem Phi0_is_certificate : IsCertificate 4 omega0 Phi0 (-64) 64 := by
  sorry

/-- (4.5), derivatives of `Φ₀` at the roots. -/
theorem Phi0_deriv_at_roots :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧
    deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 := by
  sorry

/-- (4.5), derivatives of `ω₀` at the roots. -/
theorem omega0_deriv_at_roots :
    deriv omega0 (-61) = -525312 ∧ deriv omega0 11 = 6912 ∧
    deriv omega0 15 = -6080 ∧ deriv omega0 35 = 46080 := by
  sorry

/-! ## 5. Stability -/

/-- `mu_y` and `σ_y` of (4.1), defined from the roots `y`. -/
def muOf {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n
def sigmaOf (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - muOf y) ^ 2) / 12)

/-- `Ψ_y` of (5.1). -/
def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q4 t + 1440 * plusPow (muOf y + sigmaOf y - t) 1
    - kappa * plusPow (muOf y - sigmaOf y - t) 1 + 249 * plusPow (muOf y - t) 2

/-- Cubic interpolant of `Ψ_y` at the roots `y` (the correction term; see PLAN.md, gap). -/
def Corr (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (Lagrange.interpolate Finset.univ y (fun i => Psi y (y i))).eval t

/-- Repaired certificate `Φ_y = Ψ_y - Corr_y`. It vanishes at every root `y_i`. -/
def PhiY (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Psi y t - Corr y t

/-- `Φ_y` vanishes at the roots (needed for the sign argument on `J_i`). -/
theorem PhiY_zero_at_roots (y : Fin 4 → ℝ) (hy : StrictMono y) (i : Fin 4) :
    PhiY y (y i) = 0 := by
  sorry

/-- `Φ_y ∈ S_{ω_y}` whenever `y` is strictly increasing with `σ_y > 0`. -/
theorem PhiY_mem (y : Fin 4 → ℝ) (hy : StrictMono y) :
    PhiY y ∈ Somega 4 (omega y) := by
  sorry

/-- Proposition 5.1 (repaired): for `y` near `t0`, `Φ_y` is a certificate for `ω_y`
on `[-64, 64]`. -/
theorem stability :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ y : Fin 4 → ℝ, IsRootVector (-64) 64 y →
      (∀ i, |y i - t0 i| < ε) → IsCertificate 4 (omega y) (PhiY y) (-64) 64 := by
  sorry

/-! ## 6. Rescaling and the proof of Theorem 1.1 -/

/-- Rescaling: mirrors on `[-1,1]` of `ω` correspond to mirrors on `[-T, T]` of
`t ↦ Tⁿ ω(t/T)`, via `Ω ↦ Ω(·/T)`. -/
theorem mirror_rescale {n : ℕ} (T : ℝ) (hT : 0 < T) (ω Ω : ℝ → ℝ)
    (hM : IsMirror n (-1) 1 ω Ω) :
    IsMirror n (-T) T (fun t => T ^ n * ω (t / T)) (fun t => Ω (t / T)) := by
  sorry

/-- `64⁴ ω_x(t/64) = ω_{64x}(t)`. -/
theorem omega_rescale {n : ℕ} (x : Fin n → ℝ) (T : ℝ) (hT : T ≠ 0) (t : ℝ) :
    T ^ n * omega x (t / T) = omega (fun i => T * x i) t := by
  sorry

/-- Theorem 1.1(b). -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧
      U ⊆ {x | IsRootVector (-1) 1 x} ∧
      (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω : ℝ → ℝ, IsMirror 4 (-1) 1 (omega x) Ω →
        ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

end Mirror
