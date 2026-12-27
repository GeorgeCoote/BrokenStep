import Mathlib

/-!
# Mirrors of polynomials with real roots: Lean skeleton for Theorem 1.1

Skeleton only: every theorem is stated, and proofs are `sorry` (to be filled in
following PLAN.md). No `axiom` is used: all background results needed
(absolute continuity, integral Taylor formula, Rolle, IVT, compactness) are in Mathlib.
-/

open Polynomial Set MeasureTheory intervalIntegral Filter Topology
open scoped Interval

noncomputable section

namespace Mirror

/-! ## 0. Basic objects -/

/-- `s`-th derivative of a real polynomial. -/
def pderiv (s : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (⇑(derivative : ℝ[X] →ₗ[ℝ] ℝ[X]))^[s] p

/-- Monic polynomial with prescribed root vector `x`, i.e. `∏ (X - x_i)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] :=
  ∏ i, (X - C (x i))

/-- Root data of Theorem 1.1: strictly increasing roots in the open interval `(-T, T)`. -/
structure RootData (T : ℝ) (n : ℕ) where
  x : Fin n → ℝ
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo (-T) T

/-- Truncated power `u₊^k`: `u₊^0 = 1` if `u > 0` else `0`, and `u₊^k = max(u,0)^k` for `k ≥ 1`. -/
def tpow (u : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- Hat function `H_{a,b,c}`: equals `1` at `b`, vanishes outside `(a,c)`, affine on `[a,b]` and `[b,c]`. -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

/-! ## 1. Mirrors -/

/-- Mirror of `ω` on `[-T, T]` (Definition in the paper, with `T = 1` the original one).
`n ≥ 1` is assumed. `Ω ∈ W^{n,1}(-T,T)`: `C^{n-1}` with `(n-1)`-th derivative absolutely continuous.
Derivatives are within `Icc (-T) T`, so endpoint values are one-sided. -/
structure IsMirrorT (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  /-- `Ω ∈ W^{n,1}(-T,T)`. -/
  regularity :
    ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T
  /-- (1.1): `Ω^{(j)}(±T) = 0` for `0 ≤ j ≤ n-1`. -/
  boundary : ∀ j < n,
    iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
    iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  /-- (1.2) for `s = 0`: almost everywhere. -/
  sign_zero : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) x * (pderiv 0 ω).eval x
  /-- (1.2) for `1 ≤ s ≤ n`: everywhere on `[-T, T]`. -/
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) x * (pderiv s ω).eval x

/-- Mirrors on `[-1, 1]`. -/
abbrev IsMirror (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop := IsMirrorT 1 n ω Ω

/-- "Non-zero" function on `[-T,T]`. -/
def NonzeroOn (T : ℝ) (Ω : ℝ → ℝ) : Prop := ∃ x ∈ Icc (-T) T, Ω x ≠ 0

/-! ## 2. Linear conditions and certificates -/

/-- The space `S_ω = P_{n-1} + span{(c-x)₊^{s-1} : 1 ≤ s ≤ n-1, ω^{(s)}(c) = 0}` (2.1),
viewed as a subspace of functions `ℝ → ℝ`. -/
def Somega (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun x => x ^ k} ∪
     {f | ∃ c : ℝ, ∃ s : ℕ, 1 ≤ s ∧ s ≤ n - 1 ∧ (pderiv s ω).eval c = 0 ∧
            f = fun x => tpow (c - x) (s - 1)})

/-- A certificate for `ω` (Corollary 2.3): `Φ ∈ S_ω` and `Φ ω > 0` on `[-1,1]` off a finite set. -/
def IsCertificate (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Somega n ω ∧ {x ∈ Icc (-1 : ℝ) 1 | ¬ 0 < Φ x * ω.eval x}.Finite

/-! ## 3. Structural lemmas for `ω` with real simple roots -/

/-- Rolle + counting (paper, Section 2, first paragraph): for `0 ≤ s ≤ n-1`, `ω^{(s)}`
has exactly `n-s` simple zeros, all in `(-1,1)`, and between consecutive zeros of `ω^{(s)}`
there is exactly one zero of `ω^{(s+1)}`. -/
theorem zeros_of_derivs {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (hI : ∀ i, x i ∈ Ioo (-1 : ℝ) 1)
    (s : ℕ) (hs : s ≤ n - 1) :
    (pderiv s (rootPoly x)).roots.Nodup ∧
    Multiset.card (pderiv s (rootPoly x)).roots = n - s ∧
    ∀ z ∈ (pderiv s (rootPoly x)).roots, z ∈ Ioo (-1 : ℝ) 1 := by
  sorry

/-! ## 4. Section 2: characterisation of mirrors -/

/-- Proposition 2.1. Let `Ω ∈ W^{n,1}` satisfy (1.1). Then `Ω` is a mirror iff
(i) `(-1)^n Ω^{(n)} ω ≥ 0` a.e. and (ii) `Ω^{(n-s)}(c) = 0` whenever `1 ≤ s ≤ n-1`, `ω^{(s)}(c) = 0`.
(Only the forward direction and the converse are stated separately to keep proofs modular.) -/
theorem mirror_of_conditions {n : ℕ} (hn : 1 ≤ n) (ω : ℝ[X]) (hω : ∃ x : Fin n → ℝ, StrictMono x ∧
      (∀ i, x i ∈ Ioo (-1 : ℝ) 1) ∧ ω = rootPoly x) (Ω : ℝ → ℝ)
    (hreg : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-1) 1) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-1) 1)) (-1) 1)
    (hbd : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
      iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0)
    (hi : ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) x * ω.eval x)
    (hii : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Ioo (-1 : ℝ) 1, (pderiv s ω).eval c = 0 →
      iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) :
    IsMirror n ω Ω := by
  sorry

/-- Converse direction of Proposition 2.1: every mirror satisfies (i) and (ii). -/
theorem mirror_conditions {n : ℕ} (hn : 1 ≤ n) (ω : ℝ[X]) (Ω : ℝ → ℝ)
    (hΩ : IsMirror n ω Ω) :
    (∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) x * ω.eval x) ∧
    (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Ioo (-1 : ℝ) 1, (pderiv s ω).eval c = 0 →
      iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := by
  sorry

/-- Lemma 2.2 (Taylor with integral remainder, using Mathlib's
`taylor_integral_remainder_of_absolutelyContinuous`): for a mirror `Ω` and `Φ ∈ S_ω`,
`∫_{-1}^{1} Φ(x) Ω^{(n)}(x) dx = 0`. -/
theorem integral_orthogonal {n : ℕ} (hn : 1 ≤ n) (ω : ℝ[X]) (Ω : ℝ → ℝ) (hΩ : IsMirror n ω Ω)
    (Φ : ℝ → ℝ) (hΦ : Φ ∈ Somega n ω) :
    ∫ x in (-1 : ℝ)..1, Φ x * iteratedDerivWithin n Ω (Icc (-1) 1) x = 0 := by
  sorry

/-- Corollary 2.3: a certificate forces the zero mirror. -/
theorem zero_mirror_of_certificate {n : ℕ} (hn : 1 ≤ n) (ω : ℝ[X])
    (hω : ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1 : ℝ) 1) ∧ ω = rootPoly x)
    (Φ : ℝ → ℝ) (hΦ : IsCertificate n ω Φ) (Ω : ℝ → ℝ) (hΩ : IsMirror n ω Ω) :
    ∀ x ∈ Icc (-1 : ℝ) 1, Ω x = 0 := by
  sorry

/-! ## 5. Section 3: degrees 1, 2, 3 (part (a)) -/

/-- Degree 1: `Ω = H_{-1,x₁,1}` is a non-zero mirror. -/
theorem deg_one_mirror (x : Fin 1 → ℝ) (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) :
    ∃ Ω : ℝ → ℝ, IsMirror 1 (rootPoly x) Ω ∧ NonzeroOn 1 Ω := by
  sorry

/-- Degree 2: `Ω(x) = ∫_{-1}^x u`, `u = 2(mu+1)^{-1} H_{-1,x₁,mu} - 2(1-mu)^{-1} H_{mu,x₂,1}`, `mu = (x₁+x₂)/2`. -/
theorem deg_two_mirror (x : Fin 2 → ℝ) (hx : StrictMono x) (hI : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) :
    ∃ Ω : ℝ → ℝ, IsMirror 2 (rootPoly x) Ω ∧ NonzeroOn 1 Ω := by
  sorry

/-- Reflection (paper, Section 3): for `n = 3`, `Ω` is a mirror of `ω` iff `t ↦ Ω(-t)` is a mirror of
`ω̃(X) = -ω(-X)`. (The sign factors `(-1)^{n-s}` and `(-1)^{s+1}` agree for `n = 3`.) -/
theorem mirror_reflect (x : Fin 3 → ℝ) (Ω : ℝ → ℝ) :
    IsMirror 3 (rootPoly x) Ω ↔
      IsMirror 3 (-(rootPoly x).comp (-X)) (fun t => Ω (-t)) := by
  sorry

/-- Reduction: `-ω(-X)` is `rootPoly` of the reflected root vector `t ↦ -x(rev t)`. -/
theorem rootPoly_reflect (x : Fin 3 → ℝ) :
    -(rootPoly x).comp (-X) = rootPoly (fun i => -x (Fin.rev i)) := by
  sorry

/-- The convex-type set `𝔅` of the paper (Section 3, degree 3): non-negative Lipschitz `B`,
vanishing outside `(m₁,m₂)`, non-decreasing on `[m₁,x₂]`, non-increasing on `[x₂,m₂]`,
not identically zero. -/
def BSet (m1 x2 m2 : ℝ) : Set (ℝ → ℝ) :=
  {B | (∀ x, 0 ≤ B x) ∧ (∀ x, (x ≤ m1 ∨ m2 ≤ x) → B x = 0) ∧
       MonotoneOn B (Icc m1 x2) ∧ AntitoneOn B (Icc x2 m2) ∧
       (∃ K : NNReal, LipschitzOnWith K B (Icc (-1) 1)) ∧ ∃ x, B x ≠ 0}

/-- Degree-3 moment lemma: `M(B) = ∫ k B` is linear in `B`; if `M(B') > 0 > M(B'')` for some
`B', B'' ∈ 𝔅`, then `M(B) = 0` for some `B ∈ 𝔅` (IVT on the segment `[B'', B']`).
Remark: `𝔅` as defined is not convex (non-zero condition), but every point of the open segment
is non-zero because `B', B''` are non-negative and non-zero; so the argument goes through
with the segment `{λB' + (1-λ)B'' : 0 < λ < 1}`. -/
theorem exists_B_moment_zero (m1 x2 m2 : ℝ) (hm : m1 < x2 ∧ x2 < m2) (k : ℝ → ℝ)
    (hk : Continuous k) (B1 B2 : ℝ → ℝ) (h1 : B1 ∈ BSet m1 x2 m2) (h2 : B2 ∈ BSet m1 x2 m2)
    (p1 : 0 < ∫ x in m1..m2, k x * B1 x) (p2 : ∫ x in m1..m2, k x * B2 x < 0) :
    ∃ B ∈ BSet m1 x2 m2, ∫ x in m1..m2, k x * B x = 0 := by
  sorry

/-- Degree 3 under the normalisation `x₁ + x₂ + x₃ ≤ 3·x₂`, i.e. `x₂ ≥ mu` (paper's (3.2)).
Construction: `v = vB = p B₁ - B + q B₃` with `B ∈ 𝔅` from `exists_B_moment_zero`, `Ω(x) = ∫_{-1}^x (x-y) v(y) dy`. -/
theorem deg_three_mirror_of_mean_le (x : Fin 3 → ℝ) (hx : StrictMono x)
    (hI : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) (hmean : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ Ω : ℝ → ℝ, IsMirror 3 (rootPoly x) Ω ∧ NonzeroOn 1 Ω := by
  sorry

/-- Degree 3: `ω = (x-x₁)(x-x₂)(x-x₃)` with `x₁<m₁<x₂<m₂<x₃` has a non-zero mirror.
Follows from `deg_three_mirror_of_mean_le` by `mirror_reflect` and `rootPoly_reflect`. -/
theorem deg_three_mirror (x : Fin 3 → ℝ) (hx : StrictMono x) (hI : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) :
    ∃ Ω : ℝ → ℝ, IsMirror 3 (rootPoly x) Ω ∧ NonzeroOn 1 Ω := by
  sorry

/-- Theorem 1.1(a). -/
theorem theorem_1_1_a {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : StrictMono x) (hI : ∀ i, x i ∈ Ioo (-1 : ℝ) 1) :
    ∃ Ω : ℝ → ℝ, IsMirror n (rootPoly x) Ω ∧ NonzeroOn 1 Ω := by
  sorry

/-! ## 6. Section 4: certificate in degree 4 (for `ω₀` with roots `(-61, 11, 15, 35)` on `[-64, 64]`) -/

/-- The root vector `t = (-61, 11, 15, 35)` of `ω₀`. -/
def tRoots : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- `q(t) = (t-35)((t-34)² + 71)`. -/
def qpoly (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- `κ = 171393/40`. -/
def kappa : ℝ := 171393 / 40

/-- The certificate `Φ₀` of (4.3). -/
def Phi0 (t : ℝ) : ℝ :=
  qpoly t + 1440 * tpow (21 - t) 1 - kappa * tpow (-21 - t) 1 + 249 * tpow (-t) 2

/-- Proposition 4.1, membership part: `Φ₀ ∈ S_{ω₀}` (here `mu = 0`, `σ = 21`). -/
theorem Phi0_mem : Phi0 ∈ Somega 4 (rootPoly tRoots) := by
  sorry

/-- Proposition 4.1, piecewise form (4.4). -/
theorem Phi0_pieces :
    (∀ t ∈ Icc (-64 : ℝ) (-21), Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (∀ t ∈ Icc (-21 : ℝ) 0, Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (∀ t ∈ Icc (0 : ℝ) 21, Phi0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t ∈ Icc (21 : ℝ) 64, Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71)) := by
  sorry

/-- Proposition 4.1, sign part: `Φ₀ ω₀ > 0` on `[-64,64] \ {-61,11,15,35}`. -/
theorem Phi0_sign : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Phi0 t * (rootPoly tRoots).eval t := by
  sorry

/-- Proposition 4.1: `Φ₀` is a certificate for `ω₀` on `[-64,64]`, so `ω₀` has only the zero mirror. -/
theorem prop_4_1 : IsCertificate 4 (rootPoly tRoots) Phi0 := by
  sorry

/-- The derivative values (4.5) at the roots. -/
theorem prop_4_1_derivs :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧
    deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 := by
  sorry

/-! ## 7. Section 5: stability -/

/-- Mirror on `[-64,64]` for roots `y`, with the "interpolation-corrected" certificate
`Φ_y = Ψ_y + ℓ_y`. Here `Ψ_y` is (5.1), and `ℓ_y ∈ P₃` interpolates `-Ψ_y(y_i)` at `y_1..y_4`
(this correction is needed: see PLAN.md, gap in the paper's Proposition 5.1). -/
def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  let mu := (∑ i, y i) / 4
  let σ := Real.sqrt ((∑ i, (y i - mu) ^ 2) / 12)
  qpoly t + 1440 * tpow (mu + σ - t) 1 - kappa * tpow (mu - σ - t) 1 + 249 * tpow (mu - t) 2

/-- Proposition 5.1 (stability): there is `ε > 0` such that for `|yᵢ - tᵢ| < ε`, the only mirror
of `ω_y` on `[-64,64]` is the zero function. -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - tRoots i| < ε) →
    (StrictMono y) →
    ∀ Ω : ℝ → ℝ, IsMirrorT 64 4 (rootPoly y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-! ## 8. Scaling and Theorem 1.1(b) -/

/-- Scaling (Section 1): `Ω` is a mirror of `ω` on `[-T,T]` iff `t ↦ Ω(t/T)` is a mirror of
`t ↦ T^n ω(t/T)` on `[-T,T]`… stated here in the form used by the proof: a mirror of
`rootPoly y` on `[-64,64]` gives a mirror of `rootPoly (y/64)` on `[-1,1]`, and conversely. -/
theorem mirror_scaling {n : ℕ} (hn : 1 ≤ n) (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirrorT T n (rootPoly x) Ω ↔
      IsMirrorT 1 n (rootPoly (fun i => x i / T)) (fun t => Ω (T * t)) := by
  sorry

/-- The open set in Theorem 1.1(b): root vectors `x` with `|64 xᵢ - tᵢ| < ε`. -/
def Uset (ε : ℝ) : Set (Fin 4 → ℝ) := {x | ∀ i, |64 * x i - tRoots i| < ε}

/-- Theorem 1.1(b). -/
theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧
    (∀ x ∈ U, StrictMono x ∧ ∀ i, x i ∈ Ioo (-1 : ℝ) 1) ∧
    (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
    ∀ x ∈ U, ∀ Ω : ℝ → ℝ, IsMirror 4 (rootPoly x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

end Mirror
