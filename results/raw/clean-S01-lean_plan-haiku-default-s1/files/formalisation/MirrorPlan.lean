import Mathlib

/-!
# Formalisation skeleton: Theorem 1.1 of "Mirroring the sign patterns of the derivatives
# of a polynomial with real roots"

Every statement below is intended to be a Lean declaration; every proof is `sorry`.
The file is a plan: it fixes the definitions and the statements of all intermediate results,
so that the proof work can be split and checked piece by piece.

Conventions
* The paper works on `[-1,1]` (Sections 1–3) and on `[-64,64]` (Sections 4–5). We therefore
  parametrise everything by `T > 0`, as the paper remarks at the end of Section 1.
* No literature results are assumed as axioms. Taylor's formula with absolutely continuous
  remainder is in Mathlib (`taylor_integral_remainder_of_absolutelyContinuous`), and so is the
  notion `AbsolutelyContinuousOnInterval`.
-/

open Polynomial MeasureTheory Set

noncomputable section

namespace Mirror

/-! ## 0. Basic notions -/

/-- Lipschitz continuity on a set (some constant). -/
def LipschitzOnAny (f : ℝ → ℝ) (s : Set ℝ) : Prop := ∃ K : NNReal, LipschitzOnWith K f s

/-- The closed interval `[-T, T]`. -/
abbrev Ivl (T : ℝ) : Set ℝ := Icc (-T) T

/-- `u₊^k` of the paper: `(max u 0)^k` for `k ≥ 1`, and for `k = 0` the indicator of `u > 0`. -/
def truncPow (u : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- The monic polynomial `∏ (X - r i)`. -/
def polyOfRoots {n : ℕ} (r : Fin n → ℝ) : ℝ[X] :=
  ∏ i, (X - C (r i))

/-- Root vectors: strictly increasing, all entries in `(-T, T)`. -/
def GoodRoots (T : ℝ) {n : ℕ} (r : Fin n → ℝ) : Prop :=
  StrictMono r ∧ ∀ i, r i ∈ Ioo (-T) T

/-- `ω` is admissible: monic of degree `n` with `n` distinct roots in `(-T, T)`. -/
def Admissible (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Prop :=
  ∃ r : Fin n → ℝ, GoodRoots T r ∧ ω = polyOfRoots r

/-- The `k`-th derivative `ω^{(k)}` of a polynomial. -/
def dpow (k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (derivative : ℝ[X] → ℝ[X])^[k] p

/-! ## 1. Mirrors -/

/-- `f ∈ W^{n,1}(-T,T)`: `f` is `C^{n-1}` on `[-T,T]` and `f^{(n-1)}` is absolutely continuous.
Its `n`-th derivative is `iteratedDerivWithin n f (Ivl T)`, defined almost everywhere. -/
structure InW (T : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop where
  one_le : 1 ≤ n
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞) f (Ivl T)
  absCont : AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) f (Ivl T)) (-T) T

/-- (1.1): every derivative of order `j < n` vanishes at both endpoints. -/
def BoundaryZero (T : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j < n, iteratedDerivWithin j f (Ivl T) (-T) = 0 ∧ iteratedDerivWithin j f (Ivl T) T = 0

/-- (1.2) for `s = 0`: holds almost everywhere on `[-T,T]`. -/
def SignZero (T : ℝ) (n : ℕ) (ω : ℝ[X]) (f : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict (Ivl T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n f (Ivl T) x * eval x ω

/-- (1.2) for `1 ≤ s ≤ n`: holds at every point of `[-T,T]`. -/
def SignPos (T : ℝ) (n : ℕ) (ω : ℝ[X]) (f : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Ivl T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) f (Ivl T) x * eval x (dpow s ω)

/-- A mirror of `ω` on `[-T,T]`. -/
structure IsMirrorOn (T : ℝ) (n : ℕ) (ω : ℝ[X]) (f : ℝ → ℝ) : Prop where
  W : InW T n f
  bc : BoundaryZero T n f
  sign0 : SignZero T n ω f
  signPos : SignPos T n ω f

/-- `ω` has a non-zero mirror on `[-T,T]`. -/
def HasNonzeroMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Prop :=
  ∃ f, IsMirrorOn T n ω f ∧ ∃ x ∈ Ivl T, f x ≠ 0

/-- The only mirror of `ω` on `[-T,T]` is the zero function. -/
def OnlyZeroMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Prop :=
  ∀ f, IsMirrorOn T n ω f → ∀ x ∈ Ivl T, f x = 0

/-! ## 1'. Main theorem (the target) -/

/-- Theorem 1.1(a). -/
theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {ω : ℝ[X]}
    (hω : Admissible 1 n ω) : HasNonzeroMirror 1 n ω := by
  sorry

/-- Theorem 1.1(b). The point `(-61/64, 11/64, 15/64, 35/64)` lies in `U`. -/
theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ {r | GoodRoots 1 r} ∧
    (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
    ∀ r ∈ U, OnlyZeroMirror 1 4 (polyOfRoots r) := by
  sorry

/-! ## 2. Linear conditions and certificates -/

/-- The space `S_ω` of (2.1): `P_{n-1}` plus the functions `(c - x)₊^{s-1}` for `1 ≤ s ≤ n-1`
and `c ∈ [-T,T]` with `ω^{(s)}(c) = 0`. -/
def Sspace (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({g | ∃ k < n, g = fun x => x ^ k} ∪
     {g | ∃ s c, 1 ≤ s ∧ s + 1 ≤ n ∧ c ∈ Ivl T ∧ eval c (dpow s ω) = 0 ∧
            g = fun x => truncPow (c - x) (s - 1)})

/-- Proposition 2.1. Given the regularity and (1.1), the sign conditions (1.2) for `s ≥ 1`
are equivalent to (ii), once the `s = 0` condition (i) is assumed. -/
theorem prop_2_1 {T : ℝ} {n : ℕ} {ω : ℝ[X]} (hω : Admissible T n ω)
    {f : ℝ → ℝ} (hW : InW T n f) (hbc : BoundaryZero T n f) (hi : SignZero T n ω f) :
    SignPos T n ω f ↔
      ∀ s, 1 ≤ s → s + 1 ≤ n → ∀ c ∈ Ivl T, eval c (dpow s ω) = 0 →
        iteratedDerivWithin (n - s) f (Ivl T) c = 0 := by
  sorry

/-- Taylor identity (2.2): `∫ (c-x)₊^{s-1} f^{(n)}(x) dx = (s-1)! f^{(n-s)}(c)`. Proof via
`taylor_integral_remainder_of_absolutelyContinuous`, using (1.1) at `-T`. -/
theorem taylor_identity {T : ℝ} {n : ℕ} {ω : ℝ[X]} {f : ℝ → ℝ}
    (hf : IsMirrorOn T n ω f) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Ivl T) :
    ∫ x in (-T)..T, truncPow (c - x) (s - 1) * iteratedDerivWithin n f (Ivl T) x
      = ((s - 1).factorial : ℝ) * iteratedDerivWithin (n - s) f (Ivl T) c := by
  sorry

/-- Lemma 2.2: every element of `S_ω` is orthogonal to `f^{(n)}` for every mirror `f`. -/
theorem lemma_2_2 {T : ℝ} {n : ℕ} {ω : ℝ[X]} (hω : Admissible T n ω) {f : ℝ → ℝ}
    (hf : IsMirrorOn T n ω f) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sspace T n ω) :
    ∫ x in (-T)..T, Φ x * iteratedDerivWithin n f (Ivl T) x = 0 := by
  sorry

/-- Corollary 2.3 (certificate criterion): if `Φ ∈ S_ω` and `Φ ω > 0` off a finite set,
then the only mirror of `ω` is zero. -/
theorem cor_2_3 {T : ℝ} {n : ℕ} {ω : ℝ[X]} (hω : Admissible T n ω) (hn : 1 ≤ n)
    {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sspace T n ω)
    (hfin : {x | x ∈ Ivl T ∧ ¬ (0 < Φ x * eval x ω)}.Finite) :
    OnlyZeroMirror T n ω := by
  sorry

/-! ## 3. Degrees one, two and three -/

/-- Hat function: `1` at `b`, `0` outside `(a, c)`, affine on `[a,b]` and `[b,c]`. -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ b then max 0 ((x - a) / (b - a)) else max 0 ((c - x) / (c - b))

/-- (3.1): integral and first moment of a hat function. -/
theorem hat_integrals {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 ∧ ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by
  sorry

/-- Degree one: the hat `H_{-1,x₁,1}` is a mirror. -/
theorem deg1_mirror {x1 : ℝ} (h : x1 ∈ Ioo (-1) 1) :
    IsMirrorOn 1 1 (polyOfRoots ![x1]) (hat (-1) x1 1) := by
  sorry

/-- The degree-two witness `Ω(x) = ∫_{-1}^x u`, with `u` built from two normalised hats. -/
def deg2Witness (x1 x2 : ℝ) : ℝ → ℝ :=
  fun x => ∫ y in (-1)..x,
    (2 / ((x1 + x2) / 2 + 1) * hat (-1) x1 ((x1 + x2) / 2) y
      - 2 / (1 - (x1 + x2) / 2) * hat ((x1 + x2) / 2) x2 1 y)

/-- Degree two. -/
theorem deg2_mirror {x1 x2 : ℝ} (h1 : -1 < x1) (h12 : x1 < x2) (h2 : x2 < 1) :
    IsMirrorOn 1 2 (polyOfRoots ![x1, x2]) (deg2Witness x1 x2) := by
  sorry

/-- Reflection (valid for `n = 3`): `x ↦ Ω(-x)` is a mirror of `-ω(-x)`. -/
theorem reflect_mirror {r : Fin 3 → ℝ} {f : ℝ → ℝ}
    (hf : IsMirrorOn 1 3 (polyOfRoots r) f) :
    IsMirrorOn 1 3 (polyOfRoots (fun i => -(r (Fin.rev i)))) (fun x => f (-x)) := by
  sorry

/-- Monotonicity pattern required of `v = Ω''` in Section 3. -/
def VPattern (x1 x2 x3 : ℝ) (v : ℝ → ℝ) : Prop :=
  MonotoneOn v (Icc (-1) x1) ∧ AntitoneOn v (Icc x1 x2) ∧
  MonotoneOn v (Icc x2 x3) ∧ AntitoneOn v (Icc x3 1)

/-- Sufficiency (Section 3, first displayed construction): a Lipschitz `v` satisfying (3.3),
(3.4) and the monotone pattern yields the mirror `Ω(x) = ∫_{-1}^x (x - y) v(y) dy`. -/
theorem deg3_from_v {x1 x2 x3 m1 m2 : ℝ}
    (hx : -1 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < 1)
    (hm : x1 < m1 ∧ m1 < x2 ∧ x2 < m2 ∧ m2 < x3)
    (hdw : ∀ x, eval x (derivative (polyOfRoots ![x1, x2, x3])) = 3 * (x - m1) * (x - m2))
    {v : ℝ → ℝ} (hv : LipschitzOnAny v (Icc (-1) 1))
    (hpat : VPattern x1 x2 x3 v)
    (h33 : v (-1) = 0 ∧ v m1 = 0 ∧ v m2 = 0 ∧ v 1 = 0)
    (h34 : ∫ x in (-1)..((x1 + x2 + x3) / 3), v x = 0 ∧
           ∫ x in ((x1 + x2 + x3) / 3)..1, v x = 0 ∧
           ∫ x in (-1)..1, (x - (x1 + x2 + x3) / 3) * v x = 0) :
    IsMirrorOn 1 3 (polyOfRoots ![x1, x2, x3])
      (fun x => ∫ y in (-1)..x, (x - y) * v y) := by
  sorry

/-- Existence of a non-zero `v` (the functional `M` and the convex set `𝓑`). -/
theorem deg3_exists_v {x1 x2 x3 m1 m2 : ℝ}
    (hx : -1 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < 1)
    (hm : x1 < m1 ∧ m1 < x2 ∧ x2 < m2 ∧ m2 < x3)
    (hmid : m1 + m2 = 2 * ((x1 + x2 + x3) / 3))
    (hx2 : (x1 + x2 + x3) / 3 ≤ x2) :
    ∃ v : ℝ → ℝ, LipschitzOnAny v (Icc (-1) 1) ∧ (∃ x ∈ Icc (-1 : ℝ) 1, v x ≠ 0) ∧
      VPattern x1 x2 x3 v ∧
      v (-1) = 0 ∧ v m1 = 0 ∧ v m2 = 0 ∧ v 1 = 0 ∧
      (∫ x in (-1)..((x1 + x2 + x3) / 3), v x = 0) ∧
      (∫ x in ((x1 + x2 + x3) / 3)..1, v x = 0) ∧
      (∫ x in (-1)..1, (x - (x1 + x2 + x3) / 3) * v x = 0) := by
  sorry

/-- The set `𝓑` of non-negative Lipschitz test functions of Section 3: supported in `(m1,m2)`,
non-decreasing on `[m1,x2]`, non-increasing on `[x2,m2]`, not identically zero. -/
def Bclass (m1 m2 x2 : ℝ) : Set (ℝ → ℝ) :=
  {B | (∀ x, 0 ≤ B x) ∧ LipschitzOnAny B (Icc (-1) 1) ∧ (∀ x ∉ Ioo m1 m2, B x = 0) ∧
    MonotoneOn B (Icc m1 x2) ∧ AntitoneOn B (Icc x2 m2) ∧ (∃ x, B x ≠ 0)}

/-- Sub-lemma: `𝓑` is convex. Non-negativity, Lipschitz continuity, support, and both monotonicity
clauses are preserved by non-negative combinations; non-vanishing is preserved because a
non-negative combination with weights summing to 1 is non-zero wherever one summand is. -/
theorem Bclass_convex {m1 m2 x2 : ℝ} (hm : m1 < m2) (hx2 : x2 ∈ Icc m1 m2) :
    Convex ℝ (Bclass m1 m2 x2) := by
  sorry

/-- Sub-lemma (the functional `M`): `M(B) = ∫_{m1}^{m2} k B` for a bounded `k` which is positive on
`[µ, m2]` and has `∫_{m1}^{m2} k < 0`. Then there are `B', B'' ∈ 𝓑` with `M(B') > 0 > M(B'')`;
by affinity of `M` along segments, `M` vanishes at a point of the segment `[B', B'']` in `𝓑`. -/
theorem M_sign_change {m1 m2 x2 μ : ℝ} (k : ℝ → ℝ)
    (hm : m1 < m2) (hμ : μ ∈ Icc m1 m2) (hx2 : μ ≤ x2 ∧ x2 ∈ Ioo m1 m2)
    (hk : IntegrableOn k (Icc m1 m2)) (hkpos : ∀ x ∈ Icc μ m2, 0 < k x)
    (hint : ∫ x in m1..m2, k x < 0) :
    ∃ B' ∈ Bclass m1 m2 x2, ∃ B'' ∈ Bclass m1 m2 x2,
      0 < ∫ x in m1..m2, k x * B' x ∧ ∫ x in m1..m2, k x * B'' x < 0 := by
  sorry

/-- Degree three. -/
theorem deg3_mirror {r : Fin 3 → ℝ} (hr : GoodRoots 1 r) :
    HasNonzeroMirror 1 3 (polyOfRoots r) := by
  sorry

/-! ## 4. A certificate in degree four (`ω₀`, `T = 64`) -/

/-- `q(t) = (t-35)((t-34)² + 71)`. -/
def q4 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- `κ = 171393/40`. -/
def kappa4 : ℝ := 171393 / 40

/-- The certificate `Φ₀` of (4.3). -/
def Phi0 (t : ℝ) : ℝ :=
  q4 t + 1440 * truncPow (21 - t) 1 - kappa4 * truncPow (-21 - t) 1 + 249 * truncPow (-t) 2

/-- `ω₀ = (t+61)(t-11)(t-15)(t-35)`, the counterexample point (1.3) rescaled to `[-64,64]`. -/
def omega0 : ℝ[X] := polyOfRoots ![-61, 11, 15, 35]

theorem omega0_admissible : Admissible 64 4 omega0 := by
  sorry

/-- (4.1) for `ω₀`: `ω₀''' = 24 t` and `ω₀'' = 12 (t² - 441)`. -/
theorem omega0_derivs (t : ℝ) :
    eval t (dpow 3 omega0) = 24 * t ∧ eval t (dpow 2 omega0) = 12 * (t ^ 2 - 441) := by
  sorry

/-- `Φ₀ ∈ S_{ω₀}`, by (4.2): the breakpoints are zeros of `ω₀''` (at ±21) and `ω₀'''` (at 0). -/
theorem Phi0_mem_S : Phi0 ∈ Sspace 64 4 omega0 := by
  sorry

/-- (4.4): the four explicit piecewise formulas for `Φ₀`. -/
theorem Phi0_piece_1 (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) (-21)) :
    Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by sorry
theorem Phi0_piece_2 (t : ℝ) (ht : t ∈ Icc (-21 : ℝ) 0) :
    Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by sorry
theorem Phi0_piece_3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 21) :
    Phi0 t = (t - 11) * (t - 15) * (t - 77) := by sorry
theorem Phi0_piece_4 (t : ℝ) (ht : t ∈ Icc (21 : ℝ) 64) :
    Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71) := by sorry

/-- Sign of the product `Φ₀ ω₀` on `[-64,64]` away from the four roots. -/
theorem Phi0_sign (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (hroot : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Phi0 t * eval t omega0 := by
  sorry

/-- (4.5): values of `Φ₀'` and `ω₀'` at the roots, which have the same sign at each root. -/
theorem Phi0_deriv_values :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧
    deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 ∧
    eval (-61) (derivative omega0) = -525312 ∧ eval 11 (derivative omega0) = 6912 ∧
    eval 15 (derivative omega0) = -6080 ∧ eval 35 (derivative omega0) = 46080 := by
  sorry

/-- Proposition 4.1. -/
theorem prop_4_1 : Phi0 ∈ Sspace 64 4 omega0 ∧
    ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) → 0 < Phi0 t * eval t omega0 := by
  sorry

/-- The `ω₀` case of Theorem 1.1(b): the only mirror on `[-64,64]` is zero. -/
theorem omega0_only_zero : OnlyZeroMirror 64 4 omega0 := by
  sorry

/-! ## 5. Stability -/

/-- `μ_y = (y₁+…+y₄)/4`. -/
def muOf (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

/-- `σ_y > 0` with `12 σ_y² = ∑ (y_i - μ_y)²`. -/
def sigmaOf (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - muOf y) ^ 2) / 12)

/-- `Ψ_y` of (5.1). -/
def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q4 t + 1440 * truncPow (muOf y + sigmaOf y - t) 1
    - kappa4 * truncPow (muOf y - sigmaOf y - t) 1 + 249 * truncPow (muOf y - t) 2

/-- The cubic correction `p_y` interpolating `Ψ_y` at the four roots. -/
def pCorr (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.univ : Finset (Fin 4)) y (fun i => Psi y (y i))

/-- `Φ_y = Ψ_y - p_y`, vanishing at each `y_i`. -/
def PhiY (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Psi y t - eval t (pCorr y)

/-- (4.1) for a general quartic: `ω'''= 24(t-µ)`, `ω'' = 12((t-µ)² - σ²)`. -/
theorem quartic_derivs (y : Fin 4 → ℝ) (t : ℝ) :
    eval t (dpow 3 (polyOfRoots y)) = 24 * (t - muOf y) ∧
    eval t (dpow 2 (polyOfRoots y)) = 12 * ((t - muOf y) ^ 2 - sigmaOf y ^ 2) := by
  sorry

/-- Membership `Φ_y ∈ S_{ω_y}` for admissible `y` with `σ_y > 0`, by (4.2) and `P₃ ⊂ S`. -/
theorem PhiY_mem_S {y : Fin 4 → ℝ} (hy : GoodRoots 64 y) :
    PhiY y ∈ Sspace 64 4 (polyOfRoots y) := by
  sorry

/-- Local sign lemma on `J_i`: if `F', G'` are non-vanishing with a common constant sign on an
interval and `F, G` vanish at the same point `x0`, then `F G > 0` on the interval off `x0`. -/
theorem local_sign {a b x0 : ℝ} (hx0 : x0 ∈ Ioo a b) (F G : ℝ → ℝ)
    (hFd : DifferentiableOn ℝ F (Ioo a b)) (hGd : DifferentiableOn ℝ G (Ioo a b))
    (hF0 : F x0 = 0) (hG0 : G x0 = 0)
    (hsign : ((∀ t ∈ Ioo a b, 0 < deriv F t) ∧ (∀ t ∈ Ioo a b, 0 < deriv G t)) ∨
             ((∀ t ∈ Ioo a b, deriv F t < 0) ∧ (∀ t ∈ Ioo a b, deriv G t < 0))) :
    ∀ t ∈ Ioo a b, t ≠ x0 → 0 < F t * G t := by
  sorry

/-- Proposition 5.1 (stability). There is `ε > 0` such that for every `y` with
`|y_i - t_i| < ε` the only mirror of `ω_y` on `[-64,64]` is zero. Here `τ = (-61,11,15,35)`. -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, GoodRoots 64 y →
    (∀ i, |y i - (![-61, 11, 15, 35] : Fin 4 → ℝ) i| < ε) →
    OnlyZeroMirror 64 4 (polyOfRoots y) := by
  sorry

/-! ## 6. Scaling between `[-1,1]` and `[-T,T]` -/

/-- `T^n ω(t/T)` as a polynomial. -/
def scaledPoly (T : ℝ) (n : ℕ) (ω : ℝ[X]) : ℝ[X] :=
  C (T ^ n) * ω.comp (C T⁻¹ * X)

/-- Mirrors transform by `f ↦ f(·/T)` (the paper's remark at the end of Section 1). -/
theorem mirror_scaling {T : ℝ} (hT : 0 < T) {n : ℕ} {ω : ℝ[X]} {f : ℝ → ℝ} :
    IsMirrorOn 1 n ω f ↔ IsMirrorOn T n (scaledPoly T n ω) (fun t => f (t / T)) := by
  sorry

/-- Roots scale: `polyOfRoots (T · r) = scaledPoly T n (polyOfRoots r)`. -/
theorem polyOfRoots_scale {T : ℝ} (hT : 0 < T) {n : ℕ} (r : Fin n → ℝ) :
    polyOfRoots (fun i => T * r i) = scaledPoly T n (polyOfRoots r) := by
  sorry

/-! ## 7. Assembly (to be written as proofs, not statements)

Theorem 1.1(b) follows from `prop_5_1`, `mirror_scaling` and `polyOfRoots_scale`:
take `U = {r | GoodRoots 1 r ∧ ∀ i, |64 * r i - τ i| < ε}` with `ε` from `prop_5_1`.
`U` is open (finitely many strict inequalities between continuous functions), it lies in
`{GoodRoots 1}` (take `ε ≤ 1`), and it contains `(-61/64, 11/64, 15/64, 35/64)` (distance 0).
-/

end Mirror

end
