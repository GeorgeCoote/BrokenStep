import Mathlib

/-!
# Mirrors of polynomials with real roots (Theorem 1.1)

Skeleton for a Lean 4 / Mathlib formalisation of the paper
"Mirroring the sign patterns of the derivatives of a polynomial with real roots".

Conventions
* Everything is parametrised by an interval `[-T, T]` (T > 0), as in Section 1 of the paper;
  the main theorem is the case `T = 1`, and the degree-4 counterexample is used with `T = 64`.
* A root vector is `x : Fin n → ℝ`; `rootPoly x = ∏ i, (X - C (x i))` is the monic polynomial ω.
* Every theorem whose proof is still to be written is a `sorry` stub with a `-- PLAN:` comment.
  No `axiom` is used yet; the only place where a standard non-Mathlib fact may be needed is
  flagged with `-- STANDARD:`.
-/

open Polynomial MeasureTheory Set
open scoped Interval

noncomputable section

namespace Mirror

/-! ## 0. Basic definitions -/

/-- The monic polynomial with roots `x 0 < … < x (n-1)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] :=
  ∏ i, (X - C (x i))

/-- Admissible root data on `[-T, T]`: `0 < T`, the roots are strictly increasing and lie in `(-T, T)`.
(The paper's hypothesis `−1 < x1 < … < xn < 1` is `Admissible 1 x`.) -/
def Admissible {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  0 < T ∧ StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `ω^{(s)}`, the s-th derivative of the monic polynomial with roots `x`, as a real function. -/
def omegaDer {n : ℕ} (x : Fin n → ℝ) (s : ℕ) : ℝ → ℝ :=
  fun y => ((derivative : ℝ[X] → ℝ[X])^[s] (rootPoly x)).eval y

/-- `f^{(j)}` on `[-T, T]` (one-sided at the endpoints). -/
def dOn (T : ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ → ℝ :=
  iteratedDerivWithin j f (Icc (-T) T)

/-- The classical n-th derivative on `[-T,T]`; it exists a.e. when `f ∈ W^{n,1}`. -/
def dn (T : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  derivWithin (dOn T f (n - 1)) (Icc (-T) T)

/-- `f ∈ W^{n,1}(-T,T)`: `f` is `C^{n-1}` on `[-T,T]` and its `(n-1)`-st derivative is
absolutely continuous. -/
def InW (T : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞) f (Icc (-T) T) ∧
    AbsolutelyContinuousOnInterval (dOn T f (n - 1)) (-T) T

/-- A mirror of `ω` on `[-T, T]` (Section 1 of the paper).
* `bc`   : (1.1) `Ω^{(j)}(±T) = 0` for `0 ≤ j ≤ n-1`;
* `sign0`: (1.2) with `s = 0`, almost everywhere;
* `sign` : (1.2) with `1 ≤ s ≤ n`, at every point of `[-T,T]`. -/
structure IsMirror {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  inW : InW T n Ω
  bc : ∀ j, j ≤ n - 1 → dOn T Ω j (-T) = 0 ∧ dOn T Ω j T = 0
  sign0 : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * dn T n Ω y * omegaDer x 0 y
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * dOn T Ω (n - s) y * omegaDer x s y

/-- The truncated power `(c - y)_+^k`, with the paper's convention `u^0_+ = 1` iff `u > 0`. -/
def truncPow (c : ℝ) (k : ℕ) : ℝ → ℝ :=
  fun y => if 0 < c - y then (c - y) ^ k else 0

/-- The space `S_ω = P_{n-1} + span{(c - y)_+^{s-1} : 1 ≤ s ≤ n-1, ω^{(s)}(c) = 0}`  (2.1). -/
def SpaceS {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.natDegree < n ∧ f = fun y => p.eval y} ∪
     {f | ∃ s : ℕ, ∃ c ∈ Ioo (-T) T, 1 ≤ s ∧ s ≤ n - 1 ∧
        omegaDer x s c = 0 ∧ f = truncPow c (s - 1)})

/-- A certificate for `ω` (Corollary 2.3): `Φ ∈ S_ω` and `Φ ω > 0` off a finite set. -/
def IsCertificate {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ SpaceS T x ∧ {y | y ∈ Icc (-T) T ∧ ¬ (0 < Φ y * (rootPoly x).eval y)}.Finite

/-! ## 1. Taylor / moment identity and the linear conditions (Section 2) -/

-- PLAN (Lemma 2.2, generators): for a mirror Ω, 1 ≤ s ≤ n, c ∈ [-T,T]:
--   ∫_{[-T,T]} (c - y)_+^{s-1} · Ω^{(n)}(y) dy = (s-1)! · Ω^{(n-s)}(c).
-- Proof: repeated integration by parts (AC version), using bc at -T.
-- Mathlib has `taylor_integral_remainder` for C^n functions; the W^{n,1} version
-- needs the AC analogue (`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_deriv_mul`
-- and induction). This is the only analytic input of Section 2.
theorem moment_identity_gen {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (hT : 0 < T) (hΩ : IsMirror T x Ω) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ y in Icc (-T) T, truncPow c (s - 1) y * dn T n Ω y
      = ((s - 1).factorial : ℝ) * dOn T Ω (n - s) c := by
  sorry

-- PLAN (Lemma 2.2): integral of Φ · Ω^{(n)} vanishes for every Φ ∈ S_ω.
-- Proof: by `Submodule.span_induction`. The polynomial part follows from
-- moment_identity_gen with c = T (where the RHS vanishes by bc) and the fact that
-- {(T - y)^{s-1} : 1 ≤ s ≤ n} spans P_{n-1} (Mathlib: `Polynomial.degreeLT`/`Polynomial.basis`
-- style argument, or a direct Vandermonde-type linear-independence argument on degrees).
-- The truncated-power generators follow from moment_identity_gen and the defining zero
-- condition ω^{(s)}(c) = 0 via Prop 2.1 (ii).
theorem moment_identity {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (hT : 0 < T) (hΩ : IsMirror T x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ SpaceS T x) :
    ∫ y in Icc (-T) T, Φ y * dn T n Ω y = 0 := by
  sorry

/-- Proposition 2.1: for `Ω ∈ W^{n,1}` satisfying (1.1), being a mirror is equivalent to
(i) the a.e. sign condition for `s = 0`, and (ii) the vanishing of `Ω^{(n-s)}` at the zeros
of `ω^{(s)}` for `1 ≤ s ≤ n-1`. -/
theorem mirror_iff {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x)
    {Ω : ℝ → ℝ} (hW : InW T n Ω)
    (hbc : ∀ j, j ≤ n - 1 → dOn T Ω j (-T) = 0 ∧ dOn T Ω j T = 0) :
    IsMirror T x Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
          0 ≤ (-1 : ℝ) ^ n * dn T n Ω y * omegaDer x 0 y) ∧
       (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Ioo (-T) T,
          omegaDer x s c = 0 → dOn T Ω (n - s) c = 0)) := by
  sorry
-- PLAN (Prop 2.1):
--  (→) sign0 is (i). For (ii): ω^{(s)} changes sign at a simple zero c (Rolle gives simplicity
--      from `Admissible`), so the continuous function Ω^{(n-s)} has one sign on each side of c
--      near c, hence vanishes at c.
--  (←) induction on s. Let c_1<…<c_{n-s-1} be the zeros of ω^{(s+1)}, c_0=-1, c_{n-s}=1.
--      Each (c_{i-1},c_i) contains exactly one zero z_i of ω^{(s)} (Rolle + counting, using
--      that ω^{(s)} has n-s distinct zeros in (-T,T)). Put G = e·(-1)^{n-s-1}Ω^{(n-s-1)} with
--      e = sign ω^{(s+1)} on (c_{i-1},c_i); G' has the right sign, G is AC, vanishes at c_{i-1}
--      and c_i, hence G ≥ 0 there.
--  Mathlib: `exists_deriv_eq_zero` / `exists_hasDerivAt_eq_slope` (Rolle, MVT), and
--  `AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero` for the monotonicity of AC G.

/-- Corollary 2.3: a certificate forces the zero mirror. -/
theorem zero_of_certificate {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate T x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) :
    ∀ y ∈ Icc (-T) T, Ω y = 0 := by
  sorry
-- PLAN (Cor 2.3): Φ·(-1)^n Ω^{(n)} ≥ 0 a.e. (from sign0, since Φ and ω agree in sign off a
-- finite set), its integral is 0 by moment_identity, so Φ Ω^{(n)} = 0 a.e., so Ω^{(n)} = 0 a.e.
-- Then Ω^{(j)}(-T) = 0 for j ≤ n-1 forces Ω = 0 on [-T,T] (Taylor with integral remainder).

/-! ## 2. Degrees one, two, three (Section 3, part (a)) -/

/-- Hat function `H_{a,b,c}`: 1 at b, 0 outside (a,c), affine on [a,b] and [b,c]. -/
def hat (a b c : ℝ) : ℝ → ℝ :=
  fun y => if y ≤ a ∨ c ≤ y then 0 else if y ≤ b then (y - a) / (b - a) else (c - y) / (c - b)

-- PLAN: lemmas `hat_integral : ∫ y in a..c, hat a b c y = (c - a)/2` and
-- `hat_moment : ∫ y in a..c, y * hat a b c y = (a+b+c)*(c-a)/6` (formula (3.1)).

/-- Degree 1: Ω = H_{-1,x_1,1} is a non-zero mirror. -/
theorem mirror_degree_one (x : Fin 1 → ℝ) (hx : Admissible 1 x) :
    IsMirror 1 x (hat (-1) (x 0) 1) := by
  sorry

/-- Degree 2: Ω = ∫_{-1}^{x} u, u = 2(µ+1)^{-1} H_{-1,x_1,µ} - 2(1-µ)^{-1} H_{µ,x_2,1}, µ=(x_1+x_2)/2. -/
def degTwoMirror (x : Fin 2 → ℝ) : ℝ → ℝ :=
  fun y => ∫ t in (-1 : ℝ)..y,
    (2 / ((x 0 + x 1) / 2 + 1) * hat (-1) (x 0) ((x 0 + x 1) / 2) t
      - 2 / (1 - (x 0 + x 1) / 2) * hat ((x 0 + x 1) / 2) (x 1) 1 t)

theorem mirror_degree_two (x : Fin 2 → ℝ) (hx : Admissible 1 x) :
    IsMirror 1 x (degTwoMirror x) := by
  sorry

/-- Reflection: `y ↦ Ω(-y)` is a mirror of the reflected root vector (paper, degree three). -/
def negRoots {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => -x (Fin.rev i)

theorem mirror_reflect {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Admissible T x) (Ω : ℝ → ℝ) :
    IsMirror T x Ω ↔ IsMirror T (negRoots x) (fun y => Ω (-y)) := by
  sorry
-- PLAN: rootPoly (negRoots x) = (-1)^n · (rootPoly x).comp(-X); derivatives of Ω(-·) are
-- (-1)^j Ω^{(j)}(-·); the sign factors cancel as (-1)^{n+s}·(-1)^{n-s} = 1 (note (-1)^{2s}=1).

/-- Degree 3, construction step (the function v of the paper, (3.3)-(3.4) and the monotonicity
conditions). Assumes the normalisation x_2 ≥ µ (µ = (x_1+x_2+x_3)/3). -/
theorem deg_three_v_exists {x : Fin 3 → ℝ} (hx : Admissible 1 x)
    (hmid : (x 1) ≥ (x 0 + x 1 + x 2) / 3) :
    ∃ v : ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K v (Icc (-1) 1)) ∧ v ≠ 0 ∧
      -- (3.3): zeros at -1, m1, m2, 1
      v (-1) = 0 ∧ v (1) = 0 ∧
      -- (3.4): three moment conditions
      (∫ y in (-1:ℝ)..(x 0 + x 1 + x 2) / 3, v y) = 0 ∧
      (∫ y in ((x 0 + x 1 + x 2) / 3)..1, v y) = 0 ∧
      (∫ y in (-1:ℝ)..1, (y - (x 0 + x 1 + x 2) / 3) * v y) = 0 := by
  sorry
-- PLAN (deg 3): this is the longest elementary argument. Sub-lemmas:
--  (a) B1 := η⁻¹ H_{x1-η,x1,x1+η},  B3 := (4/3)η⁻¹ H_{x3-η,x3,x3+η/2}, d1, d3 (3.5).
--  (b) the convex set 𝓑 of admissible bump functions B (non-negative, Lipschitz, supported in
--      (m1,m2), non-decreasing on [m1,x2], non-increasing on [x2,m2], not 0);
--  (c) v_B := p B1 - B + q B3 satisfies (3.3), monotonicity, and the first two moments of (3.4);
--  (d) M(B) := ∫ (x-µ) v_B is affine in B, M(B') > 0 > M(B'') for explicit B', B'' (δ-limit),
--      so M vanishes on a segment, hence at some B ∈ 𝓑 by convexity (intermediate value).
--  (e) v_B ≠ 0 because v_B = -B on (m1,m2) and B ≠ 0.

/-- Degree 3 (non-zero mirror). Reduces to `deg_three_v_exists` via `Ω = ∫∫ v` and reflection. -/
theorem mirror_degree_three (x : Fin 3 → ℝ) (hx : Admissible 1 x) :
    ∃ Ω : ℝ → ℝ, IsMirror 1 x Ω ∧ ∃ y ∈ Icc (-1 : ℝ) 1, Ω y ≠ 0 := by
  sorry

/-- Part (a) of Theorem 1.1. -/
theorem part_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible 1 x) :
    ∃ Ω : ℝ → ℝ, IsMirror 1 x Ω ∧ ∃ y ∈ Icc (-1 : ℝ) 1, Ω y ≠ 0 := by
  sorry
-- PLAN: `interval_cases n`, then dispatch to mirror_degree_one / two / three.

/-! ## 3. The degree-four certificate (Section 4) -/

/-- The root vector (-61, 11, 15, 35) on the interval [-64, 64]. -/
def t4 : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- `κ = 171393/40`. -/
def kappa : ℝ := 171393 / 40

/-- `q(t) = (t-35)((t-34)^2+71)`. -/
def qPoly (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- The certificate Φ₀ of Proposition 4.1 (4.3). -/
def Phi0 (t : ℝ) : ℝ :=
  qPoly t + 1440 * truncPow 21 1 t - kappa * truncPow (-21) 1 t + 249 * truncPow 0 2 t

-- PLAN (ω₀ facts): rootPoly t4 = (X+61)(X-11)(X-15)(X-35) (`Fin.prod_univ_four`, simp);
-- ω₀'' = 12 (t² - 441), ω₀''' = 24 t, so ω₀^{(2)}(±21) = 0 and ω₀^{(3)}(0) = 0.
-- These are the only facts about ω₀ needed for Phi0 ∈ S_{ω₀}.

theorem phi0_mem : Phi0 ∈ SpaceS 64 t4 := by
  sorry
-- PLAN: q ∈ P_3 (natDegree 3 < 4); truncPow 21 1 = truncPow c (s-1) with s=2, c=21;
-- truncPow (-21) 1 likewise with c=-21; truncPow 0 2 with s=3, c=0. Use `Submodule.subset_span`.

/-- The piecewise form (4.4) of Φ₀. -/
theorem phi0_pieces :
    (∀ t ∈ Icc (-64 : ℝ) (-21), Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (∀ t ∈ Icc (-21 : ℝ) 0, Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (∀ t ∈ Icc (0 : ℝ) 21, Phi0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t ∈ Icc (21 : ℝ) 64, Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71)) := by
  sorry
-- PLAN: unfold truncPow, `split_ifs`, then `ring`/`norm_num`. (Checked by sympy: all four match.)

/-- Proposition 4.1 (sign part): Φ₀(t) ω₀(t) > 0 on I \ {-61, 11, 15, 35}. -/
theorem phi0_sign (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (hroots : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Phi0 t * (rootPoly t4).eval t := by
  sorry
-- PLAN: case split on the four pieces of phi0_pieces.
--   [-64,-21]: Φ₀ has the sign of -(t+61) because (t+64)(t+21) ≤ 0 and the bracket is < 0.
--   [-21,0]:  Φ₀ convex (Φ₀'' = 6t+292 > 0); chord bound from Φ₀(-21) = -3087, Φ₀(0) = -12705 < 0
--             (in Lean: `nlinarith` with the hint (t+21)*t ≤ 0 and convexity via the chord inequality).
--   [0,21]:   sign of -(t-11)(t-15) for both factors; [21,64]: sign of t-35 for both.
-- Each piece is a polynomial inequality on an interval: `nlinarith` / `positivity` after `factor`.

theorem phi0_certificate : IsCertificate 64 t4 Phi0 := by
  sorry
-- PLAN: combine phi0_mem and phi0_sign; the exceptional set is ⊆ {-61,11,15,35}, which is finite.

/-- Derivative values (4.5); needed for the stability argument. -/
theorem phi0_deriv_values :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧
    deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 := by
  sorry
-- PLAN: `Phi0` agrees with the relevant piece in a neighbourhood of each root (for -61 use
-- piece 1, for 11 and 15 piece 3, for 35 piece 4); use `Filter.EventuallyEq.deriv_eq` + `HasDerivAt`.

/-- The counterexample of Foucart [3] (the point (1.3) on [-64,64]). -/
theorem counterexample_64 {Ω : ℝ → ℝ} (hΩ : IsMirror 64 t4 Ω) :
    ∀ y ∈ Icc (-64 : ℝ) 64, Ω y = 0 :=
  zero_of_certificate (by sorry) phi0_certificate hΩ

/-! ## 4. Scaling and stability (Section 5) -/

/-- Scaling of the interval: roots and the mirror are scaled by `T`. -/
theorem mirror_scale {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} {T : ℝ} (hT : 0 < T) :
    IsMirror 1 x Ω ↔ IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) := by
  sorry
-- PLAN: rootPoly (T • x) (t) = T^n · rootPoly x (t/T); derivatives scale by T^{-j};
-- the sign factors are T^{n-s} · T^{-(n-s)} = 1, so all conditions are preserved exactly.

/-- `µ_y` and `σ_y` of (4.1). -/
def muOf {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n

/-- For the degree-four case, `12 σ² = Σ (y_i - µ)²` (4.1). -/
def sigmaOf4 (y : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((∑ i, (y i - muOf y) ^ 2) / 12)

/-- Breakpoint-dependent certificate Ψ_y (5.1). -/
def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  qPoly t + 1440 * truncPow (muOf y + sigmaOf4 y) 1 t
    - kappa * truncPow (muOf y - sigmaOf4 y) 1 t + 249 * truncPow (muOf y) 2 t

/-- Ω'' formula (4.1) for a monic quartic: `ω'' = 12((t-µ)^2 - σ^2)`. -/
theorem second_deriv_formula (y : Fin 4 → ℝ) :
    omegaDer y 2 = fun t => 12 * ((t - muOf y) ^ 2 - sigmaOf4 y ^ 2) := by
  sorry
-- PLAN: expand rootPoly y with `Fin.prod_univ_four`, use Vieta: e1 = 4µ and
-- e2 = 6µ² - 6σ² exactly when 12σ² = Σ(y_i-µ)² (algebraic identity; `ring`/`field_simp`).

/-- Ψ_y lies in S_{ω_y} for every admissible y (uses (4.2)). -/
theorem psi_mem {y : Fin 4 → ℝ} (hy : Admissible 64 y) (hσ : 0 < sigmaOf4 y) :
    Psi y ∈ SpaceS 64 y := by
  sorry

/-- Uniform convergence `Ψ_y → Φ₀` and `ω_y → ω₀` on I as `y → t4`. -/
theorem psi_tendsto :
    Filter.Tendsto (fun y : Fin 4 → ℝ => fun t => Psi y t) (nhds t4)
      (nhds (fun t => Phi0 t)) := by
  sorry
-- PLAN: muOf and sigmaOf4 are continuous near t4 (sqrt of a positive number), truncPow is
-- 1-Lipschitz in c, so the convergence is uniform on I (use `tendstoUniformlyOn` on compact I).

/-- Stability (Proposition 5.1): there is ε > 0 such that for all admissible y on [-64,64] with
|y_i - t_i| < ε, the only mirror of ω_y is the zero function. -/
theorem stability :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - t4 i| < ε) → Admissible 64 y →
      ∀ Ω : ℝ → ℝ, IsMirror 64 y Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry
-- PLAN (Prop 5.1):
--  (1) choose δ ∈ (0,1) with J_i = [t_i-δ, t_i+δ] pairwise disjoint, Φ₀' and ω₀' non-zero on J_i,
--      and no breakpoint in [t_i - 1, t_i + 1] (checked from the numbers in (4.5), breakpoints ±21, 0).
--  (2) on J_i: Ψ_y' → Φ₀' and ω_y' → ω₀' uniformly, so for y near t4 both are strictly monotone
--      on J_i in the same sense; their values at the endpoints of J_i have opposite signs,
--      so Ψ_y ω_y > 0 on J_i except at finitely many points.
--  (3) on I' = I \ ∪ (t_i - δ, t_i + δ) (compact): Φ₀ ω₀ ≥ c > 0 (`IsCompact.exists_isMinOn`,
--      phi0_sign), and uniform convergence Ψ_y ω_y → Φ₀ ω₀ gives positivity for y near t4.
--  (4) Ψ_y ∈ S_{ω_y} (psi_mem), so IsCertificate 64 y (Ψ_y) and zero_of_certificate applies.

/-! ## 5. Theorem 1.1 -/

/-- The open set U of part (b): root vectors (scaled to [-1,1]) close to (-61,11,15,35)/64. -/
def Ucube (ε : ℝ) : Set (Fin 4 → ℝ) :=
  {x | ∀ i, |64 * x i - t4 i| < ε}

/-- **Theorem 1.1.** -/
theorem theorem_1_1 :
    (∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ x : Fin n → ℝ, Admissible 1 x →
        ∃ Ω : ℝ → ℝ, IsMirror 1 x Ω ∧ ∃ y ∈ Icc (-1 : ℝ) 1, Ω y ≠ 0) ∧
    (∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ ![-61 / 64, 11 / 64, 15 / 64, 35 / 64] ∈ U ∧
        ∀ x ∈ U, Admissible 1 x ∧ ∀ Ω : ℝ → ℝ, IsMirror 1 x Ω → ∀ y ∈ Icc (-1 : ℝ) 1, Ω y = 0) := by
  refine ⟨fun n h1 h3 x hx => part_a n h1 h3 x hx, ?_⟩
  obtain ⟨ε, hε, hstab⟩ := stability
  refine ⟨Ucube ε, ?_, ?_, ?_⟩
  · sorry -- PLAN: Ucube is a finite intersection of preimages of open sets under continuous maps.
  · sorry -- PLAN: membership: |64·(-61/64) - (-61)| = 0 < ε, etc.
  · sorry -- PLAN: from x ∈ Ucube, y := 64·x satisfies the hypotheses of `stability`
          -- (ordering and |y_i - t_i| < ε force Admissible 64 y since gaps ≥ 4 and ε ≤ 1);
          -- then `mirror_scale` transports the mirror from [-1,1] to [-64,64].

end Mirror
