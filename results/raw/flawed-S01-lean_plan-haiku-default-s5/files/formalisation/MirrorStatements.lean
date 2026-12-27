import Mathlib

/-!
# Statement skeleton for Theorem 1.1 (mirrors of polynomials with real roots)

Source: paper.pdf (Foucart-style note, "Mirroring the sign patterns of the derivatives of a
polynomial with real roots").

Status: STATEMENTS ONLY. Every theorem/lemma has proof `sorry`. The `def`s are the formal
content and are what must be reviewed against the paper. No `axiom`s are used.
Section numbers refer to the paper.
-/

open Polynomial MeasureTheory Set Filter Finset
open scoped Interval

noncomputable section

namespace Mirror

/-! ## §0. Basic definitions -/

/-- `(u)_+^k` of the paper: `u^k` if `u > 0`, else `0`.
For `k = 0` this is the indicator of `u > 0`, as in the paper. -/
def plusPow (u : ℝ) (k : ℕ) : ℝ := if 0 < u then u ^ k else 0

/-- Monic polynomial with roots `x 0, …, x (n-1)`. -/
def polyOfRoots {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Admissible root vectors for `(-T, T)`: strictly increasing, all in `(-T, T)`. -/
def GoodRoots (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `j`-th derivative of `f` on `[-T, T]` (one-sided at the endpoints). -/
def D (T : ℝ) (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin j f (Icc (-T) T)

/-- `Ω ∈ W^{n,1}(-T,T)` (C^{n-1}, with (n-1)-th derivative absolutely continuous),
satisfying the boundary conditions (1.1). -/
structure WnOneBC (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop where
  one_le : 1 ≤ n
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T)
  absCont : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T
  bc : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0

/-- Sign condition (1.2) for `s = 0`: holds almost everywhere. -/
def CondI (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * D T n Ω x * ω.eval x

/-- Sign condition (1.2) for `1 ≤ s ≤ n`: holds for every `x ∈ [-T, T]`. -/
def CondPos (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω x * (derivative^[s] ω).eval x

/-- A mirror of `ω` on `[-T, T]` (Definition in §1). -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  reg : WnOneBC T n Ω
  sign0 : CondI T n ω Ω
  signPos : CondPos T n ω Ω

/-- "ω has a non-zero mirror": some mirror is not identically zero on `[-T, T]`. -/
def HasNonzeroMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Prop :=
  ∃ Ω : ℝ → ℝ, IsMirror T n ω Ω ∧ ∃ t ∈ Icc (-T) T, Ω t ≠ 0

/-- Condition (ii) of Proposition 2.1. -/
def CondII (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-T) T,
    (derivative^[s] ω).eval c = 0 → D T (n - s) Ω c = 0

/-! ## §2. The space S_ω and certificates -/

/-- Polynomials of degree ≤ k, viewed as functions `ℝ → ℝ`. -/
def polyFuns (k : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ j ≤ k, f = fun x => x ^ j}

/-- The space `S_ω` of (2.1): `P_{n-1} + span{(c-x)_+^{s-1} : 1 ≤ s ≤ n-1, ω^{(s)}(c) = 0}`. -/
def SOmega (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  polyFuns (n - 1) ⊔
    Submodule.span ℝ {f | ∃ s : ℕ, ∃ c : ℝ, 1 ≤ s ∧ s ≤ n - 1 ∧
      (derivative^[s] ω).eval c = 0 ∧ f = fun x => plusPow (c - x) (s - 1)}

/-- A certificate for `ω` on `[-T,T]`: `Φ ∈ S_ω` and `Φ ω > 0` off a finite set. -/
def IsCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ SOmega n ω ∧ {x ∈ Icc (-T) T | ¬ (0 < Φ x * ω.eval x)}.Finite

/-- Roots of `ω^{(s)}` for `0 ≤ s ≤ n-1`: simple, exactly `n - s` of them, all in `(-T, T)`
(§2, first paragraph; by Rolle). -/
theorem zeros_of_derivatives {T : ℝ} {n : ℕ} (x : Fin n → ℝ) (hx : GoodRoots T x)
    (s : ℕ) (hs : s < n) :
    (derivative^[s] (polyOfRoots x)).roots.Nodup ∧
    Multiset.card (derivative^[s] (polyOfRoots x)).roots = n - s ∧
    ∀ z ∈ (derivative^[s] (polyOfRoots x)).roots, z ∈ Ioo (-T) T := by
  sorry

/-- Proposition 2.1: for `Ω ∈ W^{n,1}` satisfying (1.1), `Ω` is a mirror iff (i) and (ii). -/
theorem prop_2_1 {T : ℝ} {n : ℕ} (x : Fin n → ℝ) (hx : GoodRoots T x) {Ω : ℝ → ℝ}
    (hΩ : WnOneBC T n Ω) :
    IsMirror T n (polyOfRoots x) Ω ↔
      CondI T n (polyOfRoots x) Ω ∧ CondII T n (polyOfRoots x) Ω := by
  sorry

/-- Lemma 2.2 core (Taylor with integral remainder, after Fubini):
`∫ (c-x)_+^{s-1} Ω^{(n)}(x) dx = (s-1)! Ω^{(n-s)}(c)` for `1 ≤ s ≤ n`, `c ∈ [-T,T]`. -/
theorem plusPow_integral {T : ℝ} {n : ℕ} {Ω : ℝ → ℝ} (hT : 0 < T) (hΩ : WnOneBC T n Ω)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ x in (-T)..T, plusPow (c - x) (s - 1) * D T n Ω x
      = ((s - 1).factorial : ℝ) * D T (n - s) Ω c := by
  sorry

/-- Lemma 2.2: mirrors are orthogonal to `S_ω` against `Ω^{(n)}`. -/
theorem orthogonality {T : ℝ} {n : ℕ} {ω : ℝ[X]} {Ω Φ : ℝ → ℝ} (hT : 0 < T)
    (hΩ : IsMirror T n ω Ω) (hΦ : Φ ∈ SOmega n ω) :
    ∫ x in (-T)..T, Φ x * D T n Ω x = 0 := by
  sorry

/-- Corollary 2.3: a certificate forces the zero mirror. -/
theorem certificate_no_mirror {T : ℝ} {n : ℕ} {ω : ℝ[X]} {Φ Ω : ℝ → ℝ} (hT : 0 < T)
    (hΦ : IsCertificate T n ω Φ) (hΩ : IsMirror T n ω Ω) :
    ∀ x ∈ Icc (-T) T, Ω x = 0 := by
  sorry

/-! ## §3. Degrees one, two and three -/

/-- Hat function: `1` at `b`, `0` outside `(a, c)`, affine on `[a,b]` and `[b,c]`. -/
def hat (a b c x : ℝ) : ℝ :=
  if a < x ∧ x ≤ b then (x - a) / (b - a)
  else if b < x ∧ x < c then (c - x) / (c - b) else 0

/-- (3.1), first part: `∫ H = (c - a)/2`. -/
theorem hat_integral {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by
  sorry

/-- (3.1), second part: `∫ x H(x) dx = (a+b+c)(c-a)/6`. -/
theorem hat_moment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by
  sorry

/-- Degree one (§3): `Ω = H_{-1,x_1,1}`. -/
theorem deg_one (x : Fin 1 → ℝ) (hx : GoodRoots 1 x) :
    HasNonzeroMirror 1 1 (polyOfRoots x) := by
  sorry

/-- Degree two (§3): `Ω' = u` with `u = 2(µ+1)^{-1} H_{-1,x_1,µ} - 2(1-µ)^{-1} H_{µ,x_2,1}`. -/
theorem deg_two (x : Fin 2 → ℝ) (hx : GoodRoots 1 x) :
    HasNonzeroMirror 1 2 (polyOfRoots x) := by
  sorry

/-- µ of the paper for a cubic: the zero of `ω''`. -/
def mu3 (x : Fin 3 → ℝ) : ℝ := (x 0 + x 1 + x 2) / 3

/-- σ of the paper for a cubic: the zeros of `ω'` are `µ ± σ`. -/
def sigma3 (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((x 0 + x 1 + x 2) ^ 2 - 3 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) / 3

/-- Conditions (3.3), (3.4), the monotonicity pattern, and Lipschitz continuity on
`v = Ω''` for the cubic case (§3, degree three). -/
structure IsGoodV (x : Fin 3 → ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K : NNReal, LipschitzOnWith K v (Icc (-1) 1)
  zeros : v (-1) = 0 ∧ v (mu3 x - sigma3 x) = 0 ∧ v (mu3 x + sigma3 x) = 0 ∧ v 1 = 0
  int1 : ∫ y in (-1)..(mu3 x), v y = 0
  int2 : ∫ y in (mu3 x)..1, v y = 0
  int3 : ∫ y in (-1)..1, (y - mu3 x) * v y = 0
  mono1 : MonotoneOn v (Icc (-1) (x 0))
  mono2 : AntitoneOn v (Icc (x 0) (x 1))
  mono3 : MonotoneOn v (Icc (x 1) (x 2))
  mono4 : AntitoneOn v (Icc (x 2) 1)

/-- Ω(x) = ∫_{-1}^x (x - y) v(y) dy is a mirror whenever `v` is good (§3). -/
theorem mirror_of_good_v {x : Fin 3 → ℝ} (hx : GoodRoots 1 x) {v : ℝ → ℝ}
    (hv : IsGoodV x v) :
    IsMirror 1 3 (polyOfRoots x) (fun t => ∫ y in (-1)..t, (t - y) * v y) := by
  sorry

/-- Existence of a non-zero good `v` when the middle root is `≥ µ` (§3, via the convex set
`𝔅`, affine functional `M`, and intermediate value theorem). -/
theorem exists_good_v {x : Fin 3 → ℝ} (hx : GoodRoots 1 x) (hmid : mu3 x ≤ x 1) :
    ∃ v : ℝ → ℝ, IsGoodV x v ∧ ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0 := by
  sorry

/-- Reflection of a root vector `x ↦ (-x_3, -x_2, -x_1)`, and the corresponding polynomial
identity `ω̃(X) = -ω(-X)` for cubics. -/
def reflectRoots (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => -x (Fin.rev i)

theorem polyOfRoots_reflect (x : Fin 3 → ℝ) :
    polyOfRoots (reflectRoots x) = -((polyOfRoots x).comp (-X)) := by
  sorry

/-- Reflection of mirrors: `t ↦ Ω(-t)` is a mirror of `-ω(-t)` (degree three). -/
theorem mirror_reflect {T : ℝ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (hΩ : IsMirror T 3 ω Ω) :
    IsMirror T 3 (-(ω.comp (-X))) (fun t => Ω (-t)) := by
  sorry

/-- Degree three (§3). -/
theorem deg_three (x : Fin 3 → ℝ) (hx : GoodRoots 1 x) :
    HasNonzeroMirror 1 3 (polyOfRoots x) := by
  sorry

/-! ## §4. A certificate in degree four (on `I = [-64, 64]`) -/

/-- Roots `t_1..t_4 = -61, 11, 15, 35` of the counterexample (1.3), scaled by 64. -/
def roots4 : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- `ω_0` of (4.4) context. -/
abbrev w0 : ℝ[X] := polyOfRoots roots4

/-- `q(t) = (t-35)((t-34)^2+71)` of (4.3). -/
def q4 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- `κ = 171393/40` of (4.3). -/
def kappa : ℝ := 171393 / 40

/-- The certificate `Φ_0` of Proposition 4.1 (4.3). -/
def Phi0 (t : ℝ) : ℝ :=
  q4 t + 1440 * plusPow (21 - t) 1 - kappa * plusPow (-21 - t) 1 + 249 * plusPow (-t) 2

/-- Σ-formulas for a monic quartic (4.1): `ω''' = 24(t-µ)`, `ω'' = 12((t-µ)^2 - σ^2)`. -/
def mu4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

def sigma4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu4 y) ^ 2) / 12)

theorem quartic_third_deriv (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[3] (polyOfRoots y)).eval t = 24 * (t - mu4 y) := by
  sorry

theorem quartic_second_deriv (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[2] (polyOfRoots y)).eval t
      = 12 * ((t - mu4 y) ^ 2 - sigma4 y ^ 2) := by
  sorry

/-- (4.2) / membership `Φ_0 ∈ S_{ω_0}`. -/
theorem Phi0_mem_SOmega : Phi0 ∈ SOmega 4 w0 := by
  sorry

/-- The four piecewise formulas (4.4). -/
theorem Phi0_piece_neg64_neg21 {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) (-21)) :
    Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by
  sorry

theorem Phi0_piece_neg21_0 {t : ℝ} (ht : t ∈ Icc (-21 : ℝ) 0) :
    Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by
  sorry

theorem Phi0_piece_0_21 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 21) :
    Phi0 t = (t - 11) * (t - 15) * (t - 77) := by
  sorry

theorem Phi0_piece_21_64 {t : ℝ} (ht : t ∈ Icc (21 : ℝ) 64) :
    Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71) := by
  sorry

/-- Proposition 4.1 (sign part): `Φ_0 ω_0 > 0` on `I` minus the roots. -/
theorem Phi0_sign {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64)
    (hroot : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Phi0 t * w0.eval t := by
  sorry

/-- (4.5): derivatives of `Φ_0` at the roots. -/
theorem Phi0_deriv_at_roots :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧
    deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 := by
  sorry

/-- (4.5): derivatives of `ω_0` at the roots. -/
theorem w0_deriv_at_roots :
    (derivative w0).eval (-61) = -525312 ∧ (derivative w0).eval 11 = 6912 ∧
    (derivative w0).eval 15 = -6080 ∧ (derivative w0).eval 35 = 46080 := by
  sorry

/-- The counterexample of [3]: `Φ_0` is a certificate, so the only mirror of `ω_0` on `I` is `0`. -/
theorem w0_only_zero_mirror {Ω : ℝ → ℝ} (hΩ : IsMirror 64 4 w0 Ω) :
    ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-! ## §5. Stability -/

/-- Scaling (§1): mirrors on `[-T,T]` correspond to mirrors on `[-1,1]` with roots `x_i / T`. -/
theorem scale_mirror {T : ℝ} (hT : 0 < T) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror T n (polyOfRoots x) Ω ↔
      IsMirror 1 n (polyOfRoots (fun i => x i / T)) (fun s => Ω (T * s)) := by
  sorry

/-- `Ψ_y` of (5.1). -/
def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q4 t + 1440 * plusPow (mu4 y + sigma4 y - t) 1
    - kappa * plusPow (mu4 y - sigma4 y - t) 1 + 249 * plusPow (mu4 y - t) 2

/-- CORRECTED certificate: `Φ_y = Ψ_y + p_y`, where `p_y ∈ P_3` is the Lagrange interpolant
of `-Ψ_y` at the nodes `y_1..y_4`. This forces `Φ_y(y_i) = 0`, which the paper's proof of
Proposition 5.1 silently needs (see PLAN.md, "Gap in Proposition 5.1"). -/
def PhiY (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Psi y t + (Lagrange.interpolate univ y (fun i => -Psi y (y i))).eval t

/-- Membership `Φ_y ∈ S_{ω_y}` (needs `σ_y > 0`, i.e. distinct roots). -/
theorem PhiY_mem_SOmega {y : Fin 4 → ℝ} (hy : GoodRoots 1 y) :
    PhiY y ∈ SOmega 4 (polyOfRoots y) := by
  sorry

/-- Interpolation property `Φ_y(y_i) = 0` (needs the nodes `y_i` to be distinct). -/
theorem PhiY_vanish_at_roots {y : Fin 4 → ℝ} (hy : StrictMono y) (i : Fin 4) :
    PhiY y (y i) = 0 := by
  sorry

/-- Uniform convergence `Φ_y → Φ_0`, `ω_y → ω_0` on `I`, and of derivatives on the windows
`[t_i - 1, t_i + 1]` (which contain no breakpoint of `Φ_0` or `Φ_y`). -/
theorem uniform_convergence :
    ∀ η > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - roots4 i| < ε) →
      (∀ t ∈ Icc (-64 : ℝ) 64, |PhiY y t - Phi0 t| < η ∧
        |(polyOfRoots y).eval t - w0.eval t| < η) ∧
      (∀ i, ∀ t ∈ Icc (roots4 i - 1) (roots4 i + 1),
        |deriv (PhiY y) t - deriv Phi0 t| < η ∧
        |(derivative (polyOfRoots y)).eval t - (derivative w0).eval t| < η) := by
  sorry

/-- Local sign step on `J_i = [t_i - δ, t_i + δ]` (Prop 5.1, first half). For `y` close to
`τ`, `Φ_y ω_y > 0` on `J_i` except at `y_i`. -/
theorem local_sign (i : Fin 4) :
    ∃ δ > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, StrictMono y → (∀ j, |y j - roots4 j| < ε) →
      ∀ t ∈ Icc (roots4 i - δ) (roots4 i + δ), t ≠ y i →
        0 < PhiY y t * (polyOfRoots y).eval t := by
  sorry

/-- Compact step (Prop 5.1, second half): positivity away from the four intervals. -/
theorem compact_sign (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, StrictMono y → (∀ j, |y j - roots4 j| < ε) →
      ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, t ∉ Ioo (roots4 i - δ) (roots4 i + δ)) →
        0 < PhiY y t * (polyOfRoots y).eval t := by
  sorry

/-- Proposition 5.1 (stability): for `y` near `τ`, `ω_y` has only the zero mirror on `I`. -/
theorem stability :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - roots4 i| < ε) → StrictMono y →
      ∀ Ω : ℝ → ℝ, IsMirror 64 4 (polyOfRoots y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-! ## Main theorem -/

/-- Theorem 1.1(a). -/
theorem theorem_1_1_a :
    ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ x : Fin n → ℝ, GoodRoots 1 x →
      HasNonzeroMirror 1 n (polyOfRoots x) := by
  sorry

/-- Theorem 1.1(b). The open set `U` is `{x : |64 x_i - t_i| < ε}` for the `ε` of `stability`
(and `ε ≤ 1`, so that `U ⊆ GoodRoots 1`). -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ {x | GoodRoots 1 x} ∧
      (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω : ℝ → ℝ, IsMirror 1 4 (polyOfRoots x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

end Mirror
