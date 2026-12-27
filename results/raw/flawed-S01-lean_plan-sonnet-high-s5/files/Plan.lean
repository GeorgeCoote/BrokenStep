import Mathlib
open Polynomial MeasureTheory Set Finset

noncomputable section
namespace MirrorSigns

/-! ## 0. Definitions -/

/-- `ω(x) = ∏ (x - x_i)` -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- the roots are strictly increasing and lie in `(-T,T)` -/
def ValidRoots {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `Ω ∈ W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]` with absolutely continuous `(n-1)`-th derivative. -/
def InW1 (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- A mirror of `ω` on `[-T,T]` (conditions (1.1), (1.2)). -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  w1 : InW1 n T Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  sign0 : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) x * ω.eval x
  signs : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) x *
        ((derivative^[s]) ω).eval x

/-- `u ↦ u_+^k` composed with `c - x`, with the convention `u_+^0 = 1_{u>0}`. -/
def truncPow (k : ℕ) (c x : ℝ) : ℝ := if x < c then (c - x) ^ k else 0

/-- The space `S_ω` of (2.1). -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ j < n, f = fun x => x ^ j} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ ((derivative^[s]) ω).eval c = 0 ∧ f = truncPow (s - 1) c})

/-- a certificate for `ω` on `[-T,T]` -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n ω ∧ ∃ F : Finset ℝ, ∀ x ∈ Icc (-T) T, x ∉ F → 0 < Φ x * ω.eval x

/-! ## 1. Section 2: linear conditions and certificates -/

/-- Rolle: zeros of the derivatives, simple, interlacing. -/
structure DerivRoots (n : ℕ) (x : Fin n → ℝ) where
  z : (s : ℕ) → Fin (n - s) → ℝ
  strictMono : ∀ s, StrictMono (z s)
  eq_prod : ∀ s ≤ n, (derivative^[s]) (rootPoly x) =
      C (n.descFactorial s : ℝ) * ∏ i, (X - C (z s i))
  interlace : ∀ s i (h : i + 1 < n - s),
      z s ⟨i, by omega⟩ < z (s + 1) ⟨i, by omega⟩ ∧ z (s + 1) ⟨i, by omega⟩ < z s ⟨i + 1, h⟩
  -- zeros of derivatives of order ≥ 1 lie in the open hull of the roots (hence in (-T,T))

theorem derivRoots_exists {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) : Nonempty (DerivRoots n x) := by
  sorry -- induction on s using `exists_deriv_eq_zero` (Rolle) + counting via
        -- `Polynomial.card_roots_le_derivative`/`Splits.derivative`

/-- Proposition 2.1 -/
theorem isMirror_iff {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hn : 1 ≤ n) (hx : ValidRoots T x) (Ω : ℝ → ℝ) :
    IsMirror n T (rootPoly x) Ω ↔
      InW1 n T Ω ∧ (∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (-T) T)),
        0 ≤ (-1) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) t * (rootPoly x).eval t) ∧
      (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-T) T, ((derivative^[s]) (rootPoly x)).eval c = 0 →
        iteratedDerivWithin (n - s) Ω (Icc (-T) T) c = 0) := by
  sorry

/-- Taylor formula (2.2) (needs `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, induction on `s`). -/
theorem taylor_trunc {n : ℕ} {T : ℝ} (hT : 0 < T) {Ω : ℝ → ℝ} (hΩ : InW1 n T Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ x in (-T)..T, truncPow (s - 1) c x * iteratedDerivWithin n Ω (Icc (-T) T) x
      = ((s - 1).factorial : ℝ) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) c := by
  sorry

/-- Lemma 2.2 -/
theorem integral_sω_eq_zero {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hn : 1 ≤ n) (hx : ValidRoots T x)
    {Ω : ℝ → ℝ} (hΩ : IsMirror n T (rootPoly x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sω n (rootPoly x)) :
    ∫ t in (-T)..T, Φ t * iteratedDerivWithin n Ω (Icc (-T) T) t = 0 := by
  sorry

/-- Corollary 2.3 -/
theorem eq_zero_of_certificate {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hn : 1 ≤ n) (hx : ValidRoots T x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate n T (rootPoly x) Φ) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n T (rootPoly x) Ω) : ∀ t ∈ Icc (-T) T, Ω t = 0 := by
  sorry

/-- Scaling (Introduction): needed only in this direction. -/
theorem IsMirror.scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror n 1 (rootPoly x) Ω) :
    IsMirror n T (rootPoly (fun i => T * x i)) (fun t => Ω (t / T)) := by
  sorry

/-! ## 2. Section 3: degrees 1,2,3 -/

/-- Converse of Lemma 2.2 in "kernel form": the cheapest way to produce mirrors.
  `Ω(x) = ∫_{-1}^x (x-y)^{n-1}/(n-1)! g(y) dy`. -/
def kernelOmega (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..x, (x - y) ^ (n - 1) / ((n - 1).factorial : ℝ) * g y

theorem exists_mirror_of_kernel {n : ℕ} {x : Fin n → ℝ} (hn : 1 ≤ n) (hx : ValidRoots 1 x)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Icc (-1) 1))
    (hmom : ∀ k < n, ∫ y in (-1 : ℝ)..1, (1 - y) ^ k * g y = 0)
    (hzero : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, ((derivative^[s]) (rootPoly x)).eval c = 0 →
        ∫ y in (-1 : ℝ)..1, truncPow (s - 1) c y * g y = 0)
    (hsign : ∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)), 0 ≤ (-1) ^ n * g y * (rootPoly x).eval y) :
    IsMirror n 1 (rootPoly x) (kernelOmega n g) := by
  sorry -- Prop 2.1 (⇐) + Taylor + Lebesgue differentiation

/-- hat function, integral `(c-a)/2`, first moment `(a+b+c)(c-a)/6` (3.1) -/
def hat (a b c x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by sorry
theorem integral_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry

/-- reflection `x ↦ -x` -/
theorem IsMirror.reflect {n : ℕ} {T : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror n T (rootPoly x) Ω) :
    IsMirror n T (rootPoly (fun i : Fin n => - x (Fin.rev i))) (fun t => Ω (-t)) := by
  sorry -- ω̃(t) = (-1)^n ω(-t); chain rule for iteratedDerivWithin on the symmetric interval

theorem exists_mirror_one (x : Fin 1 → ℝ) (hx : ValidRoots 1 x) :
    ∃ Ω, IsMirror 1 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by sorry
theorem exists_mirror_two (x : Fin 2 → ℝ) (hx : ValidRoots 1 x) :
    ∃ Ω, IsMirror 2 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by sorry

/-- Degree 3 *under the normalisation* `x₂ ≥ µ` (3.2). -/
theorem exists_mirror_three_aux (x : Fin 3 → ℝ) (hx : ValidRoots 1 x)
    (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ Ω, IsMirror 3 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by sorry
theorem exists_mirror_three (x : Fin 3 → ℝ) (hx : ValidRoots 1 x) :
    ∃ Ω, IsMirror 3 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by sorry

/-- Key step of §3, the intermediate value argument: an affine functional on a convex set that takes
  both signs vanishes somewhere. -/
theorem exists_zero_of_affine_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ᵃ[ℝ] ℝ) (B' B'' : E) (h1 : 0 < M B') (h2 : M B'' < 0) :
    ∃ θ ∈ Icc (0 : ℝ) 1, M (AffineMap.lineMap B' B'' θ) = 0 := by sorry

/-! ## 3. Section 4: the certificate -/

def ω0 (t : ℝ) : ℝ := (t + 61) * (t - 11) * (t - 15) * (t - 35)
def q0 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def κ : ℝ := 171393 / 40
def Φ0 (t : ℝ) : ℝ := q0 t + 1440 * max (21 - t) 0 - κ * max (-21 - t) 0 + 249 * (max (-t) 0) ^ 2


/-- (4.1) -/
def μ4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σ4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ4 y) ^ 2) / 12)

theorem deriv3_rootPoly (y : Fin 4 → ℝ) :
    (derivative^[3]) (rootPoly y) = C 24 * (X - C (μ4 y)) := by sorry
theorem deriv2_rootPoly (y : Fin 4 → ℝ) :
    (derivative^[2]) (rootPoly y) = C 12 * ((X - C (μ4 y)) ^ 2 - C (σ4 y ^ 2)) := by sorry

/-- (4.2): the three truncated powers lie in `S_ω` -/
theorem truncs_mem_Sω (y : Fin 4 → ℝ) (hσ : 0 < σ4 y) (hy : StrictMono y) :
    (truncPow 1 (μ4 y + σ4 y)) ∈ Sω 4 (rootPoly y) ∧ truncPow 1 (μ4 y - σ4 y) ∈ Sω 4 (rootPoly y) ∧
    truncPow 2 (μ4 y) ∈ Sω 4 (rootPoly y) := by sorry

theorem μσ_tau : μ4 ![(-61 : ℝ), 11, 15, 35] = 0 ∧ σ4 ![(-61 : ℝ), 11, 15, 35] = 21 := by sorry

/-- Prop 4.1, the positivity: pure real-algebraic, `nlinarith`/`positivity` after case split on the 4 pieces -/
theorem Φ0_mul_ω0_pos (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (h1 : t ≠ -61) (h2 : t ≠ 11) (h3 : t ≠ 15)
    (h4 : t ≠ 35) : 0 < Φ0 t * ω0 t := by
  sorry

/-- (4.5) -/
theorem Φ0_deriv_signs :
    (HasDerivAt Φ0 (-7887 / 40) (-61)) ∧ HasDerivAt Φ0 264 11 ∧ HasDerivAt Φ0 (-248) 15 ∧
    HasDerivAt Φ0 72 35 := by sorry

/-! ## 4. Section 5: stability — with the repaired certificate -/

def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q0 t + 1440 * max (μ4 y + σ4 y - t) 0 - κ * max (μ4 y - σ4 y - t) 0 + 249 * (max (μ4 y - t) 0) ^ 2

/-- Cubic Lagrange correction `r_y ∈ P_3` with `r_y(y_i) = -Ψ_y(y_i)`.
  **Needed**: the paper's `Φ_y = Ψ_y` does *not* vanish at the `y_i`. -/
def corr (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate univ y (fun i => - Ψ y (y i))

def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t + (corr y).eval t

theorem Φy_mem (y : Fin 4 → ℝ) (hy : StrictMono y) : Φy y ∈ Sω 4 (rootPoly y) := by sorry
theorem Φy_root (y : Fin 4 → ℝ) (hy : StrictMono y) (i : Fin 4) : Φy y (y i) = 0 := by sorry
theorem Φy_tau : Φy ![(-61 : ℝ), 11, 15, 35] = Φ0 := by sorry

/-- joint continuity at `y = τ` (also of `∂_t` on the intervals `J_i`) -/
theorem continuousOn_Φy : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => Φy p.1 p.2)
    {p | Function.Injective p.1} := by sorry

/-- topological lemma: tube lemma. -/
theorem eventually_pos_of_compact {Y : Type*} [TopologicalSpace Y] {K : Set ℝ} (hK : IsCompact K)
    {f : Y × ℝ → ℝ} (hf : Continuous f) {y₀ : Y} (h : ∀ t ∈ K, 0 < f (y₀, t)) :
    ∀ᶠ y in nhds y₀, ∀ t ∈ K, 0 < f (y, t) := by
  sorry -- `IsCompact.eventually_forall_of_forall_eventually`

/-- Prop 5.1 (repaired). -/
theorem stability : ∀ᶠ y in nhds (![(-61 : ℝ), 11, 15, 35]),
    StrictMono y ∧ IsCertificate 4 64 (rootPoly y) (Φy y) := by sorry

/-- Theorem 1.1 -/
theorem theorem_1_1_a (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : ValidRoots 1 x) :
    ∃ Ω, IsMirror n 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by
  sorry

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![(-61 / 64 : ℝ), 11 / 64, 15 / 64, 35 / 64] ∈ U) ∧
      (∀ x ∈ U, ValidRoots 1 x) ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (rootPoly x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

end MirrorSigns
