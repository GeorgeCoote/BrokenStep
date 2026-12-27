import Mathlib
open MeasureTheory Set Polynomial Topology
noncomputable section
namespace Mirror

/-- monic polynomial with prescribed roots `x 0 < … < x (n-1)`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors in `(-T,T)`. -/
def Roots (T : ℝ) (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T}

/-- `Ω^{(j)}` on `[-T,T]` (one-sided derivatives at the endpoints). -/
def D (T : ℝ) (j : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin j Ω (Icc (-T) T)

/-- Mirror of `ω` on `[-T,T]` (Definition in §1). `Ω ∈ W^{n,1}` is encoded as: `C^{n-1}` with
absolutely continuous `(n-1)`-st derivative. -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign_zero : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * D T n Ω x * ω.eval x
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω x * (derivative^[s] ω).eval x

/-- Only the zero mirror (up to a.e./on-interval equality). -/
def OnlyZeroMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) : Prop :=
  ∀ Ω, IsMirror T n ω Ω → ∀ x ∈ Icc (-T) T, Ω x = 0

/-- truncated powers `(u)_+^k`, with `u_+^0 = 1_{u>0}` -/
def tp (u : ℝ) : ℕ → ℝ
  | 0 => if 0 < u then 1 else 0
  | k + 1 => (max u 0) ^ (k + 1)

/-- The space `S_ω` of (2.1). -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun x => p.eval x} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧ f = fun x => tp (c - x) (s - 1)})

/-- Certificate (after Cor 2.3). -/
def IsCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ {x ∈ Icc (-T) T | ¬ 0 < Φ x * ω.eval x}.Finite

/-! ### Standard facts (Rolle) – provable from Mathlib
`Polynomial.card_roots_toFinset_le_card_roots_derivative_diff_roots_succ`, `Polynomial.card_roots_le_derivative` -/
theorem rolle_interlace (T : ℝ) (n : ℕ) (x : Fin n → ℝ) (hx : x ∈ Roots T n) (s : ℕ) (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo (-T) T) ∧
      (derivative^[s] (omega x)).roots = (Finset.univ.image z).val ∧
      (s < n → ∀ i : Fin (n - s), (derivative^[s] (omega x)).eval (z i) = 0) := by
  sorry

/-! ### §2 -/
theorem prop_2_1 (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : x ∈ Roots 1 n) (Ω : ℝ → ℝ)
    (h1 : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-1) 1))
    (h2 : AbsolutelyContinuousOnInterval (D 1 (n - 1) Ω) (-1) 1)
    (h3 : ∀ j < n, D 1 j Ω (-1) = 0 ∧ D 1 j Ω 1 = 0) :
    IsMirror 1 n (omega x) Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)), 0 ≤ (-1 : ℝ) ^ n * D 1 n Ω y * (omega x).eval y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1 : ℝ) 1,
         (derivative^[s] (omega x)).eval c = 0 → D 1 (n - s) Ω c = 0) := by
  sorry

/-- (2.2) Taylor formula with integral remainder. -/
theorem taylor_trunc (n : ℕ) (Ω : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (h1 : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T))
    (h2 : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T)
    (h3 : ∀ j < n, D T j Ω (-T) = 0) (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (c : ℝ) (hc : c ∈ Icc (-T) T) :
    ∫ x in (-T)..T, tp (c - x) (s - 1) * D T n Ω x = (s - 1).factorial * D T (n - s) Ω c := by
  sorry

theorem lemma_2_2 (T : ℝ) (hT : 0 < T) (n : ℕ) (x : Fin n → ℝ) (hx : x ∈ Roots T n) (Ω : ℝ → ℝ)
    (hΩ : IsMirror T n (omega x) Ω) (Φ : ℝ → ℝ) (hΦ : Φ ∈ S n (omega x)) :
    ∫ y in (-T)..T, Φ y * D T n Ω y = 0 := by
  sorry

theorem cor_2_3 (T : ℝ) (hT : 0 < T) (n : ℕ) (x : Fin n → ℝ) (hx : x ∈ Roots T n) (Φ : ℝ → ℝ)
    (hΦ : IsCertificate T n (omega x) Φ) : OnlyZeroMirror T n (omega x) := by
  sorry

/-- scaling (end of §1): `Ω ↦ Ω(·/T)`, roots `T • x`. -/
theorem scaling (T : ℝ) (hT : 0 < T) (n : ℕ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror 1 n (omega x) Ω ↔ IsMirror T n (omega (fun i => T * x i)) (fun t => Ω (t / T)) := by
  sorry

/-- reflection (used in degree 3) -/
theorem reflection (T : ℝ) (n : ℕ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) (hn : Odd n) :
    IsMirror T n (omega x) Ω ↔
      IsMirror T n (omega (fun i => - x (Fin.rev i))) (fun t => Ω (-t)) := by
  sorry

/-! ### §3: `n = 1,2,3` -/
def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

theorem hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by sorry
theorem hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry

theorem exists_mirror_deg1 (x : Fin 1 → ℝ) (hx : x ∈ Roots 1 1) :
    ∃ Ω, IsMirror 1 1 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by sorry
theorem exists_mirror_deg2 (x : Fin 2 → ℝ) (hx : x ∈ Roots 1 2) :
    ∃ Ω, IsMirror 1 2 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by sorry

/-- Degree 3 key step: existence of `v = Ω''` (3.3)–(3.4) with monotonicity, assuming `x₂ ≥ μ`. -/
theorem deg3_exists_v (x : Fin 3 → ℝ) (hx : x ∈ Roots 1 3)
    (μ : ℝ) (hμ : 3 * μ = x 0 + x 1 + x 2) (h : μ ≤ x 1) (m₁ m₂ : ℝ)
    (hm : (derivative (omega x)).roots = {m₁, m₂}) (hm12 : m₁ < m₂) :
    ∃ (v : ℝ → ℝ) (K : NNReal), LipschitzWith K v ∧ (∃ y, v y ≠ 0) ∧
      v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
      ∫ y in (-1 : ℝ)..μ, v y = 0 ∧ ∫ y in μ..1, v y = 0 ∧ ∫ y in (-1 : ℝ)..1, (y - μ) * v y = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) := by
  sorry  -- v = p B₁ − B + q B₃; B on segment between B', B'' by IVT on affine M

theorem exists_mirror_deg3 (x : Fin 3 → ℝ) (hx : x ∈ Roots 1 3) :
    ∃ Ω, IsMirror 1 3 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by sorry

/-! ### §4: certificate -/
def κ : ℝ := 171393 / 40
def q0 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Φ0 (t : ℝ) : ℝ := q0 t + 1440 * tp (21 - t) 1 - κ * tp (-21 - t) 1 + 249 * tp (-t) 2
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

theorem Φ0_mem : Φ0 ∈ S 4 (omega τ) := by sorry   -- (ω₀''' zero 0, ω₀'' zeros ±21)
theorem Φ0_pos (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (h : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Φ0 t * (omega τ).eval t := by sorry  -- four piecewise cases, nlinarith / convexity

/-! ### §5: stability -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  let μ := (∑ i, y i) / 4
  let σ := Real.sqrt ((∑ i, (y i - μ) ^ 2) / 12)
  q0 t + 1440 * tp (μ + σ - t) 1 - κ * tp (μ - σ - t) 1 + 249 * tp (μ - t) 2

theorem Ψ_mem (y : Fin 4 → ℝ) : Ψ y ∈ S 4 (omega y) := by sorry
/-- Lagrange interpolation correction `p_y ∈ P₃` (use `Lagrange.interpolate`), `Φ_y = Ψ_y − p_y`. -/
theorem exists_cert_near : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∃ Φ, IsCertificate 64 4 (omega y) Φ := by sorry
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    OnlyZeroMirror 64 4 (omega y) := by sorry

/-! ### Theorem 1.1 -/
theorem theorem_1_1a (n : ℕ) (hn : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : x ∈ Roots 1 n) :
    ∃ Ω, IsMirror 1 n (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by sorry

theorem theorem_1_1b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ Roots 1 4 ∧
    (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
    ∀ x ∈ U, OnlyZeroMirror 1 4 (omega x) := by sorry

/-- Remark 6.3 -/
theorem remark_6_3 (n : ℕ) (x : Fin n → ℝ) (x' : Fin (n+1) → ℝ) (hx' : x' ∈ Roots 1 (n+1))
    (h : derivative (omega x') = C ((n + 1 : ℝ)) * omega x) (Ω : ℝ → ℝ) :
    IsMirror 1 (n+1) (omega x') Ω → IsMirror 1 n (omega x) Ω := by sorry
end Mirror
