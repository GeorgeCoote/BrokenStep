import Mathlib

open Set MeasureTheory Polynomial

namespace Mirror

/-! ## Definitions -/

/-- monic polynomial with roots `x i` -/
noncomputable def omega (n : ℕ) (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors: strictly increasing, inside `(-T,T)`. -/
def Admissible (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- `W^{n,1}(-T,T)`. -/
def InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- Mirror of `ω` on `[-T,T]` (Definition in §1). -/
structure IsMirror (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  inW : InW T n Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) t *
        (derivative^[s] ω).eval t
  sign_zero : ∀ᵐ t ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) t * ω.eval t

/-- truncated powers `u_+^k` with the convention `u_+^0 = 1_{u>0}`. -/
noncomputable def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1), as a set of functions. -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
          f = fun t => tpow (s - 1) (c - t)})

/-- certificate. -/
def IsCertificate (T : ℝ) (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n ω ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * ω.eval t

/-! ## §2 -/

/-- Rolle: zeros of `ω^(s)` are simple, in `(-1,1)`, `n - s` many, and interlace. -/
theorem rolle_interlace (n : ℕ) (x : Fin n → ℝ) (hx : Admissible 1 x) (s : ℕ) (hs : s < n) :
    ((derivative^[s] (omega n x)).roots.toFinset.card = n - s) ∧
    (∀ c ∈ (derivative^[s] (omega n x)).roots, c ∈ Ioo (-1 : ℝ) 1 ∧
        (derivative^[s+1] (omega n x)).eval c ≠ 0) ∧
    (∀ a b, a < b → (derivative^[s] (omega n x)).IsRoot a → (derivative^[s] (omega n x)).IsRoot b →
        (∀ c ∈ Ioo a b, ¬ (derivative^[s] (omega n x)).IsRoot c) →
        ∃! c, c ∈ Ioo a b ∧ (derivative^[s+1] (omega n x)).IsRoot c) := by
  sorry

/-- Proposition 2.1. -/
theorem prop_2_1 (n : ℕ) (x : Fin n → ℝ) (hx : Admissible 1 x) (Ω : ℝ → ℝ)
    (hW : InW 1 n Ω)
    (h1 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                   iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror 1 n (omega n x) Ω ↔
      (∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
         0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) t * (omega n x).eval t) ∧
      ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (omega n x)).eval c = 0 →
        iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0 := by
  sorry

/-- Lemma 2.2 (via Taylor, (2.2)). -/
theorem taylor_2_2 (n : ℕ) (Ω : ℝ → ℝ) (hW : InW 1 n Ω)
    (h1 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0) (s : ℕ) (hs1 : 1 ≤ s)
    (hsn : s ≤ n) (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..1, tpow (s - 1) (c - t) * iteratedDerivWithin n Ω (Icc (-1) 1) t
      = (s - 1).factorial * iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c := by
  sorry

theorem lemma_2_2 (n : ℕ) (x : Fin n → ℝ) (hx : Admissible 1 x) (Ω : ℝ → ℝ)
    (hΩ : IsMirror 1 n (omega n x) Ω) (Φ : ℝ → ℝ) (hΦ : Φ ∈ Sω n (omega n x)) :
    ∫ t in (-1 : ℝ)..1, Φ t * iteratedDerivWithin n Ω (Icc (-1) 1) t = 0 := by
  sorry

/-- Corollary 2.3. -/
theorem cor_2_3 (n : ℕ) (x : Fin n → ℝ) (hx : Admissible 1 x)
    (hcert : ∃ Φ, IsCertificate 1 n (omega n x) Φ) (Ω : ℝ → ℝ)
    (hΩ : IsMirror 1 n (omega n x) Ω) : ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

/-- scaling `[-1,1] ↔ [-T,T]`: `ω_T(t) = T^n ω(t/T)`. -/
theorem scaling (T : ℝ) (hT : 0 < T) (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) :
    IsMirror 1 n ω Ω ↔
      IsMirror T n (C (T ^ n) * ω.comp (C T⁻¹ * X)) (fun t => Ω (t / T)) := by
  sorry

/-! ## §3 : degrees 1, 2, 3 -/

/-- hat function `H_{a,b,c}`. -/
noncomputable def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ c ≤ t then 0 else if t ≤ b then (t - a) / (b - a) else (c - t) / (c - b)

theorem hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry

theorem hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

/-- Reduction used in all three cases: build `Ω` from `g = Ω^(n)`. -/
noncomputable def primitive (n : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..t, (t - y) ^ (n - 1) / (n - 1).factorial * g y

theorem mirror_of_top (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : Admissible 1 x) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume (-1) 1)
    (hmom : ∀ k, k < n → ∫ y in (-1 : ℝ)..1, (1 - y) ^ k * g y = 0)
    (hzero : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (omega n x)).eval c = 0 →
        ∫ y in (-1 : ℝ)..1, tpow (s - 1) (c - y) * g y = 0)
    (hsign : ∀ᵐ y, y ∈ Icc (-1 : ℝ) 1 → 0 ≤ (-1 : ℝ) ^ n * g y * (omega n x).eval y)
    (hne : ¬ g =ᵐ[volume.restrict (Icc (-1) 1)] 0) :
    IsMirror 1 n (omega n x) (primitive n g) ∧ ∃ t, primitive n g t ≠ 0 := by
  sorry

theorem thm_1_1_a1 (x : Fin 1 → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 1 (omega 1 x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

theorem thm_1_1_a2 (x : Fin 2 → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 2 (omega 2 x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

/-- reflection: `Ω(-·)` is a mirror of the monic polynomial `(-1)^n ω(-·)`. -/
theorem reflect (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) (h : IsMirror 1 n ω Ω) :
    IsMirror 1 n (C ((-1 : ℝ) ^ n) * ω.comp (-X)) (fun t => Ω (-t)) := by sorry

/-- degree 3 (the heart of §3): with `m₁<m₂` the zeros of `ω'` and `μ = (x₁+x₂+x₃)/3 ≤ x₂`,
there is a Lipschitz `v = Ω''` with (3.3), (3.4), the monotonicity pattern, `v ≠ 0`.
Proof: hats `B₁,B₃`, convex set `𝓑`, affine functional `M`, IVT on a segment `B'→B''`. -/
theorem exists_v (x : Fin 3 → ℝ) (hx : Admissible 1 x) (m₁ m₂ : ℝ) (hm : m₁ < m₂)
    (h1 : (derivative (omega 3 x)).IsRoot m₁) (h2 : (derivative (omega 3 x)).IsRoot m₂)
    (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K v) ∧
      v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1 : ℝ)..((x 0 + x 1 + x 2) / 3), v t) = 0 ∧
      (∫ t in ((x 0 + x 1 + x 2) / 3)..1, v t) = 0 ∧
      (∫ t in (-1 : ℝ)..1, (t - (x 0 + x 1 + x 2) / 3) * v t) = 0 ∧
      (∃ t, v t ≠ 0) ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) := by
  sorry

theorem thm_1_1_a3 (x : Fin 3 → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 3 (omega 3 x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

/-! ## §4 : the certificate -/

noncomputable def quartic (y : Fin 4 → ℝ) : ℝ[X] := omega 4 y
noncomputable def μ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def σ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ y) ^ 2) / 12)

theorem deriv3_deriv2 (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[3] (quartic y)).eval t = 24 * (t - μ y) ∧
    (derivative^[2] (quartic y)).eval t = 12 * ((t - μ y) ^ 2 - σ y ^ 2) := by sorry

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

theorem μ_τ : μ τ = 0 := by sorry
theorem σ_τ : σ τ = 21 := by sorry

noncomputable def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * tpow 1 (μ y + σ y - t)
    - (171393 / 40) * tpow 1 (μ y - σ y - t) + 249 * tpow 2 (μ y - t)

/-- Ψ_y ∈ S_{ω_y} (from (4.2)); needs `ω'''`, `ω''` zero formulas. -/
theorem Ψ_mem (y : Fin 4 → ℝ) (hy : Admissible 64 y) : Ψ y ∈ Sω 4 (quartic y) := by sorry

/-- Proposition 4.1 (Φ₀ = Ψ τ). -/
theorem prop_4_1 : Ψ τ ∈ Sω 4 (quartic τ) ∧
    ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Finset ℝ) →
      0 < Ψ τ t * (quartic τ).eval t := by sorry
-- proof: piecewise formulas (4.4) by `simp [Ψ, tpow]`/`ring`; on [-21,0] convexity argument
-- (or direct: cubic < 0 via nlinarith); other pieces nlinarith / sign analysis.

theorem cert_deriv_values :
    deriv (Ψ τ) (-61) = -7887 / 40 ∧ deriv (Ψ τ) 11 = 264 ∧ deriv (Ψ τ) 15 = -248 ∧
    deriv (Ψ τ) 35 = 72 ∧
    (derivative (quartic τ)).eval (-61) = -525312 ∧ (derivative (quartic τ)).eval 11 = 6912 ∧
    (derivative (quartic τ)).eval 15 = -6080 ∧ (derivative (quartic τ)).eval 35 = 46080 := by
  sorry

theorem thm_1_1_certificate_at_point (Ω : ℝ → ℝ)
    (hΩ : IsMirror 64 4 (quartic τ) Ω) : ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by sorry

/-! ## §5 : stability -/

/-- Lagrange correction: `p_y ∈ P_3` interpolating `Ψ_y(y_i)`. -/
noncomputable def corr (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))

noncomputable def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (corr y).eval t

theorem μσ_continuous : Continuous μ ∧ Continuous σ := by sorry
-- (continuity of the corr coefficients in y near τ: Lagrange formula, nodes distinct)

theorem Φy_continuity :
    ∀ η > 0, ∃ ε > 0, ∀ y, (∀ i, |y i - τ i| < ε) → ∀ t ∈ Icc (-64 : ℝ) 64,
      |Φy y t - Ψ τ t| < η := by sorry

theorem Φy_deriv_continuity (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (i : Fin 4) :
    ∀ η > 0, ∃ ε > 0, ∀ y, (∀ j, |y j - τ j| < ε) → ∀ t ∈ Icc (τ i - δ) (τ i + δ),
      |deriv (Φy y) t - deriv (Ψ τ) t| < η := by sorry

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∀ Ω, IsMirror 64 4 (quartic y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by sorry

/-! ## Theorem 1.1(b) -/

theorem thm_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧
      (∀ y ∈ U, Admissible 1 y) ∧
      (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      ∀ y ∈ U, ∀ Ω, IsMirror 1 4 (omega 4 y) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by sorry

theorem thm_1_1_a (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 n (omega n x) Ω ∧ ∃ t, Ω t ≠ 0 := by
  interval_cases n
  · exact thm_1_1_a1 x hx
  · exact thm_1_1_a2 x hx
  · exact thm_1_1_a3 x hx

end Mirror
