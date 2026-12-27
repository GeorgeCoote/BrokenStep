import Mathlib

open MeasureTheory Set Polynomial

noncomputable section
namespace Mirror

/-! ## Definitions (Section 1) -/

/-- monic polynomial with roots `x i`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `n` distinct roots in `(-T, T)`. -/
def RootsIn {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- `W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]`, `(n-1)`-th derivative absolutely continuous. -/
def IsW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  n ≥ 1 ∧ ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- `Ω^{(k)}` on `[-T,T]` (one-sided at endpoints). -/
abbrev D (k : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- (1.1) -/
def VanishesAtEnds (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ j < n, D j T Ω (-T) = 0 ∧ D j T Ω T = 0

/-- (1.2): for `s ≥ 1` everywhere on `[-T,T]`, for `s = 0` a.e. -/
def SignPattern (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) (ω : ℝ[X]) : Prop :=
  (∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
      0 ≤ (-1 : ℝ) ^ n * D n T Ω x * ω.eval x) ∧
  ∀ s ∈ Finset.Icc 1 n, ∀ x ∈ Icc (-T) T,
      0 ≤ (-1 : ℝ) ^ (n - s) * D (n - s) T Ω x * (derivative^[s] ω).eval x

/-- A mirror of `ω` on `[-T,T]`. -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem_W : IsW n T Ω
  ends : VanishesAtEnds n T Ω
  sign : SignPattern n T Ω ω

/-! ## Scaling (end of Section 1) -/

theorem isMirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (ω : ℝ[X]) (Ω : ℝ → ℝ) :
    IsMirror n 1 ω Ω ↔
      IsMirror n T (C (T ^ n) * ω.comp (C T⁻¹ * X)) (fun t => Ω (t / T)) := by
  sorry

/-! ## Section 2 -/

/-- Truncated powers `u_+^k` (with `u_+^0 = 1_{u>0}`). -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- (2.1) as a submodule of functions `ℝ → ℝ`. -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun x => p.eval x} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
            f = fun x => tpow (s - 1) (c - x)})

/-- Proposition 2.1. -/
theorem prop_2_1 {n : ℕ} {T : ℝ} (hT : 0 < T) (ω : ℝ[X]) (hω : ∃ x, RootsIn T x ∧ ω = omega (n := n) x)
    (Ω : ℝ → ℝ) (hW : IsW n T Ω) (h0 : VanishesAtEnds n T Ω) :
    IsMirror n T ω Ω ↔
      (∀ᵐ x ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * D n T Ω x * ω.eval x) ∧
      ∀ s ∈ Finset.Icc 1 (n - 1), ∀ c ∈ Icc (-T) T,
        (derivative^[s] ω).eval c = 0 → D (n - s) T Ω c = 0 := by
  sorry

/-- Lemma 2.2 (Taylor formula (2.2) first). -/
theorem taylor_identity {n : ℕ} {T : ℝ} (hT : 0 < T) (Ω : ℝ → ℝ) (hW : IsW n T Ω) (h0 : VanishesAtEnds n T Ω)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (c : ℝ) (hc : c ∈ Icc (-T) T) :
    ∫ x in Icc (-T) T, tpow (s - 1) (c - x) * D n T Ω x
      = (s - 1).factorial * D (n - s) T Ω c := by
  sorry

theorem lemma_2_2 {n : ℕ} {T : ℝ} (hT : 0 < T) (ω : ℝ[X]) (hω : ∃ x, RootsIn T x ∧ ω = omega (n := n) x)
    {Ω : ℝ → ℝ} (hΩ : IsMirror n T ω Ω) :
    ∀ Φ ∈ S n ω, ∫ x in Icc (-T) T, Φ x * D n T Ω x = 0 := by
  sorry

/-- Certificate: `Φ ∈ S_ω`, `Φ ω > 0` off a finite set of `[-1,1]`. -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Finset ℝ, ∀ x ∈ Icc (-T) T, x ∉ F → 0 < Φ x * ω.eval x

theorem cor_2_3 {n : ℕ} {T : ℝ} (hT : 0 < T) (ω : ℝ[X]) (hω : ∃ x, RootsIn T x ∧ ω = omega (n := n) x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate n T ω Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror n T ω Ω) :
    ∀ x ∈ Icc (-T) T, Ω x = 0 := by
  sorry

/-! ## Section 3: degrees 1,2,3 -/

/-- Hat function `H_{a,b,c}`. -/
def hat (a b c x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by sorry

theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry

/-- Reflection: `Ω(-x)` is a mirror of `-ω(-x)` (stated for `n` with `(-1)^n` twist). -/
theorem isMirror_reflect {n : ℕ} (ω : ℝ[X]) (Ω : ℝ → ℝ) (h : IsMirror n 1 ω Ω) :
    IsMirror n 1 (C ((-1 : ℝ) ^ n) * ω.comp (-X)) (fun x => Ω (-x)) := by
  sorry

theorem exists_mirror_deg1 (x : Fin 1 → ℝ) (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 1 1 (omega x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

theorem exists_mirror_deg2 (x : Fin 2 → ℝ) (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 2 1 (omega x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry


/-- Degree 3 core (paper §3): with `μ` the mean of the roots, `m₁ m₂ = μ ∓ σ` the zeros of `ω'`,
there is a nonzero Lipschitz `v` with (3.3), (3.4) and the stated monotonicity. -/
structure Deg3Data (x : Fin 3 → ℝ) (μ m₁ m₂ : ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K v
  ne : v ≠ 0
  zeros : v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0
  int1 : ∫ y in (-1 : ℝ)..μ, v y = 0
  int2 : ∫ y in μ..1, v y = 0
  int3 : ∫ y in (-1 : ℝ)..1, (y - μ) * v y = 0
  mono1 : MonotoneOn v (Icc (-1) (x 0))
  anti1 : AntitoneOn v (Icc (x 0) (x 1))
  mono2 : MonotoneOn v (Icc (x 1) (x 2))
  anti2 : AntitoneOn v (Icc (x 2) 1)

/-- Key analytic step in degree 3: the intermediate-value argument for `M(B)`. -/
theorem exists_deg3_data (x : Fin 3 → ℝ) (hx : RootsIn 1 x) {μ m₁ m₂ : ℝ}
    (hμ : μ = (x 0 + x 1 + x 2) / 3) (h2 : μ ≤ x 1)
    (hm : (derivative (omega x)).eval m₁ = 0 ∧ (derivative (omega x)).eval m₂ = 0 ∧ m₁ < m₂) :
    ∃ v, Deg3Data x μ m₁ m₂ v := by sorry

/-- `Ω'' = v` integrates to a mirror. -/
theorem exists_mirror_deg3_of_data (x : Fin 3 → ℝ) (hx : RootsIn 1 x) {μ m₁ m₂ : ℝ} {v : ℝ → ℝ}
    (hd : Deg3Data x μ m₁ m₂ v) : ∃ Ω, IsMirror 3 1 (omega x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

theorem exists_mirror_deg3 (x : Fin 3 → ℝ) (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 3 1 (omega x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

/-- **Theorem 1.1(a)** -/
theorem theorem_1_1a (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror n 1 (omega x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

/-! ## Section 4: the certificate on `I = [-64,64]` -/

def κ : ℝ := 171393 / 40

def ω₀ : ℝ[X] := (X + C 61) * (X - C 11) * (X - C 15) * (X - C 35)

/-- `Φ₀` of (4.3). -/
def Φ₀ (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t)
    + 249 * tpow 2 (-t)

/-- Mean and spread (4.1). -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem sigma_tau : sigma ![-61, 11, 15, 35] = 21 := by sorry
theorem omega_second_deriv (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[2] (omega y)).eval t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := by sorry
theorem omega_third_deriv (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[3] (omega y)).eval t = 24 * (t - mu y) := by sorry

/-- The certificate for general `ω_y`, as function on `I`; (5.1). -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * tpow 1 (mu y + sigma y - t)
    - κ * tpow 1 (mu y - sigma y - t) + 249 * tpow 2 (mu y - t)

theorem Ψ_mem_S (y : Fin 4 → ℝ) : Ψ y ∈ S 4 (omega y) := by sorry

/-- Closed forms (4.4). -/
theorem Φ₀_piece1 (t : ℝ) (h : t ≤ -21) :
    Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by sorry
theorem Φ₀_piece2 (t : ℝ) (h : -21 ≤ t ∧ t ≤ 0) :
    Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by sorry
theorem Φ₀_piece3 (t : ℝ) (h : 0 ≤ t ∧ t ≤ 21) : Φ₀ t = (t - 11) * (t - 15) * (t - 77) := by sorry
theorem Φ₀_piece4 (t : ℝ) (h : 21 ≤ t) : Φ₀ t = (t - 35) * ((t - 34) ^ 2 + 71) := by sorry

/-- **Proposition 4.1** (positivity of `Φ₀ ω₀` on `I` minus the roots). -/
theorem prop_4_1 (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (h : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Φ₀ t * ω₀.eval t := by sorry

/-- (4.5) -/
theorem deriv_Φ₀ : deriv Φ₀ (-61) = -7887 / 40 ∧ deriv Φ₀ 11 = 264 ∧
    deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 := by sorry
theorem deriv_ω₀ : (derivative ω₀).eval (-61) = -525312 ∧ (derivative ω₀).eval 11 = 6912 ∧
    (derivative ω₀).eval 15 = -6080 ∧ (derivative ω₀).eval 35 = 46080 := by sorry

/-- Prop 4.1 + Cor 2.3 on `I = [-64,64]`: `ω₀` has only the zero mirror. -/
theorem foucart_counterexample {Ω : ℝ → ℝ} (h : IsMirror 4 64 ω₀ Ω) : ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-! ## Section 5: stability -/

/-- Continuity of `y ↦ μ_y, σ_y` and uniform convergence `Ψ_y → Φ₀`, `ω_y → ω₀` on `I`. -/
theorem Ψ_tendsto_uniformly :
    TendstoUniformlyOn (fun y t => Ψ y t) Φ₀ (nhds ![-61, 11, 15, 35]) (Icc (-64 : ℝ) 64) := by
  sorry

/-- *Correction to the paper's proof.* `Ψ_y(y_i) ≠ 0` in general, so `Ψ_y` itself need not be a
certificate. Fix: add the cubic `r_y` interpolating `-Ψ_y(y_i)` at the nodes `y_i`. -/
theorem exists_cubic_correction :
    ∀ η > 0, ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - ![-61, 11, 15, 35] i| < ε) →
      ∃ r : ℝ[X], r.degree < 4 ∧ (∀ i, Ψ y (y i) + r.eval (y i) = 0) ∧
        ∀ t ∈ Icc (-64 : ℝ) 64, |r.eval t| < η := by sorry
  -- Lagrange interpolation; Ψ_y(y_i) → Φ₀(t_i) = 0, and Lagrange basis stays bounded.

/-- **Proposition 5.1**, certificate `Φ_y = Ψ_y + r_y`. -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - ![-61, 11, 15, 35] i| < ε) →
    ∀ {Ω : ℝ → ℝ}, IsMirror 4 64 (omega y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-- **Theorem 1.1(b)** -/
theorem theorem_1_1b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
      (∀ x ∈ U, RootsIn 1 x) ∧
      ![(-61 : ℝ) / 64, 11 / 64, 15 / 64, 35 / 64] ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (omega x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

end Mirror
