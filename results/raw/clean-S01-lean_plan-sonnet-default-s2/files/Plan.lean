import Mathlib
open Polynomial MeasureTheory Set

namespace Mirror

/-- monic polynomial with prescribed roots `x 0 < … < x (n-1)` in `(-T,T)` -/
noncomputable def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

structure Roots (n : ℕ) (T : ℝ) where
  x : Fin n → ℝ
  mono : StrictMono x
  mem : ∀ i, x i ∈ Ioo (-T) T

/-- `u_+^k` with the convention `u_+^0 = 1_{u>0}` (here `u = c - x`). -/
noncomputable def tpow (k : ℕ) (c x : ℝ) : ℝ := if 0 < c - x then (c - x) ^ k else 0

/-- `Ω^{(k)}` on `[-T,T]` (one-sided derivatives at endpoints) -/
noncomputable def D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- `W^{n,1}(-T,T)` -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- the `n`-th derivative (a.e. defined) -/
noncomputable def Dn (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := deriv (D T (n - 1) Ω)

/-- Definition of a mirror on `[-T,T]` (`n ≥ 1`). -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : InW n T Ω
  bdry : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign0 : ∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * Dn T n Ω x * ω.eval x
  signs : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω x * (derivative^[s] ω).eval x

/-- `S_ω` of (2.1), as a subspace of functions `ℝ → ℝ`. -/
noncomputable def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun x => p.eval x} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧ f = tpow (s - 1) c})

/-- Certificate: `Φ ∈ S_ω` with `Φ ω > 0` off a finite set. -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Finset ℝ, ∀ x ∈ Icc (-T) T, x ∉ F → 0 < Φ x * ω.eval x

/-! ### Section 2 -/

theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (r : Roots n T) {Ω : ℝ → ℝ}
    (hΩ : InW n T Ω) (hb : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0) :
    IsMirror n T (rootPoly r.x) Ω ↔
      (∀ᵐ x ∂(volume.restrict (Icc (-T) T)),
        0 ≤ (-1 : ℝ) ^ n * Dn T n Ω x * (rootPoly r.x).eval x) ∧
      ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (rootPoly r.x)).eval c = 0 →
        D T (n - s) Ω c = 0 := by
  sorry

/-- Taylor formula (2.2) -/
theorem taylor_22 {n : ℕ} {T : ℝ} {Ω : ℝ → ℝ} (hΩ : InW n T Ω)
    (hb : ∀ j < n, D T j Ω (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ}
    (hc : c ∈ Icc (-T) T) :
    ∫ x in (-T)..T, tpow (s - 1) c x * Dn T n Ω x = ((s - 1).factorial : ℝ) * D T (n - s) Ω c := by
  sorry

theorem lemma_2_2 {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (r : Roots n T) {Ω : ℝ → ℝ}
    (hm : IsMirror n T (rootPoly r.x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S n (rootPoly r.x)) :
    ∫ x in (-T)..T, Φ x * Dn T n Ω x = 0 := by
  sorry
  -- NB: needs T-version of S: polys of degree < n and (c-x)_+^{s-1} on [-T,T];
  -- (T-x)^{s-1} for 1≤s≤n span P_{n-1}.

theorem cor_2_3 {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (r : Roots n T) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n T (rootPoly r.x) Φ) :
    ∀ Ω, IsMirror n T (rootPoly r.x) Ω → ∀ x ∈ Icc (-T) T, Ω x = 0 := by
  sorry

/-! ### Scaling and reflection -/

theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (r : Roots n 1) {Ω : ℝ → ℝ}
    (ω' : ℝ[X]) (hω' : ω' = rootPoly (fun i => T * r.x i)) :
    IsMirror n 1 (rootPoly r.x) Ω ↔ IsMirror n T ω' (fun t => Ω (t / T)) := by
  sorry

theorem mirror_reflect {n : ℕ} {T : ℝ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (h : IsMirror n T ω Ω) :
    IsMirror n T (C ((-1 : ℝ) ^ n) * ω.comp (-X)) (fun x => Ω (-x)) := by
  sorry

/-! ### Part (a) -/

/-- Nonzero mirror exists (degrees 1,2,3).  Proved by explicit constructions. -/
theorem part_a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (r : Roots n 1) :
    ∃ Ω, IsMirror n 1 (rootPoly r.x) Ω ∧ ∃ x, Ω x ≠ 0 := by
  sorry

-- sub-lemmas
/-- hat function -/
noncomputable def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by sorry
theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry

theorem deg1 (r : Roots 1 1) : ∃ Ω, IsMirror 1 1 (rootPoly r.x) Ω ∧ ∃ x, Ω x ≠ 0 := by sorry
theorem deg2 (r : Roots 2 1) : ∃ Ω, IsMirror 2 1 (rootPoly r.x) Ω ∧ ∃ x, Ω x ≠ 0 := by sorry

/-- degree 3, under the normalisation `x₂ ≥ μ` (the general case by `mirror_reflect`). -/
theorem deg3_normalised (r : Roots 3 1)
    (h : (r.x 0 + r.x 1 + r.x 2) / 3 ≤ r.x 1) :
    ∃ Ω, IsMirror 3 1 (rootPoly r.x) Ω ∧ ∃ x, Ω x ≠ 0 := by sorry

/-- Key step of deg 3.  With `μ` the mean, `m₁ < m₂` the zeros of `ω'`, find a nonzero
Lipschitz `v` (= `Ω''`) with (3.3), (3.4) and the stated monotonicity. -/
theorem deg3_v_exists (r : Roots 3 1) (m1 m2 : ℝ)
    (hm : (derivative (rootPoly r.x)).eval m1 = 0 ∧ (derivative (rootPoly r.x)).eval m2 = 0 ∧ m1 < m2)
    (h : (r.x 0 + r.x 1 + r.x 2) / 3 ≤ r.x 1) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧
      v (-1) = 0 ∧ v m1 = 0 ∧ v m2 = 0 ∧ v 1 = 0 ∧
      (∫ x in (-1:ℝ)..((r.x 0 + r.x 1 + r.x 2) / 3), v x = 0) ∧
      (∫ x in ((r.x 0 + r.x 1 + r.x 2) / 3)..1, v x = 0) ∧
      (∫ x in (-1:ℝ)..1, (x - (r.x 0 + r.x 1 + r.x 2) / 3) * v x = 0) ∧
      MonotoneOn v (Icc (-1) (r.x 0)) ∧ AntitoneOn v (Icc (r.x 0) (r.x 1)) ∧
      MonotoneOn v (Icc (r.x 1) (r.x 2)) ∧ AntitoneOn v (Icc (r.x 2) 1) ∧ ∃ x, v x ≠ 0 := by
  sorry

/-! ### Part (b) -/

/-- quartic with roots `y`, centre and spread (4.1) -/
noncomputable def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sigma (y : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem deriv_formulas (y : Fin 4 → ℝ) :
    (∀ t, (derivative^[3] (rootPoly y)).eval t = 24 * (t - mu y)) ∧
    (∀ t, (derivative^[2] (rootPoly y)).eval t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2)) := by sorry

def tau : Fin 4 → ℝ := ![-61, 11, 15, 35]

theorem sigma_tau : mu tau = 0 ∧ sigma tau = 21 := by sorry

noncomputable def kappa : ℝ := 171393 / 40

noncomputable def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

noncomputable def Phi0 (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 21 t - kappa * tpow 1 (-21) t + 249 * tpow 2 0 t

theorem Phi0_mem : Phi0 ∈ S 4 (rootPoly tau) := by sorry   -- uses deriv_formulas

theorem Phi0_pieces :
    (∀ t ∈ Icc (-64:ℝ) (-21), Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087/40)) ∧
    (∀ t ∈ Icc (-21:ℝ) 0, Phi0 t = t^3 + 146 * t^2 + 2167 * t - 12705) ∧
    (∀ t ∈ Icc (0:ℝ) 21, Phi0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t ∈ Icc (21:ℝ) 64, Phi0 t = q t) := by sorry   -- unfold tpow; ring

theorem prop_4_1 :
    ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
      0 < Phi0 t * (rootPoly tau).eval t := by sorry
  -- 4 cases; convexity on [-21,0]: or just nlinarith / polyrith on that interval

/-- (4.5) -/
theorem deriv_values :
    deriv Phi0 (-61) = -7887/40 ∧ deriv Phi0 11 = 264 ∧ deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 ∧
    (derivative (rootPoly tau)).eval (-61) = -525312 ∧ (derivative (rootPoly tau)).eval 11 = 6912 ∧
    (derivative (rootPoly tau)).eval 15 = -6080 ∧ (derivative (rootPoly tau)).eval 35 = 46080 := by sorry

noncomputable def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (mu y + sigma y) t - kappa * tpow 1 (mu y - sigma y) t
    + 249 * tpow 2 (mu y) t

theorem Psi_mem (y : Fin 4 → ℝ) : Psi y ∈ S 4 (rootPoly y) := by sorry

/-- Lagrange interpolation correction: `p_y ∈ P_3`, `p_y(y_i)=Ψ_y(y_i)`. -/
theorem exists_interp (y : Fin 4 → ℝ) (hy : StrictMono y) (f : ℝ → ℝ) :
    ∃ p : ℝ[X], p.degree < 4 ∧ ∀ i, p.eval (y i) = f (y i) := by sorry
  -- `Lagrange.interpolate`

/-- Continuity inputs: `μ_y → 0`, `σ_y → 21`, `ω_y → ω_0` uniformly, etc. -/
theorem continuity_mu_sigma : Continuous mu ∧ Continuous sigma := by sorry

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - tau i| < ε) →
    ∃ Φ, IsCertificate 4 64 (rootPoly y) Φ := by sorry
  -- Steps: (1) Φ_y := Ψ_y - p_y ∈ S, vanishing at y_i; (2) uniform convergence Φ_y→Φ0 on I,
  -- Φ_y' → Φ0' on J_i (Ψ_y is a cubic on J_i, coefficients continuous in y);
  -- (3) sign on J_i by strict monotonicity (same sign of derivatives, common zero y_i);
  -- (4) compactness on I' = I \ ⋃ (t_i-δ,t_i+δ): positive minimum, uniform perturbation.

theorem part_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
    ∀ y ∈ U, ∃ r : Roots 4 1, r.x = y ∧
      ∀ Ω, IsMirror 4 1 (rootPoly y) Ω → ∀ x ∈ Icc (-1:ℝ) 1, Ω x = 0 := by sorry
  -- U = {y/64 | |y_i - t_i| < ε}, ε ≤ 1; uses prop_5_1, cor_2_3, mirror_scale.

theorem theorem_1_1 :
  (∀ n, 1 ≤ n → n ≤ 3 → ∀ r : Roots n 1, ∃ Ω, IsMirror n 1 (rootPoly r.x) Ω ∧ ∃ x, Ω x ≠ 0) ∧
  (∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
    ∀ y ∈ U, ∃ r : Roots 4 1, r.x = y ∧
      ∀ Ω, IsMirror 4 1 (rootPoly y) Ω → ∀ x ∈ Icc (-1:ℝ) 1, Ω x = 0) :=
  ⟨fun n h1 h3 r => part_a h1 h3 r, part_b⟩

end Mirror
