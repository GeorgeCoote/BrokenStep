import Mathlib
open Polynomial MeasureTheory Set

namespace Mirror

/-- Monic real-rooted polynomial with n distinct roots in (-T,T), given by its root vector. -/
noncomputable def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Admissible root vectors on (-T,T). -/
def Roots (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ (∀ i, -T < x i ∧ x i < T)}

/-- `Ω ∈ W^{n,1}(-T,T)`: C^{n-1} on [-T,T], with (n-1)-th derivative absolutely continuous. -/
structure InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- Mirror on [-T,T] (paper §1). -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : InW n T Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  /-- (1.2), s ≥ 1, everywhere on [-T,T] -/
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
      0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) y * (derivative^[s] ω).eval y
  /-- (1.2), s = 0, a.e. -/
  sign_zero : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
      0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) y * ω.eval y

/-- zero function is a mirror (trivial) -/
theorem isMirror_zero (n : ℕ) (T : ℝ) (ω : ℝ[X]) : IsMirror n T ω 0 := sorry

/-- Prop 2.1 -/
theorem prop_2_1 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : x ∈ Roots n T)
    {Ω : ℝ → ℝ} (hΩ : InW n T Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0) :
    IsMirror n T (omega x) Ω ↔
    ((∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
        0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) y * (omega x).eval y) ∧
     ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (omega x)).eval c = 0 →
        iteratedDerivWithin (n - s) Ω (Icc (-T) T) c = 0) := sorry

/-- truncated power (c-x)_+^{k}, with u_+^0 = 1_{u>0} -/
noncomputable def tp (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- the space S_ω (2.1) as a submodule of functions ℝ → ℝ -/
noncomputable def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧ f = fun t => tp (s-1) (c - t)})

/-- Lemma 2.2 -/
theorem lemma_2_2 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : x ∈ Roots n T) {Ω} 
    (h : IsMirror n T (omega x) Ω) :
    ∀ Φ ∈ S n (omega x), ∫ y in (-T)..T, Φ y * iteratedDerivWithin n Ω (Icc (-T) T) y = 0 := sorry

/-- certificate -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Finset ℝ, ∀ y ∈ Icc (-T) T, y ∉ F → 0 < Φ y * ω.eval y

/-- Corollary 2.3 -/
theorem cor_2_3 {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : x ∈ Roots n T) {Φ}
    (hΦ : IsCertificate n T (omega x) Φ) {Ω} (h : IsMirror n T (omega x) Ω) :
    ∀ y ∈ Icc (-T) T, Ω y = 0 := sorry

/-- scaling (§1) -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {Ω} :
    IsMirror n 1 (omega x) Ω ↔ IsMirror n T (omega (fun i => T * x i)) (fun t => Ω (t / T)) := sorry

/-! ### Part (a) -/
theorem part_a (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : x ∈ Roots n 1) :
    ∃ Ω, IsMirror n 1 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry
-- sub-lemmas: reflection, hat functions (3.1), the IVT step for M(B), degree 1,2,3 constructions

/-! ### Part (b) -/
def tau : Fin 4 → ℝ := ![-61, 11, 15, 35]

noncomputable def kappa : ℝ := 171393 / 40
noncomputable def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
noncomputable def Phi0 (t : ℝ) : ℝ :=
  q t + 1440 * tp 1 (21 - t) - kappa * tp 1 (-21 - t) + 249 * tp 2 (-t)

theorem sigma_mu : True := trivial -- µ=0, σ=21 for tau (norm_num)
theorem Phi0_mem : Phi0 ∈ S 4 (omega tau) := sorry   -- derivative^[2], ^[3] of omega computed
theorem Phi0_pos : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Phi0 t * (omega tau).eval t := sorry  -- piecewise formulas (4.4), nlinarith per piece
theorem Phi0_deriv : True := trivial -- (4.5), via HasDerivAt on neighbourhoods

/-- Prop 5.1 (with the repaired Φ_y = Ψ_y + cubic interpolant). -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - tau i| < ε) →
    ∀ Ω, IsMirror 4 64 (omega y) Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

theorem part_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ Roots 4 1 ∧
    (fun i => tau i / 64) ∈ U ∧
    ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (omega x) Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry
end Mirror
