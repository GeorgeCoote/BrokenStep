import Mathlib
open Polynomial Set MeasureTheory intervalIntegral
noncomputable section
namespace Mirror

/-! ## Definitions -/

/-- monic polynomial with prescribed roots -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors on `[-T,T]` -/
def Roots (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- `g` is the `n`-th derivative of `Ω` (a.e.): `Ω ∈ W^{n,1}` on `[-T,T]`. -/
structure IsW1 (T : ℝ) (n : ℕ) (Ω g : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1) Ω (Icc (-T) T)
  integrable : IntegrableOn g (Icc (-T) T)
  ftc : ∀ x ∈ Icc (-T) T,
    iteratedDerivWithin (n - 1) Ω (Icc (-T) T) x =
      iteratedDerivWithin (n - 1) Ω (Icc (-T) T) (-T) + ∫ y in (-T)..x, g y

/-- Mirror of `ω = omega x` on `[-T,T]`, with `g = Ω^{(n)}`. -/
structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω g : ℝ → ℝ) : Prop where
  w : IsW1 T n Ω g
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  sign0 : ∀ᵐ t ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * g t * (omega x).eval t
  signs : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) t *
        (derivative^[s] (omega x)).eval t

/-- truncated power `(u)_+^k`, with `u_+^0 = 1_{u>0}` -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- the space `S_ω` of (2.1) -/
def S {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] (omega x)).eval c = 0 ∧
            f = fun t => tpow (s - 1) (c - t)})

/-- certificate -/
def IsCertificate (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S x ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * (omega x).eval t

/-! ## Section 2 -/

/-- Rolle / interlacing: `ω^{(s)}` has `n-s` simple zeros in `(-T,T)`, strictly interlacing. -/
theorem rolle_interlace {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : Roots T x) (s : ℕ) (hs : s ≤ n) :
    ∃ r : Fin (n - s) → ℝ, StrictMono r ∧ (∀ i, -T < r i ∧ r i < T) ∧
      (∀ t, (derivative^[s] (omega x)).eval t = 0 ↔ ∃ i, r i = t) ∧
      (∀ i, (derivative^[s] (omega x)).derivative.eval (r i) ≠ 0) ∧
      (s < n → ∀ (i : Fin (n - s - 1)),
          ∃ j : Fin (n-s), j.val = i.val ∧ True) := by sorry  -- (refine interlacing clause when writing)

theorem prop_2_1 {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : Roots T x) {Ω g : ℝ → ℝ}
    (hW : IsW1 T n Ω g)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0) :
    (∃ _ : IsMirror T x Ω g, True) ↔
    ((∀ᵐ t ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * g t * (omega x).eval t) ∧
     ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-T) T,
       (derivative^[s] (omega x)).eval c = 0 → iteratedDerivWithin (n - s) Ω (Icc (-T) T) c = 0) := by
  sorry

/-- Taylor formula (2.2) -/
theorem taylor_22 {T : ℝ} {n : ℕ} {Ω g : ℝ → ℝ} (hW : IsW1 T n Ω g)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ t in (-T)..T, tpow (s - 1) (c - t) * g t =
      ((s - 1).factorial : ℝ) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) c := by sorry

theorem lemma_2_2 {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : Roots T x) {Ω g : ℝ → ℝ}
    (h : IsMirror T x Ω g) : ∀ Φ ∈ S x, ∫ t in (-T)..T, Φ t * g t = 0 := by sorry

theorem cor_2_3 {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : Roots T x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate T x Φ) {Ω g : ℝ → ℝ} (h : IsMirror T x Ω g) :
    EqOn Ω 0 (Icc (-T) T) := by sorry

/-- scaling and reflection -/
theorem mirror_scale {T : ℝ} (hT : 0 < T) {n : ℕ} {x : Fin n → ℝ} {Ω g : ℝ → ℝ}
    (h : IsMirror 1 x Ω g) :
    IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) (fun t => g (t / T) / T ^ n) := by sorry
theorem mirror_scale_inv {T : ℝ} (hT : 0 < T) {n : ℕ} {x : Fin n → ℝ} {Ω g : ℝ → ℝ}
    (h : IsMirror T (fun i => T * x i) Ω g) :
    ∃ Ω' g', IsMirror 1 x Ω' g' ∧ ∀ t, Ω t = Ω' (t / T) := by sorry
theorem mirror_reflect {n : ℕ} {x : Fin n → ℝ} {Ω g : ℝ → ℝ} (h : IsMirror 1 x Ω g) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) (fun t => (-1)^n * g (-t)) := by sorry

/-! ## Section 3: n ≤ 3 -/

/-- converse of Lemma 2.2: construct a mirror from `g`. -/
theorem mirror_of_moments {n : ℕ} {x : Fin n → ℝ} (hx : Roots 1 x) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (-1) 1))
    (hmom : ∀ Φ ∈ S x, ∫ t in (-1:ℝ)..1, Φ t * g t = 0)
    (hsign : ∀ᵐ t ∂(volume.restrict (Icc (-1:ℝ) 1)), 0 ≤ (-1 : ℝ) ^ n * g t * (omega x).eval t)
    (hne : ¬ g =ᵐ[volume.restrict (Icc (-1:ℝ) 1)] 0) :
    ∃ Ω, IsMirror 1 x Ω g ∧ ¬ EqOn Ω 0 (Icc (-1) 1) := by sorry

/-- hat function -/
def hat (a b c : ℝ) (t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

theorem hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry
theorem hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

theorem deg_le_three {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ} (hx : Roots 1 x) :
    ∃ Ω g, IsMirror 1 x Ω g ∧ ¬ EqOn Ω 0 (Icc (-1) 1) := by sorry

/-- degree 3 core: existence of `v = Ω''` (after reflection, `x₂ ≥ μ`) via IVT on `M(B_λ)` -/
theorem deg3_core {x : Fin 3 → ℝ} (hx : Roots 1 x) (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v : ℝ → ℝ, LipschitzWith 1000000 v ∧ ¬ (v = 0) ∧ True := by sorry -- precise form: (3.3),(3.4) + monotonicity

/-! ## Section 4: the certificate -/

/-- `ω₀(t) = (t+61)(t-11)(t-15)(t-35)` -/
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Φ₀ (t : ℝ) : ℝ := q t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

/-- quartic data (4.1) -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem omega_deriv_formulas (y : Fin 4 → ℝ) (t : ℝ) :
    (derivative^[3] (omega y)).eval t = 24 * (t - mu y) ∧
    (derivative^[2] (omega y)).eval t = 12 * ((t - mu y) ^ 2 - (∑ i, (y i - mu y) ^ 2) / 12) := by sorry

theorem Roots_tau : Roots 64 τ := by sorry
theorem sigma_tau : mu τ = 0 ∧ sigma τ = 21 := by sorry

theorem Phi0_mem : Φ₀ ∈ S τ := by sorry
theorem Phi0_pieces :
    (∀ t ∈ Icc (-64:ℝ) (-21), Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (∀ t ∈ Icc (-21:ℝ) 0, Φ₀ t = t^3 + 146 * t^2 + 2167 * t - 12705) ∧
    (∀ t ∈ Icc (0:ℝ) 21, Φ₀ t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t ∈ Icc (21:ℝ) 64, Φ₀ t = q t) := by sorry
theorem prop_4_1 : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ₀ t * (omega τ).eval t := by sorry
theorem tau_derivs :
    deriv Φ₀ (-61) = -7887/40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 := by sorry

/-! ## Section 5: stability -/

def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (mu y + sigma y - t) - κ * tpow 1 (mu y - sigma y - t)
      + 249 * tpow 2 (mu y - t)

/-- Lagrange-corrected certificate `Φ_y = Ψ_y - p_y` -/
def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Ψ y t - (Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))).eval t

theorem Phiy_mem {y : Fin 4 → ℝ} (hy : Roots 64 y) : Φy y ∈ S y := by sorry
theorem Phiy_roots {y : Fin 4 → ℝ} (hy : Roots 64 y) (i) : Φy y (y i) = 0 := by sorry

/-- joint continuity at `(τ,t)` for `t ∉ {−21,0,21}`-type breakpoints; use `ContinuousAt` of `(y,t) ↦ Φy y t`
    on `{(y,t) | t ≠ mu y, t ≠ mu y ± sigma y}`; in fact `Ψ` is jointly continuous everywhere (tpow k, k≥1). -/
theorem Phiy_continuous_at : ∀ t, ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => Φy p.1 p.2) (τ, t) := by sorry

theorem prop_5_1 : ∀ᶠ y in nhds τ, IsCertificate 64 y (Φy y) := by sorry

theorem thm_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      (∀ x ∈ U, Roots 1 x) ∧
      ∀ x ∈ U, ∀ Ω g, IsMirror 1 x Ω g → EqOn Ω 0 (Icc (-1) 1) := by sorry

theorem thm_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ} (hx : Roots 1 x) :
    ∃ Ω g, IsMirror 1 x Ω g ∧ ¬ EqOn Ω 0 (Icc (-1) 1) := deg_le_three h1 h3 hx
end Mirror
