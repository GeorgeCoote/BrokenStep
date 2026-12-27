import Mathlib
open MeasureTheory Set Polynomial

namespace Mirror

/-- monic polynomial with prescribed roots -/
noncomputable def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `n` distinct roots in `(-T,T)` -/
def RootsIn (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- `D k Ω` : k-th derivative on `[-T,T]` (one-sided at the ends). -/
noncomputable def D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin k Ω (Icc (-T) T)

/-- `W^{n,1}(-T,T)` : `C^{n-1}` on `[-T,T]`, `(n-1)`-th derivative absolutely continuous. -/
structure InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- Definition of a mirror (conditions (1.1), (1.2)). `s = 0` only a.e. -/
structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  inW : InW T n Ω
  zeros : ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω y * ((derivative^[s]) (omega x)).eval y
  sign_ae : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * D T n Ω y * (omega x).eval y

/-! ### Section 2 -/

/-- Rolle: structure of the zeros of `ω^{(s)}` (used in Prop 2.1 and degree 3). -/
lemma rolle_zeros {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn 1 x) {s : ℕ} (hs : s < n) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, ((derivative^[s]) (omega x)).IsRoot (z i)) ∧
      (∀ c, ((derivative^[s]) (omega x)).IsRoot c → ∃ i, z i = c) ∧
      (∀ i, -1 < z i ∧ z i < 1) := sorry
  -- plus interlacing of z for s and s+1 (state as a separate lemma `interlace`)

/-- Proposition 2.1 -/
theorem prop_2_1 {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn 1 x) {Ω : ℝ → ℝ}
    (hW : InW 1 n Ω) (h1 : ∀ j < n, D 1 j Ω (-1) = 0 ∧ D 1 j Ω 1 = 0) :
    IsMirror 1 x Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1 : ℝ) ^ n * D 1 n Ω y * (omega x).eval y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1 : ℝ) 1,
          ((derivative^[s]) (omega x)).eval c = 0 → D 1 (n - s) Ω c = 0) := sorry

/-- truncated power `u_+^k`, with `u_+^0 = 1_{u>0}`. -/
noncomputable def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1), as a submodule of functions `ℝ → ℝ`. -/
noncomputable def S {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  (Submodule.span ℝ {f | ∃ k < n, f = fun t => t ^ k}) ⊔
  Submodule.span ℝ {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧
    ((derivative^[s]) (omega x)).eval c = 0 ∧ f = fun t => tpow (s - 1) (c - t)}

/-- Taylor identity (2.2) -/
lemma taylor_22 {T : ℝ} {n : ℕ} {Ω : ℝ → ℝ} (hW : InW T n Ω)
    (h : ∀ j < n, D T j Ω (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (c : ℝ) (hc : c ∈ Icc (-T) T) :
    ∫ y in (-T)..T, tpow (s - 1) (c - y) * D T n Ω y = (s - 1).factorial * D T (n - s) Ω c := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn T x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror T x Ω) : ∀ Φ ∈ S x, ∫ y in (-T)..T, Φ y * D T n Ω y = 0 := sorry

/-- Certificate and Corollary 2.3 -/
def IsCertificate (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S x ∧ {y ∈ Icc (-T) T | ¬ 0 < Φ y * (omega x).eval y}.Finite

theorem cor_2_3 {T : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn T x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate T x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) :
    ∀ y ∈ Icc (-T) T, Ω y = 0 := sorry

/-- scaling (Intro) -/
lemma mirror_scale {T : ℝ} (hT : 0 < T) {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} :
    IsMirror 1 x Ω ↔ IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) := sorry
/-- reflection (n = 3 only: needs n odd) -/
lemma mirror_reflect {x : Fin 3 → ℝ} {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := sorry

/-! ### Section 3 : hat functions -/
noncomputable def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ c ≤ t then 0 else if t ≤ b then (t - a) / (b - a) else (c - t) / (c - b)
lemma hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := sorry
lemma hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := sorry

/-- Theorem 1.1(a) in each degree; each is built from `prop_2_1` (converse direction).
  n = 1,2: explicit Ω (the cumulative integrals of hat functions).
  n = 3: explicit v from the intermediate value argument on the affine functional M. -/
theorem deg1 (x : Fin 1 → ℝ) (hx : RootsIn 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry
theorem deg2 (x : Fin 2 → ℝ) (hx : RootsIn 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- the key degree-3 lemma: existence of `v` satisfying (3.3), (3.4) and monotonicity -/
theorem deg3_v (x : Fin 3 → ℝ) (hx : RootsIn 1 x)
    (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v : ℝ → ℝ, ∃ m₁ m₂ : ℝ,
      ((derivative (omega x)).eval m₁ = 0 ∧ (derivative (omega x)).eval m₂ = 0 ∧ m₁ < m₂) ∧
      (∃ K, LipschitzWith K v) ∧ v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
      (∫ t in (-1:ℝ)..((x 0 + x 1 + x 2) / 3), v t = 0) ∧
      (∫ t in ((x 0 + x 1 + x 2) / 3)..1, v t = 0) ∧
      (∫ t in (-1:ℝ)..1, (t - (x 0 + x 1 + x 2) / 3) * v t = 0) ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) ∧ ∃ t, v t ≠ 0 := sorry

theorem deg3 (x : Fin 3 → ℝ) (hx : RootsIn 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry

theorem thm_1_1_a (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : RootsIn 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := by
  interval_cases n
  · exact deg1 x hx
  · exact deg2 x hx
  · exact deg3 x hx

/-! ### Section 4 -/
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
/-- µ, σ of (4.1) -/
noncomputable def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

lemma omega_deriv2 (y : Fin 4 → ℝ) (t : ℝ) :
    ((derivative^[2]) (omega y)).eval t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := sorry
lemma omega_deriv3 (y : Fin 4 → ℝ) (t : ℝ) :
    ((derivative^[3]) (omega y)).eval t = 24 * (t - mu y) := sorry
lemma mem_S_pieces (y : Fin 4 → ℝ) :
    (fun t => tpow 1 (mu y + sigma y - t)) ∈ S y ∧ (fun t => tpow 1 (mu y - sigma y - t)) ∈ S y ∧
    (fun t => tpow 2 (mu y - t)) ∈ S y := sorry
lemma mu_tau : mu τ = 0 := by sorry
lemma sigma_tau : sigma τ = 21 := by sorry

noncomputable def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
noncomputable def κ : ℝ := 171393 / 40
/-- (5.1) with general parameters; Φ₀ = Ψ τ -/
noncomputable def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (mu y + sigma y - t) - κ * tpow 1 (mu y - sigma y - t)
      + 249 * tpow 2 (mu y - t)
noncomputable def Φ₀ : ℝ → ℝ := Ψ τ

lemma Φ₀_piece1 : ∀ t ∈ Icc (-64:ℝ) (-21), Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := sorry
lemma Φ₀_piece2 : ∀ t ∈ Icc (-21:ℝ) 0, Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := sorry
lemma Φ₀_piece3 : ∀ t ∈ Icc (0:ℝ) 21, Φ₀ t = (t - 11) * (t - 15) * (t - 77) := sorry
lemma Φ₀_piece4 : ∀ t ∈ Icc (21:ℝ) 64, Φ₀ t = q t := sorry

theorem prop_4_1 : Φ₀ ∈ S τ ∧
    ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) → 0 < Φ₀ t * (omega τ).eval t := sorry
lemma deriv_values :
    deriv Φ₀ (-61) = -7887 / 40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 ∧
    (derivative (omega τ)).eval (-61) = -525312 ∧ (derivative (omega τ)).eval 11 = 6912 ∧
    (derivative (omega τ)).eval 15 = -6080 ∧ (derivative (omega τ)).eval 35 = 46080 := sorry

/-! ### Section 5 (with the correction below) -/
/-- cubic `r_y` with `r_y (y i) = - Ψ y (y i)` (Lagrange interpolation; continuous in y). -/
noncomputable def corr (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate Finset.univ y (fun i => -Ψ y (y i))
noncomputable def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t + (corr y).eval t

lemma Φy_mem (y) (hy : Function.Injective y) : Φy y ∈ S y := sorry
lemma Φy_vanish (y) (hy : Function.Injective y) (i) : Φy y (y i) = 0 := sorry
lemma Φy_tendsto : Filter.Tendsto (fun y => sSup (range fun t : Icc (-64:ℝ) 64 => |Φy y t - Φ₀ t|))
    (nhds τ) (nhds 0) := sorry  -- uniform convergence on I (also for derivatives on J_i)

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    RootsIn 64 y ∧ ∀ Ω, IsMirror 64 y Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

theorem thm_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
    ∀ x ∈ U, RootsIn 1 x ∧ ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry

end Mirror
