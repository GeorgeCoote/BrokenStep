import Mathlib
open MeasureTheory Polynomial Set Filter Topology

noncomputable section
namespace Mirror

/-! ## Definitions -/

/-- `ω = ∏ (X - xᵢ)`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `n` distinct roots in `(-T,T)`, listed increasingly. -/
def RootData {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, -T < x i ∧ x i < T

/-- The `s`-th derivative of `ω` as a real function. -/
def omegaD {n : ℕ} (x : Fin n → ℝ) (s : ℕ) (y : ℝ) : ℝ := (derivative^[s] (omega x)).eval y

/-- Mirror on `[-T,T]` (paper: `T = 1`). `Ω ∈ W^{n,1}` is encoded as: `Ω ∈ C^{n-1}[-T,T]`
with absolutely continuous `(n-1)`-th derivative. -/
structure IsMirror {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T)
  absCont : AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0                         -- (1.1)
  sign_pos : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
      0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) y * omegaD x s y -- (1.2), s ≥ 1
  sign_ae : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
      0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) y * omegaD x 0 y         -- (1.2), s = 0

/-- `u₊^k` with the paper's convention `u₊⁰ = 1_{u>0}`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- `S_ω = P_{n-1} + span{(c-·)₊^{s-1} : 1 ≤ s ≤ n-1, ω^{(s)}(c) = 0}`  (2.1). -/
def Sω {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ k < n, f = fun t => t ^ k} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ omegaD x s c = 0 ∧ f = fun t => tpow (s - 1) (c - t)})

/-- Certificate: `Φ ∈ S_ω`, `Φ ω > 0` off a finite set. -/
def IsCertificate {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω x ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * omegaD x 0 t

/-- hat function -/
def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ c ≤ t then 0 else if t ≤ b then (t - a) / (b - a) else (c - t) / (c - b)

/-! ## Section 2 -/

/-- Rolle: zeros of `ω^{(s)}` are simple, in `(-T,T)`, `n-s` of them, interlacing. -/
theorem rolle_zeros {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : RootData T x) {s : ℕ} (hs : s < n) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, -T < z i ∧ z i < T) ∧
      (∀ y, omegaD x s y = 0 ↔ ∃ i, z i = y) ∧ (∀ i, omegaD x (s+1) (z i) ≠ 0) := sorry

/-- Prop 2.1 (the mirror condition reduces to (i),(ii)). -/
theorem prop_2_1 {n : ℕ} {x : Fin n → ℝ} (hx : RootData 1 x) {Ω : ℝ → ℝ}
    (hreg : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-1) 1) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-1) 1)) (-1) 1)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                   iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror 1 x Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-1:ℝ) 1)),
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) y * omegaD x 0 y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1:ℝ) 1, omegaD x s c = 0 →
          iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := sorry

/-- Taylor formula (2.2) (Mathlib: `taylor_mean_remainder_lagrange`-type lemma with AC remainder,
`Mathlib/Analysis/Calculus/Taylor.lean`). -/
theorem taylor_identity {n : ℕ} {Ω : ℝ → ℝ} (hn : 1 ≤ n)
    (hreg : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-1) 1) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-1) 1)) (-1) 1)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) :
    ∫ y in (-1:ℝ)..1, tpow (s - 1) (c - y) * iteratedDerivWithin n Ω (Icc (-1) 1) y
      = (s - 1).factorial * iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) {Φ : ℝ → ℝ}
    (hΦ : Φ ∈ Sω x) :
    ∫ y in (-1:ℝ)..1, Φ y * iteratedDerivWithin n Ω (Icc (-1) 1) y = 0 := sorry

/-- Corollary 2.3 -/
theorem cor_2_3 {n : ℕ} {x : Fin n → ℝ} (hx : RootData 1 x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate 1 x Φ) {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) : ∀ y ∈ Icc (-1:ℝ) 1, Ω y = 0 := sorry

/-- Scaling `[−1,1] → [−T,T]` -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {Ω : ℝ → ℝ} :
    IsMirror 1 x Ω ↔ IsMirror T (fun i => T * x i) (fun t => Ω (t / T)) := sorry
-- (the polynomial `T^n ω(t/T)` is `omega (T • x)`; the proof is a chain-rule computation with
--  `iteratedDerivWithin` of a composition with a linear map)

/-- Reflection (used for n = 3) -/
theorem mirror_reflect {n : ℕ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (h : IsMirror 1 x Ω) :
    IsMirror 1 (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := sorry

/-! ## Section 3: part (a) -/

theorem exists_mirror_deg1 {x : Fin 1 → ℝ} (hx : RootData 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry
theorem exists_mirror_deg2 {x : Fin 2 → ℝ} (hx : RootData 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- Degree 3 core: with `μ` the mean, `m₁ < m₂` the zeros of `ω'` there is a Lipschitz `v ≠ 0`
 satisfying (3.3), (3.4) and the four monotonicity conditions. (assuming `x 1 ≥ μ`) -/
theorem deg3_exists_v {x : Fin 3 → ℝ} (hx : RootData 1 x) (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ (m₁ m₂ : ℝ) (v : ℝ → ℝ), omegaD x 1 m₁ = 0 ∧ omegaD x 1 m₂ = 0 ∧ m₁ < m₂ ∧
      (∃ K, LipschitzWith K v) ∧ v ≠ 0 ∧
      v (-1) = 0 ∧ v m₁ = 0 ∧ v m₂ = 0 ∧ v 1 = 0 ∧
      (∫ y in (-1:ℝ)..((x 0 + x 1 + x 2) / 3), v y = 0) ∧
      (∫ y in ((x 0 + x 1 + x 2) / 3)..1, v y = 0) ∧
      (∫ y in (-1:ℝ)..1, (y - (x 0 + x 1 + x 2) / 3) * v y = 0) ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) := sorry

theorem exists_mirror_deg3 {x : Fin 3 → ℝ} (hx : RootData 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- Theorem 1.1(a). -/
theorem thm_1_1_a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ} (hx : RootData 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-! ## Section 4: certificate for (-61,11,15,35) on [-64,64] -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- `μ`, `σ` of a monic quartic with roots `y` (4.1) -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem omega_deriv_formulas (y : Fin 4 → ℝ) (t : ℝ) :
    omegaD y 3 t = 24 * (t - mu y) ∧ omegaD y 2 t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := sorry
-- (the `sigma` identity needs `sq_sqrt` + a `Fin.sum_univ_four`/`ring` computation)

theorem mu_sigma_τ : mu τ = 0 ∧ sigma τ = 21 := sorry

def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Ψ (m s : ℝ) (t : ℝ) : ℝ :=   -- (5.1); Φ₀ = Ψ 0 21
  q t + 1440 * tpow 1 (m + s - t) - κ * tpow 1 (m - s - t) + 249 * tpow 2 (m - t)
def Φ₀ : ℝ → ℝ := Ψ 0 21

theorem Ψ_mem_Sω (y : Fin 4 → ℝ) (hy : RootData 64 y) : Ψ (mu y) (sigma y) ∈ Sω y := sorry
  -- uses P₃ ⊆ Sω (q is a cubic) and (4.2), via `omega_deriv_formulas`

theorem Φ₀_piece1 : ∀ t ∈ Icc (-64:ℝ) (-21), Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087/40) := sorry -- `unfold; simp [tpow]; ring`
theorem Φ₀_piece2 : ∀ t ∈ Icc (-21:ℝ) 0, Φ₀ t = t^3 + 146*t^2 + 2167*t - 12705 := sorry
theorem Φ₀_piece3 : ∀ t ∈ Icc (0:ℝ) 21, Φ₀ t = (t - 11) * (t - 15) * (t - 77) := sorry
theorem Φ₀_piece4 : ∀ t ∈ Icc (21:ℝ) 64, Φ₀ t = q t := sorry

/-- Prop 4.1 -/
theorem prop_4_1 : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ₀ t * omegaD τ 0 t := sorry
-- proof: 4 cases; piece 2 via convexity/or directly `nlinarith`.

theorem Φ₀_derivs :
    deriv Φ₀ (-61) = -7887/40 ∧ deriv Φ₀ 11 = 264 ∧ deriv Φ₀ 15 = -248 ∧ deriv Φ₀ 35 = 72 ∧
    (derivative (omega τ)).eval (-61) = -525312 ∧ (derivative (omega τ)).eval 11 = 6912 ∧
    (derivative (omega τ)).eval 15 = -6080 ∧ (derivative (omega τ)).eval 35 = 46080 := sorry

theorem only_zero_mirror_τ {Ω : ℝ → ℝ} (h : IsMirror 64 τ Ω) : ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

/-! ## Section 5: stability -/

theorem continuous_mu_sigma : Continuous (mu : (Fin 4 → ℝ) → ℝ) ∧ Continuous (sigma : (Fin 4 → ℝ) → ℝ) := sorry

/-- Lagrange correction: `p_y ∈ P₃` interpolating `Ψ_y` at the 4 distinct nodes `y`;
  `p_y → 0` as `y → τ` uniformly on `I` (Mathlib: `Lagrange.interpolate`). -/
def corr (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ y (fun i => Ψ (mu y) (sigma y) (y i))

def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ (mu y) (sigma y) t - (corr y).eval t

theorem Φy_mem (y : Fin 4 → ℝ) (hy : RootData 64 y) : Φy y ∈ Sω y := sorry

theorem Φy_tendsto : Tendsto (fun y => sSup ((fun t => |Φy y t - Φ₀ t|) '' Icc (-64:ℝ) 64)) (𝓝 τ) (𝓝 0) := sorry
-- better: `TendstoUniformlyOn (fun y => Φy y) Φ₀ (𝓝 τ) (Icc (-64) 64)`

theorem Φy_tendstoUniformly : TendstoUniformlyOn Φy Φ₀ (𝓝 τ) (Icc (-64:ℝ) 64) := sorry
theorem Φy_deriv_tendstoUniformly (i : Fin 4) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    TendstoUniformlyOn (fun y t => deriv (Φy y) t) (deriv Φ₀) (𝓝 τ) (Icc (τ i - δ) (τ i + δ)) := sorry
theorem omega_tendstoUniformly :
    TendstoUniformlyOn (fun y t => omegaD y 0 t) (omegaD τ 0) (𝓝 τ) (Icc (-64:ℝ) 64) := sorry

/-- Prop 5.1 (neighbourhood form) -/
theorem prop_5_1 : ∀ᶠ y in 𝓝 τ, IsCertificate 64 y (Φy y) := sorry

theorem only_zero_mirror_near_τ :
    ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) → RootData 64 y ∧
      ∀ Ω, IsMirror 64 y Ω → ∀ t ∈ Icc (-64:ℝ) 64, Ω t = 0 := sorry

/-- Theorem 1.1(b). -/
theorem thm_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      (∀ x ∈ U, RootData 1 x) ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := sorry

end Mirror
