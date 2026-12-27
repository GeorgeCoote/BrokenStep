import Mathlib

open Set MeasureTheory Polynomial Filter Topology

namespace MirrorPoly

/-! ## 0. Definitions -/

/-- `ω(X) = ∏ (X - x i)`. -/
noncomputable def rootPoly (n : ℕ) (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Root vectors: `-1 < x₁ < ⋯ < xₙ < 1`. -/
def RootsIn (n : ℕ) (x : Fin n → ℝ) : Prop := StrictMono x ∧ ∀ i, -1 < x i ∧ x i < 1

/-- `k`-th derivative of `Ω` on `[-1,1]`. -/
noncomputable abbrev D (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-1) 1)

/-- `Ω ∈ W^{n,1}(-1,1)`: `C^{n-1}` on `[-1,1]`, `Ω^{(n-1)}` absolutely continuous. -/
structure InW (n : ℕ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-1) 1)
  ac : AbsolutelyContinuousOnInterval (D (n - 1) Ω) (-1) 1

/-- A mirror of `ω` on `[-1,1]` (conditions (1.1), (1.2)). -/
structure IsMirror (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : InW n Ω
  bdry : ∀ j < n, D j Ω (-1) = 0 ∧ D j Ω 1 = 0
  sign_ae : ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
    0 ≤ (-1) ^ n * D n Ω x * ω.eval x
  sign_all : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
    0 ≤ (-1) ^ (n - s) * D (n - s) Ω x * (derivative^[s] ω).eval x

/-- `u₊^k` with the convention `u₊^0 = 1_{u>0}`. -/
noncomputable def posPow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1). It does not depend on the interval. -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t} ∪
     {f | ∃ (s : ℕ) (c : ℝ), 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
        f = fun t => posPow (s - 1) (c - t)})

/-- Certificate (Cor. 2.3): `Φ ∈ S_ω`, `Φ ω > 0` off a finite set of `[-1,1]`. -/
def IsCertificate (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n ω ∧ {t ∈ Icc (-1 : ℝ) 1 | ¬ 0 < Φ t * ω.eval t}.Finite

/-! ## 1. Facts on real-rooted polynomials (Rolle) -/

section Rolle
variable {n : ℕ} {x : Fin n → ℝ} (hx : RootsIn n x)
include hx

lemma zeros_in_Ioo {s : ℕ} (hs : s < n) {c : ℝ}
    (hc : (derivative^[s] (rootPoly n x)).eval c = 0) : c ∈ Ioo (-1 : ℝ) 1 := sorry

/-- zeros of `ω^{(s)}` (s < n) are simple -/
lemma zeros_simple {s : ℕ} (hs : s < n) {c : ℝ}
    (hc : (derivative^[s] (rootPoly n x)).eval c = 0) :
    (derivative^[s + 1] (rootPoly n x)).eval c ≠ 0 := sorry

/-- exactly one zero of `ω^{(s)}` between consecutive zeros of `ω^{(s+1)}` (or `±1`). -/
lemma zero_between {s : ℕ} (hs : s < n) {a b : ℝ} (hab : a < b)
    (ha : a = -1 ∨ (derivative^[s + 1] (rootPoly n x)).eval a = 0)
    (hb : b = 1 ∨ (derivative^[s + 1] (rootPoly n x)).eval b = 0)
    (hno : ∀ c ∈ Ioo a b, (derivative^[s + 1] (rootPoly n x)).eval c ≠ 0) :
    ∃! z, z ∈ Ioo a b ∧ (derivative^[s] (rootPoly n x)).eval z = 0 := sorry
end Rolle

/-! ## 2. Linear conditions and certificates -/

/-- Proposition 2.1. -/
theorem isMirror_iff (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : RootsIn n x)
    (Ω : ℝ → ℝ) (hW : InW n Ω) (hb : ∀ j < n, D j Ω (-1) = 0 ∧ D j Ω 1 = 0) :
    IsMirror n (rootPoly n x) Ω ↔
      (∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1) ^ n * D n Ω t * (rootPoly n x).eval t) ∧
      (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1 : ℝ) 1,
          (derivative^[s] (rootPoly n x)).eval c = 0 → D (n - s) Ω c = 0) := sorry

/-- Taylor identity (2.2): from `Mathlib.Analysis.Calculus.Taylor`
`taylor_integral_remainder_of_absolutelyContinuous`. -/
lemma taylor_identity (n : ℕ) (Ω : ℝ → ℝ) (hW : InW n Ω)
    (hb : ∀ j < n, D j Ω (-1) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (c : ℝ)
    (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..1, posPow (s - 1) (c - t) * D n Ω t = (s - 1).factorial * D (n - s) Ω c := sorry

lemma integrable_Dn (n : ℕ) (Ω : ℝ → ℝ) (hW : InW n Ω) :
    IntervalIntegrable (D n Ω) volume (-1) 1 := sorry

/-- Lemma 2.2. -/
theorem integral_Sω_eq_zero (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : RootsIn n x)
    (Ω : ℝ → ℝ) (hΩ : IsMirror n (rootPoly n x) Ω) {Φ : ℝ → ℝ}
    (hΦ : Φ ∈ Sω n (rootPoly n x)) :
    ∫ t in (-1 : ℝ)..1, Φ t * D n Ω t = 0 := sorry

/-- Corollary 2.3. -/
theorem mirror_eq_zero_of_certificate (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : RootsIn n x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate n (rootPoly n x) Φ)
    (Ω : ℝ → ℝ) (hΩ : IsMirror n (rootPoly n x) Ω) : ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := sorry

/-! ## 3. Degrees one, two, three -/

/-- hat function `H_{a,b,c}` -/
noncomputable def hat (a b c : ℝ) (t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

lemma integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) : ∫ t, hat a b c t = (c - a) / 2 := sorry
lemma integral_id_mul_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := sorry

/-- reflection `ω ↦ (-1)^n ω(-X)` and `Ω ↦ Ω(-·)` -/
noncomputable def reflectPoly (n : ℕ) (ω : ℝ[X]) : ℝ[X] := C ((-1 : ℝ) ^ n) * ω.comp (-X)

lemma rootPoly_reflect (n : ℕ) (x : Fin n → ℝ) :
    reflectPoly n (rootPoly n x) = rootPoly n (fun i => - x (Fin.rev i)) := sorry

lemma RootsIn.reflect {n} {x : Fin n → ℝ} (h : RootsIn n x) :
    RootsIn n (fun i => - x (Fin.rev i)) := sorry

lemma IsMirror.reflect {n} {ω : ℝ[X]} {Ω : ℝ → ℝ} (h : IsMirror n ω Ω) :
    IsMirror n (reflectPoly n ω) (fun t => Ω (-t)) := sorry

lemma mirror_deg1 (x : Fin 1 → ℝ) (hx : RootsIn 1 x) :
    IsMirror 1 (rootPoly 1 x) (hat (-1) (x 0) 1) := sorry

lemma mirror_deg2 (x : Fin 2 → ℝ) (hx : RootsIn 2 x) :
    ∃ Ω, IsMirror 2 (rootPoly 2 x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry
  -- Ω(x) = ∫_{-1}^x u,  u = (2/(μ+1)) H_{-1,x₁,μ} - (2/(1-μ)) H_{μ,x₂,1}

/-- Data of the function `v = Ω''` in degree three, (3.3)-(3.4) and monotonicity. -/
structure Deg3Data (x1 x2 x3 m1 m2 μ : ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzOnWith K v (Icc (-1) 1)
  zeros : v (-1) = 0 ∧ v m1 = 0 ∧ v m2 = 0 ∧ v 1 = 0
  int1 : ∫ t in (-1 : ℝ)..μ, v t = 0
  int2 : ∫ t in μ..1, v t = 0
  int3 : ∫ t in (-1 : ℝ)..1, (t - μ) * v t = 0
  mono1 : MonotoneOn v (Icc (-1) x1)
  anti1 : AntitoneOn v (Icc x1 x2)
  mono2 : MonotoneOn v (Icc x2 x3)
  anti2 : AntitoneOn v (Icc x3 1)
  ne : ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0

/-- the intermediate-value construction of §3: needs `x₂ ≥ μ`. -/
lemma deg3_exists_v (x : Fin 3 → ℝ) (hx : RootsIn 3 x) (m1 m2 : ℝ) (hm : m1 < m2)
    (h1 : (derivative (rootPoly 3 x)).eval m1 = 0) (h2 : (derivative (rootPoly 3 x)).eval m2 = 0)
    (hμ : (m1 + m2) / 2 ≤ x 1) :
    ∃ v, Deg3Data (x 0) (x 1) (x 2) m1 m2 ((m1 + m2) / 2) v := sorry

/-- `Ω(t) = ∫_{-1}^t (t-y) v(y) dy` is a mirror -/
lemma mirror_of_deg3Data (x : Fin 3 → ℝ) (hx : RootsIn 3 x) (m1 m2 : ℝ) (hm : m1 < m2)
    (h1 : (derivative (rootPoly 3 x)).eval m1 = 0) (h2 : (derivative (rootPoly 3 x)).eval m2 = 0)
    {v : ℝ → ℝ} (hv : Deg3Data (x 0) (x 1) (x 2) m1 m2 ((m1 + m2) / 2) v) :
    IsMirror 3 (rootPoly 3 x) (fun t => ∫ y in (-1 : ℝ)..t, (t - y) * v y) := sorry

/-- **Theorem 1.1(a)** -/
theorem theorem_1_1_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : RootsIn n x) :
    ∃ Ω, IsMirror n (rootPoly n x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := sorry

/-! ## 4. Certificate for (-61, 11, 15, 35) in the variable t ∈ [-64, 64] -/

noncomputable def tau : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- barycentre and spread of a quartic's roots, (4.1) -/
noncomputable def mu4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sigma4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu4 y) ^ 2) / 12)

lemma deriv3_rootPoly4 (y : Fin 4 → ℝ) :
    derivative^[3] (rootPoly 4 y) = C 24 * (X - C (mu4 y)) := sorry
lemma deriv2_rootPoly4 (y : Fin 4 → ℝ) :
    derivative^[2] (rootPoly 4 y) = C 12 * ((X - C (mu4 y)) ^ 2 - C (sigma4 y) ^ 2) := sorry

/-- (4.2): `Sω` contains `P₃`, `(μ±σ - t)₊`, `(μ - t)₊²`. -/
lemma poly_mem_Sω4 (y : Fin 4 → ℝ) (p : ℝ[X]) (hp : p.degree < 4) :
    (fun t => p.eval t) ∈ Sω 4 (rootPoly 4 y) := sorry
lemma posPow1_plus_mem (y : Fin 4 → ℝ) : (fun t => posPow 1 (mu4 y + sigma4 y - t)) ∈ Sω 4 (rootPoly 4 y) := sorry
lemma posPow1_minus_mem (y : Fin 4 → ℝ) : (fun t => posPow 1 (mu4 y - sigma4 y - t)) ∈ Sω 4 (rootPoly 4 y) := sorry
lemma posPow2_mem (y : Fin 4 → ℝ) : (fun t => posPow 2 (mu4 y - t)) ∈ Sω 4 (rootPoly 4 y) := sorry

noncomputable def q4 (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
noncomputable def kappa : ℝ := 171393 / 40

/-- shape (5.1) with moving breakpoints; `y = tau` gives `Φ₀` of (4.3) -/
noncomputable def Psi (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q4 t + 1440 * posPow 1 (mu4 y + sigma4 y - t) - kappa * posPow 1 (mu4 y - sigma4 y - t)
    + 249 * posPow 2 (mu4 y - t)

noncomputable def Phi0 : ℝ → ℝ := Psi tau

lemma mu4_tau : mu4 tau = 0 := sorry
lemma sigma4_tau : sigma4 tau = 21 := sorry   -- 12σ² = 5292

/-- (4.4): explicit piecewise form; each case is `ring`/`norm_num` after unfolding `posPow`. -/
lemma Phi0_piece1 {t : ℝ} (h : t ≤ -21) :
    Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := sorry
lemma Phi0_piece2 {t : ℝ} (h1 : -21 ≤ t) (h2 : t ≤ 0) :
    Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := sorry
lemma Phi0_piece3 {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 21) : Phi0 t = (t - 11) * (t - 15) * (t - 77) := sorry
lemma Phi0_piece4 {t : ℝ} (h : 21 ≤ t) : Phi0 t = q4 t := sorry

/-- Proposition 4.1 (sign part).  `nlinarith`/`positivity` on each of four intervals;
on `[-21,0]` use convexity or directly `Φ₀ ≤ max(endpoint values) < 0` via a cubic bound. -/
theorem Phi0_mul_pos {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64)
    (hne : t ≠ -61 ∧ t ≠ 11 ∧ t ≠ 15 ∧ t ≠ 35) :
    0 < Phi0 t * (rootPoly 4 tau).eval t := sorry

/-- (4.5) derivatives at roots -/
lemma Phi0_deriv_at_roots :
    deriv Phi0 (-61) = -7887 / 40 ∧ deriv Phi0 11 = 264 ∧ deriv Phi0 15 = -248 ∧ deriv Phi0 35 = 72 := sorry
lemma omega0_deriv_at_roots :
    (derivative (rootPoly 4 tau)).eval (-61) = -525312 ∧ (derivative (rootPoly 4 tau)).eval 11 = 6912 ∧
    (derivative (rootPoly 4 tau)).eval 15 = -6080 ∧ (derivative (rootPoly 4 tau)).eval 35 = 46080 := sorry

/-! ## 5. Stability -/

/-- `p_y ∈ P₃` interpolating `Ψ_y` at the `y_i` and `Φ_y = Ψ_y - p_y`. -/
noncomputable def pCorr (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ y (fun i => Psi y (y i))
noncomputable def Phi (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Psi y t - (pCorr y).eval t

lemma Phi_mem (y : Fin 4 → ℝ) (hy : Function.Injective y) : Phi y ∈ Sω 4 (rootPoly 4 y) := sorry
lemma Phi_vanish (y : Fin 4 → ℝ) (hy : Function.Injective y) (i) : Phi y (y i) = 0 := sorry

/-- joint continuity of `(y,t) ↦ Φ_y(t)` near `tau` (exponents are ≥ 1; Lagrange coefficients are
rational functions of `y` with non-vanishing denominators) -/
lemma continuousAt_Phi (t : ℝ) : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => Phi p.1 p.2) (tau, t) := sorry
lemma continuousAt_omega (t : ℝ) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => (rootPoly 4 p.1).eval p.2) (tau, t) := sorry
lemma Phi_tau : Phi tau = Phi0 := sorry   -- since `pCorr tau = 0`

/-- local step near root `tᵢ`: same-sign derivative ⇒ `Φ_y ω_y > 0` off `y_i`. -/
lemma local_sign (i : Fin 4) : ∃ δ > 0, ∀ᶠ y in 𝓝 tau, ∀ t ∈ Icc (tau i - δ) (tau i + δ), t ≠ y i →
    0 < Phi y t * (rootPoly 4 y).eval t := sorry

/-- global step on the compact set `I' = [-64,64] \ ⋃ (tᵢ-δ,tᵢ+δ)`; use
`IsCompact.eventually_forall_of_forall_eventually`. -/
lemma global_sign (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : ∀ᶠ y in 𝓝 tau,
    ∀ t ∈ Icc (-64 : ℝ) 64 \ ⋃ i, Ioo (tau i - δ) (tau i + δ), 0 < Phi y t * (rootPoly 4 y).eval t := sorry

/-- Proposition 5.1, certificate form on `I = [-64,64]`. -/
theorem stability : ∀ᶠ y in 𝓝 tau,
    (∀ t ∈ Icc (-64 : ℝ) 64, 0 < Phi y t * (rootPoly 4 y).eval t ∨ ∃ i, t = y i) ∧
    (∀ i, y i ∈ Icc (-64 : ℝ) 64) ∧ Function.Injective y := sorry

/-- scaling `t = 64 x`: certificates transfer from `[-64,64]` to `[-1,1]`. -/
lemma Sω_comp_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (y : Fin n → ℝ) {Φ : ℝ → ℝ}
    (h : Φ ∈ Sω n (rootPoly n y)) : (fun x => Φ (T * x)) ∈ Sω n (rootPoly n (fun i => y i / T)) := sorry

lemma rootPoly_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (y : Fin n → ℝ) (x : ℝ) :
    (rootPoly n (fun i => y i / T)).eval x = ((T ^ n)⁻¹) * (rootPoly n y).eval (T * x) := sorry

/-- **Theorem 1.1(b)** -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, RootsIn 4 x) ∧
      (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 (rootPoly 4 x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := sorry

end MirrorPoly
