import Mathlib
open Polynomial MeasureTheory Set

namespace Mirror

/-! ## Definitions -/

/-- monic polynomial with prescribed roots -/
noncomputable def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- root vectors: n strictly increasing points in (-T,T) -/
def Roots (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ (∀ i, -T < x i ∧ x i < T)}

/-- `Ω ∈ W^{n,1}(-T,T)`: C^{n-1} with absolutely continuous (n-1)-th derivative. -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- Mirror of `ω` on `[-T,T]` (conditions (1.1), (1.2)). -/
structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  inW : InW n T Ω
  bdry : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
                  iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  sign0 : ∀ᵐ x ∂volume.restrict (Icc (-T) T),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) x * ω.eval x
  signs : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) x *
        (derivative^[s] ω).eval x

/-- `u_+^k` of the paper (`u_+^0 = 1_{u>0}`). -/
noncomputable def pospow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` (2.1). -/
noncomputable def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun x => p.eval x} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
        f = fun x => pospow (s - 1) (c - x)})

/-- certificate: `Φ ∈ S_ω`, `Φ ω > 0` on `[-T,T]` off a finite set. -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n ω ∧ ∃ F : Finset ℝ, ∀ x ∈ Icc (-T) T, x ∉ F → 0 < Φ x * ω.eval x

/-! ## Section 1: scaling -/

/-- `t ↦ T^n ω(t/T)` -/
noncomputable def scalePoly (n : ℕ) (T : ℝ) (ω : ℝ[X]) : ℝ[X] :=
  C (T ^ n) * ω.comp (C T⁻¹ * X)

theorem scale_mirror {n : ℕ} {T : ℝ} (hT : 0 < T) {ω : ℝ[X]} {Ω : ℝ → ℝ}
    (h : IsMirror n 1 ω Ω) : IsMirror n T (scalePoly n T ω) (fun t => Ω (t / T)) := sorry
theorem scale_mirror' {n : ℕ} {T : ℝ} (hT : 0 < T) {ω : ℝ[X]} {Ω : ℝ → ℝ}
    (h : IsMirror n T (scalePoly n T ω) Ω) : IsMirror n 1 ω (fun x => Ω (T * x)) := sorry

/-! ## Section 2 -/

/-- Rolle: `ω^(s)` (s ≤ n-1) has `n-s` simple zeros in (-1,1), and the zeros of `ω^(s+1)`
interlace them. -/
theorem rolle_roots {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Roots n 1) (s : ℕ) (hs : s ≤ n - 1) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, -1 < z i ∧ z i < 1) ∧
      (∀ i, (derivative^[s] (rootPoly x)).eval (z i) = 0 ∧
            (derivative^[s+1] (rootPoly x)).eval (z i) ≠ 0) ∧
      (∀ c, (derivative^[s] (rootPoly x)).eval c = 0 → ∃ i, c = z i) := sorry

/-- Proposition 2.1 -/
theorem prop_2_1 {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Roots n 1) {Ω : ℝ → ℝ}
    (hW : InW n 1 Ω)
    (h0 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                   iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror n 1 (rootPoly x) Ω ↔
      ((∀ᵐ y ∂volume.restrict (Icc (-1 : ℝ) 1),
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) y * (rootPoly x).eval y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (rootPoly x)).eval c = 0 →
          iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := sorry

/-- (2.2): Taylor with integral remainder (Mathlib: `taylor_integral_remainder` for
AC derivatives, Analysis/Calculus/Taylor.lean). -/
theorem taylor_identity {n : ℕ} {Ω : ℝ → ℝ} (hW : InW n 1 Ω)
    (h0 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0) {s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ y in (-1 : ℝ)..1, pospow (s - 1) (c - y) * iteratedDerivWithin n Ω (Icc (-1) 1) y
      = (s - 1).factorial * iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Roots n 1) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n 1 (rootPoly x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sω n (rootPoly x)) :
    ∫ y in (-1 : ℝ)..1, Φ y * iteratedDerivWithin n Ω (Icc (-1) 1) y = 0 := sorry

/-- Corollary 2.3 -/
theorem cor_2_3 {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Roots n 1) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n 1 (rootPoly x) Φ) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n 1 (rootPoly x) Ω) : ∀ y ∈ Icc (-1 : ℝ) 1, Ω y = 0 := sorry

/-! ## Section 3: n ≤ 3 -/

/-- hat function `H_{a,b,c}` -/
noncomputable def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0 else if x ≤ b then (x - a) / (b - a) else (c - x) / (c - b)

theorem hat_integral {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := sorry
theorem hat_moment {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := sorry

theorem mirror_reflect {n : ℕ} {ω : ℝ[X]} {Ω : ℝ → ℝ} (h : IsMirror n 1 ω Ω) :
    IsMirror n 1 (C ((-1 : ℝ) ^ n) * ω.comp (-X)) (fun x => Ω (-x)) := sorry

theorem deg1 {x : Fin 1 → ℝ} (hx : x ∈ Roots 1 1) :
    ∃ Ω, IsMirror 1 1 (rootPoly x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry
theorem deg2 {x : Fin 2 → ℝ} (hx : x ∈ Roots 2 1) :
    ∃ Ω, IsMirror 2 1 (rootPoly x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- Degree 3: conditions (3.3), (3.4) + monotonicity on `v = Ω''`. -/
structure Deg3Data (x : Fin 3 → ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K v
  zeros : ∀ c, (c = -1 ∨ c = 1 ∨ (derivative (rootPoly x)).eval c = 0) → v c = 0
  int1 : ∫ y in (-1 : ℝ)..((x 0 + x 1 + x 2) / 3), v y = 0
  int2 : ∫ y in ((x 0 + x 1 + x 2) / 3)..1, v y = 0
  mom : ∫ y in (-1 : ℝ)..1, (y - (x 0 + x 1 + x 2) / 3) * v y = 0
  mono1 : MonotoneOn v (Icc (-1) (x 0))
  anti1 : AntitoneOn v (Icc (x 0) (x 1))
  mono2 : MonotoneOn v (Icc (x 1) (x 2))
  anti2 : AntitoneOn v (Icc (x 2) 1)
  ne : ∃ y, v y ≠ 0

/-- Existence of `v` when `x₂ ≥ μ` (affine functional `M(B)` + intermediate value). -/
theorem deg3_exists_v {x : Fin 3 → ℝ} (hx : x ∈ Roots 3 1)
    (h : (x 0 + x 1 + x 2) / 3 ≤ x 1) : ∃ v, Deg3Data x v := sorry

theorem deg3_of_v {x : Fin 3 → ℝ} (hx : x ∈ Roots 3 1) {v : ℝ → ℝ} (hv : Deg3Data x v) :
    ∃ Ω, IsMirror 3 1 (rootPoly x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry
theorem deg3 {x : Fin 3 → ℝ} (hx : x ∈ Roots 3 1) :
    ∃ Ω, IsMirror 3 1 (rootPoly x) Ω ∧ ∃ y, Ω y ≠ 0 := sorry

/-- Theorem 1.1 (a) -/
theorem thm_1_1_a (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : x ∈ Roots n 1) :
    ∃ Ω, IsMirror n 1 (rootPoly x) Ω ∧ ∃ y, Ω y ≠ 0 := by
  sorry -- interval_cases n; deg1 / deg2 / deg3

/-! ## Section 4: the certificate -/

noncomputable def ω0 : ℝ[X] := (X + 61) * (X - 11) * (X - 15) * (X - 35)

/-- (4.1) -/
theorem quartic_derivs (y : Fin 4 → ℝ) (μ σ : ℝ) (hμ : μ = (∑ i, y i) / 4)
    (hσ : 12 * σ ^ 2 = ∑ i, (y i - μ) ^ 2) :
    (∀ t, (derivative^[3] (rootPoly y)).eval t = 24 * (t - μ)) ∧
    (∀ t, (derivative^[2] (rootPoly y)).eval t = 12 * ((t - μ) ^ 2 - σ ^ 2)) := sorry

noncomputable def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- (4.2): the three truncated powers lie in `S_ω` (n = 4, on any `[-T,T]`) -/
theorem pospow_mem_S {y : Fin 4 → ℝ} (hy : y ∈ Roots 4 64) :
    (fun t => pospow 1 (mu y + sigma y - t)) ∈ Sω 4 (rootPoly y) ∧
    (fun t => pospow 1 (mu y - sigma y - t)) ∈ Sω 4 (rootPoly y) ∧
    (fun t => pospow 2 (mu y - t)) ∈ Sω 4 (rootPoly y) := sorry

theorem mu_sigma_τ : mu τ = 0 ∧ sigma τ = 21 := sorry

noncomputable def κ : ℝ := 171393 / 40
noncomputable def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- (5.1) with breakpoints `a = μ+σ`, `b = μ-σ`, `m = μ`. -/
noncomputable def Ψ (a b m : ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * pospow 1 (a - t) - κ * pospow 1 (b - t) + 249 * pospow 2 (m - t)
noncomputable def Φ0 : ℝ → ℝ := Ψ 21 (-21) 0

/-- (4.4): `ring`/`norm_num` on each piece (checked by computer algebra). -/
theorem Φ0_pieces :
    (∀ t ∈ Icc (-64 : ℝ) (-21), Φ0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40)) ∧
    (∀ t ∈ Icc (-21 : ℝ) 0, Φ0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705) ∧
    (∀ t ∈ Icc (0 : ℝ) 21, Φ0 t = (t - 11) * (t - 15) * (t - 77)) ∧
    (∀ t ∈ Icc (21 : ℝ) 64, Φ0 t = (t - 35) * ((t - 34) ^ 2 + 71)) := sorry

/-- Proposition 4.1 (second part; four-piece sign analysis with `nlinarith`) -/
theorem prop_4_1 : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ0 t * ω0.eval t := sorry

/-- Φ0 ∈ S_{ω0} follows from `pospow_mem_S` at `τ`; then Cor. 2.3 on `[-64,64]`
(rescaled from `[-1,1]` via `scale_mirror`). -/
theorem no_mirror_ω0 {Ω : ℝ → ℝ} (h : IsMirror 4 64 ω0 Ω) : ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := sorry

/-- (4.5) -/
theorem derivs_at_roots :
    (deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧
      deriv Φ0 35 = 72) ∧
    ((derivative ω0).eval (-61) = -525312 ∧ (derivative ω0).eval 11 = 6912 ∧
     (derivative ω0).eval 15 = -6080 ∧ (derivative ω0).eval 35 = 46080) := sorry

/-! ## Section 5: stability -/

theorem mu_sigma_continuous : ContinuousAt (fun y => (mu y, sigma y)) τ := sorry

theorem rootPoly_tendsto :
    TendstoUniformlyOn (fun (y : Fin 4 → ℝ) t => (rootPoly y).eval t)
      (fun t => ω0.eval t) (nhds τ) (Icc (-64) 64) := sorry

theorem Ψ_tendsto :
    TendstoUniformlyOn (fun (y : Fin 4 → ℝ) t => Ψ (mu y + sigma y) (mu y - sigma y) (mu y) t)
      Φ0 (nhds τ) (Icc (-64) 64) := sorry

/-- Local step near a simple sign change: if `f₀, g₀` are C¹ on `[a,b]` with `f₀', g₀'`
nonvanishing of the same sign, and `f₀, g₀` change sign across `[a,b]`, then for `f, g` uniformly
C¹-close, `f g > 0` on `[a,b]` off a finite set. -/
theorem local_sign {f₀ g₀ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f₀ (Icc a b)) (hg : ContDiffOn ℝ 1 g₀ (Icc a b))
    (hf' : ∀ x ∈ Icc a b, 0 < deriv f₀ x * deriv g₀ x)
    (hfa : f₀ a * f₀ b < 0) (hga : g₀ a * g₀ b < 0) :
    ∃ η > 0, ∀ f g : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc a b) → ContDiffOn ℝ 1 g (Icc a b) →
      (∀ x ∈ Icc a b, |f x - f₀ x| < η ∧ |deriv f x - deriv f₀ x| < η) →
      (∀ x ∈ Icc a b, |g x - g₀ x| < η ∧ |deriv g x - deriv g₀ x| < η) →
      ∃ F : Finset ℝ, ∀ x ∈ Icc a b, x ∉ F → 0 < f x * g x := sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∃ Φ, IsCertificate 4 64 (rootPoly y) Φ := sorry
  /- Φ = Ψ(μ_y+σ_y, μ_y-σ_y, μ_y); membership by pospow_mem_S; sign: local_sign near each
     t_i (δ from derivs_at_roots), compactness + uniform convergence elsewhere (prop_4_1). -/

theorem prop_5_1' : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∀ Ω, IsMirror 4 64 (rootPoly y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := sorry
  -- prop_5_1 + cor_2_3 rescaled

/-- Theorem 1.1 (b) -/
theorem thm_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ Roots 4 1 ∧
      (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (rootPoly x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry -- U = {x | ∀ i, |64 x i - τ i| < min ε 1}; scale_mirror

end Mirror
