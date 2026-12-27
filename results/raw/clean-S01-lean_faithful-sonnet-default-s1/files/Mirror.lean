import Mathlib

open MeasureTheory Polynomial Set Filter Topology
open scoped Nat

noncomputable section
namespace Mirror

/-! ## Basic definitions (§1) -/

/-- `ω(x) = ∏ (x - xᵢ)`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Roots strictly increasing inside `(-T,T)`. -/
def Admissible {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `W^{n,1}(-T,T)`: `C^{n-1}` with absolutely continuous `(n-1)`-st derivative. -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- `ω^{(s)}(x)`. -/
def dω (ω : ℝ[X]) (s : ℕ) (x : ℝ) : ℝ := (derivative^[s] ω).eval x

/-- A mirror of `ω` on `[-T,T]`: conditions (1.1), (1.2). -/
def IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  InW n T Ω ∧
  (∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0 ∧
            iteratedDerivWithin j Ω (Icc (-T) T) T = 0) ∧
  (∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
      0 ≤ (-1) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) y * dω ω s y) ∧
  (∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
      0 ≤ (-1) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) y * dω ω 0 y)

/-! ## §1 scaling and §3 reflection -/

/-- rescaling `t ↦ Tⁿ ω(t/T)`; for monic `ω` of roots `xᵢ` this is `omega (T • x)`. -/
lemma omega_smul {n : ℕ} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (t : ℝ) :
    (omega (fun i => T * x i)).eval t = T ^ n * (omega x).eval (t / T) := by
  sorry

lemma isMirror_scale {n : ℕ} (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror n 1 (omega x) Ω ↔
      IsMirror n T (omega (fun i => T * x i)) (fun t => Ω (t / T)) := by
  sorry

/-- reflection: `x ↦ Ω(-x)` is a mirror of `-ω(-x)`; roots `-x_{n-1-i}`. -/
lemma isMirror_reflect {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) (h : IsMirror n 1 (omega x) Ω) :
    IsMirror n 1 (omega (fun i => - x (Fin.rev i))) (fun t => Ω (-t)) := by
  sorry

/-! ## §2 Linear conditions and certificates -/

/-- Rolle: for `s < n`, `ω^{(s)}` has `n-s` simple roots in `(-1,1)`, interlacing those of
`ω^{(s+1)}`.  (Basic Mathlib: `Polynomial.card_roots_le_derivative`, etc.) -/
lemma rolle_roots {n : ℕ} {x : Fin n → ℝ} (hx : Admissible 1 x) {s : ℕ} (hs : s < n) :
    (derivative^[s] (omega x)).roots.card = n - s ∧ (derivative^[s] (omega x)).roots.Nodup ∧
    ∀ c ∈ (derivative^[s] (omega x)).roots, c ∈ Ioo (-1 : ℝ) 1 := by
  sorry

/-- between consecutive zeros of `ω^{(s)}` lies exactly one zero of `ω^{(s+1)}`; and
between consecutive zeros `c_{i-1}<c_i` of `ω^{(s+1)}` (with `±1` added) lies exactly one zero of
`ω^{(s)}`. -/
lemma rolle_interlace {n : ℕ} {x : Fin n → ℝ} (hx : Admissible 1 x) {s : ℕ} (hs : s < n)
    {a b : ℝ} (hab : a < b) (ha : dω (omega x) s a = 0) (hb : dω (omega x) s b = 0)
    (hno : ∀ c ∈ Ioo a b, dω (omega x) s c ≠ 0) :
    ∃! c, c ∈ Ioo a b ∧ dω (omega x) (s + 1) c = 0 := by
  sorry

lemma rolle_interlace' {n : ℕ} {x : Fin n → ℝ} (hx : Admissible 1 x) {s : ℕ} (hs : s + 1 < n)
    {a b : ℝ} (hab : a < b) (hcons : (a = -1 ∨ dω (omega x) (s + 1) a = 0))
    (hcons' : (b = 1 ∨ dω (omega x) (s + 1) b = 0))
    (hno : ∀ c ∈ Ioo a b, dω (omega x) (s + 1) c ≠ 0) :
    ∃! z, z ∈ Ioo a b ∧ dω (omega x) s z = 0 := by
  sorry

/-- **Proposition 2.1.** -/
theorem prop_2_1 {n : ℕ} {x : Fin n → ℝ} (hx : Admissible 1 x) {Ω : ℝ → ℝ}
    (hW : InW n 1 Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
                   iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror n 1 (omega x) Ω ↔
      (∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) y * (omega x).eval y) ∧
      (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, dω (omega x) s c = 0 →
          iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := by
  sorry

/-- truncated powers: `u₊^k`, with `u₊^0 = 1_{u>0}`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if k = 0 then (if 0 < u then 1 else 0) else (max u 0) ^ k

/-- The space `S_ω` of (2.1). -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ k < n, f = fun t => t ^ k} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dω ω s c = 0 ∧ f = fun t => tpow (s - 1) (c - t)})

/-- Taylor formula (2.2), from `taylor_integral_remainder_of_absolutelyContinuous`. -/
lemma taylor_2_2 {n : ℕ} {Ω : ℝ → ℝ} (hW : InW n 1 Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ y in Icc (-1 : ℝ) 1, tpow (s - 1) (c - y) * iteratedDerivWithin n Ω (Icc (-1) 1) y
      = (s - 1)! * iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c := by
  sorry

/-- **Lemma 2.2.** -/
theorem lemma_2_2 {n : ℕ} {x : Fin n → ℝ} (hx : Admissible 1 x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror n 1 (omega x) Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ Sω n (omega x)) :
    ∫ y in Icc (-1 : ℝ) 1, Φ y * iteratedDerivWithin n Ω (Icc (-1) 1) y = 0 := by
  sorry

/-- A certificate: `Φ ∈ S_ω`, `Φ ω > 0` off a finite set. -/
def IsCertificate (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n ω ∧ ∃ F : Finset ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, y ∉ F → 0 < Φ y * ω.eval y

/-- **Corollary 2.3.** -/
theorem cor_2_3 {n : ℕ} {x : Fin n → ℝ} (hx : Admissible 1 x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n (omega x) Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror n 1 (omega x) Ω) :
    ∀ y ∈ Icc (-1 : ℝ) 1, Ω y = 0 := by
  sorry

/-! ## §3 Part (a) -/

/-- hat function `H_{a,b,c}`. -/
def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

lemma integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry

lemma integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

lemma deg1 (x : Fin 1 → ℝ) (hx : Admissible 1 x) : ∃ Ω, IsMirror 1 1 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by
  sorry   -- Ω = hat (-1) (x 0) 1

lemma deg2 (x : Fin 2 → ℝ) (hx : Admissible 1 x) : ∃ Ω, IsMirror 2 1 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by
  sorry   -- u = 2(μ+1)⁻¹ H_{-1,x1,μ} - 2(1-μ)⁻¹ H_{μ,x2,1}, Ω = ∫ u

/-- Degree 3, the sufficient condition on `v = Ω''` (3.3)–(3.4) plus monotonicity. -/
structure Deg3Data (x : Fin 3 → ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K v
  -- (3.3): vanishing at -1, m1, m2, 1, with m1,2 = μ ∓ σ zeros of ω'
  vz : ∀ m, dω (omega x) 1 m = 0 → v m = 0
  vz' : v (-1) = 0 ∧ v 1 = 0
  -- (3.4)
  int1 : ∫ y in Icc (-1 : ℝ) ((x 0 + x 1 + x 2) / 3), v y = 0
  int2 : ∫ y in Icc ((x 0 + x 1 + x 2) / 3) 1, v y = 0
  int3 : ∫ y in Icc (-1 : ℝ) 1, (y - (x 0 + x 1 + x 2) / 3) * v y = 0
  -- monotonicity
  m1 : MonotoneOn v (Icc (-1) (x 0))
  m2 : AntitoneOn v (Icc (x 0) (x 1))
  m3 : MonotoneOn v (Icc (x 1) (x 2))
  m4 : AntitoneOn v (Icc (x 2) 1)

lemma deg3_mirror_of_v (x : Fin 3 → ℝ) (hx : Admissible 1 x) (v : ℝ → ℝ) (hv : Deg3Data x v)
    (hne : ∃ y, v y ≠ 0) :
    ∃ Ω, IsMirror 3 1 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by
  sorry   -- Ω(x) = ∫_{-1}^x (x-y) v(y) dy

/-- Convexity/intermediate value step: the affine functional `M` on the convex set `𝓑`. -/
lemma deg3_exists_v (x : Fin 3 → ℝ) (hx : Admissible 1 x)
    (h32 : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v, Deg3Data x v ∧ ∃ y, v y ≠ 0 := by
  sorry

/-- **Theorem 1.1(a)**. -/
theorem theorem_1_1_a (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror n 1 (omega x) Ω ∧ ∃ y, Ω y ≠ 0 := by
  sorry

/-! ## §4 The certificate in degree 4 -/

/-- on `I = [-64,64]`, variable `t`; `ω₀(t) = (t+61)(t-11)(t-15)(t-35)`. -/
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

lemma omega_tau (t : ℝ) : (omega τ).eval t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by sorry

/-- (4.1): `ω'''`, `ω''` for a monic quartic. -/
def mu (y : Fin 4 → ℝ) : ℝ := (y 0 + y 1 + y 2 + y 3) / 4
def sigma (y : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (((y 0 - mu y) ^ 2 + (y 1 - mu y) ^ 2 + (y 2 - mu y) ^ 2 + (y 3 - mu y) ^ 2) / 12)

lemma d3_omega (y : Fin 4 → ℝ) (t : ℝ) : dω (omega y) 3 t = 24 * (t - mu y) := by sorry
lemma d2_omega (y : Fin 4 → ℝ) (t : ℝ) :
    dω (omega y) 2 t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := by sorry

/-- sigma > 0 when roots distinct. -/
lemma sigma_pos (y : Fin 4 → ℝ) (hy : StrictMono y) : 0 < sigma y := by sorry

/-- (4.2): the three truncated functions lie in `S_ω` (zero of `ω'''` at `μ`, of `ω''` at `μ±σ`). -/
lemma tpow_mem_Sω (y : Fin 4 → ℝ) (hy : StrictMono y) :
    (fun t => tpow 1 (mu y + sigma y - t)) ∈ Sω 4 (omega y) ∧
    (fun t => tpow 1 (mu y - sigma y - t)) ∈ Sω 4 (omega y) ∧
    (fun t => tpow 2 (mu y - t)) ∈ Sω 4 (omega y) := by
  sorry

lemma mu_sigma_tau : mu τ = 0 ∧ sigma τ = 21 := by sorry

def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- (4.3) -/
def Φ0 (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

/-- (4.4), four explicit expansions (`ring`/`norm_num` after unfolding `tpow`). -/
lemma Φ0_piece1 {t : ℝ} (h : t ≤ -21) :
    Φ0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by sorry
lemma Φ0_piece2 {t : ℝ} (h1 : -21 ≤ t) (h2 : t ≤ 0) :
    Φ0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by sorry
lemma Φ0_piece3 {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 21) :
    Φ0 t = (t - 11) * (t - 15) * (t - 77) := by sorry
lemma Φ0_piece4 {t : ℝ} (h : 21 ≤ t) : Φ0 t = (t - 35) * ((t - 34) ^ 2 + 71) := by sorry

/-- **Proposition 4.1** (positivity part; membership in `Sω` is `tpow_mem_Sω` + `q ∈ P₃`). -/
theorem prop_4_1_pos {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64) (h : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Φ0 t * (omega τ).eval t := by
  sorry

/-- derivative values (4.5) -/
lemma Φ0_deriv : deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧
    deriv Φ0 35 = 72 := by sorry
lemma omega_tau_deriv : dω (omega τ) 1 (-61) = -525312 ∧ dω (omega τ) 1 11 = 6912 ∧
    dω (omega τ) 1 15 = -6080 ∧ dω (omega τ) 1 35 = 46080 := by sorry

/-- Theorem on `I = [-64,64]` for the point τ (Foucart). Using `isMirror_scale` with T = 64. -/
theorem tau_only_zero_mirror {Ω : ℝ → ℝ} (hΩ : IsMirror 4 64 (omega τ) Ω) :
    ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by
  sorry

/-! ## §5 Stability -/

/-- (5.1) -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (mu y + sigma y - t) - κ * tpow 1 (mu y - sigma y - t)
    + 249 * tpow 2 (mu y - t)

lemma continuous_mu : Continuous mu := by sorry
lemma continuousAt_sigma_tau : ContinuousAt sigma τ := by sorry
/-- `(y,t) ↦ Ψ y t` is jointly continuous near `(τ, t)` (the `tpow 1`, `tpow 2` are continuous). -/
lemma continuousOn_Ψ : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => Ψ p.1 p.2)
    {p | StrictMono p.1} := by sorry

/-- Lagrange-correction `p_y ∈ P₃` with `p_y(y_i) = Ψ_y(y_i)`; `Φ_y = Ψ_y - p_y`. -/
def corr (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))

def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (corr y).eval t

lemma corr_degree (y : Fin 4 → ℝ) (hy : Function.Injective y) : (corr y).degree < 4 := by sorry
lemma Φy_mem (y : Fin 4 → ℝ) (hy : StrictMono y) : Φy y ∈ Sω 4 (omega y) := by sorry
lemma Φy_root (y : Fin 4 → ℝ) (hy : StrictMono y) (i : Fin 4) : Φy y (y i) = 0 := by sorry

/-- `p_y → 0` as `y → τ` (Lagrange's formula, `Ψ_y(y_i) → Φ0(t_i) = 0`), hence
uniform convergence `Φy y → Φ0` on `I`. -/
lemma Φy_tendsto_uniform :
    TendstoUniformlyOn (fun y t => Φy y t) Φ0 (𝓝 τ) (Icc (-64 : ℝ) 64) := by sorry

/-- Local step near a root: if `f, g` are `C¹` on `J = [t-δ,t+δ]`, vanish at a common
point `r ∈ J`, and `f', g'` have the same constant sign on `J`, then `f g > 0` on `J \ {r}`. -/
lemma pos_near_root {f g : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (deriv f t) t) (hg : ∀ t ∈ Icc a b, HasDerivAt g (deriv g t) t)
    (hf0 : f r = 0) (hg0 : g r = 0)
    (hs : (∀ t ∈ Icc a b, 0 < deriv f t ∧ 0 < deriv g t) ∨
          (∀ t ∈ Icc a b, deriv f t < 0 ∧ deriv g t < 0)) :
    ∀ t ∈ Icc a b, t ≠ r → 0 < f t * g t := by sorry

/-- Compactness step: positivity persists under uniform perturbation on a compact set. -/
lemma eventually_pos_on_compact {K : Set ℝ} (hK : IsCompact K) {F G : ℝ → ℝ} (hFG : ContinuousOn (fun t => F t * G t) K)
    (hpos : ∀ t ∈ K, 0 < F t * G t) {ι : Type*} {l : Filter ι} {Fy Gy : ι → ℝ → ℝ}
    (hF : TendstoUniformlyOn Fy F l K) (hG : TendstoUniformlyOn Gy G l K)
    (hFb : ContinuousOn F K) (hGb : ContinuousOn G K) :
    ∀ᶠ i in l, ∀ t ∈ K, 0 < Fy i t * Gy i t := by sorry

/-- **Proposition 5.1**: `Φy` is a certificate of `ω_y` for `y` near `τ`. -/
theorem prop_5_1_cert : ∀ᶠ y in 𝓝 τ, ∃ F : Finset ℝ, ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ F →
    0 < Φy y t * (omega y).eval t := by sorry

theorem prop_5_1 : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) → StrictMono y →
    ∀ Ω, IsMirror 4 64 (omega y) Ω → ∀ t ∈ Icc (-64 : ℝ) 64, Ω t = 0 := by sorry

/-- **Theorem 1.1(b)**. -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      (∀ x ∈ U, Admissible 1 x) ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (omega x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

end Mirror
