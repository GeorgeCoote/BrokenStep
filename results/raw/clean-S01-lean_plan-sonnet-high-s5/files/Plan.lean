import Mathlib

open MeasureTheory Set Polynomial Filter Topology
open scoped Nat

noncomputable section
namespace MirrorPlan

/-! ## 0. Definitions -/

/-- `u_+^k = max(u,0)^k` for `k ≥ 1`, and `u_+^0 = 1_{u>0}`. -/
def plusPow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The monic polynomial `ω(x) = ∏ (x - xᵢ)`. -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `−T < x₁ < ⋯ < xₙ < T`. -/
def IsRoots {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Ioo (-T) T

/-- `Ω ∈ W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]`, with absolutely continuous `(n-1)`-st derivative. -/
structure IsW {n : ℕ} (T : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc (-T) T)) (-T) T

/-- Mirror of `ω` (monic, roots `x`) on `[-T,T]`: conditions (1.1) and (1.2) of the paper.
`iteratedDerivWithin n Ω (Icc (-T) T)` is the a.e.-defined `n`-th derivative. -/
structure IsMirror {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop extends IsW (n := n) T Ω where
  bdry_left  : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0
  bdry_right : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) T = 0
  sign_ge1 : ∀ s, 1 ≤ s → s ≤ n → ∀ y ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) y *
        (derivative^[s] (omega x)).eval y
  sign_ae0 : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-T) T) y * (omega x).eval y

/-- "Ω is the zero function" only matters on `[-T,T]`. -/
def VanishesOn (T : ℝ) (Ω : ℝ → ℝ) : Prop := ∀ y ∈ Icc (-T) T, Ω y = 0

/-- The space `S_ω` of (2.1): `P_{n-1}` plus the truncated powers `(c-x)_+^{s-1}`, `ω^{(s)}(c)=0`. -/
def Sω {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun t => t ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] (omega x)).eval c = 0 ∧
            f = fun t => plusPow (s - 1) (c - t)})

/-- Certificate: `Φ ∈ S_ω` with `Φ ω > 0` off a finite set of `[-T,T]`. -/
def IsCertificate {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω x ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * (omega x).eval t

/-! ## 1. Standard facts (Rolle / interlacing), to be proved from Mathlib or axiomatised -/

/-- Zeros of `ω^{(s)}` are simple, `n - s` many, interlacing.  `z s i` is the `i`-th zero of `ω^{(s)}`. -/
theorem rolle_interlacing {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    ∃ z : ℕ → ℕ → ℝ,
      (∀ i : Fin n, z 0 i = x i) ∧
      (∀ s, s < n → ∀ i, i + 1 < n - s → z s i < z s (i + 1)) ∧
      (∀ s, s < n → ∀ i, i + 1 < n - s → z s i < z (s + 1) i ∧ z (s + 1) i < z s (i + 1)) ∧
      (∀ s, s < n → ∀ c, (derivative^[s] (omega x)).eval c = 0 ↔ ∃ i < n - s, z s i = c) ∧
      (∀ s, s < n → ∀ i < n - s, (derivative^[s + 1] (omega x)).eval (z s i) ≠ 0) := by
  sorry

/-! ## 2. Linear conditions and certificates -/

/-- Prop 2.1. -/
theorem prop_2_1 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : IsRoots 1 x) {Ω : ℝ → ℝ}
    (hW : IsW (n := n) 1 Ω)
    (hb₁ : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0)
    (hb₂ : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror 1 x Ω ↔
      ((∀ᵐ y ∂(volume.restrict (Icc (-1 : ℝ) 1)),
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc (-1) 1) y * (omega x).eval y) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1 : ℝ) 1,
          (derivative^[s] (omega x)).eval c = 0 → iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := by
  sorry

/-- Identity (2.2) (Taylor with integral remainder; `Mathlib.Analysis.Calculus.Taylor`,
`taylor_integral_remainder_of_absolutelyContinuous`). -/
theorem taylor_identity {n : ℕ} {T : ℝ} (hT : 0 < T) {Ω : ℝ → ℝ} (hW : IsW (n := n) T Ω)
    (hb : ∀ j < n, iteratedDerivWithin j Ω (Icc (-T) T) (-T) = 0)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc (-T) T) :
    ∫ y in (-T)..T, plusPow (s - 1) (c - y) * iteratedDerivWithin n Ω (Icc (-T) T) y
      = ((s - 1)! : ℝ) * iteratedDerivWithin (n - s) Ω (Icc (-T) T) c := by
  sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : IsRoots 1 x) {Ω : ℝ → ℝ}
    (hΩ : IsMirror 1 x Ω) (Φ : ℝ → ℝ) (hΦ : Φ ∈ Sω x) :
    ∫ y in (-1 : ℝ)..1, Φ y * iteratedDerivWithin n Ω (Icc (-1) 1) y = 0 := by
  sorry

/-- Cor 2.3 (on `[-T,T]`, `T>0`; the `T=1` case is the paper's statement). -/
theorem cor_2_3 {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} (hx : IsRoots T x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate T x Φ) {Ω : ℝ → ℝ} (hΩ : IsMirror T x Ω) :
    VanishesOn T Ω := by
  sorry

/-- Scaling `[-1,1] ↔ [-T,T]`: `ω_T(t) = T^n ω(t/T)` has roots `T xᵢ`. -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) (Ω : ℝ → ℝ) :
    IsMirror 1 x Ω ↔ IsMirror T (T • x) (fun t => Ω (t / T)) := by
  sorry

/-- Reflection `x ↦ -x` (used to assume `x₂ ≥ μ` in degree 3). -/
theorem mirror_reflect {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) (T : ℝ) :
    IsMirror T x Ω ↔ IsMirror T (fun i => - x (Fin.rev i)) (fun t => Ω (-t)) := by
  sorry

/-- Converse of `taylor_identity`: build a mirror from its top derivative `u ∈ L¹`
satisfying the moment conditions `∫ (T-y)^k u = 0` (`k<n`):
`Ω(x) = ∫_{-T}^x (x-y)^{n-1}/(n-1)! u(y) dy`. -/
def primitive (n : ℕ) (T : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-T)..t, (t - y) ^ (n - 1) / ((n - 1)! : ℝ) * u y

theorem isW_primitive {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume (-T) T) : IsW (n := n) T (primitive n T u) := by
  sorry

theorem primitive_deriv_ae {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume (-T) T) :
    ∀ᵐ y ∂(volume.restrict (Icc (-T) T)),
      iteratedDerivWithin n (primitive n T u) (Icc (-T) T) y = u y := by
  sorry

/-! ## 3. Degrees 1, 2, 3 -/

/-- Hat function `H_{a,b,c}`. -/
def hat (a b c : ℝ) (t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

theorem integral_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry

theorem integral_x_hat {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

theorem deg1 {x : Fin 1 → ℝ} (hx : IsRoots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ¬ VanishesOn 1 Ω := by sorry
theorem deg2 {x : Fin 2 → ℝ} (hx : IsRoots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ¬ VanishesOn 1 Ω := by sorry

/-- Degree 3, after reflection assume `x₂ ≥ μ`: the existence of the Lipschitz `v = Ω''`. -/
theorem deg3_aux {x : Fin 3 → ℝ} (hx : IsRoots 1 x) (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ v ≠ 0 ∧
      -- (3.3)/(3.4) (with m₁ m₂ the zeros of ω'), and the monotonicity pattern
      True := by sorry

/-- Key IVT step: `M(B) = ∫ k B` is affine, positive at `B'`, negative at `B''`. -/
theorem deg3_ivt {k B' B'' : ℝ → ℝ} {m₁ m₂ : ℝ}
    (hB' : 0 < ∫ t in m₁..m₂, k t * B' t) (hB'' : ∫ t in m₁..m₂, k t * B'' t < 0) :
    ∃ l ∈ Icc (0 : ℝ) 1, ∫ t in m₁..m₂, k t * (l • B' + (1 - l) • B'') t = 0 := by sorry

theorem deg3 {x : Fin 3 → ℝ} (hx : IsRoots 1 x) : ∃ Ω, IsMirror 1 x Ω ∧ ¬ VanishesOn 1 Ω := by sorry

/-- Theorem 1.1(a). -/
theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ} (hx : IsRoots 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ¬ VanishesOn 1 Ω := by
  sorry

/-! ## 4. The degree-four certificate -/

def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Φ0 (t : ℝ) : ℝ :=
  q t + 1440 * plusPow 1 (21 - t) - κ * plusPow 1 (-21 - t) + 249 * plusPow 2 (-t)

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def ω0 (t : ℝ) : ℝ := (t + 61) * (t - 11) * (t - 15) * (t - 35)

/-- For a quartic: `ω'''=24(t-μ)`, `ω'' = 12((t-μ)²-σ²)`. -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem omega_deriv3 (y : Fin 4 → ℝ) (t : ℝ) :
    ((derivative^[3]) (omega y)).eval t = 24 * (t - mu y) := by sorry
theorem omega_deriv2 (y : Fin 4 → ℝ) (t : ℝ) :
    ((derivative^[2]) (omega y)).eval t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := by sorry
theorem mu_sigma_tau : mu τ = 0 ∧ sigma τ = 21 := by sorry

/-- (4.2): `S_ω ∋ (μ+σ-t)_+, (μ-σ-t)_+, (μ-t)_+^2`, and `P_3 ⊆ S_ω`. -/
theorem mem_Sω_of_quartic (y : Fin 4 → ℝ) (hσ : 0 < sigma y) :
    (fun t => plusPow 1 (mu y + sigma y - t)) ∈ Sω y ∧
    (fun t => plusPow 1 (mu y - sigma y - t)) ∈ Sω y ∧
    (fun t => plusPow 2 (mu y - t)) ∈ Sω y ∧
    (∀ k < 4, (fun t : ℝ => t ^ k) ∈ Sω y) := by sorry

/-- Prop 4.1 (piecewise expansion (4.4) by `norm_num`/`ring`; positivity by `nlinarith`/convexity). -/
theorem Φ0_pos {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64) (h : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Φ0 t * ω0 t := by sorry

theorem Φ0_deriv_roots :
    deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 := by sorry
theorem ω0_deriv_roots :
    deriv ω0 (-61) = -525312 ∧ deriv ω0 11 = 6912 ∧ deriv ω0 15 = -6080 ∧ deriv ω0 35 = 46080 := by sorry

/-- The single point of Foucart. -/
theorem foucart_point : IsCertificate 64 τ Φ0 := by sorry

/-! ## 5. Stability -/

def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * plusPow 1 (mu y + sigma y - t) - κ * plusPow 1 (mu y - sigma y - t)
      + 249 * plusPow 2 (mu y - t)

/-- Lagrange interpolant `p_y ∈ P_3` with `p_y(yᵢ) = Ψ_y(yᵢ)`. -/
def corr (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))

def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (corr y).eval t

theorem Φy_mem (y : Fin 4 → ℝ) (hy : IsRoots 64 y) (hσ : 0 < sigma y) (hinj : Function.Injective y) :
    Φy y ∈ Sω y := by sorry

/-- `(y,t) ↦ Φ_y(t) ω_y(t)` is jointly continuous; `Φ_y → Φ0` locally uniformly. -/
theorem continuous_Φy_prod : Continuous (fun p : (Fin 4 → ℝ) × ℝ => Φy p.1 p.2 * (omega p.1).eval p.2) := by
  sorry

/-- Away from the roots: compactness (`IsCompact.eventually_forall_of_forall_eventually`). -/
theorem away_from_roots (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 τ, ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, δ ≤ |t - τ i|) → 0 < Φy y t * (omega y).eval t := by
  sorry

/-- Near a root `tᵢ`: write `Φ_y = (t-yᵢ)A_y`, `ω_y = (t-yᵢ)B_y` (or use MVT) with `A_y B_y → Φ0'(tᵢ)ω0'(tᵢ) > 0`. -/
theorem near_roots : ∃ δ > 0, ∀ᶠ y in 𝓝 τ, ∀ i, ∀ t ∈ Icc (τ i - δ) (τ i + δ), t ≠ y i →
    0 < Φy y t * (omega y).eval t := by sorry

/-- Prop 5.1 in `Filter` form. -/
theorem prop_5_1 : ∀ᶠ y in 𝓝 τ, ∀ Ω, IsMirror 64 y Ω → VanishesOn 64 Ω := by sorry

/-- Theorem 1.1(b). -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
      (∀ x ∈ U, IsRoots 1 x) ∧
      (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 1 x Ω → VanishesOn 1 Ω := by sorry

end MirrorPlan
