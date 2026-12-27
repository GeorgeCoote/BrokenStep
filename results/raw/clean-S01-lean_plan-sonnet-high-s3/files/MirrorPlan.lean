import Mathlib

open Polynomial MeasureTheory Set Filter Topology

noncomputable section
namespace Mirror

/-! ## 0. Basic definitions -/

/-- `ω(X) = ∏ (X - xᵢ)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `-T < x₁ < ⋯ < xₙ < T`. -/
structure Roots (n : ℕ) (T : ℝ) (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  gt : ∀ i, -T < x i
  lt : ∀ i, x i < T

/-- `s`-th derivative of a polynomial, as a polynomial. -/
abbrev dpoly (s : ℕ) (ω : ℝ[X]) : ℝ[X] := (derivative (R := ℝ))^[s] ω

/-- `k`-th derivative on `[-T,T]` (one–sided at the endpoints). -/
abbrev D (T : ℝ) (k : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc (-T) T)

/-- `Ω ∈ W^{n,1}(-T,T)`: `C^{n-1}` on `[-T,T]` with absolutely continuous `(n-1)`-st derivative. -/
def InW (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc (-T) T) ∧
  AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

/-- (1.1) -/
def Bdry (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0

/-- (1.2): all `x ∈ [-T,T]` if `s ≥ 1`, almost all `x` if `s = 0`. -/
def SignCond (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  (∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-T) T,
      0 ≤ (-1) ^ (n - s) * D T (n - s) Ω x * (dpoly s ω).eval x) ∧
  (∀ᵐ x ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1) ^ n * D T n Ω x * ω.eval x)

/-- A mirror of `ω` on `[-T,T]`. -/
def IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  InW n T Ω ∧ Bdry n T Ω ∧ SignCond n T ω Ω

/-- `u₊ᵏ` with the convention `u₊⁰ = 1_{u>0}`. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1). -/
def Sω (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t} ∪
     {f | ∃ (s : ℕ) (c : ℝ), 1 ≤ s ∧ s ≤ n - 1 ∧ (dpoly s ω).eval c = 0 ∧
            f = fun x => tpow (s - 1) (c - x)})

/-- A certificate: `Φ ∈ S_ω` and `Φ ω > 0` except at finitely many points of `[-T,T]`. -/
def IsCertificate (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sω n ω ∧ {x ∈ Icc (-T) T | ¬ 0 < Φ x * ω.eval x}.Finite

/-! ## 1. Real-rootedness of derivatives (Rolle) -/

/-- Every `ω^{(s)}` (`s ≤ n`) has exactly `n - s` roots, all simple and in `(-T,T)`. -/
theorem dpoly_roots {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Roots n T x) (s : ℕ) (hs : s ≤ n) :
    Multiset.card (dpoly s (rootPoly x)).roots = n - s ∧
    (dpoly s (rootPoly x)).roots.Nodup ∧
    ∀ r ∈ (dpoly s (rootPoly x)).roots, -T < r ∧ r < T := by
  sorry

/-- zeros of `ω^{(s)}` are simple (`s < n`): `ω^{(s+1)}(r) ≠ 0`. -/
theorem dpoly_simple {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : Roots n T x) {s : ℕ} (hs : s < n)
    {r : ℝ} (hr : (dpoly s (rootPoly x)).eval r = 0) : (dpoly (s + 1) (rootPoly x)).eval r ≠ 0 := by
  sorry

/-- Interlacing: between two consecutive zeros of `p` lies exactly one zero of `p'`;
this is what is used in the induction of Proposition 2.1. -/
theorem interlace (p : ℝ[X]) (m : ℕ) (z : Fin (m + 1) → ℝ) (hz : StrictMono z)
    (hp : p.roots = Finset.univ.val.map z) (hdeg : p.natDegree = m + 1) :
    ∃ c : Fin m → ℝ, StrictMono c ∧ (derivative p).roots = Finset.univ.val.map c ∧
      ∀ i : Fin m, z i.castSucc < c i ∧ c i < z i.succ := by
  sorry

/-! ## 2. Linear conditions and certificates -/

/-- Proposition 2.1. -/
theorem mirror_iff {n : ℕ} {T : ℝ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Roots n T x)
    {Ω : ℝ → ℝ} (hW : InW n T Ω) (hB : Bdry n T Ω) :
    SignCond n T (rootPoly x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-T) T)),
          0 ≤ (-1) ^ n * D T n Ω t * (rootPoly x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (dpoly s (rootPoly x)).eval c = 0 → D T (n - s) Ω c = 0) := by
  sorry

/-- Taylor formula (2.2): for `Ω ∈ W^{n,1}` with `Ω^{(j)}(-T)=0`, `1 ≤ s ≤ n`, `c ∈ [-T,T]`. -/
theorem taylor_moment {n : ℕ} {T : ℝ} (hT : 0 < T) {Ω : ℝ → ℝ} (hW : InW n T Ω)
    (hL : ∀ j < n, D T j Ω (-T) = 0) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {c : ℝ}
    (hc : c ∈ Icc (-T) T) :
    ∫ y in (-T)..T, tpow (s - 1) (c - y) * D T n Ω y = (s - 1).factorial * D T (n - s) Ω c := by
  sorry

/-- Elements of `S_ω` are bounded and measurable on `[-T,T]` (needed for integrability). -/
theorem Sω_bdd_meas (n : ℕ) (ω : ℝ[X]) (T : ℝ) {Φ : ℝ → ℝ} (h : Φ ∈ Sω n ω) :
    Measurable Φ ∧ ∃ C, ∀ x ∈ Icc (-T) T, |Φ x| ≤ C := by
  sorry

/-- Lemma 2.2. -/
theorem mirror_orthogonal {n : ℕ} {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Roots n T x) {Ω : ℝ → ℝ} (hΩ : IsMirror n T (rootPoly x) Ω) {Φ : ℝ → ℝ}
    (hΦ : Φ ∈ Sω n (rootPoly x)) : ∫ y in (-T)..T, Φ y * D T n Ω y = 0 := by
  sorry

/-- If `D T n Ω = 0` a.e. and `Ω` satisfies (1.1)-left then `Ω = 0` on `[-T,T]`. -/
theorem eq_zero_of_top_deriv_ae_zero {n : ℕ} {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) {Ω : ℝ → ℝ}
    (hW : InW n T Ω) (hL : ∀ j < n, D T j Ω (-T) = 0)
    (h0 : ∀ᵐ y ∂(volume.restrict (Icc (-T) T)), D T n Ω y = 0) : ∀ y ∈ Icc (-T) T, Ω y = 0 := by
  sorry

/-- Corollary 2.3. -/
theorem no_mirror_of_certificate {n : ℕ} {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Roots n T x) {Φ : ℝ → ℝ} (hΦ : IsCertificate n T (rootPoly x) Φ)
    {Ω : ℝ → ℝ} (hΩ : IsMirror n T (rootPoly x) Ω) : ∀ y ∈ Icc (-T) T, Ω y = 0 := by
  sorry

/-- Rescaling of certificates (replaces the rescaling of mirrors in the paper's introduction). -/
theorem IsCertificate.scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {Φ : ℝ → ℝ}
    (h : IsCertificate n T (rootPoly x) Φ) :
    IsCertificate n 1 (rootPoly (fun i => x i / T)) (fun t => Φ (T * t)) := by
  sorry

/-! ## 3. Degrees ≤ 3 -/

/-- `m`-fold primitive based at `-T`: `prim T 0 g = g`, `prim T (k+1) g x = ∫_{-T}^x prim T k g`. -/
def prim (T : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | k + 1, g => fun x => ∫ y in (-T)..x, prim T k g y

/-- The primitive of an AC function vanishing at `-T` is a function in `W^{n,1}` whose
`(n-1-k)`-th derivative is `prim k g`. -/
theorem prim_spec {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g (-T) T) (hg0 : g (-T) = 0) :
    InW n T (prim T (n - 1) g) ∧ (∀ j < n, D T j (prim T (n - 1) g) (-T) = 0) ∧
    ∀ k ≤ n - 1, ∀ y ∈ Icc (-T) T, D T (n - 1 - k) (prim T (n - 1) g) y = prim T k g y := by
  sorry

/-- Hat function. -/
def hat (a b c : ℝ) (x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

theorem integral_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, hat a b c x = (c - a) / 2 := by sorry

theorem integral_mul_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry

/-- Degree 1,2: explicit `Ω`. -/
theorem exists_mirror_one {T : ℝ} (hT : 0 < T) {x : Fin 1 → ℝ} (hx : Roots 1 T x) :
    ∃ Ω, IsMirror 1 T (rootPoly x) Ω ∧ ∃ t ∈ Icc (-T) T, Ω t ≠ 0 := by sorry

theorem exists_mirror_two {T : ℝ} (hT : 0 < T) {x : Fin 2 → ℝ} (hx : Roots 2 T x) :
    ∃ Ω, IsMirror 2 T (rootPoly x) Ω ∧ ∃ t ∈ Icc (-T) T, Ω t ≠ 0 := by sorry

/-- Data `v = Ω''` in the degree-3 construction, conditions (3.3), (3.4) + monotonicity. -/
structure DegThreeV (x1 x2 x3 m1 m2 μ : ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K : NNReal, LipschitzWith K v
  zeros : v (-1) = 0 ∧ v m1 = 0 ∧ v m2 = 0 ∧ v 1 = 0
  mom1 : ∫ y in (-1)..μ, v y = 0
  mom2 : ∫ y in μ..1, v y = 0
  mom3 : ∫ y in (-1)..1, (y - μ) * v y = 0
  mono1 : MonotoneOn v (Icc (-1) x1)
  anti2 : AntitoneOn v (Icc x1 x2)
  mono3 : MonotoneOn v (Icc x2 x3)
  anti4 : AntitoneOn v (Icc x3 1)
  ne : ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0

/-- Case `x₂ ≥ μ` of the degree-3 construction (hats `B₁`, `B₃`, the convex set `𝓑`, the
affine functional `M`, intermediate value theorem on a segment). -/
theorem exists_v {x1 x2 x3 m1 m2 μ : ℝ} (h1 : -1 < x1) (h12 : x1 < m1) (h2 : m1 < x2)
    (h3 : x2 < m2) (h4 : m2 < x3) (h5 : x3 < 1) (hμ : μ = (x1 + x2 + x3) / 3)
    (hm : μ = (m1 + m2) / 2) (hx2 : μ ≤ x2) : ∃ v, DegThreeV x1 x2 x3 m1 m2 μ v := by sorry

/-- Reflection at the level of `v`: replaces the reflection of mirrors in the paper. -/
theorem DegThreeV.reflect {x1 x2 x3 m1 m2 μ : ℝ} {v : ℝ → ℝ}
    (h : DegThreeV (-x3) (-x2) (-x1) (-m2) (-m1) (-μ) v) :
    DegThreeV x1 x2 x3 m1 m2 μ (fun t => v (-t)) := by sorry

/-- From `v` to a mirror: `Ω = prim 2 v`, verified through Proposition 2.1 (⇐). -/
theorem mirror_of_v {x : Fin 3 → ℝ} (hx : Roots 3 1 x) {m1 m2 : ℝ}
    (hm1 : (dpoly 1 (rootPoly x)).eval m1 = 0) (hm2 : (dpoly 1 (rootPoly x)).eval m2 = 0)
    (hlt : m1 < m2) {v : ℝ → ℝ}
    (hv : DegThreeV (x 0) (x 1) (x 2) m1 m2 ((x 0 + x 1 + x 2) / 3) v) :
    ∃ Ω, IsMirror 3 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by sorry

theorem exists_mirror_three {x : Fin 3 → ℝ} (hx : Roots 3 1 x) :
    ∃ Ω, IsMirror 3 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by sorry

/-- **Theorem 1.1 (a)**. -/
theorem theorem_1_1a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ} (hx : Roots n 1 x) :
    ∃ Ω, IsMirror n 1 (rootPoly x) Ω ∧ ∃ t ∈ Icc (-1 : ℝ) 1, Ω t ≠ 0 := by sorry

/-! ## 4. The certificate in degree four -/

def κ : ℝ := 171393 / 40
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def ω0 : ℝ[X] := rootPoly τ

def Φ0 (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * max (21 - t) 0 - κ * max (-21 - t) 0 + 249 * (max (-t) 0) ^ 2

/-- (4.1) for a general quartic. -/
def μ4 (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σ4 (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ4 y) ^ 2) / 12)

theorem dpoly3_eval (y : Fin 4 → ℝ) (t : ℝ) : (dpoly 3 (rootPoly y)).eval t = 24 * (t - μ4 y) := by
  sorry
theorem dpoly2_eval (y : Fin 4 → ℝ) (t : ℝ) :
    (dpoly 2 (rootPoly y)).eval t = 12 * ((t - μ4 y) ^ 2 - σ4 y ^ 2) := by
  sorry

/-- (4.2): the three truncated powers belong to `S_ω`. -/
theorem trunc_mem_Sω (y : Fin 4 → ℝ) :
    (fun t => max (μ4 y + σ4 y - t) 0) ∈ Sω 4 (rootPoly y) ∧
    (fun t => max (μ4 y - σ4 y - t) 0) ∈ Sω 4 (rootPoly y) ∧
    (fun t => (max (μ4 y - t) 0) ^ 2) ∈ Sω 4 (rootPoly y) := by
  sorry

theorem μσ_tau : μ4 τ = 0 ∧ σ4 τ = 21 := by sorry

/-- Proposition 4.1. -/
theorem Φ0_mem : Φ0 ∈ Sω 4 ω0 := by sorry
theorem Φ0_pos : ∀ t ∈ Icc (-64 : ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ0 t * ω0.eval t := by sorry
theorem Φ0_certificate : IsCertificate 4 64 ω0 Φ0 := by sorry

/-- (4.5) -/
theorem Φ0_deriv_tau :
    deriv Φ0 (-61) = -7887 / 40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 := by
  sorry
theorem ω0_deriv_tau :
    (derivative ω0).eval (-61) = -525312 ∧ (derivative ω0).eval 11 = 6912 ∧
    (derivative ω0).eval 15 = -6080 ∧ (derivative ω0).eval 35 = 46080 := by sorry

/-! ## 5. Stability -/

def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * max (μ4 y + σ4 y - t) 0 - κ * max (μ4 y - σ4 y - t) 0
    + 249 * (max (μ4 y - t) 0) ^ 2

/-- cubic correcting `Ψ y` at the four nodes (Lagrange interpolation). -/
def corr (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))

def Φy (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (corr y).eval t

theorem Φy_mem {y : Fin 4 → ℝ} (hy : StrictMono y) : Φy y ∈ Sω 4 (rootPoly y) := by sorry
theorem Φy_zero {y : Fin 4 → ℝ} (hy : StrictMono y) (i : Fin 4) : Φy y (y i) = 0 := by sorry

/-- joint continuity of `(y,t) ↦ Φy y t` near `τ × ℝ`, plus `Φy τ = Φ0`. -/
theorem Φy_tau : Φy τ = Φ0 := by sorry
theorem continuousAt_Φy (t : ℝ) : ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => Φy p.1 p.2) (τ, t) := by
  sorry

/-- Near `tᵢ` (and away from `-21,0,21`), `Φy y` is a cubic with coefficients depending
continuously on `y`, so `∂ₜ Φy` is jointly continuous at `(τ,t)` for `t ∈ [tᵢ-1,tᵢ+1]`. -/
theorem continuousAt_dΦy (i : Fin 4) {t : ℝ} (ht : |t - τ i| ≤ 1) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => deriv (Φy p.1) p.2) (τ, t) := by sorry

/-- Same-sign monotonicity trick on `Jᵢ`. -/
theorem prod_pos_of_monotone {f g : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {c : ℝ} (hc : c ∈ J)
    (hf0 : f c = 0) (hg0 : g c = 0)
    (hf : ∀ t ∈ J, HasDerivAt f (deriv f t) t) (hg : ∀ t ∈ J, HasDerivAt g (deriv g t) t)
    (hfg : ∀ t ∈ J, 0 < deriv f t * deriv g t) : ∀ t ∈ J, t ≠ c → 0 < f t * g t := by sorry

/-- Proposition 5.1 (filter form). -/
theorem eventually_certificate :
    ∀ᶠ y in 𝓝 τ, IsCertificate 4 64 (rootPoly y) (Φy y) := by sorry

/-- **Theorem 1.1 (b)**. -/
theorem theorem_1_1b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (fun i => τ i / 64) ∈ U ∧
      (∀ x ∈ U, Roots 4 1 x) ∧
      ∀ x ∈ U, ∀ Ω, IsMirror 4 1 (rootPoly x) Ω → ∀ t ∈ Icc (-1 : ℝ) 1, Ω t = 0 := by
  sorry

example : (fun i => τ i / 64) = ![-61/64, 11/64, 15/64, 35/64] := by
  ext i; fin_cases i <;> simp [τ] <;> norm_num

end Mirror
