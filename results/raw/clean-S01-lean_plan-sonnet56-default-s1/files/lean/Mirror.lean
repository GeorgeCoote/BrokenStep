/-
Skeleton for Theorem 1.1 of "Mirroring the sign patterns of the derivatives of a
polynomial with real roots".  Check with
  cd ~/mathlib_env && lake env lean <abs path>/Mirror.lean
`sorry` marks work still to do.  No axioms are introduced.
-/
import Mathlib

open Polynomial Set MeasureTheory Filter Topology

noncomputable section

namespace Mirror

variable {n : ℕ} {a b : ℝ}

/-! ## §1  Definitions and the theorem (the trusted part) -/

/-- `ω(t) = ∏ (t - xᵢ)`. -/
def rootPoly (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `a < x₁ < ⋯ < xₙ < b`. -/
def Admissible (a b : ℝ) (x : Fin n → ℝ) : Prop := StrictMono x ∧ ∀ i, x i ∈ Ioo a b

/-- `ω⁽ˢ⁾(t)`. -/
def dω (x : Fin n → ℝ) (s : ℕ) (t : ℝ) : ℝ := (derivative^[s] (rootPoly x)).eval t

/-- `Ω⁽ᵏ⁾`, one-sided at the endpoints of `[a, b]`. -/
abbrev D (a b : ℝ) (Ω : ℝ → ℝ) (k : ℕ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc a b)

/-- `Ω ∈ W^{n,1}(a,b)`, for `n ≥ 1`: `C^{n-1}` with absolutely continuous top derivative. -/
def MemW (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b) ∧
    AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b

/-- Condition (1.1). -/
def Flat (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop := ∀ j < n, D a b Ω j a = 0 ∧ D a b Ω j b = 0

/-- Condition (1.2) at `s = 0`, i.e. condition (i) of Proposition 2.1. -/
def TopSign (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1) ^ n * D a b Ω n t * dω x 0 t

structure IsMirror (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : MemW n a b Ω
  flat : Flat n a b Ω
  top : TopSign a b x Ω
  lower : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc a b,
    0 ≤ (-1) ^ (n - s) * D a b Ω (n - s) t * dω x s t

/- "Non-zero" must be tested on `[a,b]` only: values of `Ω` outside are unconstrained. -/
def HasNonzeroMirror (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ Ω, IsMirror a b x Ω ∧ ∃ t ∈ Icc a b, Ω t ≠ 0

def OnlyZeroMirror (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ Ω, IsMirror a b x Ω → EqOn Ω 0 (Icc a b)

/-- The point (1.3). -/
def x13 : Fin 4 → ℝ := ![-61/64, 11/64, 15/64, 35/64]

/-! ## §2  Roots of the derivatives -/

def SimpleRootsIn (p : ℝ[X]) (a b : ℝ) : Prop :=
  p.roots.Nodup ∧ p.roots.card = p.natDegree ∧ ∀ r ∈ p.roots, r ∈ Ioo a b

theorem simpleRootsIn_rootPoly {x : Fin n → ℝ} (hx : Admissible a b x) :
    SimpleRootsIn (rootPoly x) a b := by sorry

theorem SimpleRootsIn.derivative {p : ℝ[X]} (hp : SimpleRootsIn p a b) :
    SimpleRootsIn p.derivative a b := by sorry

/-- Interlacing, in the form used by Proposition 2.1: every gap of `p'` (the ends `a`, `b`
included) contains a root of `p`. -/
theorem exists_root_in_gap {p : ℝ[X]} (hp : SimpleRootsIn p a b) (hd : 1 ≤ p.natDegree)
    {c d : ℝ} (hcd : c < d)
    (hc : c = a ∨ p.derivative.IsRoot c) (hd' : d = b ∨ p.derivative.IsRoot d)
    (hgap : ∀ t ∈ Ioo c d, ¬ p.derivative.IsRoot t) :
    ∃ z ∈ Ioo c d, p.IsRoot z := by sorry

/-! ## §2  Two real-variable lemmas behind Proposition 2.1 -/

theorem eq_zero_of_mul_nonneg_of_simple_root {h : ℝ → ℝ} {p : ℝ[X]} {c : ℝ}
    (hh : ContinuousAt h c) (hc : p.IsRoot c) (hc' : ¬ p.derivative.IsRoot c)
    (hs : ∀ᶠ t in 𝓝 c, 0 ≤ h t * p.eval t) : h c = 0 := by sorry

theorem nonneg_of_increasing_then_decreasing {G : ℝ → ℝ} {c z d : ℝ} (hz : z ∈ Icc c d)
    (hG : AbsolutelyContinuousOnInterval G c d) (h0 : G c = 0) (h1 : G d = 0)
    (hup : ∀ᵐ t ∂volume.restrict (Icc c z), 0 ≤ deriv G t)
    (hdown : ∀ᵐ t ∂volume.restrict (Icc z d), deriv G t ≤ 0) :
    ∀ t ∈ Icc c d, 0 ≤ G t := by sorry

/-! ## §2  Proposition 2.1, the space `S_ω`, Lemma 2.2, Corollary 2.3 -/

/-- Condition (ii) of Proposition 2.1. -/
def Interp (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, dω x s c = 0 → D a b Ω (n - s) c = 0

/-- Proposition 2.1. -/
theorem isMirror_iff (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible a b x)
    {Ω : ℝ → ℝ} (hW : MemW n a b Ω) (hF : Flat n a b Ω) :
    IsMirror a b x Ω ↔ TopSign a b x Ω ∧ Interp a b x Ω := by sorry

/-- `u₊ᵏ`, with `u₊⁰ = 1` if `u > 0` and `0` otherwise. -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

def polyFuns (n : ℕ) : Set (ℝ → ℝ) := {f | ∃ p : ℝ[X], p.natDegree < n ∧ f = fun t => p.eval t}

def truncFuns (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dω x s c = 0 ∧ f = fun t => tpow (s - 1) (c - t)}

/-- (2.1). -/
def S (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (polyFuns n ∪ truncFuns x)

/-- (2.2). -/
theorem integral_tpow_mul (hab : a < b) {Ω : ℝ → ℝ} (hW : MemW n a b Ω) (hF : Flat n a b Ω)
    {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ t in a..b, tpow (s - 1) (c - t) * D a b Ω n t = (s - 1).factorial * D a b Ω (n - s) c := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + (m + 1) := ⟨n - (m + 1), by omega⟩
  simp only [add_tsub_cancel_right]
  -- the integrand vanishes to the right of `c`
  have hcut : ∫ t in a..b, tpow m (c - t) * D a b Ω (j + (m + 1)) t
      = ∫ t in a..c, (c - t) ^ m * D a b Ω (j + (m + 1)) t := by
    have h1 : (fun t => tpow m (c - t) * D a b Ω (j + (m + 1)) t)
        = (Iio c).indicator (fun t => (c - t) ^ m * D a b Ω (j + (m + 1)) t) := by
      funext t
      by_cases h : t < c
      · simp [tpow, h]
      · simp [tpow, h]
    rw [h1, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hc.1,
      setIntegral_indicator measurableSet_Iio, integral_Ioc_eq_integral_Ioo (x := a) (y := c)]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hc.2⟩, h.2⟩⟩
  rw [hcut]
  rcases hc.1.eq_or_lt with rfl | hac
  · rw [intervalIntegral.integral_same, (hF j (by omega)).1, mul_zero]
  -- Taylor's theorem at `a` for `f = Ω⁽ʲ⁾`
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hUc : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc hac
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  set f := D a b Ω j with hf
  have htop : j + (m + 1) - 1 = j + m := by omega
  obtain ⟨hC, hAC⟩ := hW
  rw [htop] at hC hAC
  have hshift : ∀ k, iteratedDerivWithin k f (Icc a b) = D a b Ω (k + j) := by
    intro k
    have e : ∀ (i : ℕ) (g : ℝ → ℝ), iteratedDerivWithin i g (Icc a b)
        = (fun g => derivWithin g (Icc a b))^[i] g :=
      fun i g => funext fun _ => iteratedDerivWithin_eq_iterate
    simp only [hf, D, e, Function.iterate_add_apply]
  have hfC : ContDiffOn ℝ m f (Icc a b) := by
    refine contDiffOn_of_continuousOn_differentiableOn_deriv (fun k hk => ?_) (fun k hk => ?_)
    · have hk' : k ≤ m := by exact_mod_cast hk
      rw [hshift]
      exact hC.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : k + j ≤ j + m)) hU
    · have hk' : k < m := by exact_mod_cast hk
      rw [hshift]
      exact hC.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast (by omega : k + j < j + m)) hU
  -- passing from `[a, b]` to `[a, c]`
  have hres : ∀ k ≤ m, EqOn (iteratedDerivWithin k f (Icc a c))
      (iteratedDerivWithin k f (Icc a b)) (Icc a c) := by
    intro k hk t ht
    simp only [iteratedDerivWithin]
    rw [iteratedFDerivWithin_subset hsub hUc hU (hfC.of_le (by exact_mod_cast hk)) ht]
  have hu : uIcc a c = Icc a c := uIcc_of_le hac.le
  have hACf : AbsolutelyContinuousOnInterval (iteratedDerivWithin m f (uIcc a c)) a c := by
    have h0 : AbsolutelyContinuousOnInterval (iteratedDerivWithin m f (Icc a b)) a c := by
      rw [hshift, add_comm]
      exact hAC.mono (by rw [hu, uIcc_of_le hab.le]; exact hsub)
    rw [hu]
    exact h0.congr (fun t ht => (hres m le_rfl (hu ▸ ht)).symm)
  have taylor := taylor_integral_remainder_of_absolutelyContinuous
    (f := f) (x := c) (x₀ := a) (n := m) (by rw [hu]; exact (hfC.mono hsub)) hACf
  have hpoly : taylorWithinEval f m (uIcc a c) a c = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ m := by simp at hk; omega
    rw [hu, hres k hk' (left_mem_Icc.2 hac.le), hshift, (hF (k + j) (by omega)).1, smul_zero]
  rw [hpoly, sub_zero] at taylor
  rw [taylor, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ c := volume.ae_ne c
  filter_upwards [hne] with t htc ht
  rw [uIoc_of_le hac.le] at ht
  have hto : t ∈ Ioo a c := ⟨ht.1, lt_of_le_of_ne ht.2 htc⟩
  have hD : iteratedDerivWithin (m + 1) f (uIcc a c) t = D a b Ω (j + (m + 1)) t := by
    rw [hu, add_comm j, ← hshift,
      iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_of_mem_nhds (Icc_mem_nhds hto.1 hto.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hto.1 (hto.2.trans_le hc.2))]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hto.1 hto.2] with u hu'
    exact hres m le_rfl (Ioo_subset_Icc_self hu')
  rw [hD]
  field_simp

/-- Lemma 2.2.  Integrability is part of the statement so that span induction goes through. -/
theorem integral_S_mul_eq_zero (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Admissible a b x) {Ω : ℝ → ℝ} (hΩ : IsMirror a b x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x) :
    IntervalIntegrable (fun t => Φ t * D a b Ω n t) volume a b ∧
      ∫ t in a..b, Φ t * D a b Ω n t = 0 := by sorry

structure IsCertificate (a b : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ S x
  pos : {t ∈ Icc a b | ¬ 0 < Φ t * dω x 0 t}.Finite

/-- Corollary 2.3. -/
theorem onlyZeroMirror_of_certificate (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Admissible a b x) {Φ : ℝ → ℝ} (hΦ : IsCertificate a b x Φ) :
    OnlyZeroMirror a b x := by sorry

/-! ## §3  Degrees one, two and three -/

/-- `iprim a k v` is the `k`-fold primitive of `v` based at `a`. -/
def iprim (a : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, v => v
  | k + 1, v => fun t => ∫ y in a..t, iprim a k v y

/-- One criterion for all three constructions: `v` plays the role of `Ω⁽ⁿ⁻¹⁾`. -/
theorem hasNonzeroMirror_of_density (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Admissible a b x) {v : ℝ → ℝ} {K : NNReal} (hv : LipschitzOnWith K v (Icc a b))
    (hva : v a = 0) (hmom : ∀ j < n, iprim a j v b = 0)
    (hzero : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, dω x s c = 0 → iprim a (s - 1) v c = 0)
    (hsign : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1) ^ n * deriv v t * dω x 0 t)
    (hne : ∃ t ∈ Icc a b, v t ≠ 0) : HasNonzeroMirror a b x := by sorry

/-- `H_{a,b,c}`. -/
def hat (a b c t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

theorem integral_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, hat a b c t = (c - a) / 2 := by sorry

/-- (3.1). -/
theorem integral_id_mul_hat {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

theorem hasNonzeroMirror_one {x : Fin 1 → ℝ} (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 x := by sorry

theorem hasNonzeroMirror_two {x : Fin 2 → ℝ} (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 x := by sorry

/-- `x ↦ -x`, keeping the roots increasing. -/
def reflect (x : Fin n → ℝ) : Fin n → ℝ := fun i => -x i.rev

theorem admissible_reflect {T : ℝ} {x : Fin n → ℝ} (hx : Admissible (-T) T x) :
    Admissible (-T) T (reflect x) := by sorry

theorem hasNonzeroMirror_of_reflect {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ}
    (h : HasNonzeroMirror (-T) T (reflect x)) : HasNonzeroMirror (-T) T x := by sorry

/-- Zeros of `ω'` in degree three. -/
theorem cubic_critical_points {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) :
    let μ := (x 0 + x 1 + x 2) / 3
    ∃ σ > 0, (∀ c, dω x 1 c = 0 ↔ c = μ - σ ∨ c = μ + σ) ∧
      (∀ c, dω x 2 c = 0 ↔ c = μ) ∧
      x 0 < μ - σ ∧ μ - σ < x 1 ∧ x 1 < μ + σ ∧ μ + σ < x 2 := by sorry

/-- The class `𝓑`, with `m₁ = l`, `x₂ = z`, `m₂ = r`. -/
structure Bump (l z r : ℝ) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K B
  nonneg : ∀ t, 0 ≤ B t
  supp : ∀ t ∉ Ioo l r, B t = 0
  mono : MonotoneOn B (Icc l z)
  anti : AntitoneOn B (Icc z r)
  ne : ∃ t, B t ≠ 0

/-- The kernel `k` of the functional `M`. -/
def kker (μ d₁ d₃ t : ℝ) : ℝ := if t < μ then -d₁ + (μ - t) else d₃ - (t - μ)

/-- The intermediate value step: `B'` (a thin hat) gives `M > 0`, `B''` (a wide trapezoid)
gives `M < 0`, and `M` is affine on the convex set `𝓑`. -/
theorem exists_bump_moment_zero {μ σ z d₁ d₃ : ℝ} (hσ : 0 < σ) (hz : μ ≤ z) (hz' : z < μ + σ)
    (h13 : d₃ < d₁) (h3 : σ < d₃) :
    ∃ B, Bump (μ - σ) z (μ + σ) B ∧ ∫ t in (μ - σ)..(μ + σ), kker μ d₁ d₃ t * B t = 0 := by
  sorry

/-- The density `v = Ω''` of degree three (conditions (3.3), (3.4), monotonicity). -/
theorem exists_cubic_density {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x)
    (h32 : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    let μ := (x 0 + x 1 + x 2) / 3
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ v (-1) = 0 ∧ v 1 = 0 ∧
      (∀ c, dω x 1 c = 0 → v c = 0) ∧
      (∫ t in (-1)..μ, v t) = 0 ∧ (∫ t in μ..1, v t) = 0 ∧ (∫ t in (-1)..1, (t - μ) * v t) = 0 ∧
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) ∧
      ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0 := by sorry

theorem hasNonzeroMirror_three_of_le {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x)
    (h32 : (x 0 + x 1 + x 2) / 3 ≤ x 1) : HasNonzeroMirror (-1) 1 x := by sorry

theorem hasNonzeroMirror_three {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 x := by
  by_cases h : (x 0 + x 1 + x 2) / 3 ≤ x 1
  · exact hasNonzeroMirror_three_of_le hx h
  · refine hasNonzeroMirror_of_reflect one_pos
      (hasNonzeroMirror_three_of_le (admissible_reflect hx) ?_)
    have e0 : reflect x 0 = -x 2 := rfl
    have e1 : reflect x 1 = -x 1 := rfl
    have e2 : reflect x 2 = -x 0 := rfl
    rw [e0, e1, e2]
    linarith [not_le.mp h]

/-! ## §4  The certificate in degree four, on [-64, 64] -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def κ : ℝ := 171393 / 40
def q : ℝ[X] := (X - 35) * ((X - 34) ^ 2 + 71)

/-- (4.1). -/
def μq (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def σq (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μq y) ^ 2) / 12)

theorem quartic_derivatives (y : Fin 4 → ℝ) (t : ℝ) :
    dω y 3 t = 24 * (t - μq y) ∧ dω y 2 t = 12 * ((t - μq y) ^ 2 - σq y ^ 2) := by sorry

/-- (5.1); at `y = τ` this is `Φ₀` of (4.3). -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q.eval t + 1440 * tpow 1 (μq y + σq y - t) - κ * tpow 1 (μq y - σq y - t)
    + 249 * tpow 2 (μq y - t)

/-- (4.2): holds for every `y`. -/
theorem Ψ_mem_S (y : Fin 4 → ℝ) : Ψ y ∈ S y := by sorry

theorem μq_τ : μq τ = 0 := by
  simp [μq, τ, Fin.sum_univ_four]; norm_num

theorem σq_τ : σq τ = 21 := by
  have : (∑ i, (τ i - μq τ) ^ 2) / 12 = 21 ^ 2 := by
    rw [μq_τ]; simp [τ, Fin.sum_univ_four]; norm_num
  rw [σq, this, Real.sqrt_sq (by norm_num)]

theorem Ψτ_eq (t : ℝ) : Ψ τ t = (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * tpow 1 (21 - t)
    - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t) := by
  simp [Ψ, q, μq_τ, σq_τ]

theorem dω_τ (t : ℝ) : dω τ 0 t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
  simp [dω, rootPoly, τ, Fin.prod_univ_four, eval_prod]

/- The four lines of (4.4). -/
theorem Ψτ_1 {t : ℝ} (h : t ≤ -21) : Ψ τ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by
  have e1 : tpow 1 (21 - t) = 21 - t := by rw [tpow, if_pos (by linarith), pow_one]
  have e2 : tpow 1 (-21 - t) = -21 - t := by
    unfold tpow; split_ifs <;> [ring; linarith]
  have e3 : tpow 2 (-t) = t ^ 2 := by rw [tpow, if_pos (by linarith)]; ring
  rw [Ψτ_eq, e1, e2, e3, κ]; ring

theorem Ψτ_2 {t : ℝ} (h : -21 ≤ t) (h' : t ≤ 0) :
    Ψ τ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by
  have e1 : tpow 1 (21 - t) = 21 - t := by rw [tpow, if_pos (by linarith), pow_one]
  have e2 : tpow 1 (-21 - t) = 0 := if_neg (by linarith)
  have e3 : tpow 2 (-t) = t ^ 2 := by
    unfold tpow; split_ifs
    · ring
    · rw [show t = 0 by linarith]; ring
  rw [Ψτ_eq, e1, e2, e3]; ring

theorem Ψτ_3 {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 21) : Ψ τ t = (t - 11) * (t - 15) * (t - 77) := by
  have e1 : tpow 1 (21 - t) = 21 - t := by
    unfold tpow; split_ifs <;> [ring; linarith]
  have e2 : tpow 1 (-21 - t) = 0 := if_neg (by linarith)
  have e3 : tpow 2 (-t) = 0 := if_neg (by linarith)
  rw [Ψτ_eq, e1, e2, e3]; ring

theorem Ψτ_4 {t : ℝ} (h : 21 ≤ t) : Ψ τ t = (t - 35) * ((t - 34) ^ 2 + 71) := by
  have e1 : tpow 1 (21 - t) = 0 := if_neg (by linarith)
  have e2 : tpow 1 (-21 - t) = 0 := if_neg (by linarith)
  have e3 : tpow 2 (-t) = 0 := if_neg (by linarith)
  rw [Ψτ_eq, e1, e2, e3]; ring

/-- Proposition 4.1, sign part.  Stated as `0 ≤` plus the zero set, to suit §5. -/
theorem Ψτ_sign {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64) (h : ∀ i, t ≠ τ i) :
    0 < Ψ τ t * dω τ 0 t := by sorry

/- (4.5): derivatives at the roots have the same non-zero sign. -/
theorem deriv_signs (i : Fin 4) : 0 < deriv (Ψ τ) (τ i) * dω τ 1 (τ i) := by sorry

/-! ## §5  Stability -/

/-- `Φ_y = Ψ_y - p_y`, with `p_y` the cubic interpolating `Ψ_y` at the roots. -/
def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Ψ y t - (Lagrange.interpolate Finset.univ y fun i => Ψ y (y i)).eval t

theorem Φ_mem_S {y : Fin 4 → ℝ} (hy : Function.Injective y) : Φ y ∈ S y := by sorry

theorem Φ_root {y : Fin 4 → ℝ} (hy : Function.Injective y) (i : Fin 4) : Φ y (y i) = 0 := by
  sorry

theorem eventually_admissible : ∀ᶠ y in 𝓝 τ, Admissible (-64) 64 y := by sorry

/-- The intervals `J_i`. -/
theorem eventually_pos_near_roots : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝 τ, ∀ i,
    ∀ t ∈ Icc (τ i - δ) (τ i + δ), t ≠ y i → 0 < Φ y t * dω y 0 t := by sorry

/-- The compact remainder `I'`. -/
theorem eventually_pos_away {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ y in 𝓝 τ,
    ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, δ ≤ |t - τ i|) → 0 < Φ y t * dω y 0 t := by sorry

/-- Proposition 5.1 (certificate form). -/
theorem eventually_certificate :
    ∀ᶠ y in 𝓝 τ, Admissible (-64) 64 y ∧ IsCertificate (-64) 64 y (Φ y) := by
  obtain ⟨δ, hδ, hnear⟩ := eventually_pos_near_roots
  filter_upwards [hnear, eventually_pos_away hδ.1, eventually_admissible] with y h1 h2 h3
  refine ⟨h3, Φ_mem_S h3.1.injective, (finite_range y).subset ?_⟩
  rintro t ⟨ht, hneg⟩
  by_contra hty
  apply hneg
  by_cases h : ∀ i, δ ≤ |t - τ i|
  · exact h2 t ht h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [abs_lt] at hi
    exact h1 i t ⟨by linarith, by linarith⟩ fun e => hty ⟨i, e.symm⟩

/-- Rescaling: pull the certificate back rather than push mirrors forward. -/
theorem IsCertificate.rescale {T : ℝ} (hT : 0 < T) {y : Fin n → ℝ} {F : ℝ → ℝ}
    (h : IsCertificate (-T) T y F) :
    IsCertificate (-1) 1 (fun i => y i / T) (fun t => F (T * t)) := by sorry

theorem Admissible.rescale {T : ℝ} (hT : 0 < T) {y : Fin n → ℝ} (h : Admissible (-T) T y) :
    Admissible (-1) 1 (fun i => y i / T) := by sorry

/-! ## Theorem 1.1 -/

theorem theorem_1_1_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : Admissible (-1) 1 x) : HasNonzeroMirror (-1) 1 x := by
  interval_cases n
  · exact hasNonzeroMirror_one hx
  · exact hasNonzeroMirror_two hx
  · exact hasNonzeroMirror_three hx

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ x13 ∈ U ∧
    ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror (-1) 1 x := by
  have hc : Continuous fun x : Fin 4 → ℝ => fun i => 64 * x i := by fun_prop
  have h13 : (fun i => 64 * x13 i) = τ := by
    funext i; fin_cases i <;> simp [x13, τ] <;> ring
  have key : ∀ᶠ x in 𝓝 x13, Admissible (-1) 1 x ∧ OnlyZeroMirror (-1) 1 x := by
    have := (h13 ▸ hc.tendsto x13 : Tendsto _ (𝓝 x13) (𝓝 τ)).eventually eventually_certificate
    filter_upwards [this] with x hx
    have e : (fun i => 64 * x i / 64) = x := by funext i; ring
    have hA := hx.1.rescale (by norm_num : (0 : ℝ) < 64)
    have hC := hx.2.rescale (by norm_num : (0 : ℝ) < 64)
    rw [e] at hA hC
    exact ⟨hA, onlyZeroMirror_of_certificate (by norm_num) (by norm_num) hA hC⟩
  obtain ⟨U, hU, hUo, hmem⟩ := eventually_nhds_iff.mp key
  exact ⟨U, hUo, hmem, hU⟩

/-! ## Guard against a vacuous part (b) (not needed for the theorem) -/

/-- Some quartic does have a non-zero mirror (Legendre `P₄`, mirror `(1-t²)⁴`, Example 6.1). -/
theorem exists_quartic_with_mirror :
    ∃ x : Fin 4 → ℝ, Admissible (-1) 1 x ∧ HasNonzeroMirror (-1) 1 x := by sorry

end Mirror

#print axioms Mirror.theorem_1_1_a
#print axioms Mirror.theorem_1_1_b
