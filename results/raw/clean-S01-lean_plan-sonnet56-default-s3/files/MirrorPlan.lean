/-
Formalisation skeleton for Theorem 1.1 of
"Mirroring the sign patterns of the derivatives of a polynomial with real roots".

`sorry` marks a proof still to be written.  There are no `axiom`s.
Section numbers and equation numbers refer to the paper.
-/
import Mathlib

open Polynomial MeasureTheory Set Filter Topology
open scoped Nat NNReal

noncomputable section

namespace Mirror

/-! ## 0. Definitions -/

/-- `ω(X) = ∏ (X - xᵢ)`. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `a < x₁ < ⋯ < xₙ < b`. -/
structure AdmissibleRoots {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo a b

/-- `Ω^{(j)}` on `[a,b]` (one-sided at the end points). -/
abbrev D (a b : ℝ) (Ω : ℝ → ℝ) (j : ℕ) : ℝ → ℝ := iteratedDerivWithin j Ω (Icc a b)

/-- `Ω ∈ W^{n,1}(a,b)`, for `n ≥ 1`. -/
structure MemW (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b)
  absCont : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b

/-- (1.1) -/
def VanishesAtEnds (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ j < n, D a b Ω j a = 0 ∧ D a b Ω j b = 0

/-- (1.2) for `s = 0`, almost everywhere. -/
def SignTop (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1 : ℝ) ^ n * D a b Ω n t * ω.eval t

/-- (1.2) for `1 ≤ s ≤ n`, everywhere. -/
def SignLower (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc a b,
    0 ≤ (-1 : ℝ) ^ (n - s) * D a b Ω (n - s) t * (derivative^[s] ω).eval t

structure IsMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  memW : MemW n a b Ω
  ends : VanishesAtEnds n a b Ω
  signTop : SignTop n a b ω Ω
  signLower : SignLower n a b ω Ω

/-- "Non-zero" means non-zero somewhere on `[a,b]`, not merely as a function on `ℝ`. -/
def HasNonzeroMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∃ Ω, IsMirror n a b ω Ω ∧ ∃ t ∈ Icc a b, Ω t ≠ 0

def OnlyZeroMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : Prop :=
  ∀ Ω, IsMirror n a b ω Ω → EqOn Ω 0 (Icc a b)

/-- (ii) of Proposition 2.1. -/
def LinearConditions (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s < n → ∀ c, (derivative^[s] ω).IsRoot c → D a b Ω (n - s) c = 0

/-- `u₊ᵏ`, with `u₊⁰` the indicator of `u > 0`. -/
def truncPow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- `S_ω` of (2.1). -/
def Sspace (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun t => p.eval t} ∪
     {f | ∃ s c, 1 ≤ s ∧ s < n ∧ (derivative^[s] ω).IsRoot c ∧
        f = fun t => truncPow (s - 1) (c - t)})

def IsCertificate (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sspace n ω ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ Icc a b \ F, 0 < Φ t * ω.eval t

/-- Sanity check: the zero function is a mirror, so `OnlyZeroMirror` is not vacuous. -/
theorem isMirror_zero (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : IsMirror n a b ω 0 := by
  have h : ∀ j, D a b (0 : ℝ → ℝ) j = 0 := fun j => by
    funext t; simp [D, Pi.zero_def]
  refine ⟨⟨contDiffOn_const, ?_⟩, fun j _ => by simp, ?_, fun s _ _ t _ => by simp⟩
  · rw [h]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact Eventually.of_forall fun t => by simp

/-! ## 1. Rolle and interlacing (start of Section 2) -/

theorem interlacing {n : ℕ} {a b : ℝ} {x : Fin (n + 1) → ℝ} (hx : AdmissibleRoots a b x) :
    ∃ c : Fin n → ℝ, AdmissibleRoots a b c ∧
      derivative (rootPoly x) = C ((n : ℝ) + 1) * rootPoly c ∧
      ∀ i : Fin n, x i.castSucc < c i ∧ c i < x i.succ := by
  sorry

theorem iterate_derivative_rootPoly {n s : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hx : AdmissibleRoots a b x) (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, AdmissibleRoots a b z ∧
      derivative^[s] (rootPoly x) = C (n.descFactorial s : ℝ) * rootPoly z := by
  sorry

/-! ## 2. Linear conditions and certificates (Section 2), on a general `[a,b]` -/

/-- Proposition 2.1. -/
theorem isMirror_iff {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {Ω : ℝ → ℝ} (hn : 1 ≤ n)
    (hx : AdmissibleRoots a b x) (hW : MemW n a b Ω) (hbc : VanishesAtEnds n a b Ω) :
    IsMirror n a b (rootPoly x) Ω ↔
      SignTop n a b (rootPoly x) Ω ∧ LinearConditions n a b (rootPoly x) Ω := by
  sorry

theorem Icc_eventuallyEq_of {a b c t : ℝ} (ht : t ∈ Ioo a c) (hcb : c ≤ b) :
    Icc a c =ᶠ[𝓝 t] Icc a b := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact ⟨fun _ => ⟨hu.1.le, hu.2.le.trans hcb⟩, fun _ => ⟨hu.1.le, hu.2.le⟩⟩

/-- Derivatives of order `< n` do not see whether the right end point is `b` or `c`. -/
theorem D_eq_of_right_le {n k : ℕ} {a b c : ℝ} {Ω : ℝ → ℝ} (hW : MemW n a b Ω) (hk : k ≤ n - 1)
    (hac : a < c) (hcb : c ≤ b) : EqOn (D a c Ω k) (D a b Ω k) (Icc a c) := by
  intro t ht
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  simp only [D, iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hac)
    (uniqueDiffOn_Icc (hac.trans_le hcb)) (hW.contDiffOn.of_le (by exact_mod_cast hk)) ht]

theorem D_add (a b : ℝ) (Ω : ℝ → ℝ) (j k : ℕ) :
    iteratedDerivWithin j (D a b Ω k) (Icc a b) = D a b Ω (j + k) := by
  have h : ∀ m, D a b Ω m = (fun g => derivWithin g (Icc a b))^[m] Ω := fun m =>
    funext fun _ => iteratedDerivWithin_eq_iterate
  funext t
  rw [iteratedDerivWithin_eq_iterate, h, h, Function.iterate_add_apply]

/-- (2.2): Taylor's formula with integral remainder. -/
theorem integral_truncPow_mul {n s : ℕ} {a b c : ℝ} {Ω : ℝ → ℝ} (hab : a < b)
    (hW : MemW n a b Ω) (hbc : VanishesAtEnds n a b Ω) (hs : 1 ≤ s) (hsn : s ≤ n)
    (hc : c ∈ Icc a b) :
    ∫ t in a..b, truncPow (s - 1) (c - t) * D a b Ω n t = (s - 1)! * D a b Ω (n - s) c := by
  have hind : ∫ t in a..b, truncPow (s - 1) (c - t) * D a b Ω n t
      = ∫ t in a..c, (c - t) ^ (s - 1) * D a b Ω n t := by
    rw [← intervalIntegral.integral_indicator hc]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume c] with t ht _
    rcases ht.lt_or_gt with h | h
    · rw [indicator_of_mem (show t ∈ {x | x ≤ c} from h.le), truncPow, ite_eq_left (by linarith)]
    · rw [indicator_of_notMem (show t ∉ {x | x ≤ c} from not_le.2 h), truncPow,
        ite_eq_right (by linarith), zero_mul]
  rw [hind]
  rcases hc.1.eq_or_lt with rfl | hac
  · simp [(hbc (n - s) (by omega)).1]
  have hU : uIcc a c = Icc a c := uIcc_of_le hac.le
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
  set f := D a b Ω (n - s) with hf
  -- derivatives of `f` on `[a,c]`
  have hder : ∀ k ≤ s - 1, EqOn (iteratedDerivWithin k f (Icc a c)) (D a b Ω (k + (n - s)))
      (Icc a c) := by
    intro k hk t ht
    have h1 : EqOn f (D a c Ω (n - s)) (Icc a c) :=
      (D_eq_of_right_le hW (by omega) hac hc.2).symm
    rw [iteratedDerivWithin_congr h1 ht, D_add]
    exact D_eq_of_right_le hW (by omega) hac hc.2 ht
  have hcd : ContDiffOn ℝ (s - 1 : ℕ) f (uIcc a c) := by
    rw [hU]
    have h : ContDiffOn ℝ (s - 1 : ℕ) (D a c Ω (n - s)) (Icc a c) := by
      have hΩ : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a c) := hW.contDiffOn.mono hsub
      rw [show D a c Ω (n - s) = fun t => iteratedFDerivWithin ℝ (n - s) Ω (Icc a c) t fun _ => 1
        from funext fun t => iteratedDerivWithin_eq_iteratedFDerivWithin]
      have hF : ContDiffOn ℝ (s - 1 : ℕ) (iteratedFDerivWithin ℝ (n - s) Ω (Icc a c)) (Icc a c) :=
        fun t ht => (hΩ t ht).iteratedFDerivWithin_right (uniqueDiffOn_Icc hac)
          (by exact_mod_cast (by omega : s - 1 + (n - s) ≤ n - 1)) ht
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n - s) => ℝ) ℝ
        fun _ => 1).contDiff.comp_contDiffOn hF
    exact h.congr (D_eq_of_right_le hW (by omega) hac hc.2).symm
  have hac' : AbsolutelyContinuousOnInterval (iteratedDerivWithin (s - 1) f (uIcc a c)) a c := by
    have h1 : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a c :=
      hW.absCont.mono (by rw [uIcc_of_le hab.le, hU]; exact hsub)
    have h2 : EqOn (D a b Ω (n - 1)) (iteratedDerivWithin (s - 1) f (uIcc a c)) (uIcc a c) := by
      intro t ht
      rw [hU] at ht ⊢
      rw [hder _ le_rfl ht]
      congr 2; omega
    exact h1.congr h2
  have taylor := taylor_integral_remainder_of_absolutelyContinuous hcd hac'
  have hpoly : taylorWithinEval f (s - 1) (uIcc a c) a c = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ s - 1 := by simpa [Nat.lt_succ_iff] using hk
    rw [hU, hder k hk' (left_mem_Icc.2 hac.le), (hbc _ (by omega)).1, smul_zero]
  rw [hpoly, sub_zero] at taylor
  rw [taylor, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume c] with t htc ht
  rw [uIoc_of_le hac.le] at ht
  have hio : t ∈ Ioo a c := ⟨ht.1, ht.2.lt_of_ne htc⟩
  have htop : iteratedDerivWithin (s - 1 + 1) f (uIcc a c) t = D a b Ω n t := by
    have hn : D a b Ω n = iteratedDerivWithin s f (Icc a b) := by
      rw [hf, D_add]; congr 1; omega
    rw [hn, show s - 1 + 1 = s by omega, hU]
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_congr_set]
    exact (Icc_eventuallyEq_of hio hc.2)
  rw [htop]
  have : ((s - 1)! : ℝ) ≠ 0 := by positivity
  field_simp

theorem intervalIntegrable_Sspace_mul {n : ℕ} {a b : ℝ} {ω : ℝ[X]} {Ω Φ : ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hW : MemW n a b Ω) (hΦ : Φ ∈ Sspace n ω) :
    IntervalIntegrable (fun t => Φ t * D a b Ω n t) volume a b := by
  sorry

/-- Lemma 2.2. -/
theorem integral_Sspace_mul_eq_zero {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {Ω Φ : ℝ → ℝ}
    (hn : 1 ≤ n) (hx : AdmissibleRoots a b x) (hΩ : IsMirror n a b (rootPoly x) Ω)
    (hΦ : Φ ∈ Sspace n (rootPoly x)) :
    ∫ t in a..b, Φ t * D a b Ω n t = 0 := by
  sorry

theorem eqOn_zero_of_top_ae_zero {n : ℕ} {a b : ℝ} {Ω : ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b)
    (hW : MemW n a b Ω) (hbc : VanishesAtEnds n a b Ω)
    (h0 : ∀ᵐ t ∂volume.restrict (Icc a b), D a b Ω n t = 0) :
    EqOn Ω 0 (Icc a b) := by
  sorry

/-- Corollary 2.3. -/
theorem onlyZeroMirror_of_certificate {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {Φ : ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hx : AdmissibleRoots a b x)
    (hΦ : IsCertificate n a b (rootPoly x) Φ) :
    OnlyZeroMirror n a b (rootPoly x) := by
  sorry

/-! ## 3. Degrees one, two and three (Section 3) -/

/-- Iterated primitives based at `a`. -/
def prim (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun t => ∫ u in a..t, f u

/-- `a, x₁, …, xₙ, b`. -/
def knots {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons a (Fin.snoc x b)

/-- `v` increases on the gaps `0, 2, …` between knots and decreases on gaps `1, 3, …`. -/
def AltMonotone {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ i : Fin (n + 1),
    if Even i.val then MonotoneOn v (Icc (knots a b x i.castSucc) (knots a b x i.succ))
    else AntitoneOn v (Icc (knots a b x i.castSucc) (knots a b x i.succ))

/-- On the gap with index `i` the sign of `ω` is `(-1)^(n-i)`. -/
theorem sign_rootPoly_gap {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} (hx : AdmissibleRoots a b x)
    (i : Fin (n + 1)) :
    ∀ t ∈ Icc (knots a b x i.castSucc) (knots a b x i.succ),
      0 ≤ (-1 : ℝ) ^ (n - i.val) * (rootPoly x).eval t := by
  sorry

/-- `v` is a candidate for `Ω^{(n-1)}`. -/
structure IsGenerator {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (v : ℝ → ℝ) : Prop where
  lipschitz : ∃ K, LipschitzOnWith K v (Icc a b)
  left : v a = 0
  moments : ∀ k < n, (prim a)^[k] v b = 0
  linear : ∀ s, 1 ≤ s → s < n → ∀ c, (derivative^[s] (rootPoly x)).IsRoot c →
    (prim a)^[s - 1] v c = 0
  altMono : AltMonotone a b x v
  ne_zero : ∃ t ∈ Icc a b, v t ≠ 0

/-- The common final step of the three constructions: `Ω = prim^[n-1] v`. -/
theorem IsGenerator.hasNonzeroMirror {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {v : ℝ → ℝ}
    (hn : 1 ≤ n) (hx : AdmissibleRoots a b x) (hv : IsGenerator a b x v) :
    HasNonzeroMirror n a b (rootPoly x) := by
  sorry

/-- Hat function: `0` outside `(p,r)`, `1` at `q`, affine in between. -/
def hat (p q r t : ℝ) : ℝ := max 0 (min ((t - p) / (q - p)) ((r - t) / (r - q)))

theorem integral_hat {p q r a b : ℝ} (hpq : p < q) (hqr : q < r) (ha : a ≤ p) (hb : r ≤ b) :
    ∫ t in a..b, hat p q r t = (r - p) / 2 := by
  sorry

/-- (3.1) -/
theorem integral_id_mul_hat {p q r a b : ℝ} (hpq : p < q) (hqr : q < r) (ha : a ≤ p)
    (hb : r ≤ b) : ∫ t in a..b, t * hat p q r t = (p + q + r) * (r - p) / 6 := by
  sorry

theorem generator_one {x : Fin 1 → ℝ} (hx : AdmissibleRoots (-1) 1 x) :
    IsGenerator (-1) 1 x (hat (-1) (x 0) 1) := by
  sorry

theorem generator_two {x : Fin 2 → ℝ} (hx : AdmissibleRoots (-1) 1 x) :
    let μ := (x 0 + x 1) / 2
    IsGenerator (-1) 1 x (fun t =>
      2 / (μ + 1) * hat (-1) (x 0) μ t - 2 / (1 - μ) * hat μ (x 1) 1 t) := by
  sorry

/-- Reflection `x ↦ -x`. -/
theorem hasNonzeroMirror_reflect {n : ℕ} {x : Fin n → ℝ}
    (h : HasNonzeroMirror n (-1) 1 (rootPoly fun i => -x i.rev)) :
    HasNonzeroMirror n (-1) 1 (rootPoly x) := by
  sorry

/-! ### Degree three -/

/-- The zero of `ω''`. -/
def center3 (x : Fin 3 → ℝ) : ℝ := (x 0 + x 1 + x 2) / 3

/-- The class `ℬ`. -/
structure Bump (m₁ x₂ m₂ : ℝ) (B : ℝ → ℝ) : Prop where
  lipschitz : ∃ K, LipschitzWith K B
  nonneg : ∀ t, 0 ≤ B t
  support : ∀ t, t ∉ Ioo m₁ m₂ → B t = 0
  mono : MonotoneOn B (Icc m₁ x₂)
  anti : AntitoneOn B (Icc x₂ m₂)
  ne_zero : ∃ t, B t ≠ 0

def B₁ (x : Fin 3 → ℝ) (η : ℝ) : ℝ → ℝ :=
  fun t => η⁻¹ * hat (x 0 - η) (x 0) (x 0 + η) t

def B₃ (x : Fin 3 → ℝ) (η : ℝ) : ℝ → ℝ :=
  fun t => 4 / 3 * η⁻¹ * hat (x 2 - η) (x 2) (x 2 + η / 2) t

/-- `v_B = p B₁ - B + q B₃`. -/
def vB (x : Fin 3 → ℝ) (η m₁ m₂ : ℝ) (B : ℝ → ℝ) : ℝ → ℝ := fun t =>
  (∫ u in m₁..center3 x, B u) * B₁ x η t - B t + (∫ u in center3 x..m₂, B u) * B₃ x η t

/-- The data fixed before `B` is chosen. -/
structure Setup3 (x : Fin 3 → ℝ) (η m₁ m₂ : ℝ) : Prop where
  roots : AdmissibleRoots (-1) 1 x
  wlog : center3 x ≤ x 1                                              -- (3.2)
  deriv_eq : derivative (rootPoly x) = C 3 * ((X - C m₁) * (X - C m₂))
  sum : m₁ + m₂ = 2 * center3 x
  lt₁ : x 0 < m₁
  lt₂ : m₁ < x 1
  lt₃ : x 1 < m₂
  lt₄ : m₂ < x 2
  η_pos : 0 < η
  left₁ : -1 < x 0 - η
  right₁ : x 0 + η < m₁
  left₃ : m₂ < x 2 - η
  right₃ : x 2 + η < 1

theorem exists_setup3 {x : Fin 3 → ℝ} (hx : AdmissibleRoots (-1) 1 x)
    (h : center3 x ≤ x 1) : ∃ η m₁ m₂, Setup3 x η m₁ m₂ := by
  sorry

/-- Everything except the third equation of (3.4) holds for every `B ∈ ℬ`. -/
theorem generator_three_of_moment {x η m₁ m₂} (S : Setup3 x η m₁ m₂) {B}
    (hB : Bump m₁ (x 1) m₂ B)
    (hM : ∫ t in (-1)..1, (t - center3 x) * vB x η m₁ m₂ B t = 0) :
    IsGenerator (-1) 1 x (vB x η m₁ m₂ B) := by
  sorry

/-- `M(B) = ∫ k B`, where `k = x₁ - t` left of `μ` and `k = x₃ - η/6 - t` right of it. -/
theorem moment_vB {x η m₁ m₂} (S : Setup3 x η m₁ m₂) {B} (hB : Bump m₁ (x 1) m₂ B) :
    ∫ t in (-1)..1, (t - center3 x) * vB x η m₁ m₂ B t
      = ∫ t in m₁..m₂, ((if t < center3 x then x 0 else x 2 - η / 6) - t) * B t := by
  sorry

theorem exists_bump_moment_pos {x η m₁ m₂} (S : Setup3 x η m₁ m₂) :
    ∃ B, Bump m₁ (x 1) m₂ B ∧ 0 < ∫ t in (-1)..1, (t - center3 x) * vB x η m₁ m₂ B t := by
  sorry

theorem exists_bump_moment_neg {x η m₁ m₂} (S : Setup3 x η m₁ m₂) :
    ∃ B, Bump m₁ (x 1) m₂ B ∧ ∫ t in (-1)..1, (t - center3 x) * vB x η m₁ m₂ B t < 0 := by
  sorry

/-- Convexity of `ℬ` and linearity of `M`. -/
theorem exists_bump_moment_zero {x η m₁ m₂} (S : Setup3 x η m₁ m₂) :
    ∃ B, Bump m₁ (x 1) m₂ B ∧ ∫ t in (-1)..1, (t - center3 x) * vB x η m₁ m₂ B t = 0 := by
  sorry

theorem exists_generator_three {x : Fin 3 → ℝ} (hx : AdmissibleRoots (-1) 1 x)
    (h : center3 x ≤ x 1) : ∃ v, IsGenerator (-1) 1 x v := by
  obtain ⟨η, m₁, m₂, S⟩ := exists_setup3 hx h
  obtain ⟨B, hB, hM⟩ := exists_bump_moment_zero S
  exact ⟨_, generator_three_of_moment S hB hM⟩

theorem admissible_reflect {n : ℕ} {x : Fin n → ℝ} (hx : AdmissibleRoots (-1) 1 x) :
    AdmissibleRoots (-1) 1 (fun i => -x i.rev) where
  strictMono i j hij := neg_lt_neg (hx.strictMono (Fin.rev_lt_rev.2 hij))
  mem i := ⟨neg_lt_neg (hx.mem _).2, by linarith [(hx.mem i.rev).1]⟩

/-- **Theorem 1.1 (a)** -/
theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : AdmissibleRoots (-1) 1 x) : HasNonzeroMirror n (-1) 1 (rootPoly x) := by
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · exact (generator_one hx).hasNonzeroMirror le_rfl hx
  · exact (generator_two hx).hasNonzeroMirror (by norm_num) hx
  · by_cases h : center3 x ≤ x 1
    · obtain ⟨v, hv⟩ := exists_generator_three hx h
      exact hv.hasNonzeroMirror (by norm_num) hx
    · have hx' := admissible_reflect hx
      have h' : center3 (fun i => -x i.rev) ≤ -x (Fin.rev 1) := by
        have e0 : Fin.rev (0 : Fin 3) = 2 := rfl
        have e1 : Fin.rev (1 : Fin 3) = 1 := rfl
        have e2 : Fin.rev (2 : Fin 3) = 0 := rfl
        simp only [center3, e0, e1, e2] at h ⊢
        linarith
      obtain ⟨v, hv⟩ := exists_generator_three hx' h'
      exact hasNonzeroMirror_reflect (hv.hasNonzeroMirror (by norm_num) hx')

/-! ## 4. The certificate in degree four (Section 4), on `[-64,64]` -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

def μ₄ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

def σ₄ (y : Fin 4 → ℝ) : ℝ := √((∑ i, (y i - μ₄ y) ^ 2) / 12)

def κ : ℝ := 171393 / 40

def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)

/-- (5.1).  The certificate `Φ₀` of (4.3) is `Ψ τ`. -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * truncPow 1 (μ₄ y + σ₄ y - t) - κ * truncPow 1 (μ₄ y - σ₄ y - t)
    + 249 * truncPow 2 (μ₄ y - t)

theorem μ₄_τ : μ₄ τ = 0 := by
  norm_num [μ₄, τ, Fin.sum_univ_four]

theorem σ₄_τ : σ₄ τ = 21 := by
  have : (∑ i, (τ i - μ₄ τ) ^ 2) / 12 = 21 ^ 2 := by
    rw [μ₄_τ]; norm_num [τ, Fin.sum_univ_four]
  rw [σ₄, this, Real.sqrt_sq (by norm_num)]

theorem eval_rootPoly_τ (t : ℝ) :
    (rootPoly τ).eval t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
  simp [rootPoly, τ, Fin.prod_univ_four, eval_mul]

/-- Positivity part of Proposition 4.1, via the four pieces (4.4). -/
theorem Ψ_τ_mul_pos (t : ℝ) (h1 : t ≠ -61) (h2 : t ≠ 11) (h3 : t ≠ 15) (h4 : t ≠ 35)
    (hl : -64 ≤ t) : 0 < Ψ τ t * (rootPoly τ).eval t := by
  have sq_pos' : ∀ a : ℝ, t ≠ a → 0 < (t - a) ^ 2 := fun a ha => by
    have : t - a ≠ 0 := sub_ne_zero.2 ha
    positivity
  rw [eval_rootPoly_τ]
  simp only [Ψ, μ₄_τ, σ₄_τ, truncPow, q, κ]
  rcases le_or_gt 21 t with h | h
  · -- `t ≥ 21`
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have : 0 < (t + 61) * (t - 11) * (t - 15) * ((t - 34) ^ 2 + 71) := by
      have : 0 < t + 61 := by linarith
      have : 0 < t - 11 := by linarith
      have : 0 < t - 15 := by linarith
      positivity
    nlinarith [mul_pos this (sq_pos' 35 h4)]
  rcases le_or_gt 0 t with h0 | h0
  · -- `0 ≤ t < 21`
    rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have : 0 < (77 - t) * (35 - t) * (t + 61) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith [mul_pos this (mul_pos (sq_pos' 11 h2) (sq_pos' 15 h3))]
  have hw : (t + 61) * (t - 11) * (t - 15) * (t - 35)
      = -((t + 61) * ((11 - t) * (15 - t) * (35 - t))) := by ring
  have hpos : 0 < (11 - t) * (15 - t) * (35 - t) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rcases le_or_gt (-21) t with hm | hm
  · -- `-21 ≤ t < 0` : the cubic is negative by convexity
    rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have hc : t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 < 0 := by
      nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h0.le) (by linarith : (0:ℝ) ≤ t + 21))
        (by linarith : (0:ℝ) ≤ t + 146 - 21)]
    have hω : (t + 61) * (t - 11) * (t - 15) * (t - 35) < 0 := by
      rw [hw]; exact neg_neg_of_pos (mul_pos (by linarith) hpos)
    refine mul_pos_of_neg_of_neg ?_ hω
    nlinarith [hc]
  · -- `-64 ≤ t < -21`
    rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
    have hf : (t + 64) * (t + 21) - 3087 / 40 < 0 := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t + 64) (by linarith : (0:ℝ) ≤ -21 - t)]
    have key : 0 < -((t + 64) * (t + 21) - 3087 / 40) * (t + 61) ^ 2 *
        ((11 - t) * (15 - t) * (35 - t)) :=
      mul_pos (mul_pos (neg_pos.2 hf) (by simpa using sq_pos' (-61) h1)) hpos
    rw [hw]
    nlinarith [key]

/-! ## 5. Stability (Section 5) -/

/-- (4.1): the breakpoints of `Ψ y` are zeros of `ω''` and `ω'''`. -/
theorem isRoot_derivatives {y : Fin 4 → ℝ} (hy : StrictMono y) :
    (derivative^[2] (rootPoly y)).IsRoot (μ₄ y + σ₄ y) ∧
    (derivative^[2] (rootPoly y)).IsRoot (μ₄ y - σ₄ y) ∧
    (derivative^[3] (rootPoly y)).IsRoot (μ₄ y) := by
  sorry

theorem Ψ_mem {y : Fin 4 → ℝ} (hy : StrictMono y) : Ψ y ∈ Sspace 4 (rootPoly y) := by
  obtain ⟨hp, hm, h3⟩ := isRoot_derivatives hy
  have hq : q ∈ Sspace 4 (rootPoly y) := by
    refine Submodule.subset_span <| Or.inl
      ⟨(X - C 35) * ((X - C 34) ^ 2 + C 71), ?_, by funext t; simp [q]⟩
    refine degree_le_natDegree.trans_lt ?_
    have : ((X - C 35) * ((X - C 34) ^ 2 + C 71) : ℝ[X]).natDegree < 4 :=
      lt_of_le_of_lt (b := 3) (by compute_degree) (by norm_num)
    exact_mod_cast this
  have hs : ∀ (s : ℕ) (c : ℝ), 1 ≤ s → s < 4 → (derivative^[s] (rootPoly y)).IsRoot c →
      (fun t => truncPow (s - 1) (c - t)) ∈ Sspace 4 (rootPoly y) := fun s c h1 h2 hc =>
    Submodule.subset_span <| Or.inr ⟨s, c, h1, h2, hc, rfl⟩
  have e : Ψ y = q + (1440 : ℝ) • (fun t => truncPow 1 (μ₄ y + σ₄ y - t))
      - κ • (fun t => truncPow 1 (μ₄ y - σ₄ y - t))
      + (249 : ℝ) • (fun t => truncPow 2 (μ₄ y - t)) := by
    funext t; simp [Ψ]
  rw [e]
  exact add_mem (sub_mem (add_mem hq (Submodule.smul_mem _ _ (hs 2 _ (by norm_num) (by norm_num) hp)))
    (Submodule.smul_mem _ _ (hs 2 _ (by norm_num) (by norm_num) hm)))
    (Submodule.smul_mem _ _ (hs 3 _ (by norm_num) (by norm_num) h3))

/-- `p_y`: the cubic interpolating `Ψ y` at the `yᵢ`. -/
def corr (y : Fin 4 → ℝ) : ℝ[X] := Lagrange.interpolate Finset.univ y (fun i => Ψ y (y i))

/-- `Φ_y = Ψ_y - p_y`. -/
def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ y t - (corr y).eval t

theorem Φ_mem {y : Fin 4 → ℝ} (hy : StrictMono y) : Φ y ∈ Sspace 4 (rootPoly y) := by
  have hc : (fun t => (corr y).eval t) ∈ Sspace 4 (rootPoly y) :=
    Submodule.subset_span <| Or.inl
      ⟨corr y, (Lagrange.degree_interpolate_lt _ hy.injective.injOn).trans_eq (by simp), rfl⟩
  exact (Sspace 4 (rootPoly y)).sub_mem (Ψ_mem hy) hc

theorem Ψ_τ_root (i : Fin 4) : Ψ τ (τ i) = 0 := by
  fin_cases i <;> simp only [Ψ, μ₄_τ, σ₄_τ] <;>
    norm_num [τ, q, κ, truncPow, Matrix.vecHead, Matrix.vecTail]

theorem Φ_τ : Φ τ = Ψ τ := by
  have : corr τ = 0 := by
    simp [corr, Lagrange.interpolate_apply, Ψ_τ_root]
  funext t; simp [Φ, this]

/-- The cubic which `Ψ y` coincides with near `τ i`. -/
def piece (y : Fin 4 → ℝ) (i : Fin 4) : ℝ[X] :=
  let Q : ℝ[X] := (X - C 35) * ((X - C 34) ^ 2 + C 71)
  let A : ℝ[X] := C 1440 * (C (μ₄ y + σ₄ y) - X)
  let B : ℝ[X] := C κ * (C (μ₄ y - σ₄ y) - X)
  let E : ℝ[X] := C 249 * (C (μ₄ y) - X) ^ 2
  ![Q + A - B + E, Q + A, Q + A, Q] i

theorem Ψ_eq_piece : ∀ᶠ y in 𝓝 τ, ∀ i, ∀ t ∈ Icc (τ i - 1) (τ i + 1),
    Ψ y t = (piece y i).eval t := by
  sorry

/-- (4.5): at each root, `Φ₀'` and `ω₀'` are non-zero with the same sign. -/
theorem slopes_τ (i : Fin 4) :
    0 < (derivative (piece τ i)).eval (τ i) * (derivative (rootPoly τ)).eval (τ i) := by
  fin_cases i <;>
    simp only [piece, μ₄_τ, σ₄_τ, rootPoly, Fin.prod_univ_four, sq, derivative_mul,
      derivative_sub, derivative_X, derivative_C] <;>
    norm_num [τ, κ, Matrix.vecHead, Matrix.vecTail]

/-- Near the roots: compare derivatives in `t`. -/
theorem eventually_pos_near_roots :
    ∃ δ > 0, ∀ᶠ y in 𝓝 τ, ∀ i, ∀ t ∈ Icc (τ i - δ) (τ i + δ), t ≠ y i →
      0 < Φ y t * (rootPoly y).eval t := by
  sorry

/-- Away from the roots: compactness. -/
theorem eventually_pos_away (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 τ, ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, δ ≤ |t - τ i|) →
      0 < Φ y t * (rootPoly y).eval t := by
  sorry

theorem eventually_admissible : ∀ᶠ y in 𝓝 τ, AdmissibleRoots (-64) 64 y := by
  have hm : ∀ᶠ y in 𝓝 τ, ∀ i, y i ∈ Ioo (-64 : ℝ) 64 := by
    refine eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_mem
      (Ioo_mem_nhds ?_ ?_) <;> fin_cases i <;> norm_num [τ]
  have hs : ∀ᶠ y : Fin 4 → ℝ in 𝓝 τ, ∀ i : Fin 3, y i.castSucc < y i.succ := by
    refine eventually_all.2 fun i =>
      (continuous_apply _).continuousAt.eventually_lt (continuous_apply _).continuousAt ?_
    fin_cases i <;> norm_num [τ, Matrix.vecHead, Matrix.vecTail]
  filter_upwards [hm, hs] with y h1 h2
  exact ⟨Fin.strictMono_iff_lt_succ.2 h2, h1⟩

/-- Proposition 5.1 (which contains the conclusion of Proposition 4.1 at `y = τ`). -/
theorem eventually_certificate :
    ∀ᶠ y in 𝓝 τ, AdmissibleRoots (-64) 64 y ∧
      IsCertificate 4 (-64) 64 (rootPoly y) (Φ y) := by
  obtain ⟨δ, hδ, hnear⟩ := eventually_pos_near_roots
  filter_upwards [eventually_admissible, hnear, eventually_pos_away δ hδ] with y ha hn hf
  refine ⟨ha, Φ_mem ha.strictMono, range y, finite_range y, fun t ht => ?_⟩
  by_cases h : ∃ i, |t - τ i| < δ
  · obtain ⟨i, hi⟩ := h
    have := abs_lt.1 hi
    exact hn i t ⟨by linarith, by linarith⟩ fun e => ht.2 ⟨i, e.symm⟩
  · push Not at h
    exact hf t ht.1 h

/-- Invariance under `t = T x`. -/
theorem onlyZeroMirror_of_scaled {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ}
    (h : OnlyZeroMirror n (-T) T (rootPoly fun i => T * x i)) :
    OnlyZeroMirror n (-1) 1 (rootPoly x) := by
  sorry

/-- **Theorem 1.1 (b)** -/
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ {x | AdmissibleRoots (-1) 1 x} ∧
      ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧
      ∀ x ∈ U, OnlyZeroMirror 4 (-1) 1 (rootPoly x) := by
  obtain ⟨V, hV, hVo, hτ⟩ := eventually_nhds_iff.1 eventually_certificate
  refine ⟨(fun x i => 64 * x i) ⁻¹' V, hVo.preimage (by fun_prop), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨hm, hb⟩, -⟩ := hV _ hx
    refine ⟨fun i j hij => by linarith [hm hij], fun i => ?_⟩
    have := hb i
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have : (fun i => 64 * (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) i) = τ := by
      funext i; fin_cases i <;> norm_num [τ, Matrix.vecHead, Matrix.vecTail]
    simpa [this] using hτ
  · intro x hx
    obtain ⟨ha, hc⟩ := hV _ hx
    exact onlyZeroMirror_of_scaled (by norm_num : (0:ℝ) < 64)
      (onlyZeroMirror_of_certificate (by norm_num) (by norm_num) ha hc)

end Mirror
