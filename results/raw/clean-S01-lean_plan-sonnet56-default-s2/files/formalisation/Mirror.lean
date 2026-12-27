/-
Skeleton for "Mirroring the sign patterns of the derivatives of a polynomial with real roots".
Every `sorry` is a proof obligation. No axioms are introduced.
Section and equation numbers refer to the paper.
-/
import Mathlib

noncomputable section

open Polynomial Set MeasureTheory Filter
open scoped Topology Nat

namespace Mirror

/-! ## §1 Definitions -/

/-- `ω = ∏ (X - rᵢ)`. -/
def rootPoly {n : ℕ} (r : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (r i))

/-- The roots are distinct, ordered and inside `(a, b)`. -/
def Admissible {n : ℕ} (a b : ℝ) (r : Fin n → ℝ) : Prop :=
  StrictMono r ∧ ∀ i, r i ∈ Ioo a b

/-- `Ω ∈ W^{n,1}(a,b)` together with the endpoint conditions (1.1). -/
structure IsTest (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b)
  absCont : AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc a b)) a b
  left : ∀ j < n, iteratedDerivWithin j Ω (Icc a b) a = 0
  right : ∀ j < n, iteratedDerivWithin j Ω (Icc a b) b = 0

/-- A mirror of `ω` on `[a, b]`: (1.1) and (1.2). Only the values of `Ω` on `[a,b]` matter. -/
structure IsMirror (n : ℕ) (ω : ℝ[X]) (a b : ℝ) (Ω : ℝ → ℝ) : Prop
    extends IsTest n a b Ω where
  /-- (1.2) for `s ≥ 1`, everywhere. -/
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc a b,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc a b) x
          * (derivative^[s] ω).eval x
  /-- (1.2) for `s = 0`, almost everywhere. -/
  sign₀ : ∀ᵐ x ∂volume.restrict (Icc a b),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc a b) x * ω.eval x

/-- "`Ω` is not the zero function" must be read on `[a,b]`, not on `ℝ`. -/
def NonzeroOn (a b : ℝ) (Ω : ℝ → ℝ) : Prop := ∃ x ∈ Icc a b, Ω x ≠ 0

def HasNonzeroMirror (n : ℕ) (ω : ℝ[X]) (a b : ℝ) : Prop :=
  ∃ Ω, IsMirror n ω a b Ω ∧ NonzeroOn a b Ω

def OnlyZeroMirror (n : ℕ) (ω : ℝ[X]) (a b : ℝ) : Prop :=
  ∀ Ω, IsMirror n ω a b Ω → EqOn Ω 0 (Icc a b)

/-! ## §2 Linear conditions and certificates -/

/-- `u₊^k`, with `u₊^0 = 1` if `u > 0` and `0` otherwise. -/
def trunc (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- The space `S_ω` of (2.1). -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun x => p.eval x} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).IsRoot c ∧
          f = fun x => trunc (s - 1) (c - x)})

/-- Rolle, one step: the roots of `ω'` strictly interlace those of `ω`. Iterate for `ω⁽ˢ⁾`. -/
theorem derivative_rootPoly {m : ℕ} (z : Fin (m + 1) → ℝ) (hz : StrictMono z) :
    ∃ w : Fin m → ℝ, derivative (rootPoly z) = C (m + 1 : ℝ) * rootPoly w ∧
      ∀ i : Fin m, z i.castSucc < w i ∧ w i < z i.succ := by
  sorry

/-- Iterated Rolle: `ω⁽ˢ⁾` has `n - s` simple roots, all in `(a, b)`. -/
theorem iterate_derivative_rootPoly {n : ℕ} {a b : ℝ} {r : Fin n → ℝ} (hr : Admissible a b r)
    (s : ℕ) (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, Admissible a b z ∧
      derivative^[s] (rootPoly r) = C (n.descFactorial s : ℝ) * rootPoly z := by
  induction s with
  | zero => exact ⟨r, hr, by simp⟩
  | succ s ih =>
    obtain ⟨z, hz, e⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - s = m + 1 := ⟨n - s - 1, by omega⟩
    have hm' : n - (s + 1) = m := by omega
    -- reindex `z` by `Fin (m + 1)`
    set z' : Fin (m + 1) → ℝ := z ∘ Fin.cast hm.symm with hz'
    have hz'm : StrictMono z' := hz.1.comp (Fin.cast_strictMono _)
    have hpr : rootPoly z = rootPoly z' :=
      (Fintype.prod_equiv (finCongr hm.symm) _ _ fun i => rfl).symm
    obtain ⟨w, hw, hi⟩ := derivative_rootPoly z' hz'm
    have hwm : StrictMono w := by
      intro i j hij
      have h1 : z' i.succ ≤ z' j.castSucc := hz'm.monotone (Fin.succ_le_castSucc_iff.2 hij)
      linarith [(hi i).2, (hi j).1]
    have hwI : ∀ i, w i ∈ Ioo a b := fun i =>
      ⟨(hz.2 _).1.trans (hi i).1, (hi i).2.trans (hz.2 _).2⟩
    refine ⟨w ∘ Fin.cast hm', ⟨hwm.comp (Fin.cast_strictMono _), fun i => hwI _⟩, ?_⟩
    have hpw : rootPoly (w ∘ Fin.cast hm') = rootPoly w :=
      Fintype.prod_equiv (finCongr hm') _ _ fun i => rfl
    have hc : (n.descFactorial (s + 1) : ℝ) = n.descFactorial s * (m + 1) := by
      rw [Nat.descFactorial_succ, hm]; push_cast; ring
    rw [Function.iterate_succ_apply', e, derivative_C_mul, hpr, hw, hpw, hc, C_mul, mul_assoc]

theorem mem_Ioo_of_isRoot_iterate_derivative {n s : ℕ} {a b c : ℝ} {r : Fin n → ℝ}
    (hr : Admissible a b r) (hs : s ≤ n) (hc : (derivative^[s] (rootPoly r)).IsRoot c) :
    c ∈ Ioo a b := by
  obtain ⟨z, hz, e⟩ := iterate_derivative_rootPoly hr s hs
  have h0 : (n.descFactorial s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (by omega))
  rw [e, IsRoot, eval_mul, eval_C] at hc
  have hc' := (mul_eq_zero.1 hc).resolve_left h0
  rw [rootPoly, eval_prod, Finset.prod_eq_zero_iff] at hc'
  obtain ⟨i, -, hi⟩ := hc'
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  exact hi ▸ hz.2 i

/-- **Proposition 2.1.** -/
theorem isMirror_iff {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {r : Fin n → ℝ}
    (hr : Admissible a b r) {Ω : ℝ → ℝ} (hΩ : IsTest n a b Ω) :
    IsMirror n (rootPoly r) a b Ω ↔
      (∀ᵐ x ∂volume.restrict (Icc a b),
        0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc a b) x * (rootPoly r).eval x) ∧
      (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (rootPoly r)).IsRoot c →
        iteratedDerivWithin (n - s) Ω (Icc a b) c = 0) := by
  sorry

/-- The top derivative of a `W^{n,1}` function is integrable. -/
theorem IsTest.intervalIntegrable_top {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {Ω : ℝ → ℝ} (hΩ : IsTest n a b Ω) :
    IntervalIntegrable (iteratedDerivWithin n Ω (Icc a b)) volume a b := by
  refine (hΩ.absCont.intervalIntegrable_deriv).congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  filter_upwards [Measure.ae_ne volume b] with x hxb hx
  rw [uIoc_of_le hab.le] at hx
  have hI : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxb)
  conv_rhs => rw [show n = (n - 1) + 1 by omega, iteratedDerivWithin_succ,
    derivWithin_of_mem_nhds hI]

/-- Identity (2.2): Taylor's formula at `a` with integral remainder. -/
theorem IsTest.integral_trunc_mul {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) {Ω : ℝ → ℝ} (hΩ : IsTest n a b Ω) :
    ∫ x in a..b, trunc (s - 1) (c - x) * iteratedDerivWithin n Ω (Icc a b) x
      = (s - 1)! * iteratedDerivWithin (n - s) Ω (Icc a b) c := by
  set I := Icc a b with hI
  have hIu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have haI : a ∈ I := left_mem_Icc.2 hab.le
  rcases hc.1.eq_or_lt with rfl | hac
  · rw [hΩ.left _ (by omega : n - s < n), mul_zero]
    apply intervalIntegral.integral_zero_ae
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hab.le] at hx
    simp [trunc, not_lt.2 hx.1.le]
  set F := iteratedDerivWithin (n - s) Ω I with hF
  set J := uIcc a c with hJ
  have hJc : J = Icc a c := uIcc_of_le hac.le
  have hJI : J ⊆ I := by rw [hJc]; exact Icc_subset_Icc le_rfl hc.2
  have hJu : UniqueDiffOn ℝ J := by rw [hJc]; exact uniqueDiffOn_Icc hac
  have hcd : ∀ j ≤ n - 1, ContDiffOn ℝ (n - 1 - j : ℕ) (iteratedDerivWithin j Ω I) I := by
    intro j
    induction j with
    | zero => intro _; simpa using hΩ.contDiff
    | succ j ih =>
      intro hj
      rw [iteratedDerivWithin_succ]
      refine (ih (by omega)).derivWithin hIu ?_
      exact_mod_cast (by omega : n - 1 - (j + 1) + 1 ≤ n - 1 - j)
  have hcomp : ∀ k, EqOn (iteratedDerivWithin k F I)
      (iteratedDerivWithin (k + (n - s)) Ω I) I := by
    intro k
    induction k with
    | zero => intro x _; simp [hF]
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, Nat.add_right_comm, iteratedDerivWithin_succ]
      exact derivWithin_congr ih (ih hx)
  have hFd : ContDiffOn ℝ (s - 1 : ℕ) F I := by
    have := hcd (n - s) (by omega)
    rwa [show n - 1 - (n - s) = s - 1 by omega] at this
  have hsub : ∀ k ≤ s - 1, EqOn (iteratedDerivWithin k F J) (iteratedDerivWithin k F I) J := by
    intro k hk x hx
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hJI hJu hIu (hFd.of_le (by exact_mod_cast hk)) hx]
  have htop : EqOn (iteratedDerivWithin (s - 1) F J) (iteratedDerivWithin (n - 1) Ω I) J := by
    intro x hx
    rw [hsub _ le_rfl hx, hcomp _ (hJI hx), show s - 1 + (n - s) = n - 1 by omega]
  have hac' : AbsolutelyContinuousOnInterval (iteratedDerivWithin (s - 1) F J) a c := by
    refine (hΩ.absCont.mono ?_).congr htop.symm
    rw [uIcc_of_le hab.le]; exact hJI
  have T := taylor_integral_remainder_of_absolutelyContinuous (f := F) (x := c) (x₀ := a)
    (n := s - 1) (hFd.mono hJI) hac'
  have hP : taylorWithinEval F (s - 1) J a c = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ s - 1 := by simpa [Nat.lt_succ_iff] using hk
    have haJ : a ∈ J := left_mem_uIcc
    rw [hsub k hk' haJ, hcomp k haI, hΩ.left _ (by omega), smul_zero]
  rw [← hJ, hP, sub_zero, show s - 1 + 1 = s by omega] at T
  -- restrict the integral on the left to `[a, c]`
  have hint := hΩ.intervalIntegrable_top (by omega) hab
  have hsplit : ∫ x in a..b, trunc (s - 1) (c - x) * iteratedDerivWithin n Ω I x
      = ∫ x in a..c, (c - x) ^ (s - 1) * iteratedDerivWithin n Ω I x := by
    have e : ∀ᵐ x ∂volume, x ∈ uIoc a b →
        trunc (s - 1) (c - x) * iteratedDerivWithin n Ω I x
          = (Iic c).indicator (fun x => (c - x) ^ (s - 1) * iteratedDerivWithin n Ω I x) x := by
      filter_upwards [Measure.ae_ne volume c] with x hxc _
      rcases lt_or_gt_of_ne hxc with h | h
      · simp [trunc, h, h.le]
      · simp [trunc, not_lt.2 h.le, not_le.2 h]
    rw [intervalIntegral.integral_congr_ae e]
    exact intervalIntegral.integral_indicator hc
  rw [hsplit]
  have e2 : ∀ᵐ t ∂volume, t ∈ uIoc a c →
      (c - t) ^ (s - 1) * iteratedDerivWithin n Ω I t
        = (s - 1)! * ((c - t) ^ (s - 1) / (s - 1)! * iteratedDerivWithin s F J t) := by
    filter_upwards [Measure.ae_ne volume c] with t htc ht
    rw [uIoc_of_le hac.le] at ht
    have htJ : J ∈ 𝓝 t := by rw [hJc]; exact Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htc)
    have htI : I ∈ 𝓝 t := mem_of_superset htJ hJI
    have : iteratedDerivWithin s F J t = iteratedDerivWithin n Ω I t := by
      rw [show s = (s - 1) + 1 by omega, iteratedDerivWithin_succ,
        show n = (n - 1) + 1 by omega, iteratedDerivWithin_succ,
        derivWithin_of_mem_nhds htJ, derivWithin_of_mem_nhds htI]
      exact Filter.EventuallyEq.deriv_eq (htop.eventuallyEq_of_mem htJ)
    rw [this]
    field_simp
  rw [intervalIntegral.integral_congr_ae e2, intervalIntegral.integral_const_mul, ← T]

/-- **Lemma 2.2.** Integrability is part of the statement, to make `integral_add` usable. -/
theorem integral_eq_zero_of_mem_S {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {r : Fin n → ℝ}
    (hr : Admissible a b r) {Ω : ℝ → ℝ} (hΩ : IsMirror n (rootPoly r) a b Ω)
    {Φ : ℝ → ℝ} (hΦ : Φ ∈ S n (rootPoly r)) :
    IntervalIntegrable (fun x => Φ x * iteratedDerivWithin n Ω (Icc a b) x) volume a b ∧
    ∫ x in a..b, Φ x * iteratedDerivWithin n Ω (Icc a b) x = 0 := by
  set g := iteratedDerivWithin n Ω (Icc a b) with hg
  have hint : IntervalIntegrable g volume a b := hΩ.toIsTest.intervalIntegrable_top hn hab
  -- the basic vanishing statement
  have key : ∀ t, 1 ≤ t → t ≤ n → ∀ c ∈ Icc a b,
      iteratedDerivWithin (n - t) Ω (Icc a b) c = 0 →
      ∫ x in a..b, trunc (t - 1) (c - x) * g x = 0 := by
    intro t h1 h2 c hc h0
    rw [hg, hΩ.toIsTest.integral_trunc_mul h1 h2 hab hc, h0, mul_zero]
  have htr : ∀ k c, IntervalIntegrable (fun x => trunc k (c - x) * g x) volume a b := by
    intro k c
    have e : (fun x => trunc k (c - x) * g x)
        = (Iio c).indicator (fun x => (c - x) ^ k * g x) := by
      funext x
      by_cases h : x < c
      · simp [trunc, h]
      · simp [trunc, h]
    have hm : IntervalIntegrable (fun x => (c - x) ^ k * g x) volume a b :=
      hint.continuousOn_mul (by fun_prop)
    rw [e, intervalIntegrable_iff]
    exact (intervalIntegrable_iff.1 hm).indicator measurableSet_Iio
  refine Submodule.span_induction (p := fun Φ _ =>
      IntervalIntegrable (fun x => Φ x * g x) volume a b ∧ ∫ x in a..b, Φ x * g x = 0)
    ?_ ?_ ?_ ?_ hΦ
  · rintro f (⟨p, hp, rfl⟩ | ⟨t, c, h1, h2, hc, rfl⟩)
    · refine ⟨hint.continuousOn_mul p.continuous.continuousOn, ?_⟩
      -- expand `p` in powers of `b - x`
      set P := p.comp (C b - X) with hP
      have hdeg : P.natDegree < n := by
        have h1 : (C b - X : ℝ[X]).natDegree ≤ 1 := by
          refine (natDegree_sub_le _ _).trans ?_
          simp
        have h2 : p.natDegree < n := by
          rcases eq_or_ne p 0 with rfl | h0
          · rw [natDegree_zero]; omega
          · exact (natDegree_lt_iff_degree_lt h0).2 hp
        calc P.natDegree ≤ p.natDegree * (C b - X : ℝ[X]).natDegree := natDegree_comp_le
          _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ h1
          _ < n := by simpa
      have e : ∀ x, p.eval x = ∑ k ∈ Finset.range n, P.coeff k * (b - x) ^ k := by
        intro x
        rw [← eval_eq_sum_range' hdeg]
        simp [hP, eval_comp]
      have e2 : ∀ᵐ x ∂volume, x ∈ uIoc a b →
          p.eval x * g x = ∑ k ∈ Finset.range n, P.coeff k * (trunc k (b - x) * g x) := by
        filter_upwards [Measure.ae_ne volume b] with x hxb hx
        rw [uIoc_of_le hab.le] at hx
        have : 0 < b - x := sub_pos.2 (lt_of_le_of_ne hx.2 hxb)
        rw [e x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [trunc, if_pos this, mul_assoc]
      rw [intervalIntegral.integral_congr_ae e2,
        intervalIntegral.integral_finsetSum fun k _ => (htr k b).const_mul _]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [intervalIntegral.integral_const_mul]
      have := key (k + 1) (by omega) (by omega) b (right_mem_Icc.2 hab.le)
        (hΩ.right _ (by omega))
      rw [Nat.add_sub_cancel] at this
      rw [this, mul_zero]
    · -- roots of derivatives lie in `(a, b)`
      have hcI : c ∈ Icc a b :=
        Ioo_subset_Icc_self (mem_Ioo_of_isRoot_iterate_derivative hr (by omega) hc)
      refine ⟨htr _ _, key t h1 (by omega) c hcI ?_⟩
      exact ((isMirror_iff hn hab hr hΩ.toIsTest).1 hΩ).2 t h1 h2 c hc
  · simp
  · rintro f₁ f₂ _ _ ⟨i₁, z₁⟩ ⟨i₂, z₂⟩
    simp only [Pi.add_apply, add_mul]
    exact ⟨i₁.add i₂, by rw [intervalIntegral.integral_add i₁ i₂, z₁, z₂, add_zero]⟩
  · rintro k f _ ⟨i, z⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact ⟨i.const_mul k, by rw [intervalIntegral.integral_const_mul, z, mul_zero]⟩

/-- A function with (1.1) and vanishing `n`-th derivative a.e. is zero. -/
theorem IsTest.eqOn_zero {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {Ω : ℝ → ℝ}
    (hΩ : IsTest n a b Ω)
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), iteratedDerivWithin n Ω (Icc a b) x = 0) :
    EqOn Ω 0 (Icc a b) := by
  sorry

structure IsCertificate (n : ℕ) (ω : ℝ[X]) (a b : ℝ) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ S n ω
  pos : {x ∈ Icc a b | ¬ 0 < Φ x * ω.eval x}.Finite

/-- **Corollary 2.3.** -/
theorem IsCertificate.onlyZeroMirror {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {r : Fin n → ℝ} (hr : Admissible a b r) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n (rootPoly r) a b Φ) :
    OnlyZeroMirror n (rootPoly r) a b := by
  intro Ω hΩ
  obtain ⟨hint, h0⟩ := integral_eq_zero_of_mem_S hn hab hr hΩ hΦ.mem
  refine hΩ.toIsTest.eqOn_zero hn hab ?_
  set g := iteratedDerivWithin n Ω (Icc a b) with hg
  have hfin : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Icc a b ∧ 0 < Φ x * (rootPoly r).eval x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (hΦ.pos.countable.ae_notMem volume)] with x hx hx'
    exact ⟨hx, by_contra fun h => hx' ⟨hx, h⟩⟩
  have hnn : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ (-1 : ℝ) ^ n * (Φ x * g x) := by
    filter_upwards [hfin, hΩ.sign₀] with x hx hs
    have h2 : 0 ≤ (-1 : ℝ) ^ n * (Φ x * g x) * (rootPoly r).eval x ^ 2 := by
      have := mul_nonneg hx.2.le hs
      linear_combination this
    have hw : (rootPoly r).eval x ≠ 0 := right_ne_zero_of_mul hx.2.ne'
    exact nonneg_of_mul_nonneg_left h2 (by positivity)
  have hz : (fun x => (-1 : ℝ) ^ n * (Φ x * g x)) =ᵐ[volume.restrict (Ioc a b)] 0 := by
    refine (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hnn) (hint.const_mul _)).1 ?_
    rw [intervalIntegral.integral_const_mul, h0, mul_zero]
  rw [restrict_Ioc_eq_restrict_Icc] at hz
  filter_upwards [hz, hfin] with x hx hx'
  have hΦ0 : Φ x ≠ 0 := left_ne_zero_of_mul hx'.2.ne'
  simpa [hΦ0] using hx

/-! ## Tools for constructing mirrors (used in §3) -/

/-- Build a test function from an explicit chain of derivatives `D 0, …, D (n-1)`.
This avoids computing `iteratedDerivWithin` in every construction. -/
theorem isTest_of_chain {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) (D : ℕ → ℝ → ℝ)
    (hD : ∀ j, j + 1 < n → ∀ x ∈ Icc a b, HasDerivWithinAt (D j) (D (j + 1) x) (Icc a b) x)
    (hac : AbsolutelyContinuousOnInterval (D (n - 1)) a b)
    (ha : ∀ j < n, D j a = 0) (hb : ∀ j < n, D j b = 0) :
    IsTest n a b (D 0) ∧
    (∀ j < n, EqOn (iteratedDerivWithin j (D 0) (Icc a b)) (D j) (Icc a b)) ∧
    (∀ᵐ x ∂volume.restrict (Icc a b),
      iteratedDerivWithin n (D 0) (Icc a b) x = deriv (D (n - 1)) x) := by
  sorry

/-- The hat function `H_{a,b,c}`. -/
def hat (a b c x : ℝ) : ℝ := max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

theorem lipschitz_hat {a b c : ℝ} (h₁ : a < b) (h₂ : b < c) : ∃ K, LipschitzWith K (hat a b c) := by
  sorry

theorem integral_hat {a b c l u : ℝ} (h₁ : a < b) (h₂ : b < c) (hl : l ≤ a) (hu : c ≤ u) :
    ∫ x in l..u, hat a b c x = (c - a) / 2 := by
  sorry

/-- Identity (3.1). -/
theorem integral_id_mul_hat {a b c l u : ℝ} (h₁ : a < b) (h₂ : b < c) (hl : l ≤ a) (hu : c ≤ u) :
    ∫ x in l..u, x * hat a b c x = (a + b + c) * (c - a) / 6 := by
  sorry

/-! ## §3 Degrees one, two and three -/

def Ω₁ (r : Fin 1 → ℝ) : ℝ → ℝ := hat (-1) (r 0) 1

theorem mirror_one {r : Fin 1 → ℝ} (hr : Admissible (-1) 1 r) :
    IsMirror 1 (rootPoly r) (-1) 1 (Ω₁ r) ∧ NonzeroOn (-1) 1 (Ω₁ r) := by
  sorry

def u₂ (r : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  let μ := (r 0 + r 1) / 2
  2 * (μ + 1)⁻¹ * hat (-1) (r 0) μ x - 2 * (1 - μ)⁻¹ * hat μ (r 1) 1 x

def Ω₂ (r : Fin 2 → ℝ) (x : ℝ) : ℝ := ∫ y in (-1 : ℝ)..x, u₂ r y

theorem mirror_two {r : Fin 2 → ℝ} (hr : Admissible (-1) 1 r) :
    IsMirror 2 (rootPoly r) (-1) 1 (Ω₂ r) ∧ NonzeroOn (-1) 1 (Ω₂ r) := by
  sorry

/-! ### Degree three -/

/-- Reflection `x ↦ -x`; needs `n` odd (only `n = 3` is used). -/
theorem IsMirror.reflect {n : ℕ} (hn : Odd n) {r : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror n (rootPoly r) (-1) 1 Ω) :
    IsMirror n (rootPoly fun i => -r i.rev) (-1) 1 (fun x => Ω (-x)) := by
  sorry

theorem HasNonzeroMirror.of_reflect {n : ℕ} (hn : Odd n) {r : Fin n → ℝ}
    (h : HasNonzeroMirror n (rootPoly fun i => -r i.rev) (-1) 1) :
    HasNonzeroMirror n (rootPoly r) (-1) 1 := by
  sorry

/-- The data of the degree-three construction: `μ`, and the zeros `μ ∓ σ` of `ω'`. -/
structure Cubic where
  (x₁ x₂ x₃ μ σ : ℝ)
  h₁ : -1 < x₁
  h₃ : x₃ < 1
  mean : x₁ + x₂ + x₃ = 3 * μ
  σ_pos : 0 < σ
  i₁ : x₁ < μ - σ
  i₂ : μ - σ < x₂
  i₃ : x₂ < μ + σ
  i₄ : μ + σ < x₃
  wlog : μ ≤ x₂

theorem exists_cubic {r : Fin 3 → ℝ} (hr : Admissible (-1) 1 r)
    (h : (r 0 + r 1 + r 2) / 3 ≤ r 1) :
    ∃ c : Cubic, c.x₁ = r 0 ∧ c.x₂ = r 1 ∧ c.x₃ = r 2 ∧
      (derivative (rootPoly r)).IsRoot (c.μ - c.σ) ∧
      (derivative (rootPoly r)).IsRoot (c.μ + c.σ) := by
  sorry

/-- Conditions (3.3), (3.4) and the monotonicity of `v = Ω''`. -/
structure IsProfile (c : Cubic) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K v
  z₀ : v (-1) = 0
  z₁ : v (c.μ - c.σ) = 0
  z₂ : v (c.μ + c.σ) = 0
  z₃ : v 1 = 0
  int_left : ∫ x in (-1 : ℝ)..c.μ, v x = 0
  int_right : ∫ x in c.μ..(1 : ℝ), v x = 0
  moment : ∫ x in (-1 : ℝ)..1, (x - c.μ) * v x = 0
  up₁ : MonotoneOn v (Icc (-1) c.x₁)
  down₁ : AntitoneOn v (Icc c.x₁ c.x₂)
  up₂ : MonotoneOn v (Icc c.x₂ c.x₃)
  down₂ : AntitoneOn v (Icc c.x₃ 1)
  ne : NonzeroOn (-1) 1 v

/-- The class `𝓑`. -/
structure IsBump (c : Cubic) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K B
  nonneg : ∀ x, 0 ≤ B x
  supp : ∀ x ∉ Ioo (c.μ - c.σ) (c.μ + c.σ), B x = 0
  mono : MonotoneOn B (Icc (c.μ - c.σ) c.x₂)
  anti : AntitoneOn B (Icc c.x₂ (c.μ + c.σ))
  ne : ∃ x, B x ≠ 0

/-- `d₁ = μ - x₁`, `d₃ = x₃ - η/6 - μ`, see (3.5). -/
def Cubic.kern (c : Cubic) (η x : ℝ) : ℝ :=
  if x < c.μ then -(c.μ - c.x₁) + (c.μ - x) else (c.x₃ - η / 6 - c.μ) - (x - c.μ)

def Cubic.M (c : Cubic) (η : ℝ) (B : ℝ → ℝ) : ℝ :=
  ∫ x in (c.μ - c.σ)..(c.μ + c.σ), c.kern η x * B x

/-- `η` is small enough. -/
structure Cubic.Small (c : Cubic) (η : ℝ) : Prop where
  pos : 0 < η
  l₁ : -1 < c.x₁ - η
  r₁ : c.x₁ + η < c.μ - c.σ
  l₃ : c.μ + c.σ < c.x₃ - η
  r₃ : c.x₃ + η < 1

theorem Cubic.exists_small (c : Cubic) : ∃ η, c.Small η := by
  sorry

/-- Intermediate value theorem on the segment `[B'', B']`. -/
theorem Cubic.exists_bump_M_eq_zero (c : Cubic) {η : ℝ} (hη : c.Small η) :
    ∃ B, IsBump c B ∧ c.M η B = 0 := by
  -- needs `M B' > 0` for `B' = hat (x₂-δ) x₂ (μ+σ)`, `M B'' < 0` for the trapezoid `B''`
  sorry

/-- `v_B = p B₁ - B + q B₃` is a profile when `M B = 0`. -/
theorem Cubic.isProfile_of_bump (c : Cubic) {η : ℝ} (hη : c.Small η) {B : ℝ → ℝ}
    (hB : IsBump c B) (hM : c.M η B = 0) :
    IsProfile c (fun x =>
      (∫ t in (c.μ - c.σ)..c.μ, B t) * (η⁻¹ * hat (c.x₁ - η) c.x₁ (c.x₁ + η) x)
      - B x
      + (∫ t in c.μ..(c.μ + c.σ), B t)
          * (4 / 3 * η⁻¹ * hat (c.x₃ - η) c.x₃ (c.x₃ + η / 2) x)) := by
  sorry

theorem mirror_three_of_profile {r : Fin 3 → ℝ} (hr : Admissible (-1) 1 r) (c : Cubic)
    (h₁ : c.x₁ = r 0) (h₂ : c.x₂ = r 1) (h₃ : c.x₃ = r 2)
    (hm₁ : (derivative (rootPoly r)).IsRoot (c.μ - c.σ))
    (hm₂ : (derivative (rootPoly r)).IsRoot (c.μ + c.σ))
    {v : ℝ → ℝ} (hv : IsProfile c v) :
    let Ω := fun x => ∫ y in (-1 : ℝ)..x, (x - y) * v y
    IsMirror 3 (rootPoly r) (-1) 1 Ω ∧ NonzeroOn (-1) 1 Ω := by
  sorry

/-- Degree three under the normalisation (3.2). Proved from the lemmas above. -/
theorem mirror_three_of_le {r : Fin 3 → ℝ} (hr : Admissible (-1) 1 r)
    (h : (r 0 + r 1 + r 2) / 3 ≤ r 1) : HasNonzeroMirror 3 (rootPoly r) (-1) 1 := by
  obtain ⟨c, h₁, h₂, h₃, hm₁, hm₂⟩ := exists_cubic hr h
  obtain ⟨η, hη⟩ := c.exists_small
  obtain ⟨B, hB, hM⟩ := c.exists_bump_M_eq_zero hη
  exact ⟨_, mirror_three_of_profile hr c h₁ h₂ h₃ hm₁ hm₂ (c.isProfile_of_bump hη hB hM)⟩

theorem mirror_three {r : Fin 3 → ℝ} (hr : Admissible (-1) 1 r) :
    HasNonzeroMirror 3 (rootPoly r) (-1) 1 := by
  rcases le_or_gt ((r 0 + r 1 + r 2) / 3) (r 1) with h | h
  · exact mirror_three_of_le hr h
  · have hr' : Admissible (-1) 1 (fun i : Fin 3 => -r i.rev) := by
      refine ⟨fun i j hij => neg_lt_neg (hr.1 (Fin.rev_lt_rev.2 hij)), fun i => ?_⟩
      have := hr.2 i.rev
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    refine HasNonzeroMirror.of_reflect (by decide) (mirror_three_of_le hr' ?_)
    have e0 : (0 : Fin 3).rev = 2 := by decide
    have e1 : (1 : Fin 3).rev = 1 := by decide
    have e2 : (2 : Fin 3).rev = 0 := by decide
    simp only [e0, e1, e2]
    linarith

/-! ## §4 The certificate in degree four, on `[-64, 64]` -/

/-- The point (1.3), rescaled. -/
def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]

def κ : ℝ := 171393 / 40

def q : ℝ[X] := (X - C 35) * ((X - C 34) ^ 2 + C 71)

/-- (5.1) with free breakpoint parameters; `Φ₀ = Ψ 0 21` is (4.3). -/
def Ψ (μ σ t : ℝ) : ℝ :=
  q.eval t + 1440 * trunc 1 (μ + σ - t) - κ * trunc 1 (μ - σ - t) + 249 * trunc 2 (μ - t)

def Φ₀ : ℝ → ℝ := Ψ 0 21

def μ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4

def σ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - μ y) ^ 2) / 12)

/-- (4.1)–(4.2). -/
theorem Ψ_mem_S (y : Fin 4 → ℝ) (hy : StrictMono y) :
    Ψ (μ y) (σ y) ∈ S 4 (rootPoly y) := by
  sorry

theorem μ_τ : μ τ = 0 := by
  simp [μ, τ, Fin.sum_univ_four]; norm_num

theorem σ_τ : σ τ = 21 := by
  have h : (∑ i, (τ i - μ τ) ^ 2) / 12 = 21 ^ 2 := by
    rw [μ_τ]; simp [τ, Fin.sum_univ_four]; norm_num
  rw [σ, h, Real.sqrt_sq (by norm_num)]

theorem eval_rootPoly_τ (t : ℝ) :
    (rootPoly τ).eval t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
  simp [rootPoly, τ, Fin.prod_univ_four, eval_mul]

/-! The four branches (4.4). -/

theorem Φ₀_I {t : ℝ} (h : t ≤ -21) : Φ₀ t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by
  have a : 0 < 0 + 21 - t := by linarith
  have c : 0 < (0:ℝ) - t := by linarith
  rcases h.lt_or_eq with h | rfl
  · have b : 0 < 0 - 21 - t := by linarith
    simp only [Φ₀, Ψ, trunc, if_pos a, if_pos b, if_pos c]
    simp [q, κ]; ring
  · norm_num [Φ₀, Ψ, trunc, q, κ]

theorem Φ₀_II {t : ℝ} (h₁ : -21 ≤ t) (h₂ : t ≤ 0) :
    Φ₀ t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by
  have a : 0 < 0 + 21 - t := by linarith
  have b : ¬ 0 < 0 - 21 - t := by linarith
  rcases h₂.lt_or_eq with h | rfl
  · have c : 0 < (0:ℝ) - t := by linarith
    simp only [Φ₀, Ψ, trunc, if_pos a, if_neg b, if_pos c]
    simp [q]; ring
  · norm_num [Φ₀, Ψ, trunc, q]

theorem Φ₀_III {t : ℝ} (h₁ : 0 ≤ t) (h₂ : t ≤ 21) : Φ₀ t = (t - 11) * (t - 15) * (t - 77) := by
  have b : ¬ 0 < 0 - 21 - t := by linarith
  have c : ¬ 0 < (0:ℝ) - t := by linarith
  rcases h₂.lt_or_eq with h | rfl
  · have a : 0 < 0 + 21 - t := by linarith
    simp only [Φ₀, Ψ, trunc, if_pos a, if_neg b, if_neg c]
    simp [q]; ring
  · norm_num [Φ₀, Ψ, trunc, q]

theorem Φ₀_IV {t : ℝ} (h : 21 ≤ t) : Φ₀ t = (t - 35) * ((t - 34) ^ 2 + 71) := by
  have a : ¬ 0 < 0 + 21 - t := by linarith
  have b : ¬ 0 < 0 - 21 - t := by linarith
  have c : ¬ 0 < (0:ℝ) - t := by linarith
  simp only [Φ₀, Ψ, trunc, if_neg a, if_neg b, if_neg c]
  simp [q]

/-- **Proposition 4.1**, sign part. -/
theorem Φ₀_mul_pos {t : ℝ} (ht : t ∈ Icc (-64 : ℝ) 64) (h : ∀ i, t ≠ τ i) :
    0 < Φ₀ t * (rootPoly τ).eval t := by
  have h0 : t + 61 ≠ 0 := fun e => h 0 (by simp [τ]; linarith)
  have h1 : t - 11 ≠ 0 := fun e => h 1 (by simp [τ]; linarith)
  have h2 : t - 15 ≠ 0 := fun e => h 2 (by simp [τ]; linarith)
  have h3 : t - 35 ≠ 0 := fun e => h 3 (by simp [τ]; linarith)
  rw [eval_rootPoly_τ]
  rcases le_or_gt t (-21) with a | a
  · rw [Φ₀_I a]
    have hg : (t + 64) * (t + 21) - 3087 / 40 < 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t + 64 by linarith [ht.1])
        (show t + 21 ≤ 0 by linarith)]
    have hw : (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    have := mul_pos (mul_self_pos.2 h0) (mul_pos_of_neg_of_neg hg hw)
    linear_combination this
  rcases le_or_gt t 0 with b | b
  · rw [Φ₀_II a.le b]
    have hΦ : t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 < 0 := by
      -- chord bound from convexity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0 ≤ t + 21 by linarith)
        (show 0 ≤ -t by linarith)) (show -(t + 125) ≤ 0 by linarith)]
    have hw : (t + 61) * (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)) (by linarith)
    exact mul_pos_of_neg_of_neg hΦ hw
  rcases le_or_gt t 21 with c | c
  · rw [Φ₀_III b.le c]
    have hk : 0 < (t - 77) * (t - 35) * (t + 61) :=
      mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    have := mul_pos (mul_self_pos.2 (mul_ne_zero h1 h2)) hk
    linear_combination this
  · rw [Φ₀_IV c.le]
    have hk : 0 < ((t - 34) ^ 2 + 71) * ((t + 61) * (t - 11) * (t - 15)) :=
      mul_pos (by positivity) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    have := mul_pos (mul_self_pos.2 h3) hk
    linear_combination this

theorem admissible_τ : Admissible (-64) 64 τ := by
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> simp [τ] <;> norm_num
  · fin_cases i <;> constructor <;> simp [τ] <;> norm_num

theorem certificate_τ : IsCertificate 4 (rootPoly τ) (-64) 64 Φ₀ := by
  refine ⟨?_, (Set.finite_range τ).subset fun t ht => ?_⟩
  · have := Ψ_mem_S τ admissible_τ.1
    rwa [μ_τ, σ_τ] at this
  · by_contra h
    exact ht.2 (Φ₀_mul_pos ht.1 fun i hi => h ⟨i, hi.symm⟩)

/-! ## §5 Stability -/

/-- The correcting cubic `p_y`. -/
def p (y : Fin 4 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ y (fun i => Ψ (μ y) (σ y) (y i))

/-- `Φ_y = Ψ_y - p_y`. -/
def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ := Ψ (μ y) (σ y) t - (p y).eval t

theorem Φ_mem_S (y : Fin 4 → ℝ) (hy : StrictMono y) : Φ y ∈ S 4 (rootPoly y) := by
  sorry

theorem Φ_root (y : Fin 4 → ℝ) (hy : StrictMono y) (i : Fin 4) : Φ y (y i) = 0 := by
  sorry

/-- `Φ_y → Φ₀` uniformly on `[-64,64]`, phrased as joint continuity at `τ × [-64,64]`. -/
theorem continuousAt_Φ (t : ℝ) : ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ => Φ z.1 z.2) (τ, t) := by
  sorry

/-- The polynomial which `Ψ_y` equals near the `i`-th root. -/
def branch (μ σ : ℝ) : Fin 4 → ℝ[X] :=
  ![q + C 1440 * (C (μ + σ) - X) - C κ * (C (μ - σ) - X) + C 249 * (C μ - X) ^ 2,
    q + C 1440 * (C (μ + σ) - X),
    q + C 1440 * (C (μ + σ) - X),
    q]

theorem Φ_eq_branch : ∀ᶠ y in 𝓝 τ, ∀ i, ∀ t ∈ Icc (τ i - 1) (τ i + 1),
    Φ y t = (branch (μ y) (σ y) i - p y).eval t := by
  sorry

/-- (4.5): the only numerical fact about derivatives that is needed. -/
theorem deriv_branch_τ (i : Fin 4) :
    0 < (derivative (branch 0 21 i)).eval (τ i) * (derivative (rootPoly τ)).eval (τ i) := by
  fin_cases i <;>
    simp [branch, q, κ, τ, rootPoly, Fin.prod_univ_four, derivative_mul, derivative_pow] <;>
    norm_num

/-- Near each root, for `y` near `τ`, both derivatives keep the same constant sign. -/
theorem eventually_deriv_mul_pos (i : Fin 4) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝 τ,
    ∀ s ∈ Icc (τ i - δ) (τ i + δ), ∀ t ∈ Icc (τ i - δ) (τ i + δ),
      0 < (derivative (branch (μ y) (σ y) i - p y)).eval s
            * (derivative (rootPoly y)).eval t := by
  sorry

/-- Two polynomials with a common zero `z` and derivatives of the same sign. -/
theorem mul_pos_of_deriv_mul_pos {f g : ℝ[X]} {l u z : ℝ} (hz : z ∈ Icc l u)
    (hf : f.IsRoot z) (hg : g.IsRoot z)
    (h : ∀ s ∈ Icc l u, ∀ t ∈ Icc l u, 0 < (derivative f).eval s * (derivative g).eval t)
    {x : ℝ} (hx : x ∈ Icc l u) (hxz : x ≠ z) : 0 < f.eval x * g.eval x := by
  sorry

theorem eventually_admissible : ∀ᶠ y in 𝓝 τ, Admissible (-64) 64 y := by
  sorry

/-- The core of **Proposition 5.1**: `Φ_y` is a certificate. -/
theorem eventually_certificate :
    ∀ᶠ y in 𝓝 τ, IsCertificate 4 (rootPoly y) (-64) 64 (Φ y) := by
  sorry

/-- **Proposition 5.1.** -/
theorem eventually_onlyZeroMirror : ∀ᶠ y in 𝓝 τ, OnlyZeroMirror 4 (rootPoly y) (-64) 64 := by
  filter_upwards [eventually_certificate, eventually_admissible] with y hc ha
  exact hc.onlyZeroMirror (by norm_num) (by norm_num) ha

/-- Scaling `t = T x`. -/
theorem IsMirror.scale {n : ℕ} {r : Fin n → ℝ} {Ω : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h : IsMirror n (rootPoly r) (-1) 1 Ω) :
    IsMirror n (rootPoly fun i => T * r i) (-T) T (fun t => Ω (t / T)) := by
  sorry

theorem OnlyZeroMirror.unscale {n : ℕ} {r : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (h : OnlyZeroMirror n (rootPoly fun i => T * r i) (-T) T) :
    OnlyZeroMirror n (rootPoly r) (-1) 1 := by
  intro Ω hΩ x hx
  have hx' : T * x ∈ Icc (-T) T :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  simpa [hT.ne'] using h _ (hΩ.scale hT) hx'

/-! ## Theorem 1.1 -/

theorem theorem_1_1_a {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : Admissible (-1) 1 x) : HasNonzeroMirror n (rootPoly x) (-1) 1 := by
  interval_cases n
  · exact ⟨_, mirror_one hx⟩
  · exact ⟨_, mirror_two hx⟩
  · exact mirror_three hx

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (fun i => τ i / 64) ∈ U ∧
    ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror 4 (rootPoly x) (-1) 1 := by
  obtain ⟨V, hV, hVo, hτV⟩ :=
    _root_.eventually_nhds_iff.1 (eventually_onlyZeroMirror.and eventually_admissible)
  refine ⟨(fun x i => 64 * x i) ⁻¹' V, hVo.preimage (by fun_prop), ?_, fun x hx => ?_⟩
  · have : (fun i => 64 * (τ i / 64)) = τ := by funext i; ring
    simpa [this] using hτV
  · obtain ⟨h0, had⟩ := hV _ hx
    refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, h0.unscale (by norm_num)⟩
    · have := had.1 hij; linarith
    · have := had.2 i
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

end Mirror

#print axioms Mirror.theorem_1_1_a
#print axioms Mirror.theorem_1_1_b
