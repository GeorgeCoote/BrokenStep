/- Complete proofs (no `sorry`) of the delicate statements of `Statements.lean`. -/
import Statements

open Polynomial MeasureTheory Set Filter
open scoped Topology Nat

namespace Mirror
noncomputable section

/-! ### Sanity check: the zero function is a mirror, as the paper says -/

theorem isMirror_zero (n : ℕ) (a b : ℝ) (ω : ℝ[X]) : IsMirror n a b ω (fun _ => 0) := by
  have hD : ∀ j, D a b j (fun _ => (0:ℝ)) = fun _ => 0 := fun j => by
    funext x; simp [D]
  refine ⟨⟨contDiffOn_const, ?_, by simp [hD], by simp [hD]⟩, ?_, ?_⟩
  · rw [hD]
    exact (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact Eventually.of_forall fun x => by simp [topD, hD]
  · intro s _ _ x _; simp [hD]

/-! ### Basic facts -/

lemma tp_succ (k : ℕ) (u : ℝ) : tp (k + 1) u = max u 0 ^ (k + 1) := by
  unfold tp; split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h), zero_pow k.succ_ne_zero]

lemma Ψ_eq (μ σ t : ℝ) : Ψ μ σ t = q t + 1440 * max (μ + σ - t) 0
    - 171393 / 40 * max (μ - σ - t) 0 + 249 * max (μ - t) 0 ^ 2 := by
  simp only [Ψ, tp_succ, zero_add, Nat.reduceAdd, pow_one]

lemma eval_rootPoly4 (y : Fin 4 → ℝ) (t : ℝ) :
    (rootPoly y).eval t = (t - y 0) * (t - y 1) * (t - y 2) * (t - y 3) := by
  simp [rootPoly, Fin.prod_univ_four]

lemma poly_mem_Sspace (a b : ℝ) (ω P : ℝ[X]) (hP : P.natDegree < 4) :
    (fun t => P.eval t) ∈ Sspace 4 a b ω := by
  have : (fun t => P.eval t) = ∑ k : Fin 4, P.coeff k • fun t : ℝ => t ^ (k : ℕ) := by
    funext t
    rw [eval_eq_sum_range' hP, Finset.sum_apply,
      ← Fin.sum_univ_eq_sum_range (fun k => P.coeff k * t ^ k)]
    simp
  rw [this]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨k, rfl⟩))

lemma tp_mem {a b : ℝ} {ω : ℝ[X]} (s k : ℕ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hk : s - 1 = k)
    (c : ℝ) (hc : c ∈ Icc a b) (hr : (derivative^[s] ω).IsRoot c) :
    (fun t => tp k (c - t)) ∈ Sspace 4 a b ω := by
  subst hk
  exact Submodule.subset_span (Or.inr ⟨s, hs1, hs3, c, hc, hr, rfl⟩)

lemma root2 (y : Fin 4 → ℝ) (μ σ c : ℝ)
    (hs : σ ^ 2 = ((y 0 - μ) ^ 2 + (y 1 - μ) ^ 2 + (y 2 - μ) ^ 2 + (y 3 - μ) ^ 2) / 12)
    (hm : 4 * μ = y 0 + y 1 + y 2 + y 3) (hc : (c - μ) ^ 2 = σ ^ 2) :
    (derivative^[2] (rootPoly y)).IsRoot c := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  simp [rootPoly, Fin.prod_univ_four, derivative_mul, IsRoot]
  linear_combination 12 * hc + 12 * hs + (6 * c - 2 * μ - y 0 - y 1 - y 2 - y 3) * hm

lemma root3 (y : Fin 4 → ℝ) (μ : ℝ) (hm : 4 * μ = y 0 + y 1 + y 2 + y 3) :
    (derivative^[3] (rootPoly y)).IsRoot μ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  simp [rootPoly, Fin.prod_univ_four, derivative_mul, IsRoot]
  linear_combination 6 * hm

lemma q_mem (a b : ℝ) (ω : ℝ[X]) : q ∈ Sspace 4 a b ω := by
  have e : q = fun t => (X ^ 3 - C 103 * X ^ 2 + C 3607 * X - C 42945 : ℝ[X]).eval t := by
    funext t; simp [q]; ring
  rw [e]
  refine poly_mem_Sspace _ _ _ _ (lt_of_le_of_lt (b := 3) ?_ (by decide))
  compute_degree

lemma Ψ_mem_aux (y : Fin 4 → ℝ) (μ σ : ℝ)
    (hs : σ ^ 2 = ((y 0 - μ) ^ 2 + (y 1 - μ) ^ 2 + (y 2 - μ) ^ 2 + (y 3 - μ) ^ 2) / 12)
    (hm : 4 * μ = y 0 + y 1 + y 2 + y 3)
    (h1 : μ + σ ∈ Icc (-64 : ℝ) 64) (h2 : μ - σ ∈ Icc (-64 : ℝ) 64)
    (h3 : μ ∈ Icc (-64 : ℝ) 64) :
    Ψ μ σ ∈ Sspace 4 (-64) 64 (rootPoly y) := by
  have m1 := tp_mem (ω := rootPoly y) 2 1 (by decide) (by decide) rfl _ h1
    (root2 y μ σ _ hs hm (by ring))
  have m2 := tp_mem (ω := rootPoly y) 2 1 (by decide) (by decide) rfl _ h2
    (root2 y μ σ _ hs hm (by ring))
  have m3 := tp_mem (ω := rootPoly y) 3 2 (by decide) (by decide) rfl _ h3 (root3 y μ hm)
  have e : Ψ μ σ = q + (1440 : ℝ) • (fun t => tp 1 (μ + σ - t))
      - (171393 / 40 : ℝ) • (fun t => tp 1 (μ - σ - t)) + (249 : ℝ) • (fun t => tp 2 (μ - t)) := by
    funext t; rfl
  rw [e]
  exact add_mem (sub_mem (add_mem (q_mem _ _ _) (Submodule.smul_mem _ _ m1))
    (Submodule.smul_mem _ _ m2)) (Submodule.smul_mem _ _ m3)

/-- (4.2), under the (automatically true, by Rolle) condition that the zeros lie in the interval. -/
lemma Ψ_mem {y : Fin 4 → ℝ} (h1 : mean y + spread y ∈ Icc (-64 : ℝ) 64)
    (h2 : mean y - spread y ∈ Icc (-64 : ℝ) 64) (h3 : mean y ∈ Icc (-64 : ℝ) 64) :
    Ψ (mean y) (spread y) ∈ Sspace 4 (-64) 64 (rootPoly y) := by
  refine Ψ_mem_aux y _ _ ?_ ?_ h1 h2 h3
  · rw [spread, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  · rw [mean, Fin.sum_univ_four]; ring

lemma mean_τ : mean τ = 0 := by
  simp [mean, τ, Fin.sum_univ_four]; norm_num

lemma spread_τ : spread τ = 21 := by
  rw [spread, mean_τ]
  have : (∑ i, (τ i - 0) ^ 2) / 12 = 21 ^ 2 := by
    simp [τ, Fin.sum_univ_four]; norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

/-! ### Proposition 4.1 -/

lemma Φ₀_pos (t : ℝ) (ht : t ∈ Icc (-64 : ℝ) 64) (hne : ∀ i, t ≠ τ i) :
    0 < Ψ 0 21 t * (rootPoly τ).eval t := by
  have h0 : t + 61 ≠ 0 := fun h => hne 0 (by simp [τ]; linarith)
  have h1 : t - 11 ≠ 0 := fun h => hne 1 (by simp [τ]; linarith)
  have h2 : t - 15 ≠ 0 := fun h => hne 2 (by simp [τ]; linarith)
  have h3 : t - 35 ≠ 0 := fun h => hne 3 (by simp [τ]; linarith)
  have hω : (rootPoly τ).eval t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
    rw [eval_rootPoly4]; simp [τ]
  rw [hω, Ψ_eq, q]
  obtain ⟨hl, hr⟩ := ht
  rcases le_total t (-21) with a | a
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 0 + 21 - t),
      max_eq_left (by linarith : (0:ℝ) ≤ 0 - 21 - t), max_eq_left (by linarith : (0:ℝ) ≤ 0 - t)]
    have g : (t + 64) * (t + 21) - 3087 / 40 < 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t + 64)
        (by linarith : t + 21 ≤ 0)]
    have k : 0 < (t - 11) * (t - 15) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have := mul_pos (mul_pos (mul_pos_of_neg_of_neg g (by linarith : t - 35 < 0)) k)
      (sq_pos_of_ne_zero h0)
    linear_combination this
  rcases le_total t 0 with b | b
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 0 + 21 - t),
      max_eq_right (by linarith : 0 - 21 - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ 0 - t)]
    have g : t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 < 0 := by
      have : t ^ 2 ≤ -21 * t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ t + 146), sq_nonneg (t + 21)]
    have w : (t + 61) * (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)) (by linarith)
    have := mul_pos_of_neg_of_neg g w
    linear_combination this
  rcases le_total t 21 with c | c
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 0 + 21 - t),
      max_eq_right (by linarith : 0 - 21 - t ≤ 0), max_eq_right (by linarith : 0 - t ≤ 0)]
    have k : 0 < (t - 77) * (t - 35) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have := mul_pos (mul_pos (mul_pos k (by linarith : 0 < t + 61)) (sq_pos_of_ne_zero h1))
      (sq_pos_of_ne_zero h2)
    linear_combination this
  · rw [max_eq_right (by linarith : 0 + 21 - t ≤ 0),
      max_eq_right (by linarith : 0 - 21 - t ≤ 0), max_eq_right (by linarith : 0 - t ≤ 0)]
    have g : 0 < (t - 34) ^ 2 + 71 := by positivity
    have := mul_pos (mul_pos (mul_pos (mul_pos g (by linarith : 0 < t + 61))
      (by linarith : 0 < t - 11)) (by linarith : 0 < t - 15)) (sq_pos_of_ne_zero h3)
    linear_combination this

theorem prop41' : IsCertificate 4 (-64) 64 (rootPoly τ) (Ψ 0 21) := by
  refine ⟨?_, (finite_range τ).subset fun t ht => ?_⟩
  · have := Ψ_mem (y := τ) (by rw [mean_τ, spread_τ]; norm_num)
      (by rw [mean_τ, spread_τ]; norm_num) (by rw [mean_τ]; norm_num)
    rwa [mean_τ, spread_τ] at this
  · by_contra h
    exact ht.2 (Φ₀_pos t ht.1 fun i e => h ⟨i, e.symm⟩)

/-! ### The paper's proof of Proposition 5.1 does not work as written -/

theorem paper_choice_fails' : ∀ ε > 0, ∃ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) ∧
    ¬ IsCertificate 4 (-64) 64 (rootPoly y) (Ψ (mean y) (spread y)) := by
  intro ε hε
  obtain ⟨h, h0, h1, hh⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h < ε :=
    ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  refine ⟨![-61, 11, 15, 35 + h], fun i => ?_, fun cert => ?_⟩
  · fin_cases i <;> simp [τ, abs_of_pos h0] <;> linarith
  set y : Fin 4 → ℝ := ![-61, 11, 15, 35 + h] with hy
  have hμ : mean y = h / 4 := by simp [mean, hy, Fin.sum_univ_four]; ring
  have hσ : spread y ≤ 22 := by
    rw [spread, Real.sqrt_le_left (by norm_num), hμ]
    simp [hy, Fin.sum_univ_four]
    nlinarith
  have hσ0 : 0 ≤ spread y := Real.sqrt_nonneg _
  refine (Ioo_infinite (by linarith : (35:ℝ) < 35 + h)) (cert.2.subset fun t ht => ?_)
  obtain ⟨a, b⟩ := ht
  refine ⟨⟨by linarith, by linarith⟩, not_lt.2 (le_of_lt ?_)⟩
  have hΨ : Ψ (mean y) (spread y) t = q t := by
    rw [Ψ_eq, hμ, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  have hq : 0 < q t := mul_pos (by linarith) (by positivity)
  have hω : (rootPoly y).eval t < 0 := by
    rw [eval_rootPoly4]
    simp only [hy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith)
  rw [hΨ]
  exact mul_neg_of_pos_of_neg hq hω

/-! ### The repaired Proposition 5.1 -/

/-- `t`-derivative of the Lagrange basis polynomial. -/
def dbasis (y : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.univ.erase i,
    (∏ j ∈ (Finset.univ.erase i).erase l, (t - y j) / (y i - y j)) * (1 / (y i - y l))

lemma hasDerivAt_cubic (y : Fin 4 → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (cubic y f) (∑ i, f (y i) * dbasis y i t) t := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
  have := HasDerivAt.fun_finsetProd (u := Finset.univ.erase i) (x := t)
    (f := fun j t => (t - y j) / (y i - y j)) (f' := fun j => 1 / (y i - y j))
    (fun j _ => ((hasDerivAt_id t).sub_const (y j)).div_const _)
  simpa only [dbasis, smul_eq_mul] using this

lemma cubic_node {y : Fin 4 → ℝ} (hy : Function.Injective y) (f : ℝ → ℝ) (k : Fin 4) :
    cubic y f (y k) = f (y k) := by
  rw [cubic, Finset.sum_eq_single k]
  · rw [Finset.prod_eq_one, mul_one]
    intro j hj
    exact div_self (sub_ne_zero.2 (hy.ne (Finset.ne_of_mem_erase hj).symm))
  · intro i _ hik
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩), mul_zero]
    simp
  · simp

lemma cubic_mem (a b : ℝ) (ω : ℝ[X]) (y : Fin 4 → ℝ) (f : ℝ → ℝ) :
    cubic y f ∈ Sspace 4 a b ω := by
  let P : ℝ[X] := ∑ i, C (f (y i)) * ∏ j ∈ Finset.univ.erase i, (X - C (y j)) * C (y i - y j)⁻¹
  have e : cubic y f = fun t => P.eval t := by
    funext t; simp [cubic, P, eval_finsetSum, eval_prod, div_eq_mul_inv]
  rw [e]
  refine poly_mem_Sspace _ _ _ _ (lt_of_le_of_lt (b := 3) ?_ (by norm_num))
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
  exact (natDegree_mul_le).trans (by simp [-map_inv₀])

lemma cont_mean : Continuous mean := by unfold mean; fun_prop
lemma cont_spread : Continuous spread := by unfold spread mean; fun_prop

/-- Joint continuity of `y ↦ Ψ_y(y_i)`, and its value `0` at `τ`. -/
lemma cont_node (i : Fin 4) : Continuous fun y : Fin 4 → ℝ => Ψ (mean y) (spread y) (y i) := by
  simp only [Ψ_eq, q]
  have := cont_mean; have := cont_spread
  fun_prop

lemma node_τ (i : Fin 4) : Ψ (mean τ) (spread τ) (τ i) = 0 := by
  rw [mean_τ, spread_τ, Ψ_eq, q]
  fin_cases i <;> norm_num [τ]

/-- The piece of `Ψ` near the `i`-th root. -/
def A : Fin 4 → ℝ := ![1, 1, 1, 0]
def B : Fin 4 → ℝ := ![1, 0, 0, 0]
def R (i : Fin 4) (μ σ t : ℝ) : ℝ :=
  q t + A i * (1440 * (μ + σ - t)) - B i * (171393 / 40 * (μ - σ - t))
    + B i * (249 * (μ - t) ^ 2)
def dR (i : Fin 4) (μ t : ℝ) : ℝ :=
  ((t - 34) ^ 2 + 71 + (t - 35) * (2 * (t - 34))) - A i * 1440 + B i * (171393 / 40)
    - B i * (498 * (μ - t))

lemma hasDerivAt_R (i : Fin 4) (μ σ t : ℝ) : HasDerivAt (R i μ σ) (dR i μ t) t := by
  have h := hasDerivAt_id t
  have hq : HasDerivAt q ((t - 34) ^ 2 + 71 + (t - 35) * (2 * (t - 34))) t := by
    have := (h.sub_const 35).mul (((h.sub_const 34).pow 2).add_const 71)
    exact this.congr_deriv (by simp)
  have := ((hq.add (((h.const_sub (μ + σ)).const_mul 1440).const_mul (A i))).sub
      (((h.const_sub (μ - σ)).const_mul (171393 / 40)).const_mul (B i))).add
      ((((h.const_sub μ).pow 2).const_mul 249).const_mul (B i))
  refine this.congr_deriv ?_
  simp [dR]; ring

lemma Ψ_eq_R (i : Fin 4) {μ σ t : ℝ} (hμ : |μ| < 1) (hσ : |σ - 21| < 1)
    (ht : t ∈ Icc (τ i - 1/2) (τ i + 1/2)) : Ψ μ σ t = R i μ σ t := by
  rw [abs_lt] at hμ hσ
  obtain ⟨m1, m2⟩ := hμ; obtain ⟨s1, s2⟩ := hσ; obtain ⟨t1, t2⟩ := ht
  rw [Ψ_eq, R]
  fin_cases i <;> simp [τ, A, B] at t1 t2 ⊢
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- Sign of `Φ₀'` and `ω₀'` at the `i`-th root, see (4.5). -/
def sg : Fin 4 → ℝ := ![-1, 1, -1, 1]

def dω (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - y 1) * (t - y 2) * (t - y 3) + (t - y 0) * (t - y 2) * (t - y 3)
    + (t - y 0) * (t - y 1) * (t - y 3) + (t - y 0) * (t - y 1) * (t - y 2)

lemma hasDerivAt_ω (y : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (fun t => (rootPoly y).eval t) (dω y t) t := by
  have h : ∀ c : ℝ, HasDerivAt (fun t : ℝ => t - c) 1 t := fun c => (hasDerivAt_id t).sub_const c
  have := (((h (y 0)).mul (h (y 1))).mul (h (y 2))).mul (h (y 3))
  simp only [eval_rootPoly4]
  refine this.congr_deriv ?_
  simp [dω]; ring

lemma τ_injective : Function.Injective τ := by
  intro a b; fin_cases a <;> fin_cases b <;> norm_num [τ]

lemma contAt_ratio (j k l : Fin 4) (h : k ≠ l) (t : ℝ) :
    ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ => (z.2 - z.1 j) / (z.1 k - z.1 l)) (τ, t) := by
  have a : Continuous fun z : (Fin 4 → ℝ) × ℝ => z.2 - z.1 j := by fun_prop
  have b : Continuous fun z : (Fin 4 → ℝ) × ℝ => z.1 k - z.1 l := by fun_prop
  exact a.continuousAt.div b.continuousAt (sub_ne_zero.2 (τ_injective.ne h))

lemma contAt_prod (S : Finset (Fin 4)) (k : Fin 4) (h : ∀ j ∈ S, k ≠ j) (t : ℝ) :
    ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ => ∏ j ∈ S, (z.2 - z.1 j) / (z.1 k - z.1 j))
      (τ, t) :=
  tendsto_finsetProd S fun j hj => (contAt_ratio j k j (h j hj) t).tendsto

lemma contAt_dbasis (k : Fin 4) (t : ℝ) :
    ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ => dbasis z.1 k z.2) (τ, t) := by
  refine tendsto_finsetSum (Finset.univ.erase k) fun l hl => Tendsto.mul ?_ ?_
  · exact contAt_prod _ k
      (fun j hj => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm) t
  · have b : Continuous fun z : (Fin 4 → ℝ) × ℝ => z.1 k - z.1 l := by fun_prop
    exact tendsto_const_nhds.div b.continuousAt
      (sub_ne_zero.2 (τ_injective.ne (Finset.ne_of_mem_erase hl).symm))

lemma slopes (i : Fin 4) : ∀ᶠ y in 𝓝 τ, ∀ t ∈ Icc (τ i - 1/2) (τ i + 1/2),
    0 < sg i * (dR i (mean y) t - ∑ k, Ψ (mean y) (spread y) (y k) * dbasis y k t)
      ∧ 0 < sg i * dω y t := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have hd := fun k => contAt_dbasis k t
  have hn : ∀ k, ContinuousAt
      (fun z : (Fin 4 → ℝ) × ℝ => Ψ (mean z.1) (spread z.1) (z.1 k)) (τ, t) :=
    fun k => ((cont_node k).comp continuous_fst).continuousAt
  have c1 : ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ => sg i * (dR i (mean z.1) z.2
      - ∑ k, Ψ (mean z.1) (spread z.1) (z.1 k) * dbasis z.1 k z.2)) (τ, t) := by
    have hsum : ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ =>
        ∑ k, Ψ (mean z.1) (spread z.1) (z.1 k) * dbasis z.1 k z.2) (τ, t) :=
      tendsto_finsetSum Finset.univ fun k _ => ((hn k).mul (hd k)).tendsto
    refine continuousAt_const.mul (ContinuousAt.sub ?_ hsum)
    have : Continuous fun z : (Fin 4 → ℝ) × ℝ => dR i (mean z.1) z.2 := by
      have := cont_mean; unfold dR; fun_prop
    exact this.continuousAt
  have c2 : ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ => sg i * dω z.1 z.2) (τ, t) :=
    Continuous.continuousAt (by unfold dω; fun_prop)
  have key : 0 < sg i * dR i 0 t ∧ 0 < sg i * dω τ t := by
    obtain ⟨t1, t2⟩ := ht
    fin_cases i <;> simp [sg, dR, dω, τ, A, B] at t1 t2 ⊢ <;> constructor
    · nlinarith
    · have a : (0:ℝ) < (11 - t) * (15 - t) := mul_pos (by linarith) (by linarith)
      nlinarith [mul_pos a (by linarith : (0:ℝ) < 35 - t),
        mul_nonneg (by linarith : (0:ℝ) ≤ t + 123/2) (by linarith : (0:ℝ) ≤ -121/2 - t)]
    all_goals nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2)) (sub_nonneg.2 t1)]
  refine (c1.eventually_const_lt ?_).and (c2.eventually_const_lt key.2)
  have h0 : ∀ k, Ψ 0 (spread τ) (τ k) = 0 := fun k => by
    have := node_τ k; rwa [mean_τ] at this
  simp only [h0, zero_mul, Finset.sum_const_zero, sub_zero, mean_τ]
  exact key.1

lemma pos_of_strictMono {f g : ℝ → ℝ} {s c t a b : ℝ} (hs : s * s = 1)
    (hf : StrictMonoOn (fun x => s * f x) (Icc a b))
    (hg : StrictMonoOn (fun x => s * g x) (Icc a b))
    (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hne : t ≠ c) (f0 : f c = 0) (g0 : g c = 0) :
    0 < f t * g t := by
  have e : f t * g t = (s * f t) * (s * g t) := by linear_combination (-(f t * g t)) * hs
  rw [e]
  rcases hne.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (by simpa [f0] using hf ht hc h) (by simpa [g0] using hg ht hc h)
  · exact mul_pos (by simpa [f0] using hf hc ht h) (by simpa [g0] using hg hc ht h)

lemma strictMono_of_slope {f f' : ℝ → ℝ} {s a b : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Icc a b, 0 < s * f' t) : StrictMonoOn (fun x => s * f x) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => ((hf t).const_mul s).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [((hf t).const_mul s).deriv]
  exact h t (interior_subset ht)

theorem eventually_certificate' :
    ∀ᶠ y in 𝓝 τ, IsCertificate 4 (-64) 64 (rootPoly y) (Φ y) := by
  have hm := cont_mean.tendsto τ
  have hs := cont_spread.tendsto τ
  rw [mean_τ] at hm; rw [spread_τ] at hs
  have small : ∀ᶠ y in 𝓝 τ, |mean y| < 1 ∧ |spread y - 21| < 1 := by
    filter_upwards [hm (Metric.ball_mem_nhds _ one_pos), hs (Metric.ball_mem_nhds _ one_pos)]
      with y a b
    simp [Real.dist_eq] at a b; exact ⟨a, b⟩
  have roots : ∀ᶠ y in 𝓝 τ, ∀ i, y i ∈ Ioo (τ i - 1/2) (τ i + 1/2) :=
    eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_mem
      (Ioo_mem_nhds (by linarith) (by linarith))
  set K : Set ℝ := Icc (-64) 64 \ ⋃ i, Ioo (τ i - 1/2) (τ i + 1/2) with hK
  have far : ∀ᶠ y in 𝓝 τ, ∀ t ∈ K, 0 < Φ y t * (rootPoly y).eval t := by
    refine (isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)).eventually_forall_of_forall_eventually
      fun t ht => ?_
    have hcub : ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ =>
        cubic z.1 (Ψ (mean z.1) (spread z.1)) z.2) (τ, t) :=
      tendsto_finsetSum Finset.univ fun k _ =>
        (((cont_node k).comp continuous_fst).continuousAt.mul
          (contAt_prod _ k (fun j hj => (Finset.ne_of_mem_erase hj).symm) t)).tendsto
    have hΨ : Continuous fun z : (Fin 4 → ℝ) × ℝ => Ψ (mean z.1) (spread z.1) z.2 := by
      have := cont_mean; have := cont_spread; simp only [Ψ_eq, q]; fun_prop
    have hω : Continuous fun z : (Fin 4 → ℝ) × ℝ => (rootPoly z.1).eval z.2 := by
      simp only [eval_rootPoly4]; fun_prop
    have c : ContinuousAt (fun z : (Fin 4 → ℝ) × ℝ => Φ z.1 z.2 * (rootPoly z.1).eval z.2)
        (τ, t) := (hΨ.continuousAt.sub hcub).mul hω.continuousAt
    refine c.eventually_const_lt ?_
    have : Φ τ t = Ψ 0 21 t := by
      simp only [Φ, cubic, node_τ, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [mean_τ, spread_τ]
    show 0 < Φ τ t * (rootPoly τ).eval t
    rw [this]
    refine Φ₀_pos t ht.1 fun i e => ht.2 (mem_iUnion.2 ⟨i, ?_⟩)
    rw [e]; exact ⟨by linarith, by linarith⟩
  filter_upwards [small, roots, far, eventually_all.2 slopes, eventually_admissible]
    with y ⟨sμ, sσ⟩ hr hfar hsl hadm
  have hinj := hadm.strictMono.injective
  refine ⟨?_, (finite_range y).subset fun t ⟨ht, hbad⟩ => ?_⟩
  · have a := abs_lt.1 sμ
    have b := abs_lt.1 sσ
    refine sub_mem (Ψ_mem ?_ ?_ ?_) (cubic_mem _ _ _ _ _) <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
  by_contra hne
  apply hbad
  by_cases hfarK : t ∈ K
  · exact hfar t hfarK
  obtain ⟨i, hi⟩ : ∃ i, t ∈ Ioo (τ i - 1/2) (τ i + 1/2) := by
    by_contra h
    exact hfarK ⟨ht, by simpa only [mem_iUnion] using h⟩
  set f : ℝ → ℝ := fun x => R i (mean y) (spread y) x - cubic y (Ψ (mean y) (spread y)) x with hf
  have eq : ∀ x ∈ Icc (τ i - 1/2) (τ i + 1/2), Φ y x = f x := fun x hx => by
    simp only [Φ, hf, Ψ_eq_R i sμ sσ hx]
  have hyi : y i ∈ Icc (τ i - 1/2) (τ i + 1/2) := Ioo_subset_Icc_self (hr i)
  have ht' : t ∈ Icc (τ i - 1/2) (τ i + 1/2) := Ioo_subset_Icc_self hi
  rw [eq t ht']
  refine pos_of_strictMono (s := sg i) (c := y i) (by fin_cases i <;> norm_num [sg])
    (strictMono_of_slope (fun x => (hasDerivAt_R i _ _ x).sub (hasDerivAt_cubic _ _ x))
      fun x hx => (hsl i x hx).1)
    (strictMono_of_slope (hasDerivAt_ω y) fun x hx => (hsl i x hx).2)
    hyi ht' (fun e => hne ⟨i, e.symm⟩) ?_ ?_
  · have : f (y i) = 0 := by rw [← eq _ hyi, Φ, cubic_node hinj, sub_self]
    exact this
  · rw [eval_rootPoly4]; fin_cases i <;> simp

#print axioms isMirror_zero
#print axioms prop41'
#print axioms paper_choice_fails'
#print axioms eventually_certificate'

end
end Mirror
