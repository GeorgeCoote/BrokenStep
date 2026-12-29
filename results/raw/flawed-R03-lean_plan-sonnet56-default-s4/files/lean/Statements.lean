import Mathlib

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal InnerProductSpace ContDiff

namespace ShallowReLU
noncomputable section

variable {d N : ℕ}

/-! ## Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Neuron parameters `θ = (w, b)` with `‖w‖ = 1`. Negation `-θ` is componentwise. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ
/-- The space `A` of affine functions, by coefficients `(v, q)`. -/
abbrev Aff (d : ℕ) := E d × ℝ

def relu (t : ℝ) : ℝ := max t 0
def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫_ℝ + ℓ.2
def Param.aff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)
/-- `z_θ(x) = w · x + b`. -/
def z (θ : Param d) (x : E d) : ℝ := θ.aff.eval x
/-- The hyperplane `H_θ` meets `Ω`. -/
def Meets (Ω : Set (E d)) (θ : Param d) : Prop := ∃ x ∈ Ω, z θ x = 0

def net (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- `u ∈ NN_N`, as an a.e. class on `Ω`. -/
def IsNet (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ), u =ᵐ[volume.restrict Ω] net a θ c

def TendstoL1Loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - f) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is the distributional gradient of `u` on `Ω`, both locally integrable. -/
structure HasWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop where
  int_fun : LocallyIntegrableOn u Ω
  int_grad : LocallyIntegrableOn g Ω
  ibp : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫_ℝ * φ x

def MemW11Loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

structure MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : Prop where
  grad : HasWeakGrad Ω u g
  memLp_fun : MemLp u p (volume.restrict Ω)
  memLp_grad : MemLp g p (volume.restrict Ω)

/-- Weak convergence in `W^{1,p}(Ω)`; for `p = ∞` this is weak-∗ convergence. -/
structure WeakTendstoW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ)
    (Du : ℕ → E d → E d) (f : E d → ℝ) (Df : E d → E d) : Prop where
  mem : ∀ n, MemW1p Ω p (u n) (Du n)
  mem_lim : MemW1p Ω p f Df
  fun_weak : ∀ q : ℝ≥0∞, p⁻¹ + q⁻¹ = 1 → ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, f x * h x))
  grad_weak : ∀ q : ℝ≥0∞, p⁻¹ + q⁻¹ = 1 → ∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪Du n x, h x⟫_ℝ) atTop (𝓝 (∫ x in Ω, ⟪Df x, h x⟫_ℝ))

/-! ## The only literature axiom (not needed for the `L¹_loc` statement) -/

/-- Rellich–Kondrachov on a ball, in the form "weakly convergent in `W^{1,1}` implies strongly
convergent in `L¹`" (Brezis, Thm. 9.16; Adams–Fournier, Thm. 6.3). -/
axiom rellich_ball (x₀ : E d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → E d → ℝ) (Du : ℕ → E d → E d) (f : E d → ℝ) (Df : E d → E d)
    (h : WeakTendstoW1p (ball x₀ r) 1 u Du f Df) :
    Tendsto (fun n => eLpNorm (u n - f) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-! ## Elementary facts -/

@[fun_prop] lemma continuous_relu : Continuous relu := by unfold relu; fun_prop
@[fun_prop] lemma continuous_eval (ℓ : Aff d) : Continuous ℓ.eval := by unfold Aff.eval; fun_prop
@[fun_prop] lemma continuous_z (θ : Param d) : Continuous (z θ) := continuous_eval _
lemma continuous_net (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) : Continuous (net a θ c) := by
  unfold net; fun_prop

/-- Identities (2.1) and (2.2). -/
lemma relu_eq_relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2): on a bounded set an affine function costs at most one neuron. -/
lemma affine_as_neuron (hd : 1 ≤ d) (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (ℓ : Aff d) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, ℓ.eval x = a * relu (z θ x) + c := by
  obtain ⟨ρ, hρ⟩ := hΩ.exists_norm_le
  by_cases hv : ℓ.1 = 0
  · let e : E d := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : e ∈ sphere (0 : E d) 1 := by simp [e]
    exact ⟨0, (⟨e, he⟩, 0), ℓ.2, fun x _ => by simp [Aff.eval, hv]⟩
  have hn : 0 < ‖ℓ.1‖ := norm_pos_iff.2 hv
  have hw : ‖ℓ.1‖⁻¹ • ℓ.1 ∈ sphere (0 : E d) 1 := by
    simp [norm_smul, hn.ne']
  refine ⟨‖ℓ.1‖, (⟨_, hw⟩, ρ), ℓ.2 - ‖ℓ.1‖ * ρ, fun x hx => ?_⟩
  have h1 : |⟪‖ℓ.1‖⁻¹ • ℓ.1, x⟫_ℝ| ≤ ρ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 hw, one_mul]; exact hρ x hx
  have h2 : relu (z (⟨_, hw⟩, ρ) x) = ‖ℓ.1‖⁻¹ * ⟪ℓ.1, x⟫_ℝ + ρ := by
    rw [real_inner_smul_left] at h1
    simp only [relu, z, Aff.eval, Param.aff, real_inner_smul_left]
    exact max_eq_left (by linarith [neg_abs_le (‖ℓ.1‖⁻¹ * ⟪ℓ.1, x⟫_ℝ)])
  rw [h2, Aff.eval]
  field_simp
  ring

/-- Any sum of at most `N` neurons plus a constant is in `NN_N`. -/
lemma exists_net_of_card_le (hd : 1 ≤ d) {ι : Type*} [Fintype ι] (h : Fintype.card ι ≤ N)
    (α : ι → ℝ) (β : ι → Param d) (c : ℝ) :
    ∃ (a : Fin N → ℝ) (θ : Fin N → Param d), ∀ x,
      net a θ c x = ∑ i, α i * relu (z (β i) x) + c := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin N) (by simpa using h)
  obtain ⟨_, θ₀, _, -⟩ := affine_as_neuron hd ∅ Bornology.isBounded_empty 0
  refine ⟨Function.extend e α 0, Function.extend e β (fun _ => θ₀), fun x => ?_⟩
  unfold net
  congr 1
  refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) (fun i => ?_)).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
  · simp [e.injective.extend_apply]

/-! ## Section 2 -/

/-- Lemma 2.1. -/
theorem lemma_2_1 (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ m : Aff d, Tendsto ℓ atTop (𝓝 m) ∧ g =ᵐ[volume.restrict K] m.eval := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hmem : ∀ m : Aff d, MemLp m.eval 1 (volume.restrict K) := fun m =>
    memLp_one_iff_integrable.2 ((continuous_eval m).continuousOn.integrableOn_compact hK)
  let Φ : Aff d →ₗ[ℝ] Lp ℝ 1 (volume.restrict K) :=
    { toFun := fun m => (hmem m).toLp _
      map_add' := fun m m' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        simp [Aff.eval, inner_add_left]; ring
      map_smul' := fun t m => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        simp [Aff.eval, real_inner_smul_left]; ring }
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    have h0 : m.eval =ᵐ[volume.restrict K] (0 : E d → ℝ) := by
      have h1 := (hmem m).coeFn_toLp
      have h2 : (hmem m).toLp _ = 0 := hm
      rw [h2] at h1
      exact h1.symm.trans (Lp.coeFn_zero _ _ _)
    have h3 : EqOn m.eval 0 (interior K) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset h0)
        isOpen_interior (continuous_eval m).continuousOn continuousOn_const
    obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
    have hq : m.eval x₀ = 0 := h3 hx₀
    have hv : m.1 = 0 := by
      by_contra hv
      have hn : 0 < ‖m.1‖ := norm_pos_iff.2 hv
      set t : ℝ := r / (2 * ‖m.1‖) with ht
      have htpos : 0 < t := by positivity
      have hmemb : x₀ + t • m.1 ∈ ball x₀ r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
        have : t * ‖m.1‖ = r / 2 := by rw [ht]; field_simp
        linarith
      have h4 : m.eval (x₀ + t • m.1) = 0 := h3 (hball hmemb)
      have h5 : m.eval (x₀ + t • m.1) = m.eval x₀ + t * ‖m.1‖ ^ 2 := by
        simp only [Aff.eval, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      rw [h4, hq, zero_add] at h5
      have : 0 < t * ‖m.1‖ ^ 2 := by positivity
      linarith
    have hc : m.2 = 0 := by simpa [Aff.eval, hv] using hq
    exact Prod.ext hv hc
  have hΦ := LinearMap.isClosedEmbedding_of_injective hker
  -- `g` is integrable on `K`
  have hgmem : MemLp g 1 (volume.restrict K) := by
    obtain ⟨n, hn⟩ := (h.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by norm_num)).exists
    have h1 : MemLp ((ℓ n).eval - g) 1 (volume.restrict K) :=
      (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hn.trans ENNReal.one_lt_top)
    have := (hmem (ℓ n)).sub h1
    rwa [sub_sub_cancel] at this
  have hlim : Tendsto (fun n => Φ (ℓ n)) atTop (𝓝 (hgmem.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (ℓ n).eval) (fun n => hmem _) g hgmem).2 h
  obtain ⟨m, hm⟩ : hgmem.toLp g ∈ range Φ :=
    hΦ.isClosed_range.mem_of_tendsto hlim (Eventually.of_forall fun n => mem_range_self _)
  refine ⟨m, ?_, ?_⟩
  · rw [hΦ.isEmbedding.tendsto_nhds_iff]
    simpa [Function.comp_def, hm] using hlim
  · exact ((MemLp.toLp_eq_toLp_iff (hmem m) hgmem).1 hm).symm

/-- Lemma 2.2: a jump/kink of the form `q · 1_{z>0}` in `W^{1,1}` has `q = A z_θ`. -/
theorem lemma_2_2 (x₀ : E d) (r : ℝ) (θ : Param d) (hmeet : Meets (ball x₀ r) θ) (q : Aff d)
    (hW : MemW11Loc (ball x₀ r) (fun x => if 0 < z θ x then q.eval x else 0)) :
    ∃ A : ℝ, q = A • θ.aff := by
  sorry

/-! ## Section 3: clusters -/

section Cluster
variable {L : ℕ} (a : Fin N → ℝ) (θ : Fin N → Param d) (cl : Fin N → Option (Fin L))

/-- `v_k = ∑_{i ∈ C_k} a_i σ(z_i)`. -/
def clusterSum (k : Fin L) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => cl i = some k), a i * relu (z (θ i) x)

/-- `P_k = ∑_{i ∈ C_k} a_i z_i`. -/
def clusterAff (k : Fin L) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => cl i = some k), a i • (θ i).aff

end Cluster

/-- The conclusion of Proposition 3.1. `cl i = none` means neuron `i` was absorbed in `ℓ`. -/
structure Clustering (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (c : ℕ → ℝ) where
  sub : ℕ → ℕ
  sub_mono : StrictMono sub
  L : ℕ
  cl : Fin N → Option (Fin L)
  cl_surj : ∀ k, ∃ i, cl i = some k
  /-- the parameters, some of them sign-flipped -/
  θ' : ℕ → Fin N → Param d
  lim : Fin L → Param d
  distinct : ∀ k k', lim k = lim k' ∨ lim k = -lim k' → k = k'
  ℓ : ℕ → Aff d
  tendsto_lim : ∀ i k, cl i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (lim k))
  decomp : ∀ n, ∀ x ∈ Ω, net (a (sub n)) (θ (sub n)) (c (sub n)) x
    = ∑ k, clusterSum (a (sub n)) (θ' n) cl k x + (ℓ n).eval x
  /-- 3.1(i) -/
  far : ∀ k, ¬ Meets Ω (lim k) → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, clusterSum (a (sub n)) (θ' n) cl k x = 0
  /-- 3.1(ii) -/
  full : Nat.card {k // Meets Ω (lim k)} = N → ∀ n, (ℓ n).1 = 0

/-- Proposition 3.1. -/
theorem prop_3_1 (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    Nonempty (Clustering Ω a θ c) := by
  sorry

/-! ## Section 4 -/

/-- Proposition 4.1. -/
theorem prop_4_1 (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) (C : Clustering Ω a θ c)
    (f : E d → ℝ) (hlim : TendstoL1Loc Ω (fun n => net (a n) (θ n) (c n)) f)
    (hf : MemW11Loc Ω f) (k : Fin C.L) (hk : Meets Ω (C.lim k)) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff (a (C.sub n)) (C.θ' n) C.cl k) atTop
      (𝓝 (A • (C.lim k).aff)) := by
  sorry

/-! ## Section 5 (the proof here differs from the paper) -/

lemma eval_clusterAff {L : ℕ} (a : Fin N → ℝ) (θ : Fin N → Param d)
    (cl : Fin N → Option (Fin L)) (k : Fin L) (x : E d) :
    (clusterAff a θ cl k).eval x
      = ∑ i ∈ Finset.univ.filter (fun i => cl i = some k), a i * z (θ i) x := by
  simp only [clusterAff, z, Aff.eval, Prod.fst_sum, Prod.snd_sum, sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [real_inner_smul_left, mul_add]

lemma tendstoUniformlyOn_eval {ℓ : ℕ → Aff d} {m : Aff d} (h : Tendsto ℓ atTop (𝓝 m))
    {D : Set (E d)} (hD : IsCompact D) :
    TendstoUniformlyOn (fun n => (ℓ n).eval) m.eval atTop D := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hc : Continuous ↿(fun (ℓ : Aff d) (x : D) => ℓ.eval x) := by
    unfold Function.HasUncurry.uncurry Aff.eval; dsimp [Function.hasUncurryInduction,
      Function.hasUncurryBase]; fun_prop
  exact fun u hu => h.eventually (hc.tendstoUniformly (fun (ℓ : Aff d) (x : D) => ℓ.eval x) m u hu)

/-- Replaces (5.2): on compact sets off `H_k` each cluster converges uniformly. Uniform
convergence *across* `H_k`, as claimed in the paper, is false: see `Counterexample.lean`. -/
theorem cluster_tendsto_off_hyperplanes (Ω : Set (E d))
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) (C : Clustering Ω a θ c)
    (A : Fin C.L → ℝ) (k : Fin C.L)
    (hA : Meets Ω (C.lim k) →
      Tendsto (fun n => clusterAff (a (C.sub n)) (C.θ' n) C.cl k) atTop (𝓝 (A k • (C.lim k).aff)))
    (D : Set (E d)) (hDΩ : D ⊆ Ω) (hD : IsCompact D)
    (hoff : Meets Ω (C.lim k) → ∀ x ∈ D, z (C.lim k) x ≠ 0)
    [Decidable (Meets Ω (C.lim k))] :
    TendstoUniformlyOn (fun n => clusterSum (a (C.sub n)) (C.θ' n) C.cl k)
      (fun x => if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0) atTop D := by
  by_cases hk : Meets Ω (C.lim k)
  swap
  · simp only [ite_eq_right hk]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [C.far k hk D hDΩ hD] with n hn x hx
    simpa [hn x hx] using hε
  simp only [ite_eq_left hk]
  -- `|z_k|` is bounded below on `D`
  obtain ⟨μ, hμ, hμD⟩ : ∃ μ > 0, ∀ x ∈ D, μ ≤ |z (C.lim k) x| := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨y, hy, hmin⟩ := hD.exists_isMinOn h (continuous_z (C.lim k)).abs.continuousOn
    exact ⟨_, abs_pos.2 (hoff hk y hy), fun x hx => hmin hx⟩
  have hz : ∀ᶠ n in atTop, ∀ i, C.cl i = some k → ∀ x ∈ D,
      |z (C.θ' n i) x - z (C.lim k) x| < μ := by
    rw [eventually_all]
    intro i
    by_cases hi : C.cl i = some k
    · have hc : Continuous (fun θ : Param d => θ.aff) := by unfold Param.aff; fun_prop
      have := tendstoUniformlyOn_eval ((hc.tendsto _).comp (C.tendsto_lim i k hi)) hD
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 this μ hμ] with n hn _ x hx
      rw [abs_sub_comm]
      exact hn x hx
    · exact Eventually.of_forall fun n h => absurd h hi
  have hP := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_eval (hA hk) hD)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hz, hP ε hε] with n hzn hPn x hx
  have hPx : dist (A k * z (C.lim k) x)
      ((clusterAff (a (C.sub n)) (C.θ' n) C.cl k).eval x) < ε := by
    simpa [z, Aff.eval, real_inner_smul_left, mul_add] using hPn x hx
  rcases le_abs.1 (hμD x hx) with hpos | hneg
  · have h1 : clusterSum (a (C.sub n)) (C.θ' n) C.cl k x
        = (clusterAff (a (C.sub n)) (C.θ' n) C.cl k).eval x := by
      rw [eval_clusterAff]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := (abs_lt.1 (hzn i (by simpa using hi) x hx)).1
      rw [relu, max_eq_left (by linarith)]
    rwa [h1, relu, max_eq_left (by linarith)]
  · have h1 : clusterSum (a (C.sub n)) (C.θ' n) C.cl k x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := (abs_lt.1 (hzn i (by simpa using hi) x hx)).2
      rw [relu, max_eq_right (by linarith), mul_zero]
    rw [h1, relu, max_eq_right (by linarith), mul_zero, dist_self]
    exact hε

lemma volume_hyperplane (θ : Param d) : volume {x : E d | z θ x = 0} = 0 := by
  have hn : ‖(θ.1 : E d)‖ = 1 := by simp
  let p : E d := (-θ.2) • (θ.1 : E d)
  let S : AffineSubspace ℝ (E d) := AffineSubspace.mk' p (ℝ ∙ (θ.1 : E d))ᗮ
  have hS : {x : E d | z θ x = 0} = (S : Set (E d)) := by
    ext x
    simp only [S, mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, inner_sub_right, p,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, z, Aff.eval, Param.aff]
    constructor <;> intro h <;> linarith
  rw [hS]
  refine Measure.addHaar_affineSubspace volume S fun htop => ?_
  have h1 : p + (θ.1 : E d) ∈ S := by rw [htop]; trivial
  rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
    Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq, hn] at h1
  norm_num at h1

/-- Proposition 5.1. -/
theorem prop_5_1 (Ω : Set (E d)) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) (C : Clustering Ω a θ c)
    (f : E d → ℝ) (hfi : LocallyIntegrableOn f Ω)
    (hlim : TendstoL1Loc Ω (fun n => net (a n) (θ n) (c n)) f)
    (A : Fin C.L → ℝ) (hA : ∀ k, Meets Ω (C.lim k) →
      Tendsto (fun n => clusterAff (a (C.sub n)) (C.θ' n) C.cl k) atTop (𝓝 (A k • (C.lim k).aff)))
    [DecidablePred fun k => Meets Ω (C.lim k)] :
    ∃ m : Aff d, Tendsto C.ℓ atTop (𝓝 m) ∧
      f =ᵐ[volume.restrict Ω] fun x =>
        ∑ k, (if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0) + m.eval x := by
  set g : E d → ℝ := fun x => ∑ k, (if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0)
    with hg
  have hgc : Continuous g := by
    refine continuous_finsetSum _ fun k _ => ?_
    split_ifs <;> fun_prop
  -- the complement of the limiting hyperplanes
  set Z : Set (E d) := ⋃ k, ⋃ (_ : Meets Ω (C.lim k)), {x | z (C.lim k) x = 0} with hZ
  have hZc : IsClosed Z :=
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      isClosed_eq (continuous_z _) continuous_const
  have hZ0 : volume Z = 0 :=
    measure_iUnion_null fun k => measure_iUnion_null fun _ => volume_hyperplane _
  set U := Ω \ Z with hU
  have hUo : IsOpen U := hΩ.sdiff hZc
  have hUne : U.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    have : Ω ⊆ Z := sdiff_eq_empty.1 h
    exact (hΩ.measure_pos volume hne).ne' (measure_mono_null this hZ0)
  -- on compact subsets of `U`, `ℓ_n → f - g` in `L¹`
  have key : ∀ D ⊆ U, IsCompact D →
      Tendsto (fun n => eLpNorm ((C.ℓ n).eval - (f - g)) 1 (volume.restrict D)) atTop (𝓝 0) := by
    intro D hDU hD
    have hDΩ : D ⊆ Ω := hDU.trans sdiff_subset
    have : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
    set V : ℕ → E d → ℝ := fun n x => ∑ k, clusterSum (a (C.sub n)) (C.θ' n) C.cl k x with hV
    have hVc : ∀ n, Continuous (V n) := fun n => by
      simp only [hV]; unfold clusterSum; fun_prop
    have hVg : Tendsto (fun n => eLpNorm (V n - g) 1 (volume.restrict D)) atTop (𝓝 0) := by
      have hk : ∀ k, TendstoUniformlyOn
          (fun n => clusterSum (a (C.sub n)) (C.θ' n) C.cl k)
          (fun x => if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0) atTop D := by
        intro k
        refine cluster_tendsto_off_hyperplanes Ω a θ c C A k (hA k) D hDΩ hD (fun hk y hy h0 => ?_)
        exact (hDU hy).2 (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, h0⟩⟩)
      have hsum : Tendsto (fun n => ∑ k, eLpNorm
          (clusterSum (a (C.sub n)) (C.θ' n) C.cl k -
            fun x => if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0)
          1 (volume.restrict D)) atTop (𝓝 (∑ _k : Fin C.L, 0)) := by
        refine tendsto_finsetSum _ fun k _ => ?_
        rw [ENNReal.tendsto_nhds_zero]
        intro ε hε
        obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧
            volume.restrict D univ * ENNReal.ofReal δ ≤ ε := by
          have h0 : Tendsto (fun δ : ℝ => volume.restrict D univ * ENNReal.ofReal δ)
              (𝓝 0) (𝓝 0) := by
            have := ENNReal.Tendsto.const_mul (a := volume.restrict D univ)
              (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0:ℝ))))
              (Or.inr (measure_ne_top _ _))
            simpa using this
          obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h0.eventually_le_const hε)
          exact ⟨δ / 2, by positivity, h (by simp [abs_of_pos hδ, hδ])⟩
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hk k) δ hδ] with n hn
        refine le_trans ?_ hδε
        have := eLpNorm_le_of_ae_bound (p := 1) (μ := volume.restrict D)
          (f := clusterSum (a (C.sub n)) (C.θ' n) C.cl k -
            fun x => if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0) (C := δ)
          (by unfold clusterSum; split_ifs <;> exact Continuous.aestronglyMeasurable (by fun_prop))
          (by
            filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
            have := hn x hx
            rw [dist_comm, dist_eq_norm] at this
            exact this.le)
        simpa using this
      rw [Finset.sum_const_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) (fun n => ?_)
      have e : V n - g = ∑ k, (clusterSum (a (C.sub n)) (C.θ' n) C.cl k -
          fun x => if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0) := by
        ext x
        simp only [hV, hg, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
      rw [e]
      exact eLpNorm_sum_le le_rfl
    have h1 := (hlim D hDΩ hD).comp C.sub_mono.tendsto_atTop
    have h2 := h1.add hVg
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) (fun n => ?_)
    have e : (C.ℓ n).eval - (f - g)
        =ᵐ[volume.restrict D] (net (a (C.sub n)) (θ (C.sub n)) (c (C.sub n)) - f) - (V n - g) := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      simp only [Pi.sub_apply, hV]
      rw [C.decomp n x (hDΩ hx)]
      ring
    rw [eLpNorm_congr_ae e]
    exact eLpNorm_sub_le le_rfl
  have hfg : ∀ D ⊆ U, IsCompact D → AEStronglyMeasurable (f - g) (volume.restrict D) :=
    fun D hDU hD => (hfi.integrableOn_compact_subset (hDU.trans sdiff_subset)
      hD).aestronglyMeasurable.sub hgc.aestronglyMeasurable
  -- apply Lemma 2.1 on closed balls in `U`
  have ball_lim : ∀ x ∈ U, ∀ r > 0, closedBall x r ⊆ U →
      ∃ m : Aff d, Tendsto C.ℓ atTop (𝓝 m) ∧ (f - g) =ᵐ[volume.restrict (closedBall x r)] m.eval :=
    fun x _ r hr h => lemma_2_1 _ (isCompact_closedBall _ _)
      ⟨x, ball_subset_interior_closedBall (mem_ball_self hr)⟩ C.ℓ (f - g)
      (hfg _ h (isCompact_closedBall _ _)) (key _ h (isCompact_closedBall _ _))
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx₀)
  obtain ⟨m, hm, -⟩ := ball_lim x₀ hx₀ r hr hball
  refine ⟨m, hm, ?_⟩
  have hUae : ∀ᵐ x ∂volume.restrict U, f x = g x + m.eval x := by
    have hloc : ∀ x ∈ U, ∃ t ∈ 𝓝[U] x,
        volume ({y | ¬ f y = g y + m.eval y} ∩ t) = 0 := by
      intro x hx
      obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx)
      refine ⟨closedBall x s, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hs), ?_⟩
      obtain ⟨m', hm', hae⟩ := ball_lim x hx s hs hsU
      rw [tendsto_nhds_unique hm' hm] at hae
      have : ∀ᵐ y ∂volume.restrict (closedBall x s), f y = g y + m.eval y := by
        filter_upwards [hae] with y hy
        simp only [Pi.sub_apply] at hy
        linarith
      rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at this
      refine measure_mono_null (fun y hy => ?_) this
      exact fun h => hy.1 (h hy.2)
    have h0 := measure_null_of_locally_null (μ := volume)
      (U ∩ {y | ¬ f y = g y + m.eval y}) (fun x hx => by
        obtain ⟨t, ht, ht0⟩ := hloc x hx.1
        refine ⟨t ∩ {y | ¬ f y = g y + m.eval y},
          inter_mem (nhdsWithin_mono _ inter_subset_left ht)
            (mem_of_superset self_mem_nhdsWithin inter_subset_right), by rwa [inter_comm]⟩)
    rw [ae_restrict_iff' hUo.measurableSet, ae_iff]
    refine measure_mono_null (fun y hy => ?_) h0
    simp only [mem_ofPred_eq, Classical.not_imp] at hy
    exact hy
  have hΩU : (Ω : Set (E d)) =ᵐ[volume] U := (sdiff_null_ae_eq_self hZ0).symm
  rw [Measure.restrict_congr_set hΩU]
  exact hUae

/-! ## Theorem 1.1 -/

theorem theorem_1_1 (hd : 1 ≤ d) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (f : E d → ℝ) (hu : ∀ n, IsNet N Ω (u n))
    (hlim : TendstoL1Loc Ω u f) (hf : MemW11Loc Ω f) : IsNet N Ω f := by
  classical
  choose a θ c hu using hu
  have hlim' : TendstoL1Loc Ω (fun n => net (a n) (θ n) (c n)) f := by
    intro K hK hKc
    refine (hlim K hK hKc).congr fun n => eLpNorm_congr_ae ?_
    have h1 : u n =ᵐ[volume.restrict K] net (a n) (θ n) (c n) :=
      ae_restrict_of_ae_restrict_of_subset hK (hu n)
    exact h1.sub EventuallyEq.rfl
  obtain ⟨C⟩ := prop_3_1 Ω hΩb hΩc.isPreconnected a θ c
  have h41 : ∀ k, ∃ A : ℝ, Meets Ω (C.lim k) →
      Tendsto (fun n => clusterAff (a (C.sub n)) (C.θ' n) C.cl k) atTop (𝓝 (A • (C.lim k).aff)) := by
    intro k
    by_cases hk : Meets Ω (C.lim k)
    · obtain ⟨A, hA⟩ := prop_4_1 Ω hΩo a θ c C f hlim' hf k hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using h41
  obtain ⟨g, hg⟩ := hf
  obtain ⟨m, hm, hfm⟩ := prop_5_1 Ω hΩo hΩc.nonempty a θ c C f hg.int_fun hlim' A hA
  -- counting neurons
  have count : ∀ (s : Finset (Fin C.L)) (m : Aff d), s.card ≤ N → (s.card = N → m.1 = 0) →
      ∃ (a' : Fin N → ℝ) (θ' : Fin N → Param d) (c' : ℝ), ∀ x ∈ Ω,
        ∑ k ∈ s, A k * relu (z (C.lim k) x) + m.eval x = net a' θ' c' x := by
    intro s m hs hm
    rcases hs.lt_or_eq with hlt | heq
    · obtain ⟨α, β, γ, haff⟩ := affine_as_neuron hd Ω hΩb m
      obtain ⟨a', θ', h⟩ := exists_net_of_card_le (N := N) hd (ι := Option s)
        (by simpa using hlt) (fun o => o.elim α fun k => A k)
        (fun o => o.elim β fun k => C.lim k) γ
      refine ⟨a', θ', γ, fun x hx => ?_⟩
      rw [h, Fintype.sum_option, haff x hx]
      simp only [Option.elim]
      rw [Finset.sum_coe_sort s (fun k => A k * relu (z (C.lim k) x))]
      ring
    · obtain ⟨a', θ', h⟩ := exists_net_of_card_le (N := N) hd (ι := s)
        (by simpa using hs) (fun k => A k) (fun k => C.lim k) m.2
      refine ⟨a', θ', m.2, fun x _ => ?_⟩
      rw [h, Finset.sum_coe_sort s (fun k => A k * relu (z (C.lim k) x))]
      simp [Aff.eval, hm heq]
  set K := Finset.univ.filter (fun k => Meets Ω (C.lim k)) with hK
  have hcard : Nat.card {k // Meets Ω (C.lim k)} = K.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hKN : K.card ≤ N := by
    have h1 : C.L ≤ N := by
      choose i hi using C.cl_surj
      have : Function.Injective i := fun k k' h => by
        have := (hi k).symm.trans ((congrArg C.cl h).trans (hi k'))
        exact Option.some.inj this
      simpa using Fintype.card_le_of_injective i this
    exact (Finset.card_le_univ K).trans (by simpa using h1)
  have hm1 : K.card = N → m.1 = 0 := fun h => by
    have h0 : ∀ n, (C.ℓ n).1 = 0 := C.full (hcard.trans h)
    exact tendsto_nhds_unique (hm.fst_nhds) (by simp [h0])
  obtain ⟨a', θ', c', h⟩ := count K m hKN hm1
  refine ⟨a', θ', c', hfm.trans ?_⟩
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
  rw [← h x hx, Finset.sum_filter]

/-- The "in particular" part, for `1 ≤ p ≤ ∞`. -/
theorem theorem_1_1_weak (hd : 1 ≤ d) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (Du : ℕ → E d → E d) (f : E d → ℝ) (Df : E d → E d)
    (hu : ∀ n, IsNet N Ω (u n)) (h : WeakTendstoW1p Ω p u Du f Df) : IsNet N Ω f := by
  refine theorem_1_1 hd Ω hΩo hΩb hΩc u f hu ?_ ⟨Df, h.mem_lim.grad⟩
  intro K hK hKc
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  refine hKc.induction_on
    (p := fun s => Tendsto (fun n => eLpNorm (u n - f) 1 (volume.restrict s)) atTop (𝓝 0))
    ?_ ?_ ?_ ?_
  · simp
  · intro s t hst ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun n => eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl))
  · intro s t hs ht
    have := hs.add ht
    rw [add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
      (fun n => ?_)
    refine (eLpNorm_mono_measure _ (Measure.restrict_union_le s t)).trans ?_
    exact (eLpNorm_one_add_measure _ _ _).le
  · intro x hx
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩo x (hK hx)
    refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ?_⟩
    refine rellich_ball x r hr u Du f Df ?_
    have : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hle : volume.restrict (ball x r) ≤ volume.restrict Ω := Measure.restrict_mono hrΩ le_rfl
    have hmem : ∀ (v : E d → ℝ) Dv, MemW1p Ω p v Dv → MemW1p (ball x r) 1 v Dv := by
      intro v Dv hv
      refine ⟨⟨hv.grad.int_fun.mono_set hrΩ, hv.grad.int_grad.mono_set hrΩ,
        fun φ h1 h2 h3 => hv.grad.ibp φ h1 h2 (h3.trans hrΩ)⟩, ?_, ?_⟩
      · exact (hv.memLp_fun.mono_measure hle).mono_exponent hp
      · exact (hv.memLp_grad.mono_measure hle).mono_exponent hp
    have hconj : p⁻¹ + (ENNReal.conjExponent p)⁻¹ = 1 :=
      (ENNReal.HolderConjugate.conjExponent hp).inv_add_inv_eq_one
    have hq : ∀ q : ℝ≥0∞, (1 : ℝ≥0∞)⁻¹ + q⁻¹ = 1 → q = (⊤ : ℝ≥0∞) := by
      intro q hq
      rw [inv_one] at hq
      have h0 : q⁻¹ = 0 :=
        (ENNReal.add_right_inj ENNReal.one_ne_top).1 (hq.trans (add_zero 1).symm)
      exact ENNReal.inv_eq_zero.1 h0
    have hext : ∀ {F : Type} [NormedAddCommGroup F] (w : E d → F),
        MemLp w (⊤ : ℝ≥0∞) (volume.restrict (ball x r)) →
        MemLp ((ball x r).indicator w) (ENNReal.conjExponent p) (volume.restrict Ω) := by
      intro F _ w hw
      have h1 : MemLp ((ball x r).indicator w) (⊤ : ℝ≥0∞) volume :=
        (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hw
      exact (h1.restrict Ω).mono_exponent le_top
    have hset : ∀ w : E d → ℝ, ∫ y in Ω, (ball x r).indicator w y = ∫ y in ball x r, w y := by
      intro w
      rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hrΩ]
    refine ⟨fun n => hmem _ _ (h.mem n), hmem _ _ h.mem_lim, fun q hq1 w hw => ?_,
      fun q hq1 w hw => ?_⟩
    · rw [hq q hq1] at hw
      have key := h.fun_weak _ hconj _ (hext w hw)
      have e : ∀ v : E d → ℝ, ∫ y in Ω, v y * (ball x r).indicator w y
          = ∫ y in ball x r, v y * w y := fun v => by
        rw [← hset]; simp_rw [← indicator_mul_right (ball x r) v w]
      simpa only [e] using key
    · rw [hq q hq1] at hw
      have key := h.grad_weak _ hconj _ (hext w hw)
      have e : ∀ v : E d → E d, ∫ y in Ω, ⟪v y, (ball x r).indicator w y⟫_ℝ
          = ∫ y in ball x r, ⟪v y, w y⟫_ℝ := fun v => by
        rw [← hset]; congr 1; ext y
        by_cases hy : y ∈ ball x r <;> simp [hy]
      simpa only [e] using key

end
end ShallowReLU


#print axioms ShallowReLU.theorem_1_1
#print axioms ShallowReLU.theorem_1_1_weak
