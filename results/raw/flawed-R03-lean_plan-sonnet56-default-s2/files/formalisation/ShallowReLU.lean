/-
Skeleton for Theorem 1.1 of
"Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".
See PLAN.md. `sorry` marks work still to be done. The only `axiom` is
Rellich–Kondrachov.

WARNING: (5.2) in the paper's proof of Proposition 5.1 is false as stated; see
`namespace Gap`. `global_limit` proves Proposition 5.1 by a different route.
-/
import Mathlib

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace ShallowReLU

variable {d N : ℕ}

/-! ## Basic definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `θ = (w, b)` with `‖w‖ = 1`. `-θ` is `(-w, -b)`. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- Affine functions `x ↦ ⟪v, x⟫ + q`, stored by coefficients, so that
"convergence in A" is convergence in `E d × ℝ`. -/
abbrev Aff (d : ℕ) := E d × ℝ

def aeval (ℓ : Aff d) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

def affOf (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def zθ (θ : Param d) (x : E d) : ℝ := aeval (affOf θ) x

def hyp (θ : Param d) : Set (E d) := {x | zθ θ x = 0}

def relu (t : ℝ) : ℝ := max t 0

def netFun (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (zθ (θ i) x) + c

/-- `N_N`: functions a.e. equal on `Ω` to a network with at most `N` neurons. -/
def NN (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
    u =ᵐ[volume.restrict Ω] netFun a θ c}

/-- `uₙ → u` in `L¹_loc(Ω)`. `eLpNorm` avoids the junk value `0` of the
Bochner integral on non-integrable functions. -/
def TendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is the weak derivative of `f` in direction `v` on `U`. -/
structure HasWeakDirDeriv (f g : E d → ℝ) (v : E d) (U : Set (E d)) : Prop where
  intf : LocallyIntegrableOn f U
  intg : LocallyIntegrableOn g U
  ibp : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, g x * φ x

def MemW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ v : E d, ∃ g, HasWeakDirDeriv u g v Ω

abbrev e (i : Fin d) : E d := EuclideanSpace.single i 1

/-- Weak (`p < ∞`) or weak-∗ (`p = ∞`) convergence in `W^{1,p}(Ω)`, tested against
`L^q`, `1/p + 1/q = 1`. -/
def TendstoWeakW1p (p q : ℝ≥0∞) (Ω : Set (E d))
    (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (Dun : ℕ → Fin d → E d → ℝ) (Du : Fin d → E d → ℝ),
    (∀ n i, HasWeakDirDeriv (un n) (Dun n i) (e i) Ω) ∧
    (∀ i, HasWeakDirDeriv u (Du i) (e i) Ω) ∧
    (∀ n, MemLp (un n) p (volume.restrict Ω)) ∧ MemLp u p (volume.restrict Ω) ∧
    (∀ n i, MemLp (Dun n i) p (volume.restrict Ω)) ∧
    (∀ i, MemLp (Du i) p (volume.restrict Ω)) ∧
    ∀ g : E d → ℝ, MemLp g q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x)) ∧
      ∀ i, Tendsto (fun n => ∫ x in Ω, Dun n i x * g x) atTop
        (𝓝 (∫ x in Ω, Du i x * g x))

/-! ## Literature axiom (not in Mathlib) -/

/-- Rellich–Kondrachov, `W^{1,1}(B) ⊂⊂ L^1(B)` for a ball (Evans, PDE, §5.7). -/
axiom rellich_kondrachov_ball (x₀ : E d) (r : ℝ)
    (f : ℕ → E d → ℝ) (Df : ℕ → Fin d → E d → ℝ)
    (hD : ∀ n i, HasWeakDirDeriv (f n) (Df n i) (e i) (ball x₀ r))
    (C : ℝ≥0)
    (hf : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball x₀ r)) ≤ C)
    (hDf : ∀ n i, eLpNorm (Df n i) 1 (volume.restrict (ball x₀ r)) ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : E d → ℝ), StrictMono φ ∧
      MemLp g 1 (volume.restrict (ball x₀ r)) ∧
      Tendsto (fun k => eLpNorm (f (φ k) - g) 1 (volume.restrict (ball x₀ r)))
        atTop (𝓝 0)

/-! ## Section 2 -/

lemma continuous_aeval (ℓ : Aff d) : Continuous (aeval ℓ) := by
  unfold aeval; fun_prop

lemma continuous_zθ (θ : Param d) : Continuous (zθ θ) := continuous_aeval _

/-- (2.1) -/
lemma relu_flip (θ : Param d) (x : E d) :
    relu (zθ θ x) = relu (zθ (-θ) x) + zθ θ x := by
  have h : zθ (-θ) x = -zθ θ x := by
    simp [zθ, aeval, affOf, inner_neg_left]; ring
  rw [h]; unfold relu
  rcases le_total (zθ θ x) 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]; ring
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]; ring

lemma hyp_eq_iff (θ θ' : Param d) : hyp θ = hyp θ' ↔ θ' = θ ∨ θ' = -θ := by
  sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓn : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm (aeval (ℓn n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ ℓ, Tendsto ℓn atTop (𝓝 ℓ) ∧ g =ᵐ[volume.restrict K] aeval ℓ := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hmem : ∀ ℓ : Aff d, MemLp (aeval ℓ) 1 (volume.restrict K) := fun ℓ =>
    memLp_one_iff_integrable.2 ((continuous_aeval ℓ).continuousOn.integrableOn_compact hK)
  let T : Aff d →ₗ[ℝ] Lp ℝ 1 (volume.restrict K) :=
    { toFun := fun ℓ => (hmem ℓ).toLp _
      map_add' := fun ℓ m => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp [aeval, inner_add_left]; ring
      map_smul' := fun t ℓ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp [aeval, inner_smul_left]; ring }
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ℓ hℓ
    have h0 : aeval ℓ =ᵐ[volume.restrict K] 0 :=
      (hmem ℓ).coeFn_toLp.symm.trans (by
        have : (hmem ℓ).toLp _ = 0 := hℓ
        rw [this]; exact Lp.coeFn_zero _ _ _)
    have h1 : EqOn (aeval ℓ) 0 (interior K) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset h0)
        isOpen_interior (continuous_aeval ℓ).continuousOn continuousOn_const
    obtain ⟨x₀, hx₀⟩ := hint
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x₀ + t • ℓ.1 ∈ interior K := by
      have hc : Continuous fun t : ℝ => x₀ + t • ℓ.1 := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (by simpa using hx₀)))
    obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
    have e0 : aeval ℓ x₀ = 0 := h1 hx₀
    have et : aeval ℓ (x₀ + t • ℓ.1) = 0 := h1 ht
    have hv : ℓ.1 = 0 := by
      have : t * inner ℝ ℓ.1 ℓ.1 = 0 := by
        simp only [aeval, inner_add_right, inner_smul_right] at e0 et
        linarith
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ht0)
    refine Prod.ext hv ?_
    simpa [aeval, hv] using e0
  have hemb := LinearMap.isClosedEmbedding_of_injective hT
  have hg : AEStronglyMeasurable g (volume.restrict K) := by
    obtain ⟨n, hn⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
    have h1 := aestronglyMeasurable_of_eLpNorm_lt_top hn
    simpa using (continuous_aeval (ℓn n)).aestronglyMeasurable.sub h1
  have hgmem : MemLp g 1 (volume.restrict K) := by
    obtain ⟨n, hn⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
    have : MemLp (aeval (ℓn n) - g) 1 (volume.restrict K) :=
      (memLp_iff_eLpNorm_of_pos one_pos).2 hn
    simpa using (hmem (ℓn n)).sub this
  have hlim : Tendsto (fun n => T (ℓn n)) atTop (𝓝 (hgmem.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hmem (ℓn n)) _ hgmem).2 h
  obtain ⟨ℓ, hℓ⟩ := hemb.isClosed_range.mem_of_tendsto hlim
    (Eventually.of_forall fun n => mem_range_self _)
  refine ⟨ℓ, hemb.isInducing.tendsto_nhds_iff.2 (by rw [hℓ]; exact hlim), ?_⟩
  exact hgmem.coeFn_toLp.symm.trans (by rw [← hℓ]; exact (hmem ℓ).coeFn_toLp)

/-- Lemma 2.2. Only the derivative in the normal direction is used. -/
lemma halfspace_rigidity (θ : Param d) (x₀ : E d) (r : ℝ)
    (hmeet : (hyp θ ∩ ball x₀ r).Nonempty) (q : Aff d) (g : E d → ℝ)
    (h : HasWeakDirDeriv (fun x => if 0 < zθ θ x then aeval q x else 0) g
      (θ.1 : E d) (ball x₀ r)) :
    ∃ A : ℝ, q = A • affOf θ := by
  sorry

/-- (2.2) and the neuron count. -/
lemma mem_NN_of_repr [NeZero d] {ι : Type*} {Ω : Set (E d)}
    (hΩ : Bornology.IsBounded Ω) (s : Finset ι) (A : ι → ℝ) (θ : ι → Param d) (ℓ : Aff d)
    (h : s.card < N ∨ (s.card ≤ N ∧ ℓ.1 = 0)) :
    (fun x => ∑ k ∈ s, A k * relu (zθ (θ k) x) + aeval ℓ x) ∈ NN N Ω := by
  sorry

/-! ## Section 3: sorting the neurons -/

def cluster (a : Fin N → ℝ) (θ : Fin N → Param d) (C : Finset (Fin N)) (x : E d) : ℝ :=
  ∑ i ∈ C, a i * relu (zθ (θ i) x)

lemma continuous_cluster (a : Fin N → ℝ) (θ : Fin N → Param d) (C : Finset (Fin N)) :
    Continuous (cluster a θ C) :=
  continuous_finsetSum C fun i _ =>
    continuous_const.mul ((continuous_zθ (θ i)).max continuous_const)

/-- (4.1) -/
def P (a : Fin N → ℝ) (θ : Fin N → Param d) (C : Finset (Fin N)) : Aff d :=
  ∑ i ∈ C, a i • affOf (θ i)

/-- The conclusion of Proposition 3.1, as data. -/
structure Sorting (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (c : ℕ → ℝ) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun k l => Disjoint (C k) (C l)
  θlim : Fin L → Param d
  hyp_injective : Function.Injective fun k => hyp (θlim k)
  /-- the parameters after the sign changes -/
  θ' : ℕ → Fin N → Param d
  θ'_eq : ∀ n i, θ' n i = θ (φ n) i ∨ θ' n i = -θ (φ n) i
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, netFun (a (φ n)) (θ (φ n)) (c (φ n)) x
    = ∑ k, cluster (a (φ n)) (θ' n) (C k) x + aeval (ℓ n) x
  θ'_tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))
  /-- 3.1(i) -/
  vanish : ∀ k, ¬ (hyp (θlim k) ∩ Ω).Nonempty → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, cluster (a (φ n)) (θ' n) (C k) x = 0
  /-- 3.1(ii) -/
  full : ∀ s : Finset (Fin L), (∀ k ∈ s, (hyp (θlim k) ∩ Ω).Nonempty) → s.card = N →
    ∀ n, (ℓ n).1 = 0

namespace Sorting

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}

open Classical in
/-- The set `K` of clusters whose limiting hyperplane meets `Ω`. -/
noncomputable def K (S : Sorting Ω a θ c) : Finset (Fin S.L) :=
  Finset.univ.filter fun k => (hyp (S.θlim k) ∩ Ω).Nonempty

lemma mem_K (S : Sorting Ω a θ c) (k : Fin S.L) :
    k ∈ S.K ↔ (hyp (S.θlim k) ∩ Ω).Nonempty := by
  classical simp [K]

lemma L_le (S : Sorting Ω a θ c) : S.L ≤ N := by
  have h1 : ∑ _k : Fin S.L, 1 ≤ ∑ k, (S.C k).card :=
    Finset.sum_le_sum fun k _ => (S.C_nonempty k).card_pos
  have h2 : (Finset.univ.biUnion S.C).card = ∑ k, (S.C k).card :=
    Finset.card_biUnion fun k _ l _ h => S.C_disjoint h
  have h3 := Finset.card_le_univ (Finset.univ.biUnion S.C)
  simp at h1 h3
  omega

end Sorting

/-- Proposition 3.1 -/
theorem exists_sorting {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsPreconnected Ω) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    Nonempty (Sorting Ω a θ c) := by
  sorry

/-! ## Section 4 -/

/-- Away from the limiting hyperplane, a cluster is eventually exactly `P` or `0`.
This replaces the monotonicity argument for (5.2). -/
lemma cluster_eventually_eq {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d}
    {C : Finset (Fin N)} {θ₀ : Param d}
    (hθ : ∀ i ∈ C, Tendsto (fun n => θ n i) atTop (𝓝 θ₀))
    {D : Set (E d)} (hD : IsCompact D) (h0 : ∀ x ∈ D, zθ θ₀ x ≠ 0) :
    ∀ᶠ n in atTop, ∀ x ∈ D, cluster (a n) (θ n) C x
      = if 0 < zθ θ₀ x then aeval (P (a n) (θ n) C) x else 0 := by
  have key : ∀ i ∈ C, ∀ᶠ n in atTop, ∀ x ∈ D, 0 < zθ (θ n i) x * zθ θ₀ x := by
    intro i hi
    have hc : Continuous fun p : Param d × E d => zθ p.1 p.2 * zθ θ₀ p.2 := by
      unfold zθ aeval affOf; fun_prop
    have : ∀ x ∈ D, ∀ᶠ p : Param d × E d in 𝓝 θ₀ ×ˢ 𝓝 x,
        0 < zθ p.1 p.2 * zθ θ₀ p.2 := by
      intro x hx
      rw [← nhds_prod_eq]
      exact hc.continuousAt.eventually_const_lt (mul_self_pos.2 (h0 x hx))
    exact (hθ i hi).eventually (hD.eventually_forall_of_forall_eventually
      (x₀ := θ₀) (P := fun t x => 0 < zθ t x * zθ θ₀ x)
      (fun x hx => by rw [nhds_prod_eq]; exact this x hx))
  filter_upwards [(C.eventually_all).2 key] with n hn x hx
  unfold cluster
  split_ifs with hpos
  · have : aeval (P (a n) (θ n) C) x = ∑ i ∈ C, a n i * zθ (θ n i) x := by
      simp only [P, aeval, zθ, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
        sum_inner, inner_smul_left, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        conj_trivial]
    rw [this]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := pos_of_mul_pos_left (hn i hi x hx) hpos.le
    rw [relu, max_eq_left this.le]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hneg : zθ θ₀ x < 0 := lt_of_le_of_ne (not_lt.1 hpos) (h0 x hx)
    have : zθ (θ n i) x < 0 := by
      by_contra h
      exact absurd (hn i hi x hx)
        (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h) hneg.le))
    rw [relu, max_eq_right this.le, mul_zero]

/-- Proposition 4.1 -/
theorem cluster_limit {Ω : Set (E d)} (hΩo : IsOpen Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
    (S : Sorting Ω a θ c) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (hu : MemW11loc Ω u) :
    ∀ k ∈ S.K, ∃ A : ℝ, Tendsto (fun n => P (a (S.φ n)) (S.θ' n) (S.C k)) atTop
      (𝓝 (A • affOf (S.θlim k))) := by
  sorry

/-! ## Section 5 -/

lemma volume_hyp (θ : Param d) : volume (hyp θ) = 0 := by
  have hw : ‖(θ.1 : E d)‖ = 1 := by simp
  have h1 : hyp θ = (fun x => x + θ.2 • (θ.1 : E d)) ⁻¹' ((ℝ ∙ (θ.1 : E d))ᗮ : Set (E d)) := by
    ext x
    simp [hyp, zθ, aeval, affOf, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_add_right, inner_smul_right, hw]
  rw [h1, measure_preimage_add_right]
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have : (θ.1 : E d) ∈ (ℝ ∙ (θ.1 : E d))ᗮ := htop ▸ Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at this
  simp [this] at hw

/-- An open set minus finitely many hyperplanes: a nonempty-interior compact piece, and
a countable exhaustion. -/
lemma exists_compact_exhaustion_off_hyperplanes {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hne : Ω.Nonempty) {ι : Type*} (s : Finset ι) (θ : ι → Param d) :
    ∃ D : ℕ → Set (E d), (∀ m, IsCompact (D m)) ∧ (∀ m, D m ⊆ Ω) ∧
      (∀ m, ∀ k ∈ s, ∀ x ∈ D m, zθ (θ k) x ≠ 0) ∧ (interior (D 0)).Nonempty ∧
      (∀ x ∈ Ω, (∀ k ∈ s, zθ (θ k) x ≠ 0) → ∃ m, x ∈ D m) := by
  set U : Set (E d) := Ω \ ⋃ k ∈ s, hyp (θ k) with hU
  have hUo : IsOpen U := hΩo.sdiff
    (isClosed_biUnion_finset fun k _ => isClosed_eq (continuous_zθ _) continuous_const)
  have hnull : volume (⋃ k ∈ s, hyp (θ k)) = 0 :=
    (measure_biUnion_null_iff s.countable_toSet).2 fun k _ => volume_hyp _
  have hUne : U.Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [hU, measure_sdiff_null hnull]
    exact (hΩo.measure_pos volume hne).ne'
  have hmemU : ∀ x, x ∈ U ↔ x ∈ Ω ∧ ∀ k ∈ s, zθ (θ k) x ≠ 0 := by
    intro x; simp [hU, hyp]
  obtain ⟨p, hp⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo p hp
  have := hUo.locallyCompactSpace
  let Kx := CompactExhaustion.choice U
  let D : ℕ → Set (E d) := fun m =>
    Nat.casesOn m (closedBall p (ε / 2)) fun j => Subtype.val '' Kx j
  have hDU : ∀ m, D m ⊆ U := by
    rintro (_ | j)
    · exact (closedBall_subset_ball (half_lt_self hε)).trans hball
    · exact Subtype.coe_image_subset _ _
  refine ⟨D, ?_, fun m x hx => ((hmemU x).1 (hDU m hx)).1,
    fun m k hk x hx => ((hmemU x).1 (hDU m hx)).2 k hk, ?_, ?_⟩
  · rintro (_ | j)
    · exact isCompact_closedBall _ _
    · exact (Kx.isCompact j).image continuous_subtypeVal
  · exact ⟨p, ball_subset_interior_closedBall (mem_ball_self (half_pos hε))⟩
  · intro x hx h0
    obtain ⟨j, hj⟩ := Kx.exists_mem ⟨x, (hmemU x).2 ⟨hx, h0⟩⟩
    exact ⟨j + 1, _, hj, rfl⟩

/-- Proposition 5.1. The proof differs from the paper: (5.2) is only used on compact
sets which avoid the limiting hyperplanes. -/
theorem global_limit {Ω : Set (E d)} (hΩo : IsOpen Ω) (hne : Ω.Nonempty)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
    (S : Sorting Ω a θ c) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.K, Tendsto (fun n => P (a (S.φ n)) (S.θ' n) (S.C k)) atTop
      (𝓝 (A k • affOf (S.θlim k)))) :
    ∃ ℓ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ S.K, A k * relu (zθ (S.θlim k) x) + aeval ℓ x := by
  obtain ⟨D, hDc, hDs, hDint, hint, hcov⟩ :=
    exists_compact_exhaustion_off_hyperplanes hΩo hne S.K S.θlim
  set F : E d → ℝ := fun x => ∑ k ∈ S.K, A k * relu (zθ (S.θlim k) x) with hF
  have hFc : Continuous F := by
    rw [hF]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_zθ _).max continuous_const)
  -- on each `D m`, the affine parts converge to `u - F` in `L¹`
  have main : ∀ m, Tendsto (fun n => eLpNorm (aeval (S.ℓ n) - (u - F)) 1
      (volume.restrict (D m))) atTop (𝓝 0) := by
    intro m
    have h1 : Tendsto (fun n => eLpNorm (netFun (a (S.φ n)) (θ (S.φ n)) (c (S.φ n)) - u) 1
        (volume.restrict (D m))) atTop (𝓝 0) :=
      (hconv (D m) (hDs m) (hDc m)).comp S.φ_mono.tendsto_atTop
    have h2 : Tendsto (fun n => eLpNorm
        (fun x => (∑ k, cluster (a (S.φ n)) (S.θ' n) (S.C k) x) - F x) 1
        (volume.restrict (D m))) atTop (𝓝 0) := by
      have hunif : ∀ k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D m,
          |cluster (a (S.φ n)) (S.θ' n) (S.C k) x
            - (if k ∈ S.K then A k * relu (zθ (S.θlim k) x) else 0)| ≤ ε := by
        intro k ε hε
        by_cases hk : k ∈ S.K
        · simp only [ite_eq_left hk]
          obtain ⟨R, hR⟩ := (hDc m).isBounded.exists_norm_le
          have hR' : ∀ᶠ n in atTop, ∀ x ∈ D m,
              |aeval (P (a (S.φ n)) (S.θ' n) (S.C k)) x - A k * zθ (S.θlim k) x| ≤ ε := by
            set Q : ℕ → Aff d := fun n => P (a (S.φ n)) (S.θ' n) (S.C k) with hQ
            set Q₀ : Aff d := A k • affOf (S.θlim k) with hQ0
            have hb : Tendsto (fun n => ‖(Q n).1 - Q₀.1‖ * R + ‖(Q n).2 - Q₀.2‖)
                atTop (𝓝 0) := by
              have h1 := tendsto_iff_norm_sub_tendsto_zero.1
                ((continuous_fst.tendsto _).comp (hA k hk))
              have h2 := tendsto_iff_norm_sub_tendsto_zero.1
                ((continuous_snd.tendsto _).comp (hA k hk))
              simpa [Q, Q₀, Function.comp] using (h1.mul_const R).add h2
            filter_upwards [hb.eventually_le_const hε] with n hn x hx
            have heq : aeval (Q n) x - A k * zθ (S.θlim k) x
                = inner ℝ ((Q n).1 - Q₀.1) x + ((Q n).2 - Q₀.2) := by
              simp [aeval, zθ, Q₀, affOf, inner_sub_left, inner_smul_left]; ring
            rw [heq]
            refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ le_rfl) hn)
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _))
          filter_upwards [cluster_eventually_eq (a := fun n => a (S.φ n)) (θ := S.θ')
            (S.θ'_tendsto k) (hDc m) (hDint m k hk), hR'] with n h1 h2 x hx
          rw [h1 x hx]
          split_ifs with hpos
          · rw [relu, max_eq_left hpos.le]; exact h2 x hx
          · rw [relu, max_eq_right (not_lt.1 hpos)]; simpa using hε.le
        · simp only [ite_eq_right hk]
          filter_upwards [S.vanish k (fun h => hk ((S.mem_K k).2 h)) (D m) (hDs m) (hDc m)]
            with n hn x hx
          simp [hn x hx, hε.le]
      have hsum : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D m,
          ‖(∑ k, cluster (a (S.φ n)) (S.θ' n) (S.C k) x) - F x‖ ≤ ε := by
        intro ε hε
        have hL : (0 : ℝ) < S.L + 1 := by positivity
        filter_upwards [eventually_all.2 fun k => hunif k (ε / (S.L + 1)) (div_pos hε hL)]
          with n hn x hx
        have hFx : F x = ∑ k, if k ∈ S.K then A k * relu (zθ (S.θlim k) x) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hFx, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun k _ => hn k x hx).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_assoc', div_le_iff₀ hL]
        nlinarith
      have : IsFiniteMeasure (volume.restrict (D m)) :=
        isFiniteMeasure_restrict.2 (hDc m).measure_lt_top.ne
      set M := (volume.restrict (D m)) univ ^ (1 : ℝ≥0∞).toReal⁻¹ with hM
      have hMtop : M ≠ ⊤ := by simp [hM, (hDc m).measure_lt_top.ne]
      rw [ENNReal.tendsto_nhds_zero]
      intro δ hδ
      have hlim : Tendsto (fun ε : ℝ => M * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := M)
          (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))) (Or.inr hMtop)
        simpa using this.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, hεδ, hε⟩ := ((hlim.eventually_le_const hδ).and self_mem_nhdsWithin).exists
      filter_upwards [hsum ε hε] with n hn
      have hm : AEStronglyMeasurable
          (fun x => (∑ k, cluster (a (S.φ n)) (S.θ' n) (S.C k) x) - F x)
          (volume.restrict (D m)) := by
        refine Continuous.aestronglyMeasurable (Continuous.sub ?_ hFc)
        exact continuous_finsetSum (Finset.univ : Finset (Fin S.L)) fun k _ => continuous_cluster _ _ _
      refine le_trans (eLpNorm_le_of_ae_bound hm ?_) hεδ
      filter_upwards [ae_restrict_mem (hDc m).measurableSet] with x hx
      exact hn x hx
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ => zero_le) fun n => ?_
    have heq : aeval (S.ℓ n) - (u - F) =ᵐ[volume.restrict (D m)]
        (netFun (a (S.φ n)) (θ (S.φ n)) (c (S.φ n)) - u) -
          fun x => (∑ k, cluster (a (S.φ n)) (S.θ' n) (S.C k) x) - F x := by
      filter_upwards [ae_restrict_mem (hDc m).measurableSet] with x hx
      simp only [Pi.sub_apply, S.decomp n x (hDs m hx)]
      ring
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_sub_le le_rfl
  obtain ⟨ℓ, hℓ, _⟩ := affine_L1_limit (hDc 0) hint S.ℓ _ (main 0)
  refine ⟨ℓ, hℓ, ?_⟩
  have hD : ∀ m, ∀ᵐ x ∂volume, x ∈ D m → u x = F x + aeval ℓ x := by
    intro m
    rw [← ae_restrict_iff' (hDc m).measurableSet]
    -- Lemma 2.1 on `D m` when it has interior; in general enlarge `D m` by `D 0`
    have hu' : IsCompact (D m ∪ D 0) := (hDc m).union (hDc 0)
    have ht : Tendsto (fun n => eLpNorm (aeval (S.ℓ n) - (u - F)) 1
        (volume.restrict (D m ∪ D 0))) atTop (𝓝 0) := by
      have := (main m).add (main 0)
      rw [add_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
        (fun _ => zero_le) fun n => ?_
      have hle := Measure.restrict_union_le (μ := volume) (D m) (D 0)
      refine (eLpNorm_mono_measure _ hle).trans_eq ?_
      exact eLpNorm_one_add_measure _ _ _
    obtain ⟨ℓ', hℓ', hae⟩ := affine_L1_limit hu'
      (hint.mono (interior_mono subset_union_right)) S.ℓ _ ht
    obtain rfl := tendsto_nhds_unique hℓ' hℓ
    filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_union_left hae] with x hx
    simp only [Pi.sub_apply] at hx
    linarith
  have hnull : ∀ᵐ x ∂(volume : Measure (E d)), ∀ k ∈ S.K, zθ (S.θlim k) x ≠ 0 :=
    (S.K.eventually_all).2 fun k _ => measure_eq_zero_iff_ae_notMem.1 (volume_hyp _)
  rw [EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
  filter_upwards [ae_all_iff.2 hD, hnull] with x hx hx0 hxΩ
  obtain ⟨m, hm⟩ := hcov x hxΩ hx0
  exact hx m hm

/-! ## Theorem 1.1 -/

/-- First statement. (`N ≥ 1` is not needed.) -/
theorem closed_L1loc [NeZero d] {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω)
    (hconv : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) :
    u ∈ NN N Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨a, θ, c, _⟩ := hun 0
    exact ⟨a, θ, c, by simp [EventuallyEq]⟩
  choose a θ c hrep using hun
  have hconv' : TendstoL1loc Ω (fun n => netFun (a n) (θ n) (c n)) u := by
    intro K hK hKc
    refine (hconv K hK hKc).congr fun n => eLpNorm_congr_ae ?_
    have h1 : un n =ᵐ[volume.restrict K] netFun (a n) (θ n) (c n) :=
      ae_restrict_of_ae_restrict_of_subset hK (hrep n)
    exact h1.sub EventuallyEq.rfl
  obtain ⟨S⟩ := exists_sorting hΩo hΩb hΩc a θ c
  have h41 := cluster_limit hΩo S hconv' hu
  have : ∀ k, ∃ A : ℝ, k ∈ S.K → Tendsto
      (fun n => P (a (S.φ n)) (S.θ' n) (S.C k)) atTop (𝓝 (A • affOf (S.θlim k))) := by
    intro k
    by_cases hk : k ∈ S.K
    · obtain ⟨A, hA⟩ := h41 k hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using this
  obtain ⟨ℓ, hℓ, hrepr⟩ := global_limit hΩo hne S hconv' A hA
  have hcard : S.K.card ≤ N :=
    (Finset.card_le_univ _).trans (by simpa using S.L_le)
  have hcount : S.K.card < N ∨ (S.K.card ≤ N ∧ ℓ.1 = 0) := by
    rcases hcard.lt_or_eq with h | h
    · exact Or.inl h
    refine Or.inr ⟨hcard, ?_⟩
    have h0 := S.full S.K (fun k hk => (S.mem_K k).1 hk) h
    exact tendsto_nhds_unique ((continuous_fst.tendsto ℓ).comp hℓ)
      (tendsto_const_nhds.congr fun n => (h0 n).symm)
  obtain ⟨a', θ', c', h'⟩ := mem_NN_of_repr (N := N) hΩb S.K A S.θlim ℓ hcount
  exact ⟨a', θ', c', hrepr.trans h'⟩

/-- Weak convergence in `W^{1,p}(Ω)` implies `L¹_loc` convergence. Ingredients:
Hölder, Banach–Steinhaus (Mathlib) and `rellich_kondrachov_ball`. -/
lemma tendstoL1loc_of_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) [ENNReal.HolderConjugate p q]
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : TendstoWeakW1p p q Ω un u) :
    TendstoL1loc Ω un u := by
  sorry

lemma memW11loc_of_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) [ENNReal.HolderConjugate p q]
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : TendstoWeakW1p p q Ω un u) :
    MemW11loc Ω u := by
  sorry

/-- Second statement, for all `1 ≤ p ≤ ∞` at once. -/
theorem closed_weak_W1p [NeZero d] {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (p q : ℝ≥0∞) [ENNReal.HolderConjugate p q]
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω)
    (h : TendstoWeakW1p p q Ω un u) : u ∈ NN N Ω :=
  closed_L1loc hΩo hΩb hΩc un u hun (tendstoL1loc_of_weak hΩo hΩb p q un u h)
    (memW11loc_of_weak hΩo hΩb p q un u h)

/-! ## The counterexample to (5.2)

`d = 1`, `uₙ(x) = n σ(x + 1/n) - 2n σ(x) + n σ(x - 1/n)` (index shifted by one). All
three neurons lie in one cluster with limit `z(x) = x`, `P = 0`, so `A = 0`, and
`uₙ → 0` in `L¹`. But `uₙ(0) = 1` while `uₙ(±3/n) = 0`. -/
namespace Gap

noncomputable def h (n : ℕ) : ℝ := 1 / (n + 1)

def w₁ : sphere (0 : E 1) 1 := ⟨e 0, by simp⟩

noncomputable def θ (n : ℕ) : Fin 3 → Param 1 := ![(w₁, h n), (w₁, 0), (w₁, -h n)]

def a (n : ℕ) : Fin 3 → ℝ := ![n + 1, -2 * (n + 1), n + 1]

noncomputable def pt (t : ℝ) : E 1 := t • e 0

lemma z_pt (b t : ℝ) : zθ (w₁, b) (pt t) = t + b := by
  simp [zθ, aeval, affOf, w₁, pt, inner_smul_right]

lemma value (n : ℕ) (t : ℝ) : cluster (a n) (θ n) Finset.univ (pt t)
    = (n + 1) * (relu (t + h n) - 2 * relu t + relu (t - h n)) := by
  simp [cluster, Fin.sum_univ_three, a, θ, z_pt, ← sub_eq_add_neg]; ring

lemma P_eq_zero (n : ℕ) : P (a n) (θ n) Finset.univ = 0 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  refine Prod.ext ?_ ?_
  · simp [P, Fin.sum_univ_three, a, θ, affOf]; module
  · simp [P, Fin.sum_univ_three, a, θ, affOf]

lemma θ_tendsto (i : Fin 3) : Tendsto (fun n => θ n i) atTop (𝓝 (w₁, 0)) := by
  have hh : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  fin_cases i
  · exact tendsto_const_nhds.prodMk_nhds hh
  · exact tendsto_const_nhds
  · have := (tendsto_const_nhds (x := w₁) (f := atTop)).prodMk_nhds hh.neg
    rw [neg_zero] at this
    exact this

lemma at_zero (n : ℕ) : cluster (a n) (θ n) Finset.univ (pt 0) = 1 := by
  have h0 : 0 ≤ h n := by unfold h; positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [value]; simp [relu, h0]
  unfold h; field_simp

lemma at_side (n : ℕ) (s : ℝ) (hs : s = 3 ∨ s = -3) :
    cluster (a n) (θ n) Finset.univ (pt (s * h n)) = 0 := by
  have h0 : 0 ≤ h n := by unfold h; positivity
  rw [value]
  rcases hs with rfl | rfl
  · rw [relu, relu, relu, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]; ring
  · rw [relu, relu, relu, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]; ring

/-- The paper's assertion "`v(x)` lies between `v(x⁻)` and `v(x⁺)`" is false. -/
theorem not_between (n : ℕ) :
    cluster (a n) (θ n) Finset.univ (pt 0) ∉ uIcc
      (cluster (a n) (θ n) Finset.univ (pt (-3 * h n)))
      (cluster (a n) (θ n) Finset.univ (pt (3 * h n))) := by
  rw [at_zero, at_side n 3 (.inl rfl), at_side n (-3) (.inr rfl)]
  simp

/-- (5.2) is false: no uniform convergence on `D = [-1/2, 1/2]`, with `A = 0`. -/
theorem not_uniform : ¬ TendstoUniformlyOn
    (fun n => cluster (a n) (θ n) Finset.univ) (fun _ => (0 : ℝ)) atTop
    (closedBall (0 : E 1) (1 / 2)) := by
  intro hu
  have := hu.tendsto_at (x := pt 0) (by simp [pt])
  simp only [at_zero] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end Gap

end ShallowReLU

end

#print axioms ShallowReLU.Gap.not_between
#print axioms ShallowReLU.Gap.not_uniform
#print axioms ShallowReLU.cluster_eventually_eq
#print axioms ShallowReLU.closed_weak_W1p
#print axioms ShallowReLU.global_limit
#print axioms ShallowReLU.affine_L1_limit
