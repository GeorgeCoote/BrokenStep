import Mathlib

/-!
# Weak closedness of shallow ReLU networks of fixed width: formalisation skeleton

Section numbers refer to `paper.pdf`.  See `PLAN.md` for the plan.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace ReluClosed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-! ## 0. Definitions -/

/-- The ReLU activation. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A normalised neuron parameter `θ = (w, b)` with `‖w‖ = 1`.  `-θ` is `(-w, -b)`. -/
abbrev Param (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1 × ℝ

/-- `z_θ(x) = w · x + b`. -/
def zed (θ : Param E) (x : E) : ℝ := ⟪(θ.1 : E), x⟫ + θ.2

/-- The hyperplane `H_θ`. -/
def hyp (θ : Param E) : Set E := {x | zed θ x = 0}

/-- Affine functions `x ↦ v · x + q`, stored by their coefficients `(v, q)`.  Convergence "in 𝒜"
is convergence in this finite-dimensional normed space. -/
abbrev Aff (E : Type*) := E × ℝ

/-- Evaluation of an affine function. -/
def Aff.eval (l : Aff E) (x : E) : ℝ := ⟪l.1, x⟫ + l.2

/-- `z_θ` as an element of `Aff E`. -/
def Param.toAff (θ : Param E) : Aff E := ((θ.1 : E), θ.2)

/-- The function (1.1). -/
def netFun {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Param E) (c : ℝ) (x : E) : ℝ :=
  ∑ i, a i * relu (zed (θ i) x) + c

/-- `u ∈ 𝒩_N(Ω)`: `u` agrees a.e. on `Ω` with a network with at most `N` neurons. -/
def IsNet (Ω : Set E) (N : ℕ) (u : E → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Param E) (c : ℝ), u =ᵐ[volume.restrict Ω] netFun a θ c

/-- Convergence in `L¹_loc(Ω)`. -/
def TendstoL1Loc (Ω : Set E) (f : ℕ → E → ℝ) (g : E → ℝ) : Prop :=
  ∀ D ⊆ Ω, IsCompact D →
    Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict D)) atTop (𝓝 0)

/-- `g` is the weak derivative of `f` on `Ω` in the direction `e`. -/
structure HasWeakDirDeriv (Ω : Set E) (f g : E → ℝ) (e : E) : Prop where
  locInt : LocallyIntegrableOn f Ω
  locInt_deriv : LocallyIntegrableOn g Ω
  integral_eq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x e = -∫ x, g x * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def MemW11Loc (Ω : Set E) (u : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ e : E, ∃ g, HasWeakDirDeriv Ω u g e

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
structure IsW1p (Ω : Set E) (p : ℝ≥0∞) (u : E → ℝ) (G : E → E) : Prop where
  memLp : MemLp u p (volume.restrict Ω)
  memLp_grad : MemLp G p (volume.restrict Ω)
  weak : ∀ e : E, HasWeakDirDeriv Ω u (fun x => ⟪G x, e⟫) e

/-- Weak convergence in `W^{1,p}(Ω)`, tested against `L^q` with `q` the conjugate exponent.
For `p = ∞`, `q = 1` this is weak-* convergence. -/
structure WeakTendstoW1p (Ω : Set E) (p q : ℝ≥0∞) (un : ℕ → E → ℝ) (Gn : ℕ → E → E)
    (u : E → ℝ) (G : E → E) : Prop where
  mem : ∀ n, IsW1p Ω p (un n) (Gn n)
  mem_lim : IsW1p Ω p u G
  tendsto_fun : ∀ φ : E → ℝ, MemLp φ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * φ x) atTop (𝓝 (∫ x in Ω, u x * φ x))
  tendsto_grad : ∀ Φ : E → E, MemLp Φ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪Gn n x, Φ x⟫) atTop (𝓝 (∫ x in Ω, ⟪G x, Φ x⟫))

/-! ## 1. Elementary facts (Section 2) -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma continuous_zed (θ : Param E) : Continuous (zed θ) := by
  unfold zed; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma continuous_aff (l : Aff E) : Continuous l.eval := by
  unfold Aff.eval; fun_prop

lemma continuous_relu : Continuous relu := by unfold relu; fun_prop

/-- (2.1). -/
lemma relu_eq_relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by

  unfold relu
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -t)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith : -t ≤ 0)]; ring

/-- A hyperplane is Lebesgue-null. -/
lemma volume_hyp (θ : Param E) : volume (hyp θ) = 0 := by

  have hw : ‖(θ.1 : E)‖ = 1 := by simp
  set K : Submodule ℝ E := (innerₛₗ ℝ (θ.1 : E)).ker with hK
  have h : hyp θ = (fun x => x + θ.2 • (θ.1 : E)) ⁻¹' (K : Set E) := by
    ext x
    simp [hyp, zed, hK, inner_add_right, real_inner_smul_right, hw]
  rw [h, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume K fun htop => ?_
  have hmem : (θ.1 : E) ∈ K := htop ▸ Submodule.mem_top
  simp [hK, hw] at hmem

/-- Lemma 2.1. -/
lemma tendsto_aff_of_L1 {D : Set E} (hD : IsCompact D) (hint : (interior D).Nonempty)
    (l : ℕ → Aff E) (g : E → ℝ) (hg : IntegrableOn g D)
    (h : Tendsto (fun n => eLpNorm ((l n).eval - g) 1 (volume.restrict D)) atTop (𝓝 0)) :
    ∃ m : Aff E, Tendsto l atTop (𝓝 m) ∧ g =ᵐ[volume.restrict D] m.eval := by

  haveI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD.measure_lt_top⟩
  have hi : ∀ m : Aff E, MemLp m.eval 1 (volume.restrict D) := fun m =>
    memLp_one_iff_integrable.2 ((continuous_aff m).continuousOn.integrableOn_compact hD)
  let T : Aff E →ₗ[ℝ] Lp ℝ 1 (volume.restrict D) :=
    { toFun := fun m => (hi m).toLp _
      map_add' := fun x y => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        simp only [Aff.eval, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]; ring
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        simp only [Aff.eval, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left,
          smul_eq_mul]; ring }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    have h0 : m.eval =ᵐ[volume.restrict D] 0 := by
      have hm' : (hi m).toLp _ = (MemLp.zero (p := 1) (ε := ℝ)).toLp _ :=
        hm.trans (MemLp.toLp_zero _).symm
      exact (MemLp.toLp_eq_toLp_iff _ _).1 hm'
    have h1 : EqOn m.eval 0 (interior D) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset h0)
        isOpen_interior (continuous_aff m).continuousOn continuousOn_const
    obtain ⟨p, hp⟩ := hint
    have hcont : Continuous fun t : ℝ => p + t • m.1 := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 0, p + t • m.1 ∈ interior D :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hp))
    obtain ⟨t, ht, ht0⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    have e1 := h1 ht
    have e2 := h1 hp
    simp only [Aff.eval, inner_add_right, real_inner_smul_right, Pi.zero_apply] at e1 e2
    have h3 : t * ⟪m.1, m.1⟫ = 0 := by linarith
    have hv : m.1 = 0 :=
      inner_self_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by simpa using ht0))
    refine Prod.ext hv ?_
    simpa [hv] using e2
  have hemb := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hgm : MemLp g 1 (volume.restrict D) := memLp_one_iff_integrable.2 hg
  have hT : Tendsto (fun n => T (l n)) atTop (𝓝 (hgm.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (l n).eval) (fun n => hi (l n)) g hgm).2 h
  obtain ⟨m, hm⟩ : hgm.toLp g ∈ range T :=
    hemb.isClosed_range.mem_of_tendsto hT (Eventually.of_forall fun n => mem_range_self _)
  refine ⟨m, hemb.isInducing.tendsto_nhds_iff.2 (by rw [hm]; exact hT), ?_⟩
  exact ((MemLp.toLp_eq_toLp_iff (hi m) hgm).1 hm).symm

/-! ## 2. The jump lemma (Lemma 2.2) -/

/-- First half of Lemma 2.2.  The surface integral over `H_θ` is written as an integral over the
linear hyperplane `wᗮ`, translated by `-b • w`; no Hausdorff measure is needed. -/
lemma integral_hyp_eq_zero {B : Set E} (hB : IsOpen B) (θ : Param E) (q : Aff E) (g : E → ℝ)
    (hg : HasWeakDirDeriv B ({x | 0 < zed θ x}.indicator q.eval) g (θ.1 : E))
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψB : tsupport ψ ⊆ B) :
    ∫ y : (ℝ ∙ (θ.1 : E))ᗮ,
      q.eval ((y : E) - θ.2 • (θ.1 : E)) * ψ ((y : E) - θ.2 • (θ.1 : E)) = 0 := by
  sorry

/-- Lemma 2.2. -/
lemma eq_smul_toAff_of_weakDeriv {B : Set E} (hB : IsOpen B) (θ : Param E)
    (hmeet : (hyp θ ∩ B).Nonempty) (q : Aff E) (g : E → ℝ)
    (hg : HasWeakDirDeriv B ({x | 0 < zed θ x}.indicator q.eval) g (θ.1 : E)) :
    ∃ A : ℝ, q = A • θ.toAff := by

  set w : E := (θ.1 : E) with hwdef
  have hw : ‖w‖ = 1 := by simp [w]
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  -- `q` vanishes on `H ∩ B`
  have hzero : ∀ p ∈ hyp θ ∩ B, q.eval p = 0 := by
    intro p hp
    by_contra hne
    set C : Set E := B ∩ {x | 0 < q.eval p * q.eval x} with hC
    have hCo : IsOpen C :=
      hB.inter (isOpen_lt continuous_const (continuous_const.mul (continuous_aff q)))
    have hpC : p ∈ C := ⟨hp.2, mul_self_pos.2 hne⟩
    obtain ⟨ψ, hsupp, hcomp, hsmooth, hrange, hψp⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hCo.mem_nhds hpC)
    have h0 := integral_hyp_eq_zero hB θ q g hg ψ hsmooth hcomp
      (hsupp.trans inter_subset_left)
    set f : (ℝ ∙ w)ᗮ → ℝ := fun y =>
      q.eval p * (q.eval ((y : E) - θ.2 • w) * ψ ((y : E) - θ.2 • w)) with hf
    have hfc : Continuous f := by
      have := continuous_aff q
      have := hsmooth.continuous
      fun_prop
    have hfs : HasCompactSupport f := by
      have hemb : IsClosedEmbedding fun y : (ℝ ∙ w)ᗮ => (y : E) - θ.2 • w :=
        (Homeomorph.subRight (θ.2 • w)).isClosedEmbedding.comp
          (Submodule.isClosed_orthogonal _).isClosedEmbedding_subtypeVal
      have := hcomp.comp_isClosedEmbedding hemb
      exact HasCompactSupport.mul_left (f := fun _ => q.eval p)
        (HasCompactSupport.mul_left (f := fun y : (ℝ ∙ w)ᗮ => q.eval ((y : E) - θ.2 • w)) this)
    have hf0 : 0 ≤ f := by
      intro y
      by_cases h : ψ ((y : E) - θ.2 • w) = 0
      · simp [f, h]
      · have hmem := hsupp (subset_tsupport _ h)
        have : 0 ≤ ψ ((y : E) - θ.2 • w) := (hrange (mem_range_self _)).1
        simp only [f, Pi.zero_apply, ← mul_assoc]
        exact mul_nonneg hmem.2.le this
    have hy : p + θ.2 • w ∈ (ℝ ∙ w)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right,
        real_inner_smul_right, hww, mul_one]
      exact hp.1
    have hfy : f ⟨_, hy⟩ ≠ 0 := by
      simp [f, add_sub_cancel_right, hne, hψp]
    have hpos := hfc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hfs hf0 hfy
    rw [hf, integral_const_mul, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨p, hp⟩ := hmeet
  -- hence its gradient is parallel to `w`
  have hperp : ∀ h : E, ⟪w, h⟫ = 0 → ⟪q.1, h⟫ = 0 := by
    intro h hh
    have hcont : Continuous fun t : ℝ => p + t • h := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 0, p + t • h ∈ B :=
      hcont.continuousAt.preimage_mem_nhds (hB.mem_nhds (by simpa using hp.2))
    obtain ⟨t, ht, ht0⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    have hmem : p + t • h ∈ hyp θ := by
      have h1 : zed θ p = 0 := hp.1
      simp only [hyp, zed, mem_setOf_eq, inner_add_right, real_inner_smul_right, ← hwdef] at h1 ⊢
      rw [hh]; linarith
    have e1 := hzero _ ⟨hmem, ht⟩
    have e2 := hzero p hp
    simp only [Aff.eval, inner_add_right, real_inner_smul_right] at e1 e2
    have : t * ⟪q.1, h⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by simpa using ht0)
  refine ⟨⟪q.1, w⟫, ?_⟩
  have hgrad : q.1 = ⟪q.1, w⟫ • w := by
    have h1 := hperp (q.1 - ⟪q.1, w⟫ • w) (by
      rw [inner_sub_right, real_inner_smul_right, hww, real_inner_comm, mul_one, sub_self])
    have h2 : ⟪q.1 - ⟪q.1, w⟫ • w, q.1 - ⟪q.1, w⟫ • w⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, h1, inner_sub_right, real_inner_smul_right, hww,
        real_inner_comm w]
      ring
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
  refine Prod.ext hgrad ?_
  have e := hzero p hp
  have h1 : ⟪w, p⟫ + θ.2 = 0 := hp.1
  simp only [Aff.eval] at e
  rw [hgrad, real_inner_smul_left] at e
  simp only [Prod.smul_snd, Param.toAff, smul_eq_mul]
  linear_combination e - ⟪q.1, w⟫ * h1

/-! ## 3. Sorting the neurons (Proposition 3.1) -/

/-- The data and properties of Proposition 3.1, for a sequence which has already been passed to a
subsequence. -/
structure Clustering (Ω : Set E) (N : ℕ) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param E)
    (c : ℕ → ℝ) where
  /-- number of clusters -/
  L : ℕ
  /-- the index sets `C_k` -/
  C : Fin L → Finset (Fin N)
  nonempty : ∀ k, (C k).Nonempty
  disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  /-- the limit parameters `θ^(k)` -/
  lim : Fin L → Param E
  distinct : Pairwise fun j k => hyp (lim j) ≠ hyp (lim k)
  /-- the parameters after some have been replaced by their negatives -/
  θ' : ℕ → Fin N → Param E
  /-- the affine remainders `ℓ_n` -/
  ℓ : ℕ → Aff E
  decomp : ∀ n, ∀ x ∈ Ω, netFun (a n) (θ n) (c n) x =
    ∑ k, ∑ i ∈ C k, a n i * relu (zed (θ' n i) x) + (ℓ n).eval x
  tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (lim k))
  neg_of_not_meet : ∀ k, ¬ (hyp (lim k) ∩ Ω).Nonempty → ∀ x ∈ Ω, zed (lim k) x < 0
  /-- Proposition 3.1(ii) -/
  const_of_full : {k | (hyp (lim k) ∩ Ω).Nonempty}.ncard = N → ∀ n, (ℓ n).1 = 0

namespace Clustering

variable {Ω : Set E} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param E} {c : ℕ → ℝ}
  (S : Clustering Ω N a θ c)

/-- The set `K` of clusters whose limit hyperplane meets `Ω`. -/
def active : Finset (Fin S.L) := by
  classical exact Finset.univ.filter fun k => (hyp (S.lim k) ∩ Ω).Nonempty

/-- `v_{k,n}`. -/
def v (k : Fin S.L) (n : ℕ) (x : E) : ℝ := ∑ i ∈ S.C k, a n i * relu (zed (S.θ' n i) x)

/-- `P_{k,n}`, see (4.1). -/
def P (k : Fin S.L) (n : ℕ) : Aff E := ∑ i ∈ S.C k, a n i • (S.θ' n i).toAff

lemma mem_active {k : Fin S.L} : k ∈ S.active ↔ (hyp (S.lim k) ∩ Ω).Nonempty := by
  classical simp [active]

lemma L_le : S.L ≤ N := by

  have h1 : ∑ k : Fin S.L, 1 ≤ ∑ k : Fin S.L, (S.C k).card :=
    Finset.sum_le_sum fun k _ => (S.nonempty k).card_pos
  have h2 : (Finset.univ.biUnion S.C).card = ∑ k : Fin S.L, (S.C k).card :=
    Finset.card_biUnion fun j _ k _ h => S.disjoint h
  have h3 := Finset.card_le_univ (Finset.univ.biUnion S.C)
  simp at h1 h3
  omega

/-- On a compact set where `z_k > 0`, eventually `v_{k,n} = P_{k,n}`. -/
lemma eventually_v_eq_P (k : Fin S.L) {D : Set E} (hD : IsCompact D)
    (hpos : ∀ x ∈ D, 0 < zed (S.lim k) x) :
    ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = (S.P k n).eval x := by

  have h : ∀ᶠ n in atTop, ∀ i ∈ S.C k, ∀ x ∈ D, 0 < zed (S.θ' n i) x := by
    rw [eventually_all_finset]
    intro i hi
    have hz : Continuous fun y : Param E × E => zed y.1 y.2 := by unfold zed; fun_prop
    refine (S.tendsto k i hi).eventually (p := fun t => ∀ x ∈ D, 0 < zed t x)
      (hD.eventually_forall_of_forall_eventually fun x hx => ?_)
    exact hz.continuousAt.eventually (lt_mem_nhds (hpos x hx))
  filter_upwards [h] with n hn x hx
  simp only [Clustering.v, Clustering.P, Aff.eval, Prod.fst_sum, Prod.snd_sum, sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [relu, max_eq_left (hn i hi x hx).le]
  simp only [zed, Param.toAff, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
  ring

/-- On a compact set where `z_k < 0`, eventually `v_{k,n} = 0`.  Includes Proposition 3.1(i). -/
lemma eventually_v_eq_zero (k : Fin S.L) {D : Set E} (hD : IsCompact D)
    (hneg : ∀ x ∈ D, zed (S.lim k) x < 0) :
    ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0 := by

  have h : ∀ᶠ n in atTop, ∀ i ∈ S.C k, ∀ x ∈ D, zed (S.θ' n i) x < 0 := by
    rw [eventually_all_finset]
    intro i hi
    have hz : Continuous fun y : Param E × E => zed y.1 y.2 := by unfold zed; fun_prop
    refine (S.tendsto k i hi).eventually (p := fun t => ∀ x ∈ D, zed t x < 0)
      (hD.eventually_forall_of_forall_eventually fun x hx => ?_)
    exact hz.continuousAt.eventually (gt_mem_nhds (hneg x hx))
  filter_upwards [h] with n hn x hx
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [relu, max_eq_right (hn i hi x hx).le, mul_zero]

end Clustering

/-- Proposition 3.1. -/
theorem exists_clustering {Ω : Set E} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    {N : ℕ} (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param E) (c : ℕ → ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Clustering Ω N (a ∘ s) (θ ∘ s) (c ∘ s)) := by
  sorry

/-! ## 4. The affine function produced by a cluster (Proposition 4.1) -/

/-- A point of `H_k ∩ Ω` on no other limit hyperplane, with a ball around it. -/
lemma exists_generic_ball {Ω : Set E} (ho : IsOpen Ω) {L : ℕ} (lim : Fin L → Param E)
    (hd : Pairwise fun j k => hyp (lim j) ≠ hyp (lim k)) (k : Fin L)
    (hk : (hyp (lim k) ∩ Ω).Nonempty) :
    ∃ x₀ ∈ hyp (lim k), ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyp (lim j)) := by
  sorry

/-- Formula (4.2), together with the convergence `P_{k,n} → q`. -/
lemma local_representation {Ω : Set E} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param E}
    {c : ℕ → ℝ} (S : Clustering Ω N a θ c) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (k : Fin S.L) {x₀ : E} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ hyp (S.lim k))
    (hsub : closedBall x₀ r ⊆ Ω)
    (hdisj : ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyp (S.lim j))) :
    ∃ m q : Aff E, Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => m.eval x + {x | 0 < zed (S.lim k) x}.indicator q.eval x := by
  sorry

/-- Proposition 4.1. -/
theorem tendsto_P {Ω : Set E} (ho : IsOpen Ω) {N : ℕ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Param E} {c : ℕ → ℝ} (S : Clustering Ω N a θ c) {u : E → ℝ}
    (hu : MemW11Loc Ω u)
    (hconv : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (k : Fin S.L) (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by

  obtain ⟨x₀, hx₀, r, hr, hsub, hdisj⟩ :=
    exists_generic_ball ho S.lim S.distinct k (S.mem_active.1 hk)
  obtain ⟨m, q, hPq, hrep⟩ := local_representation S hu.1 hconv k hr hx₀ hsub hdisj
  set w : E := ((S.lim k).1 : E) with hw
  obtain ⟨g, hg⟩ := hu.2 w
  have hBΩ : ball x₀ r ⊆ Ω := ball_subset_closedBall.trans hsub
  set f := {x | 0 < zed (S.lim k) x}.indicator q.eval with hf
  have hfl : LocallyIntegrable f volume :=
    (continuous_aff q).locallyIntegrable.indicator
      (isOpen_lt continuous_const (continuous_zed _)).measurableSet
  -- `u - m` has a weak derivative on the ball, hence so does `q 1_{z > 0}`
  have hweak : HasWeakDirDeriv (ball x₀ r) f (fun x => g x - ⟪m.1, w⟫) w := by
    refine ⟨hfl.locallyIntegrableOn _, (hg.locInt_deriv.mono_set hBΩ).sub
      (locallyIntegrableOn_const _), fun φ hφ hφc hφB => ?_⟩
    have hφΩ := hφB.trans hBΩ
    set dφ : E → ℝ := fun x => fderiv ℝ φ x w with hdφ
    have hdc : Continuous dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hds : HasCompactSupport dφ := hφc.fderiv_apply ℝ w
    have hdB : tsupport dφ ⊆ ball x₀ r := (tsupport_fderiv_apply_subset ℝ w).trans hφB
    have integ : ∀ (h ψ : E → ℝ), LocallyIntegrableOn h Ω → Continuous ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ Ω → Integrable (fun x => h x * ψ x) := by
      intro h ψ hh hψ hψc hψΩ
      have h1 : IntegrableOn (fun x => h x * ψ x) (tsupport ψ) :=
        (hh.integrableOn_compact_subset hψΩ hψc).mul_continuousOn hψ.continuousOn hψc
      refine h1.integrable_of_forall_notMem_eq_zero fun x hx => ?_
      simp [image_eq_zero_of_notMem_tsupport hx]
    have hml : LocallyIntegrableOn m.eval Ω := (continuous_aff m).locallyIntegrable.locallyIntegrableOn _
    have i1 := integ u dφ hu.1 hdc hds (hdB.trans hBΩ)
    have i2 := integ m.eval dφ hml hdc hds (hdB.trans hBΩ)
    have i3 := integ g φ hg.locInt_deriv hφ.continuous hφc hφΩ
    have i4 : Integrable (fun x => ⟪m.1, w⟫ * φ x) :=
      (hφ.continuous.integrable_of_hasCompactSupport hφc).const_mul _
    have h1 : ∫ x, f x * dφ x = ∫ x, (u x * dφ x - m.eval x * dφ x) := by
      refine integral_congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_ball] at hrep
      filter_upwards [hrep] with x hx
      by_cases hxB : x ∈ ball x₀ r
      · rw [hx hxB]; ring
      · have : dφ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxB (hdB h)
        simp [this]
    -- integration by parts for the affine function `m`
    have hmd : ∀ x, HasFDerivAt m.eval (innerSL ℝ m.1) x := fun x =>
      (innerSL ℝ m.1).hasFDerivAt.add_const m.2
    have h2 : ∫ x, m.eval x * dφ x = -∫ x, ⟪m.1, w⟫ * φ x := by
      have hfd : ∀ x, fderiv ℝ m.eval x w = ⟪m.1, w⟫ := fun x => by
        rw [(hmd x).fderiv, innerSL_apply_apply]
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := m.eval) (g := φ) (v := w) (by simpa only [hfd] using i4) i2
        (integ m.eval φ hml hφ.continuous hφc hφΩ)
        (fun x _ => (hmd x).differentiableAt) (fun x _ => hφ.differentiable (by simp) x)
      simpa only [hfd] using this
    change ∫ x, f x * dφ x = _
    rw [h1, integral_sub i1 i2, h2, hg.integral_eq φ hφ hφc hφΩ]
    simp only [sub_mul]
    rw [integral_sub i3 i4]
    ring
  obtain ⟨A, hA⟩ := eq_smul_toAff_of_weakDeriv isOpen_ball (S.lim k)
    ⟨x₀, hx₀, mem_ball_self hr⟩ q _ hweak
  exact ⟨A, hA ▸ hPq⟩

/-! ## 5. Passing to the limit (Proposition 5.1, repaired)

The paper claims `v_{k,n} → A_k σ(z_k)` uniformly on every compact `D ⊆ Ω` (5.2).  This is false,
see `paper_claim_5_2_false` below.  It is only true, and only needed, on compact sets which avoid
the limit hyperplanes. -/

/-- (5.2) away from the kinks.  The coefficient is irrelevant for inactive clusters, because
`σ(z_k) = 0` on `Ω` there. -/
lemma tendstoUniformlyOn_v {Ω : Set E} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param E}
    {c : ℕ → ℝ} (S : Clustering Ω N a θ c) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff)))
    {D : Set E} (hD : IsCompact D) (hDΩ : D ⊆ Ω)
    (havoid : ∀ k ∈ S.active, Disjoint D (hyp (S.lim k))) (k : Fin S.L) :
    TendstoUniformlyOn (S.v k) (fun x => A k * relu (zed (S.lim k) x)) atTop D := by

  by_cases hk : k ∈ S.active
  swap
  · have hneg : ∀ x ∈ D, zed (S.lim k) x < 0 := fun x hx =>
      S.neg_of_not_meet k (mt S.mem_active.2 hk) x (hDΩ hx)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [S.eventually_v_eq_zero k hD hneg] with n hn x hx
    rw [hn x hx, relu, max_eq_right (hneg x hx).le]
    simpa using hε
  set z := zed (S.lim k) with hz
  have hzc : Continuous z := continuous_zed _
  have hne : ∀ x ∈ D, z x ≠ 0 := fun x hx h => (havoid k hk).le_bot ⟨hx, h⟩
  set Dp := D ∩ {x | 0 ≤ z x} with hDp
  set Dm := D ∩ {x | z x ≤ 0} with hDm
  have hDpc : IsCompact Dp := hD.inter_right (isClosed_le continuous_const hzc)
  have hDmc : IsCompact Dm := hD.inter_right (isClosed_le hzc continuous_const)
  have hpos : ∀ x ∈ Dp, 0 < z x := fun x hx => lt_of_le_of_ne hx.2 (hne x hx.1).symm
  have hneg : ∀ x ∈ Dm, z x < 0 := fun x hx => lt_of_le_of_ne hx.2 (hne x hx.1)
  obtain ⟨R, hR⟩ := hD.isBounded.exists_norm_le
  have hP := hA k hk
  have hbound : Tendsto (fun n => ‖(S.P k n - A k • (S.lim k).toAff).1‖ * R
      + ‖(S.P k n - A k • (S.lim k).toAff).2‖) atTop (𝓝 0) := by
    have h0 := tendsto_sub_nhds_zero_iff.2 hP
    simpa using (h0.fst_nhds.norm.mul_const R).add h0.snd_nhds.norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [S.eventually_v_eq_P k hDpc hpos, S.eventually_v_eq_zero k hDmc hneg,
    hbound.eventually (gt_mem_nhds hε)] with n h1 h2 h3 x hx
  rcases lt_or_gt_of_ne (hne x hx) with h | h
  · rw [h2 x ⟨hx, h.le⟩, relu, max_eq_right h.le]
    simpa using hε
  · rw [h1 x ⟨hx, h.le⟩, relu, max_eq_left h.le, dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ?_ h3
    have heq : (S.P k n).eval x - A k * z x
        = ⟪(S.P k n - A k • (S.lim k).toAff).1, x⟫ + (S.P k n - A k • (S.lim k).toAff).2 := by
      simp only [Aff.eval, hz, zed, Param.toAff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, inner_sub_left, real_inner_smul_left, smul_eq_mul]
      ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _))

/-- Proposition 5.1. -/
theorem representation {Ω : Set E} (ho : IsOpen Ω) {N : ℕ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Param E} {c : ℕ → ℝ} (S : Clustering Ω N a θ c) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω) (hne : Ω.Nonempty)
    (hconv : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ l : Aff E, Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ S.active, A k * relu (zed (S.lim k) x) + l.eval x := by

  set w : E → ℝ := fun x => ∑ k, A k * relu (zed (S.lim k) x) with hw
  have hwc : Continuous w := by
    have := continuous_relu
    have := fun k => continuous_zed (S.lim k)
    fun_prop
  set U : Set E := Ω \ ⋃ k ∈ S.active, hyp (S.lim k) with hU
  have hUo : IsOpen U :=
    ho.sdiff (isClosed_biUnion_finset fun k _ => isClosed_eq (continuous_zed _) continuous_const)
  have hnull : volume (⋃ k ∈ S.active, hyp (S.lim k)) = 0 :=
    (measure_biUnion_null_iff S.active.countable_toSet).2 fun k _ => volume_hyp _
  -- `ℓ_n → u - ∑ A_k σ(z_k)` in `L¹` on compact sets which avoid the kinks
  have key : ∀ D ⊆ U, IsCompact D →
      Tendsto (fun n => eLpNorm ((S.ℓ n).eval - (u - w)) 1 (volume.restrict D)) atTop (𝓝 0) := by
    intro D hDU hD
    have hDΩ : D ⊆ Ω := hDU.trans sdiff_subset
    have havoid : ∀ k ∈ S.active, Disjoint D (hyp (S.lim k)) := fun k hk =>
      disjoint_left.2 fun x hx h => (hDU hx).2 (mem_biUnion hk h)
    have hunif : TendstoUniformlyOn (fun n x => ∑ k, S.v k n x) w atTop D := by
      have : ∀ t : Finset (Fin S.L), TendstoUniformlyOn (fun n x => ∑ k ∈ t, S.v k n x)
          (fun x => ∑ k ∈ t, A k * relu (zed (S.lim k) x)) atTop D := by
        intro t
        induction t using Finset.induction with
        | empty =>
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          exact Eventually.of_forall fun n x _ => by simpa using hε
        | insert k t hk ih =>
          simp only [Finset.sum_insert hk]
          exact (tendstoUniformlyOn_v S A hA hD hDΩ havoid k).add ih
      exact this Finset.univ
    have hvc : ∀ n, Continuous fun x => ∑ k, S.v k n x := by
      intro n
      have := continuous_relu
      have := fun i => continuous_zed (S.θ' n i)
      unfold Clustering.v
      fun_prop
    have h2 : Tendsto (fun n => eLpNorm (fun x => (∑ k, S.v k n x) - w x) 1
        (volume.restrict D)) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ volume D * ENNReal.ofReal δ ≤ ε := by
        have h0 : Tendsto (fun δ : ℝ => volume D * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
          have := ENNReal.Tendsto.const_mul (a := volume D)
            (ENNReal.tendsto_ofReal (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))
              (a := 0)))) (Or.inr hD.measure_lt_top.ne)
          simpa using this
        obtain ⟨δ, h1, h2⟩ :=
          ((h0.eventually (ge_mem_nhds hε)).and self_mem_nhdsWithin).exists
        exact ⟨δ, h2, h1⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ] with n hn
      refine (eLpNorm_le_of_ae_bound (C := δ) (hvc n |>.sub hwc).aestronglyMeasurable
        ?_).trans ?_
      · refine (ae_restrict_iff' hD.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
        rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
        exact (hn x hx).le
      · simpa using hδε
    have hsum := (hconv D hDΩ hD).add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    have heq : (S.ℓ n).eval - (u - w) =ᵐ[volume.restrict D]
        (netFun (a n) (θ n) (c n) - u) - fun x => (∑ k, S.v k n x) - w x := by
      refine (ae_restrict_iff' hD.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have := S.decomp n x (hDΩ hx)
      simp only [Pi.sub_apply, Clustering.v] at this ⊢
      rw [this]; ring
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_sub_le le_rfl
  have hgi : ∀ D ⊆ U, IsCompact D → IntegrableOn (u - w) D := fun D hDU hD =>
    ((hu.mono_set (hDU.trans sdiff_subset)).integrableOn_isCompact hD).sub
      (hwc.continuousOn.integrableOn_compact hD)
  have hball : ∀ x ∈ U, ∃ r > 0, closedBall x r ⊆ U ∧ (interior (closedBall x r)).Nonempty := by
    intro x hx
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx)
    exact ⟨r, hr, h, ⟨x, ball_subset_interior_closedBall (mem_ball_self hr)⟩⟩
  have hUne : U.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    exact (ho.measure_pos volume hne).ne' (measure_mono_null (sdiff_eq_empty.1 h) hnull)
  obtain ⟨x₁, hx₁⟩ := hUne
  obtain ⟨r₁, _, hsub₁, hint₁⟩ := hball x₁ hx₁
  obtain ⟨l, hl, _⟩ := tendsto_aff_of_L1 (isCompact_closedBall x₁ r₁) hint₁ S.ℓ (u - w)
    (hgi _ hsub₁ (isCompact_closedBall _ _)) (key _ hsub₁ (isCompact_closedBall _ _))
  refine ⟨l, hl, ?_⟩
  -- the identity holds a.e. on `U`, by a covering argument
  have haeU : ∀ᵐ x ∂volume, x ∈ U → u x - w x = l.eval x := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxU : x ∈ U := (Classical.not_imp.1 hx).1
    obtain ⟨r, hr, hsub, hint⟩ := hball x hxU
    obtain ⟨l', hl', hae⟩ := tendsto_aff_of_L1 (isCompact_closedBall x r) hint S.ℓ (u - w)
      (hgi _ hsub (isCompact_closedBall _ _)) (key _ hsub (isCompact_closedBall _ _))
    obtain rfl := tendsto_nhds_unique hl' hl
    refine ⟨_, inter_mem_nhdsWithin _ (closedBall_mem_nhds x hr), ?_⟩
    rw [EventuallyEq, ae_restrict_iff' measurableSet_closedBall, ae_iff] at hae
    refine measure_mono_null (fun y hy => ?_) hae
    exact fun h => (Classical.not_imp.1 hy.1).2 (h hy.2)
  have hoff : ∀ᵐ x ∂volume, x ∉ ⋃ k ∈ S.active, hyp (S.lim k) :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
  filter_upwards [haeU, hoff] with x h1 h2 hxΩ
  have hwK : ∑ k ∈ S.active, A k * relu (zed (S.lim k) x) = w x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    rw [relu, max_eq_right (S.neg_of_not_meet k (mt S.mem_active.2 hk) x hxΩ).le, mul_zero]
  rw [hwK, ← h1 ⟨hxΩ, h2⟩]; ring

/-! ## 6. Counting neurons and Theorem 1.1, first statement -/

/-- `|K|` ridge neurons plus an affine function, which is constant if `|K| = N`, form a network
with at most `N` neurons.  Uses (2.2). -/
lemma isNet_of_representation {Ω : Set E} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {N L : ℕ}
    (K : Finset (Fin L)) (hK : K.card ≤ N) (A : Fin L → ℝ) (θ : Fin L → Param E) (l : Aff E)
    (hfull : K.card = N → l.1 = 0) {u : E → ℝ}
    (hu : u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ K, A k * relu (zed (θ k) x) + l.eval x) :
    IsNet Ω N u := by

  have θ₀ : Param E := (⟨_, ((NormedSpace.sphere_nonempty (x := (0 : E))).2
    zero_le_one).some_mem⟩, 0)
  -- any family of at most `N` neurons can be padded to exactly `N`
  have pad : ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ N →
      ∀ (A' : ι → ℝ) (θ' : ι → Param E) (c : ℝ),
      (u =ᵐ[volume.restrict Ω] fun x => ∑ j, A' j * relu (zed (θ' j) x) + c) → IsNet Ω N u := by
    intro ι _ hι A' θ' c h
    obtain ⟨f⟩ : Nonempty (ι ↪ Fin N) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hι)
    refine ⟨Function.extend f A' 0, Function.extend f θ' (fun _ => θ₀), c,
      h.trans (Eventually.of_forall fun x => ?_)⟩
    simp only [netFun]
    congr 1
    refine Fintype.sum_of_injective f f.injective _ _ (fun i hi => ?_) (fun j => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
    · rw [f.injective.extend_apply, f.injective.extend_apply]
  by_cases hv : l.1 = 0
  · refine pad K (by simpa using hK) (fun k => A k) (fun k => θ k) l.2
      (hu.trans (Eventually.of_forall fun x => ?_))
    simp only [Aff.eval, hv, inner_zero_left, zero_add]
    rw [Finset.sum_coe_sort K (fun k => A k * relu (zed (θ k) x))]
  · have hlt : K.card < N := lt_of_le_of_ne hK (mt hfull hv)
    obtain ⟨ρ, hρ⟩ := hb.exists_norm_le
    have hn : ‖l.1‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hmem : ‖l.1‖⁻¹ • l.1 ∈ sphere (0 : E) 1 := by simp [norm_smul, hn]
    refine pad (Option K) (by simpa using hlt) (fun o => o.elim ‖l.1‖ fun k => A k)
      (fun o => o.elim (⟨_, hmem⟩, ρ) fun k => θ k) (l.2 - ‖l.1‖ * ρ) (hu.trans ?_)
    -- (2.2)
    have hΩ : ∀ᵐ x ∂volume.restrict Ω, ‖x‖ ≤ ρ :=
      ae_restrict_of_forall_mem hm hρ
    filter_upwards [hΩ] with x hx
    have h0 : 0 ≤ zed (⟨_, hmem⟩, ρ) x := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (‖l.1‖⁻¹ • l.1) x)
      have h2 : ‖‖l.1‖⁻¹ • l.1‖ = 1 := by simpa using hmem
      rw [h2, one_mul] at h1
      simp only [zed]
      linarith
    simp only [Fintype.sum_option, Option.elim]
    rw [Finset.sum_coe_sort K (fun k => A k * relu (zed (θ k) x)), relu, max_eq_left h0]
    simp only [Aff.eval, zed, real_inner_smul_left]
    field_simp
    ring

/-- **Theorem 1.1**, first statement. -/
theorem isNet_of_tendsto_L1Loc {Ω : Set E} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} {un : ℕ → E → ℝ} {u : E → ℝ}
    (hun : ∀ n, IsNet Ω N (un n)) (hconv : TendstoL1Loc Ω un u) (hu : MemW11Loc Ω u) :
    IsNet Ω N u := by

  choose a θ c h using hun
  have hconv' : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u := by
    intro D hD hDc
    refine (hconv D hD hDc).congr fun n => eLpNorm_congr_ae ?_
    have h' : un n =ᵐ[volume.restrict D] netFun (a n) (θ n) (c n) :=
      ae_restrict_of_ae_restrict_of_subset hD (h n)
    exact h'.sub EventuallyEq.rfl
  obtain ⟨s, hs, ⟨S⟩⟩ := exists_clustering hb hc.isPreconnected a θ c
  have hsub : TendstoL1Loc Ω
      (fun n => netFun ((a ∘ s) n) ((θ ∘ s) n) ((c ∘ s) n)) u :=
    fun D hD hDc => (hconv' D hD hDc).comp hs.tendsto_atTop
  have hA : ∀ k, ∃ A : ℝ, k ∈ S.active → Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
    intro k
    by_cases hk : k ∈ S.active
    · obtain ⟨A, hA⟩ := tendsto_P ho S hu hsub k hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA
  obtain ⟨l, hl, hrep⟩ := representation ho S hu.1 hc.nonempty hsub A hA
  refine isNet_of_representation ho.measurableSet hb S.active ?_ A S.lim l (fun hfull => ?_) hrep
  · exact (Finset.card_le_univ _).trans (by simpa using S.L_le)
  · have hcard : {k | (hyp (S.lim k) ∩ Ω).Nonempty}.ncard = N := by
      have hset : {k | (hyp (S.lim k) ∩ Ω).Nonempty} = (S.active : Set (Fin S.L)) := by
        ext k
        exact S.mem_active.symm
      rw [hset, Set.ncard_coe_finset]
      exact hfull
    exact tendsto_nhds_unique hl.fst_nhds
      (tendsto_const_nhds.congr fun n => (S.const_of_full hcard n).symm)

/-! ## 7. Theorem 1.1, second statement -/

/-- **Literature axiom** (Rellich–Kondrachov, compactness of `W^{1,1}(B) ↪ L¹(B)` on a ball),
not in Mathlib.  See e.g. Evans, *Partial Differential Equations*, §5.7. -/
axiom rellich_kondrachov_W11_ball (x₀ : E) (r : ℝ) (hr : 0 < r)
    (f : ℕ → E → ℝ) (G : ℕ → E → E) (hf : ∀ n, IsW1p (ball x₀ r) 1 (f n) (G n))
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hbdd : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball x₀ r))
      + eLpNorm (G n) 1 (volume.restrict (ball x₀ r)) ≤ M) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : E → ℝ, IntegrableOn g (ball x₀ r) ∧
      Tendsto (fun n => eLpNorm (f (s n) - g) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-- Weak (weak-* if `p = ∞`) convergence in `W^{1,p}(Ω)` implies convergence in `L¹_loc(Ω)`. -/
lemma tendstoL1Loc_of_weakTendsto {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q] {un : ℕ → E → ℝ} {Gn : ℕ → E → E} {u : E → ℝ}
    {G : E → E} (h : WeakTendstoW1p Ω p q un Gn u G) : TendstoL1Loc Ω un u := by
  sorry

/-- `W^{1,p}(Ω) ⊆ W^{1,1}_loc(Ω)`. -/
lemma IsW1p.memW11Loc {Ω : Set E} {p : ℝ≥0∞} {u : E → ℝ} {G : E → E} (h : IsW1p Ω p u G) :
    MemW11Loc Ω u :=
  ⟨(h.weak 0).locInt, fun e => ⟨_, h.weak e⟩⟩

/-- **Theorem 1.1**, second statement, for all `1 ≤ p ≤ ∞` at once. -/
theorem isNet_of_weakTendsto_W1p {Ω : Set E} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un : ℕ → E → ℝ} {Gn : ℕ → E → E} {u : E → ℝ} {G : E → E}
    (hun : ∀ n, IsNet Ω N (un n)) (h : WeakTendstoW1p Ω p q un Gn u G) :
    IsNet Ω N u :=
  isNet_of_tendsto_L1Loc ho hc hb hun (tendstoL1Loc_of_weakTendsto ho hb h) h.mem_lim.memW11Loc

/-! ## 8. Counterexample to (5.2) as stated in the paper

`Ω = (-1, 1)`, `N = 3`, one cluster with limit `z(x) = x`. -/

/-- `n σ(x + 1/n) - 2n σ(x) + n σ(x - 1/n)`: a hat of height `1` and half-width `1/n`. -/
def hat (n : ℕ) (x : ℝ) : ℝ :=
  (n + 1) * relu (x + 1 / (n + 1)) - 2 * (n + 1) * relu x + (n + 1) * relu (x - 1 / (n + 1))

/-- The kinks converge to `0`, the affine functions `P_n` vanish identically (so `A = 0`), `hat n`
tends to `0` in `L¹(-1, 1)`, but not uniformly on `[-1/2, 1/2]`. -/
theorem paper_claim_5_2_false :
    (∀ (n : ℕ) (x : ℝ), ((n : ℝ) + 1) * (x + 1 / (n + 1)) - 2 * (n + 1) * x
        + (n + 1) * (x - 1 / (n + 1)) = 0) ∧
    Tendsto (fun n => ∫ x in Ioo (-1 : ℝ) 1, |hat n x|) atTop (𝓝 0) ∧
    ¬ TendstoUniformlyOn hat (fun _ => 0) atTop (Icc (-(1 / 2)) (1 / 2)) := by

  have h0 : ∀ n, hat n 0 = 1 := by
    intro n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    simp only [hat, relu, zero_add, zero_sub, max_eq_left hn.le,
      max_eq_right (neg_nonpos.2 hn.le), max_self]
    field_simp
    ring
  have hbd : ∀ (n : ℕ) (x : ℝ), |hat n x| ≤ (Icc (-(1 / ((n:ℝ) + 1))) (1 / (n + 1))).indicator
      (fun _ => (1 : ℝ)) x := by
    intro n x
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hh : ((n : ℝ) + 1) * (1 / (n + 1)) = 1 := by field_simp
    have hd : (0 : ℝ) < 1 / (n + 1) := by positivity
    unfold hat relu
    generalize (1 : ℝ) / (n + 1) = d at hh hd ⊢
    generalize (n : ℝ) + 1 = m at hh hn ⊢
    by_cases hx : x ∈ Icc (-d) d
    · rw [indicator_of_mem hx]
      obtain ⟨h1, h2⟩ := hx
      rw [max_eq_left (by linarith : 0 ≤ x + d), max_eq_right (by linarith : x - d ≤ 0), abs_le]
      rcases le_total x 0 with h | h
      · rw [max_eq_right h]
        constructor <;> nlinarith
      · rw [max_eq_left h]
        constructor <;> nlinarith
    · rw [indicator_of_notMem hx, abs_nonpos_iff]
      rcases not_and_or.1 hx with h | h
      · rw [not_le] at h
        rw [max_eq_right (by linarith : x + d ≤ 0), max_eq_right (by linarith : x ≤ 0),
          max_eq_right (by linarith : x - d ≤ 0)]
        ring
      · rw [not_le] at h
        rw [max_eq_left (by linarith : 0 ≤ x + d), max_eq_left (by linarith : 0 ≤ x),
          max_eq_left (by linarith : 0 ≤ x - d)]
        ring
  refine ⟨fun n x => by ring, ?_, fun h => ?_⟩
  · have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hlim
    have hd : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
    have hi : Integrable ((Icc (-(1 / ((n:ℝ) + 1))) (1 / (n + 1))).indicator
        (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      hi.integrableOn (Eventually.of_forall (hbd n))).trans ?_
    refine (setIntegral_le_integral hi (Eventually.of_forall fun x =>
      indicator_nonneg (fun _ _ => zero_le_one) x)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    ring
  · rw [Metric.tendstoUniformlyOn_iff] at h
    obtain ⟨n, hn⟩ := (h (1 / 2) (by norm_num)).exists
    have := hn 0 ⟨by norm_num, by norm_num⟩
    rw [h0] at this
    norm_num at this

end ReluClosed
