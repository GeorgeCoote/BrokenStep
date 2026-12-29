import Mathlib

/-!
# Weak closedness of shallow ReLU networks of fixed width: formalisation skeleton

Sections
  0. Definitions
  1. Elementary facts (Section 2 of the paper)
  2. Sorting the neurons (Section 3)
  3. The affine function produced by a cluster (Section 4)
  4. Passage to the limit (Section 5, REPAIRED)
  5. Theorem 1.1
  6. Counterexample to the paper's claim (5.2)

No `axiom` is used.  `sorry` marks the work that remains.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace ShallowReLU

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ}

/-- ReLU. -/
def σ (t : ℝ) : ℝ := max t 0

/-- `aff (v, q) x = ⟪v, x⟫ + q`.  The paper's space `𝒜` is `E d × ℝ` with the product topology,
and `z_θ = aff θ`.  Negating `θ` negates `z_θ`. -/
def aff (p : E d × ℝ) (x : E d) : ℝ := ⟪p.1, x⟫ + p.2

/-- The hyperplane `H_θ`. -/
def hyp (θ : E d × ℝ) : Set (E d) := {x | aff θ x = 0}

/-- Formula (1.1). -/
def network (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * σ (aff (θ i) x) + c

/-- `f` is given everywhere by (1.1) with unit directions. -/
def IsNet (N : ℕ) (f : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ), (∀ i, ‖(θ i).1‖ = 1) ∧ f = network a θ c

/-- The set `𝒩_N` on `Ω`: a.e. equality with a network. -/
def MemNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ f, IsNet N f ∧ u =ᵐ[volume.restrict Ω] f

/-- `g` is a weak gradient of `u` on `U`. -/
structure HasWeakGrad (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop where
  locInt : LocallyIntegrableOn u U
  locInt_grad : LocallyIntegrableOn g U
  ibp : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x

/-- `u ∈ W^{1,1}_loc(U)`. -/
def MemW11loc (U : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad U u g

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `u_n ⇀ u` weakly in `L¹_loc(Ω)`.  This is all the proof needs, and it follows both from
`L¹_loc` convergence and from weak(-∗) `W^{1,p}` convergence, so Rellich–Kondrachov is not used. -/
def WeakTendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∀ h : E d → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
    Tendsto (fun n => ∫ x in K, un n x * h x) atTop (𝓝 (∫ x in K, u x * h x))

/-- `u_n ⇀ u` in `W^{1,p}(Ω)` (weak-∗ if `p = ∞`), `q` being the conjugate exponent: functions and
weak gradients converge when tested against `L^q`. -/
structure WeakTendstoW1p (Ω : Set (E d)) (p q : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop where
  mem_seq : ∀ n, MemLp (un n) p (volume.restrict Ω) ∧ MemLp (gn n) p (volume.restrict Ω) ∧
    HasWeakGrad Ω (un n) (gn n)
  mem : MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGrad Ω u g
  tendsto : ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))
  tendsto_grad : ∀ H : E d → E d, MemLp H q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪gn n x, H x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, H x⟫))

/-- `v_{k,n}`: the neurons with indices in `s`. -/
def cluster (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (s : Finset (Fin N)) (x : E d) : ℝ :=
  ∑ i ∈ s, a i * σ (aff (θ i) x)

/-- `P_{k,n}`, formula (4.1). -/
def clusterAff (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (s : Finset (Fin N)) : E d × ℝ :=
  ∑ i ∈ s, a i • θ i

/-! ## 1. Elementary facts -/

@[fun_prop]
lemma continuous_σ : Continuous σ := by unfold σ; fun_prop

@[fun_prop]
lemma continuous_aff (p : E d × ℝ) : Continuous (aff p) := by unfold aff; fun_prop

@[fun_prop]
lemma continuous_aff_param (x : E d) : Continuous (fun p : E d × ℝ => aff p x) := by
  unfold aff; fun_prop

lemma aff_add (p q : E d × ℝ) (x : E d) : aff (p + q) x = aff p x + aff q x := by
  simp [aff, inner_add_left]; ring

lemma aff_smul (t : ℝ) (p : E d × ℝ) (x : E d) : aff (t • p) x = t * aff p x := by
  simp [aff, real_inner_smul_left]; ring

lemma aff_clusterAff (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (s : Finset (Fin N)) (x : E d) :
    aff (clusterAff a θ s) x = ∑ i ∈ s, a i * aff (θ i) x := by
  classical
  unfold clusterAff
  induction s using Finset.induction with
  | empty => simp [aff]
  | insert i s hi ih => simp [Finset.sum_insert hi, aff_add, aff_smul, ih]

@[fun_prop]
lemma continuous_network (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) :
    Continuous (network a θ c) := by unfold network; fun_prop

/-- Hyperplanes are Lebesgue null. -/
lemma volume_hyp {θ : E d × ℝ} (hθ : ‖θ.1‖ = 1) : volume (hyp θ) = 0 := by
  let H : AffineSubspace ℝ (E d) :=
    { carrier := hyp θ
      smul_vsub_vadd_mem' := by
        intro t p₁ p₂ p₃ h₁ h₂ h₃
        simp only [hyp, aff, mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_right,
          real_inner_smul_right, inner_sub_right] at *
        linear_combination t * h₁ - t * h₂ + h₃ }
  refine Measure.addHaar_affineSubspace volume H fun htop => ?_
  have hmem : ∀ x : E d, aff θ x = 0 := fun x => by
    have : x ∈ H := htop ▸ AffineSubspace.mem_top ℝ (E d) x
    exact this
  have h0 := hmem 0
  have h1 := hmem θ.1
  simp [aff, hθ] at h0 h1
  linarith

/-- **Lemma 2.1**, in the weak form. -/
lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ) (hg : IntegrableOn g K)
    (hw : ∀ h : E d → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      Tendsto (fun n => ∫ x in K, aff (ℓ n) x * h x) atTop (𝓝 (∫ x in K, g x * h x))) :
    ∃ m, Tendsto ℓ atTop (𝓝 m) ∧ g =ᵐ[volume.restrict K] aff m := by
  have hci : ∀ f : E d → ℝ, Continuous f → IntegrableOn f K := fun f hf =>
    hf.continuousOn.integrableOn_compact hK
  -- test against any continuous function
  have hw' : ∀ f : E d → ℝ, Continuous f →
      Tendsto (fun n => ∫ x in K, aff (ℓ n) x * f x) atTop (𝓝 (∫ x in K, g x * f x)) := by
    intro f hf
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    set M := max C 1 with hM
    have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    set h : E d → ℝ := fun x => max (-1) (min 1 (f x / M)) with hh
    have hhK : ∀ x ∈ K, h x = f x / M := by
      intro x hx
      have : |f x / M| ≤ 1 := by
        rw [abs_div, abs_of_pos hM0, div_le_one hM0]
        exact le_trans (hC x hx) (le_max_left _ _)
      rw [abs_le] at this
      simp [hh, min_eq_right this.2, max_eq_right this.1]
    have key : ∀ φ : E d → ℝ, ∫ x in K, φ x * f x = M * ∫ x in K, φ x * h x := by
      intro φ
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
      simp only [hhK x hx]
      field_simp
    simp only [key]
    refine (hw h ?_ ?_).const_mul M
    · exact (continuous_const.max (continuous_const.min (hf.div_const M))).measurable
    · intro x
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  -- the Gram map of `𝒜` in `L²(K)`
  have hII : ∀ p q : E d × ℝ, IntegrableOn (fun x => aff p x * aff q x) K := fun p q =>
    hci _ (by fun_prop)
  let G : (E d × ℝ) →ₗ[ℝ] ((E d × ℝ) →ₗ[ℝ] ℝ) :=
    LinearMap.mk₂ ℝ (fun p q => ∫ x in K, aff p x * aff q x)
      (fun p p' q => by
        simp only [aff_add, add_mul]; exact integral_add (hII _ _) (hII _ _))
      (fun t p q => by
        simp only [aff_smul, mul_assoc, smul_eq_mul]; exact integral_const_mul _ _)
      (fun p q q' => by
        simp only [aff_add, mul_add]; exact integral_add (hII _ _) (hII _ _))
      (fun t p q => by
        simp only [aff_smul, mul_left_comm _ t, smul_eq_mul]; exact integral_const_mul _ _)
  have hG : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h0 : ∫ x in K, aff p x * aff p x = 0 := by
      have := LinearMap.congr_fun hp p; simpa [G] using this
    have h1 : (fun x => aff p x * aff p x) =ᵐ[volume.restrict K] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (hII p p)).1 h0
    have h2 : EqOn (aff p) 0 (interior K) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
        (continuous_aff p).continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset h1] with x hx
      simpa using mul_self_eq_zero.1 hx
    obtain ⟨x0, hx0⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x0 hx0
    have hv : p.1 = 0 := by
      by_contra hv
      set t : ℝ := r / (2 * ‖p.1‖) with ht
      have hnv : 0 < ‖p.1‖ := norm_pos_iff.2 hv
      have htpos : 0 < t := by positivity
      have hmem : x0 + t • p.1 ∈ ball x0 r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
        have : t * ‖p.1‖ = r / 2 := by rw [ht]; field_simp
        linarith
      have a1 := h2 (hball hmem)
      have a0 := h2 hx0
      simp only [aff, Pi.zero_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at a1 a0
      have : 0 < t * ‖p.1‖ ^ 2 := by positivity
      linarith
    have hq : p.2 = 0 := by
      have a0 := h2 hx0
      simpa [aff, hv] using a0
    exact Prod.ext hv hq
  let e : (E d × ℝ) ≃ₗ[ℝ] ((E d × ℝ) →ₗ[ℝ] ℝ) :=
    G.linearEquivOfInjective hG (Subspace.dual_finrank_eq).symm
  -- the limit functional, and convergence of `ℓ`
  let b := Module.finBasis ℝ (E d × ℝ)
  let lam : (E d × ℝ) →ₗ[ℝ] ℝ := b.constr ℝ fun i => ∫ x in K, g x * aff (b i) x
  refine ⟨e.symm lam, ?_⟩
  have hconv : Tendsto ℓ atTop (𝓝 (e.symm lam)) := by
    let T : (E d × ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (E d × ℝ)) → ℝ) :=
      e.trans (b.constr ℝ).symm
    have hT : Tendsto (fun n => T (ℓ n)) atTop (𝓝 (T (e.symm lam))) := by
      rw [tendsto_pi_nhds]
      intro i
      have hTi : ∀ p, T p i = ∫ x in K, aff p x * aff (b i) x := by
        intro p
        simp [T, e, G, Module.Basis.constr_symm_apply]
      have hlim : T (e.symm lam) i = ∫ x in K, g x * aff (b i) x := by
        simp [T, lam, Module.Basis.constr_symm_apply]
      simp only [hlim, hTi]
      exact hw' _ (continuous_aff _)
    have := ((T.symm.toLinearMap.continuous_of_finiteDimensional).tendsto _).comp hT
    simpa [Function.comp_def] using this
  refine ⟨hconv, ?_⟩
  -- identification of `g`
  have hlimit : ∀ h : E d → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      ∫ x in K, g x * h x = ∫ x in K, aff (e.symm lam) x * h x := by
    intro h hhm hh1
    refine tendsto_nhds_unique (hw h hhm hh1) ?_
    have hfin : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hconv).exists_norm_le
    refine tendsto_integral_of_dominated_convergence (fun _ => M * R + M) (fun n => ?_)
      (integrable_const _) (fun n => ?_) (ae_of_all _ fun x => ?_)
    · exact ((continuous_aff _).measurable.mul hhm).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hn := hM _ (mem_range_self n)
      have h1 : ‖(ℓ n).1‖ ≤ M := le_trans (norm_fst_le _) hn
      have h2 : ‖(ℓ n).2‖ ≤ M := le_trans (norm_snd_le _) hn
      have h3 : |aff (ℓ n) x| ≤ M * R + M := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ h2)
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul h1 (hR x hx) (norm_nonneg _) (le_trans (norm_nonneg _) h1))
      rw [norm_mul]
      exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hh1 x)) h3
    · exact ((continuous_aff_param x).tendsto _ |>.comp hconv).mul_const _
  have haffi : IntegrableOn (aff (e.symm lam)) K := hci _ (continuous_aff _)
  have hdiff : IntegrableOn (fun x => g x - aff (e.symm lam) x) K := hg.sub haffi
  -- test with the sign of the difference
  set g' := hdiff.aestronglyMeasurable.mk _ with hg'
  have hg'm : Measurable g' := hdiff.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae := hdiff.aestronglyMeasurable.ae_eq_mk
  set s : E d → ℝ := fun x => if 0 ≤ g' x then 1 else -1 with hs
  have hsm : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const hg'm) measurable_const measurable_const
  have hs1 : ∀ x, |s x| ≤ 1 := fun x => by simp only [hs]; split <;> simp
  have hbd : ∀ f : E d → ℝ, IntegrableOn f K → IntegrableOn (fun x => f x * s x) K := fun f hf =>
    Integrable.mul_bdd (c := 1) hf hsm.aestronglyMeasurable (ae_of_all _ hs1)
  have habs : ∫ x in K, |g x - aff (e.symm lam) x| = 0 := by
    have : ∫ x in K, |g x - aff (e.symm lam) x|
        = ∫ x in K, (g x * s x - aff (e.symm lam) x * s x) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [← sub_mul, hx]
      simp only [hs, ← hg']
      split
      · next h => rw [abs_of_nonneg h, mul_one]
      · next h => rw [abs_of_neg (not_le.1 h), mul_neg_one]
    rw [this, integral_sub (hbd _ hg) (hbd _ haffi), hlimit s hsm hs1, sub_self]
  have := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) hdiff.abs).1 habs
  filter_upwards [this] with x hx
  exact sub_eq_zero.1 (abs_eq_zero.1 hx)

/-- **Lemma 2.2**.  (Hypothesis `W^{1,1}_loc(B)`, slightly weaker than the paper's `W^{1,1}(B)`.) -/
lemma lemma_2_2 {θ : E d × ℝ} (hθ : ‖θ.1‖ = 1) {x0 : E d} {r : ℝ}
    (hmeet : (hyp θ ∩ ball x0 r).Nonempty) (q : E d × ℝ)
    (hw : MemW11loc (ball x0 r) ({y | 0 < aff θ y}.indicator (aff q))) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-- Subtracting an affine function preserves `W^{1,1}_loc`, and so does a.e. modification. -/
lemma memW11loc_sub_aff {U : Set (E d)} (hU : IsOpen U) {u f : E d → ℝ} (hu : MemW11loc U u)
    (m : E d × ℝ) (hf : f =ᵐ[volume.restrict U] fun x => u x - aff m x) : MemW11loc U f := by
  obtain ⟨g, hg⟩ := hu
  have haff : LocallyIntegrableOn (aff m) U := (continuous_aff m).locallyIntegrable.locallyIntegrableOn U
  have hdiff : LocallyIntegrableOn (fun x => u x - aff m x) U := hg.locInt.sub haff
  have hfloc : LocallyIntegrableOn f U := by
    refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hK hKc => ?_
    exact (hdiff.integrableOn_compact_subset hK hKc).congr
      (ae_restrict_of_ae_restrict_of_subset hK hf.symm)
  refine ⟨fun x => g x - m.1, hfloc,
    hg.locInt_grad.sub ((continuous_const (y := m.1)).locallyIntegrable.locallyIntegrableOn U),
    fun φ hφ hc hs v => ?_⟩
  have hφc : Continuous φ := hφ.continuous
  have hDc : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : HasCompactSupport fun x => fderiv ℝ φ x v := hc.fderiv_apply ℝ v
  have hDt : tsupport (fun x => fderiv ℝ φ x v) ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  -- products of a locally integrable function with a compactly supported one
  have key : ∀ (w ψ : E d → ℝ), LocallyIntegrableOn w U → Continuous ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → Integrable fun x => w x * ψ x := by
    intro w ψ hw hψ hψc hψs
    have h1 : IntegrableOn (fun x => w x * ψ x) (tsupport ψ) :=
      (hw.integrableOn_compact_subset hψs hψc).mul_continuousOn hψ.continuousOn hψc
    refine h1.integrable_of_forall_notMem_eq_zero fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  have h1 : ∫ x, f x * fderiv ℝ φ x v
      = (∫ x, u x * fderiv ℝ φ x v) - ∫ x, aff m x * fderiv ℝ φ x v := by
    rw [← integral_sub (key _ _ hg.locInt hDc hDs hDt) (key _ _ haff hDc hDs hDt)]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hf] with x hx
    by_cases hxU : x ∈ U
    · rw [hx hxU]; ring
    · simp [image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x v) (fun h => hxU (hDt h))]
  have haffd : ∀ x, HasFDerivAt (aff m) (innerSL ℝ m.1) x := fun x =>
    ((innerSL ℝ m.1).hasFDerivAt (x := x)).add_const m.2
  have h2 : ∫ x, aff m x * fderiv ℝ φ x v = -∫ x, ⟪m.1, v⟫ * φ x := by
    have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hc
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
      (f := aff m) (g := φ) (v := v)
      (by simp only [(haffd _).fderiv, innerSL_apply_apply]; exact hφi.const_mul _)
      (key _ _ haff hDc hDs hDt) (key _ _ haff hφc hc hs)
      (fun x _ => (haffd x).differentiableAt) (fun x _ => (hφ.differentiable (by simp)) x)
    simpa only [(haffd _).fderiv, innerSL_apply_apply] using this
  have hgv : LocallyIntegrableOn (fun x => ⟪g x, v⟫) U := by
    refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hK hKc => ?_
    exact (hg.locInt_grad.integrableOn_compact_subset hK hKc).inner_const v
  have h3 : ∫ x, ⟪g x - m.1, v⟫ * φ x = (∫ x, ⟪g x, v⟫ * φ x) - ∫ x, ⟪m.1, v⟫ * φ x := by
    simp only [inner_sub_left, sub_mul]
    exact integral_sub (key _ _ hgv hφc hc hs)
      ((hφc.integrable_of_hasCompactSupport hc).const_mul _)
  rw [h1, h2, h3, hg.ibp φ hφ hc hs v]
  ring

/-! ## 2. Sorting the neurons (Section 3) -/

/-- The conclusion of Proposition 3.1.  `φ` is the subsequence, `θ'` the re-oriented parameters. -/
structure Sorting (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ)
    (c : ℕ → ℝ) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  lim : Fin L → E d × ℝ
  lim_unit : ∀ k, ‖(lim k).1‖ = 1
  lim_distinct : Pairwise fun j k => hyp (lim j) ≠ hyp (lim k)
  θ' : ℕ → Fin N → E d × ℝ
  θ'_unit : ∀ n i, ‖(θ' n i).1‖ = 1
  tendsto_θ' : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (lim k))
  ℓ : ℕ → E d × ℝ
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, network (a (φ n)) (θ (φ n)) (c (φ n)) x
    = ∑ k, cluster (a (φ n)) (θ' n) (C k) x + aff (ℓ n) x
  /-- Orientation of the hyperplanes missing `Ω`; this implies 3.1(i). -/
  neg_of_miss : ∀ k, ¬(hyp (lim k) ∩ Ω).Nonempty → ∀ x ∈ Ω, aff (lim k) x < 0
  /-- 3.1(ii) -/
  const_of_full : ∀ K : Finset (Fin L), (∀ k, k ∈ K ↔ (hyp (lim k) ∩ Ω).Nonempty) →
    K.card = N → ∀ n, (ℓ n).1 = 0

/-- **Proposition 3.1**. -/
theorem proposition_3_1 {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ) (c : ℕ → ℝ)
    (hθ : ∀ n i, ‖(θ n i).1‖ = 1) : Nonempty (Sorting Ω a θ c) := by
  sorry

namespace Sorting

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → E d × ℝ} {c : ℕ → ℝ}
  (S : Sorting Ω a θ c)

def v (k : Fin S.L) (n : ℕ) : E d → ℝ := cluster (a (S.φ n)) (S.θ' n) (S.C k)

def P (k : Fin S.L) (n : ℕ) : E d × ℝ := clusterAff (a (S.φ n)) (S.θ' n) (S.C k)

open Classical in
/-- The paper's set `𝒦`. -/
def active : Finset (Fin S.L) := {k | (hyp (S.lim k) ∩ Ω).Nonempty}

lemma mem_active {k} : k ∈ S.active ↔ (hyp (S.lim k) ∩ Ω).Nonempty := by
  classical simp [active]

/-- On a compact set where `z_k > 0` (resp. `< 0`), eventually `v_{k,n} = P_{k,n}` (resp. `0`). -/
lemma eventually_cluster (k : Fin S.L) {D : Set (E d)} (hD : IsCompact D) (s : ℝ)
    (hs : ∀ x ∈ D, 0 < s * aff (S.lim k) x) :
    ∀ᶠ n in atTop, ∀ x ∈ D, (0 < s → S.v k n x = aff (S.P k n) x) ∧ (s < 0 → S.v k n x = 0) := by
  have hsign : ∀ i ∈ S.C k, ∀ᶠ n in atTop, ∀ x ∈ D, 0 < s * aff (S.θ' n i) x := by
    intro i hi
    have hF : Continuous fun z : (E d × ℝ) × E d => s * aff z.1 z.2 := by unfold aff; fun_prop
    have := hD.eventually_forall_of_forall_eventually (x₀ := S.lim k)
      (P := fun p x => 0 < s * aff p x) fun x hx =>
        (isOpen_lt continuous_const hF).mem_nhds (hs x hx)
    exact (S.tendsto_θ' k i hi).eventually this
  filter_upwards [(S.C k).eventually_all.2 hsign] with n hn x hx
  constructor
  · intro hs0
    rw [P, aff_clusterAff, v, cluster]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := pos_of_mul_pos_right (hn i hi x hx) hs0.le
    rw [σ, max_eq_left this.le]
  · intro hs0
    rw [v, cluster]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := neg_of_mul_pos_right (hn i hi x hx) hs0.le
    rw [σ, max_eq_right this.le, mul_zero]

end Sorting

/-! ## 3. The affine function produced by a cluster (Section 4) -/

section Section4

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → E d × ℝ} {c : ℕ → ℝ}
  (S : Sorting Ω a θ c) {u : E d → ℝ}

/-- A point of `H_k ∩ Ω` on no other limit hyperplane, with a closed ball around it. -/
lemma exists_generic_ball (ho : IsOpen Ω) {k : Fin S.L} (hk : k ∈ S.active) :
    ∃ x0 ∈ hyp (S.lim k), ∃ r > 0, closedBall x0 r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x0 r) (hyp (S.lim j)) := by
  sorry

/-- Formula (4.2). -/
lemma formula_4_2
    (hlim : WeakTendstoL1loc Ω (fun n => network (a (S.φ n)) (θ (S.φ n)) (c (S.φ n))) u)
    (hu : LocallyIntegrableOn u Ω) {k : Fin S.L} {x0 : E d} {r : ℝ} (hr : 0 < r)
    (hx0 : x0 ∈ hyp (S.lim k)) (hB : closedBall x0 r ⊆ Ω)
    (havoid : ∀ j ≠ k, Disjoint (closedBall x0 r) (hyp (S.lim j))) :
    ∃ m q : E d × ℝ, Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x0 r)]
        fun x => aff m x + {y | 0 < aff (S.lim k) y}.indicator (aff q) x := by
  sorry

/-- **Proposition 4.1**. -/
theorem proposition_4_1 (ho : IsOpen Ω)
    (hlim : WeakTendstoL1loc Ω (fun n => network (a (S.φ n)) (θ (S.φ n)) (c (S.φ n))) u)
    (hu : MemW11loc Ω u) {k : Fin S.L} (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • S.lim k)) := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨x0, hx0, r, hr, hB, havoid⟩ := exists_generic_ball S ho hk
  obtain ⟨m, q, hP, hae⟩ := formula_4_2 S hlim hg.locInt hr hx0 hB havoid
  have hsub : ball x0 r ⊆ Ω := ball_subset_closedBall.trans hB
  have huB : MemW11loc (ball x0 r) u :=
    ⟨g, hg.locInt.mono_set hsub, hg.locInt_grad.mono_set hsub,
      fun φ h1 h2 h3 v => hg.ibp φ h1 h2 (h3.trans hsub) v⟩
  have hjump : MemW11loc (ball x0 r) ({y | 0 < aff (S.lim k) y}.indicator (aff q)) := by
    refine memW11loc_sub_aff isOpen_ball huB m ?_
    filter_upwards [hae] with x hx
    rw [hx]; ring
  obtain ⟨A, hA⟩ := lemma_2_2 (S.lim_unit k) ⟨x0, hx0, mem_ball_self hr⟩ q hjump
  exact ⟨A, hA ▸ hP⟩

end Section4

/-! ## 4. Passage to the limit (Section 5, repaired)

The paper proves `v_{k,n} → A_k σ(z_k)` uniformly on compact subsets of `Ω`.  That is false
(Section 6 below).  It is also not needed: convergence *off the limit hyperplanes* suffices. -/

/-- **Proposition 5.1**. -/
theorem proposition_5_1 {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → E d × ℝ}
    {c : ℕ → ℝ} (S : Sorting Ω a θ c) {u : E d → ℝ} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hlim : WeakTendstoL1loc Ω (fun n => network (a (S.φ n)) (θ (S.φ n)) (c (S.φ n))) u)
    (hu : LocallyIntegrableOn u Ω) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • S.lim k))) :
    ∃ ℓ, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ S.active, A k * σ (aff (S.lim k) x) + aff ℓ x := by
  set F : E d → ℝ := fun x => ∑ k ∈ S.active, A k * σ (aff (S.lim k) x) with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  set Z : Set (E d) := ⋃ k, hyp (S.lim k) with hZ
  have hZc : IsClosed Z :=
    isClosed_iUnion_of_finite fun k => isClosed_eq (continuous_aff _) continuous_const
  have hZ0 : volume Z = 0 := measure_iUnion_null fun k => volume_hyp (S.lim_unit k)
  -- a small closed ball around any point of `Ω \ Z`
  have hball : ∀ x0 ∈ Ω \ Z, ∃ r > 0, closedBall x0 r ⊆ Ω \ Z := fun x0 hx0 =>
    nhds_basis_closedBall.mem_iff.1 ((ho.sdiff hZc).mem_nhds hx0)
  -- uniform convergence of the sum of the clusters on such a ball
  have hunif : ∀ x0 r, 0 < r → closedBall x0 r ⊆ Ω \ Z →
      TendstoUniformlyOn (fun n x => ∑ k, S.v k n x) F atTop (closedBall x0 r) := by
    intro x0 r hr hsub
    have hD := isCompact_closedBall x0 r
    have hk : ∀ k, TendstoUniformlyOn (fun n x => S.v k n x)
        (fun x => if k ∈ S.active then A k * σ (aff (S.lim k) x) else 0) atTop
        (closedBall x0 r) := by
      intro k
      have hnz : ∀ x ∈ closedBall x0 r, aff (S.lim k) x ≠ 0 := fun x hx h =>
        (hsub hx).2 (mem_iUnion.2 ⟨k, h⟩)
      set s := aff (S.lim k) x0 with hs
      have hsame : ∀ x ∈ closedBall x0 r, 0 < s * aff (S.lim k) x := by
        intro x hx
        by_contra hcon
        have hx0 : x0 ∈ closedBall x0 r := mem_closedBall_self hr.le
        have hx0 : x0 ∈ closedBall x0 r := mem_closedBall_self hr.le
        have hpc := (convex_closedBall x0 r).isPreconnected
        have hzero : ∃ y ∈ closedBall x0 r, aff (S.lim k) y = 0 := by
          rcases lt_or_gt_of_ne (hnz x0 hx0) with h | h
          · exact hpc.intermediate_value₂ hx0 hx (g := fun _ => (0:ℝ))
              (continuous_aff _).continuousOn continuousOn_const h.le
              (le_of_not_gt fun h' => hcon (mul_pos_of_neg_of_neg h h'))
          · exact hpc.intermediate_value₂ hx hx0 (g := fun _ => (0:ℝ))
              (continuous_aff _).continuousOn continuousOn_const
              (le_of_not_gt fun h' => hcon (mul_pos h h')) h.le
        obtain ⟨y, hy, hy0⟩ := hzero
        exact hnz y hy hy0
      have hev := S.eventually_cluster k hD s hsame
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      rcases lt_or_gt_of_ne (hnz x0 (mem_closedBall_self hr.le)) with hneg | hpos
      · filter_upwards [hev] with n hn x hx
        have hz : aff (S.lim k) x < 0 := neg_of_mul_pos_right (hsame x hx) hneg.le
        rw [(hn x hx).2 hneg]
        simp [σ, max_eq_right hz.le, hε]
      · have hact : k ∈ S.active := by
          rw [S.mem_active]
          by_contra h
          exact absurd (S.neg_of_miss k h x0 (hsub (mem_closedBall_self hr.le)).1) hpos.le.not_gt
        have hP : TendstoUniformlyOn (fun n x => aff (S.P k n) x) (aff (A k • S.lim k)) atTop
            (closedBall x0 r) := by
          have hc : Continuous fun z : (E d × ℝ) × E d => aff z.1 z.2 := by unfold aff; fun_prop
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          have := hD.eventually_forall_of_forall_eventually (x₀ := A k • S.lim k)
            (P := fun p x => dist (aff (A k • S.lim k) x) (aff p x) < ε) fun x _ =>
              (isOpen_lt (((continuous_aff _).comp continuous_snd).dist hc)
                continuous_const).mem_nhds (by simpa using hε)
          exact (hA k hact).eventually this
        filter_upwards [hev, Metric.tendstoUniformlyOn_iff.1 hP ε hε] with n hn hn' x hx
        have hz : 0 < aff (S.lim k) x := pos_of_mul_pos_right (hsame x hx) hpos.le
        rw [(hn x hx).1 hpos, ite_eq_left hact, σ, max_eq_left hz.le, ← aff_smul]
        exact hn' x hx
    have hsum : ∀ t : Finset (Fin S.L), TendstoUniformlyOn (fun n x => ∑ k ∈ t, S.v k n x)
        (fun x => ∑ k ∈ t, if k ∈ S.active then A k * σ (aff (S.lim k) x) else 0) atTop
        (closedBall x0 r) := by
      classical
      intro t
      induction t using Finset.induction with
      | empty =>
          simp only [Finset.sum_empty]
          exact Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
            Eventually.of_forall fun n x _ => by simpa using hε
      | insert k t hkt ih =>
          simp only [Finset.sum_insert hkt]
          exact (hk k).add ih
    refine (hsum Finset.univ).congr_right fun x _ => ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter, hF]
  -- weak convergence of the sum of the clusters, hence of `ℓ_n`
  have hℓw : ∀ x0 r, 0 < r → closedBall x0 r ⊆ Ω \ Z →
      ∀ h : E d → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      Tendsto (fun n => ∫ x in closedBall x0 r, aff (S.ℓ n) x * h x) atTop
        (𝓝 (∫ x in closedBall x0 r, (u x - F x) * h x)) := by
    intro x0 r hr hsub h hhm hh
    set D := closedBall x0 r
    have hD : IsCompact D := isCompact_closedBall x0 r
    have hDΩ : D ⊆ Ω := hsub.trans sdiff_subset
    have hfin : IsFiniteMeasure (volume.restrict D) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
    have hint : ∀ f : E d → ℝ, IntegrableOn f D → IntegrableOn (fun x => f x * h x) D :=
      fun f hf => Integrable.mul_bdd (c := 1) hf hhm.aestronglyMeasurable (ae_of_all _ hh)
    have hcont : ∀ f : E d → ℝ, Continuous f → IntegrableOn f D := fun f hf =>
      hf.continuousOn.integrableOn_compact hD
    have hvc : ∀ n, Continuous fun x => ∑ k, S.v k n x := fun n => by
      unfold Sorting.v cluster; fun_prop
    have hsumlim : Tendsto (fun n => ∫ x in D, (∑ k, S.v k n x) * h x) atTop
        (𝓝 (∫ x in D, F x * h x)) := by
      obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hFc.continuousOn
      rw [Metric.tendsto_nhds]
      intro ε hε
      set δ := ε / (volume.real D + 1) with hδ
      have hvol : 0 ≤ volume.real D := measureReal_nonneg
      have hδ0 : 0 < δ := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif x0 r hr hsub) δ hδ0] with n hn
      rw [dist_eq_norm, ← integral_sub (hint _ (hcont _ (hvc n))) (hint _ (hcont _ hFc))]
      refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := δ) hD.measure_lt_top
        fun x hx => ?_) ?_
      · rw [← sub_mul, norm_mul]
        refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (hh x)) ?_
        rw [← dist_eq_norm, dist_comm]
        exact (hn x hx).le
      · rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
    have huD : IntegrableOn u D := hu.integrableOn_compact_subset hDΩ hD
    have := (hlim D hDΩ hD h hhm hh).sub hsumlim
    have hR : ∫ x in D, (u x - F x) * h x = (∫ x in D, u x * h x) - ∫ x in D, F x * h x := by
      simp only [sub_mul]
      exact integral_sub (hint _ huD) (hint _ (hcont _ hFc))
    rw [hR]
    refine this.congr fun n => ?_
    rw [← integral_sub (hint _ (hcont _ (continuous_network _ _ _))) (hint _ (hcont _ (hvc n)))]
    refine setIntegral_congr_fun hD.measurableSet fun x hx => ?_
    simp only [S.decomp n x (hDΩ hx), Sorting.v]
    ring
  have h21 : ∀ x0 r, 0 < r → closedBall x0 r ⊆ Ω \ Z →
      ∃ ℓ, Tendsto S.ℓ atTop (𝓝 ℓ) ∧ u =ᵐ[volume.restrict (ball x0 r)] fun x => F x + aff ℓ x := by
    intro x0 r hr hsub
    have hD : IsCompact (closedBall x0 r) := isCompact_closedBall x0 r
    have huF : IntegrableOn (fun x => u x - F x) (closedBall x0 r) :=
      (hu.integrableOn_compact_subset (hsub.trans sdiff_subset) hD).sub
        (hFc.continuousOn.integrableOn_compact hD)
    obtain ⟨ℓ, h1, h2⟩ := lemma_2_1 hD
      ⟨x0, ball_subset_interior_closedBall (mem_ball_self hr)⟩ S.ℓ _ huF (hℓw x0 r hr hsub)
    refine ⟨ℓ, h1, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall h2] with x hx
    rw [← hx]; ring
  -- the limit of `ℓ_n` is found on one ball, and then used on all of them
  have hΩZ : (Ω \ Z).Nonempty := by
    by_contra h
    have hsub : Ω ⊆ Z := sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h)
    exact (ho.measure_pos volume hne).ne' (measure_mono_null hsub hZ0)
  obtain ⟨y0, hy0⟩ := hΩZ
  obtain ⟨r0, hr0, hsub0⟩ := hball y0 hy0
  obtain ⟨ℓ, hℓ, -⟩ := h21 y0 r0 hr0 hsub0
  refine ⟨ℓ, hℓ, ?_⟩
  have hloc : u =ᵐ[volume.restrict (Ω \ Z)] fun x => F x + aff ℓ x := by
    have hm : MeasurableSet (Ω \ Z) := (ho.sdiff hZc).measurableSet
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hm]
    refine measure_null_of_locally_null _ fun x0 hx0 => ?_
    obtain ⟨r, hr, hsub⟩ := hball x0 hx0.2
    obtain ⟨ℓ', hℓ', hae⟩ := h21 x0 r hr hsub
    rw [tendsto_nhds_unique hℓ' hℓ, Filter.EventuallyEq, ae_iff,
      Measure.restrict_apply' measurableSet_ball] at hae
    exact ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr),
      measure_mono_null (by intro y hy; exact And.intro hy.1.1 hy.2) hae⟩
  have : (Ω \ Z : Set (E d)) =ᵐ[volume] Ω := sdiff_null_ae_eq_self hZ0
  rwa [Measure.restrict_congr_set this] at hloc

/-! ## 5. Theorem 1.1 -/

/-- A sum over `s` neurons is a network of any width `≥ s.card`, given a unit vector to pad. -/
lemma isNet_of_finset {ι : Type*} (s : Finset ι) (A : ι → ℝ) (θ : ι → E d × ℝ)
    (hθ : ∀ k ∈ s, ‖(θ k).1‖ = 1) (c : ℝ) (hN : s.card ≤ N)
    (hpad : s.card < N → ∃ e : E d, ‖e‖ = 1) :
    IsNet N (fun x => ∑ k ∈ s, A k * σ (aff (θ k) x) + c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have : ∃ e : Fin m → E d × ℝ, ∀ i, ‖(e i).1‖ = 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    · obtain ⟨e, he⟩ := hpad (by omega)
      exact ⟨fun _ => (e, 0), fun _ => he⟩
  obtain ⟨e, he⟩ := this
  refine ⟨Fin.append (fun i => A (s.equivFin.symm i)) (fun _ => 0),
    Fin.append (fun i => θ (s.equivFin.symm i)) e, c, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hθ _ (s.equivFin.symm i).2
    · rw [Fin.append_right]; exact he i
  · funext x
    simp only [network, Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [← s.sum_coe_sort, ← s.equivFin.symm.sum_comp]

/-- **Core theorem**: closedness under weak `L¹_loc` convergence. -/
theorem closed_of_weakL1loc {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ} (hun : ∀ n, MemNN N Ω (un n))
    (hlim : WeakTendstoL1loc Ω un u) (hu : MemW11loc Ω u) : MemNN N Ω u := by
  -- parameters
  have hpar : ∀ n, ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ), (∀ i, ‖(θ i).1‖ = 1) ∧
      un n =ᵐ[volume.restrict Ω] network a θ c := by
    intro n
    obtain ⟨f, ⟨a, θ, c, h1, rfl⟩, h2⟩ := hun n
    exact ⟨a, θ, c, h1, h2⟩
  choose a θ c hθ hae using hpar
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨f, hf, -⟩ := hun 0
    exact ⟨f, hf, by simp [Filter.EventuallyEq]⟩
  obtain ⟨S⟩ := proposition_3_1 hb hc a θ c hθ
  have hlim' : WeakTendstoL1loc Ω (fun n => network (a (S.φ n)) (θ (S.φ n)) (c (S.φ n))) u := by
    intro K hK hKc h hhm hh
    refine ((hlim K hK hKc h hhm hh).comp S.φ_mono.tendsto_atTop).congr fun n => ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK (hae (S.φ n))] with x hx
    rw [hx]
  have h41 : ∀ k, ∃ A : ℝ, k ∈ S.active → Tendsto (S.P k) atTop (𝓝 (A • S.lim k)) := by
    intro k
    by_cases hk : k ∈ S.active
    · obtain ⟨A, hA⟩ := proposition_4_1 S ho hlim' hu hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using h41
  obtain ⟨g, hg⟩ := hu
  obtain ⟨ℓ, hℓ, hu51⟩ := proposition_5_1 S ho hne hlim' hg.locInt A hA
  -- counting neurons
  have hcard : S.active.card ≤ N := by
    have hdisj : (S.active : Set (Fin S.L)).PairwiseDisjoint S.C := fun j _ k _ h =>
      S.C_disjoint h
    calc S.active.card ≤ (S.active.biUnion S.C).card :=
          Finset.card_le_card_biUnion hdisj fun k _ => S.C_nonempty k
      _ ≤ N := by simpa using Finset.card_le_univ (S.active.biUnion S.C)
  have hunit : S.active.card < N → ∃ e : E d, ‖e‖ = 1 := fun h =>
    ⟨_, hθ 0 ⟨0, by omega⟩⟩
  by_cases hv : ℓ.1 = 0
  · refine ⟨_, isNet_of_finset S.active A S.lim (fun k _ => S.lim_unit k) ℓ.2 hcard hunit, ?_⟩
    filter_upwards [hu51] with x hx
    rw [hx]; simp [aff, hv]
  · have hlt : S.active.card < N := by
      refine lt_of_le_of_ne hcard fun hfull => hv ?_
      have h0 := S.const_of_full S.active (fun k => S.mem_active) hfull
      have h1 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 ℓ.1) := (continuous_fst.tendsto _).comp hℓ
      simp only [h0] at h1
      exact (tendsto_nhds_unique h1 tendsto_const_nhds)
    -- formula (2.2): one extra neuron, with index `none`
    obtain ⟨ρ, hρ⟩ := hb.exists_norm_le
    set w : E d := ‖ℓ.1‖⁻¹ • ℓ.1 with hw
    have hnv : ‖ℓ.1‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hwu : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
    let s' : Finset (Option (Fin S.L)) := Finset.insertNone S.active
    let A' : Option (Fin S.L) → ℝ := fun o => o.elim ‖ℓ.1‖ A
    let θ' : Option (Fin S.L) → E d × ℝ := fun o => o.elim (w, ρ) S.lim
    have hs' : s'.card = S.active.card + 1 := Finset.card_insertNone _
    refine ⟨_, isNet_of_finset (N := N) s' A' θ' ?_ (ℓ.2 - ‖ℓ.1‖ * ρ) (by omega)
      (fun _ => ⟨w, hwu⟩), ?_⟩
    · rintro (_ | k) _
      · exact hwu
      · exact S.lim_unit k
    · filter_upwards [hu51, ae_restrict_mem ho.measurableSet] with x hx hxΩ
      have hpos : 0 ≤ aff (w, ρ) x := by
        have h1 : |⟪w, x⟫| ≤ ρ := (abs_real_inner_le_norm _ _).trans (by
          rw [hwu, one_mul]; exact hρ x hxΩ)
        have := (abs_le.1 h1).1
        simp only [aff]; linarith
      have h22 : ‖ℓ.1‖ * aff (w, ρ) x = ⟪ℓ.1, x⟫ + ‖ℓ.1‖ * ρ := by
        simp only [aff, hw, real_inner_smul_left]
        field_simp
      rw [hx]
      simp only [s', Finset.sum_insertNone, A', θ', Option.elim, σ, max_eq_left hpos, h22]
      simp only [aff]; ring

/-- `L¹_loc` convergence implies weak `L¹_loc` convergence. -/
lemma TendstoL1loc.weak {Ω : Set (E d)} {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (h : TendstoL1loc Ω un u) (hun : ∀ n, LocallyIntegrableOn (un n) Ω)
    (hu : LocallyIntegrableOn u Ω) : WeakTendstoL1loc Ω un u := by
  intro K hK hKc φ hφ hφ1
  have hi : ∀ w : E d → ℝ, LocallyIntegrableOn w Ω → Integrable (fun x => w x * φ x)
      (volume.restrict K) := fun w hw =>
    Integrable.mul_bdd (c := 1) (hw.integrableOn_compact_subset hK hKc)
      hφ.aestronglyMeasurable (ae_of_all _ hφ1)
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n => hi _ (hun n)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hK hKc)
    (fun _ => zero_le) fun n =>
      eLpNorm_mono ((hi _ (hun n)).sub (hi u hu)).aestronglyMeasurable fun x => ?_
  simp only [Pi.sub_apply, ← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hφ1 x)

lemma MemNN.locallyIntegrableOn {Ω : Set (E d)} (ho : IsOpen Ω) {u : E d → ℝ}
    (h : MemNN N Ω u) : LocallyIntegrableOn u Ω := by
  obtain ⟨f, ⟨a, θ, c, -, rfl⟩, hae⟩ := h
  refine (locallyIntegrableOn_iff ho.isLocallyClosed).2 fun K hK hKc => ?_
  exact ((continuous_network a θ c).continuousOn.integrableOn_compact hKc).congr
    (ae_restrict_of_ae_restrict_of_subset hK hae.symm)

/-- **Theorem 1.1**, first statement. -/
theorem theorem_1_1 {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ} (hun : ∀ n, MemNN N Ω (un n))
    (hlim : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) : MemNN N Ω u := by
  obtain ⟨g, hg⟩ := hu
  exact closed_of_weakL1loc hb ho hc hun
    (hlim.weak (fun n => (hun n).locallyIntegrableOn ho) hg.locInt) ⟨g, hg⟩

/-- Weak (weak-∗) `W^{1,p}` convergence implies weak `L¹_loc` convergence. -/
lemma WeakTendstoW1p.weakL1loc {Ω : Set (E d)} {p q : ℝ≥0∞} {un gn u g}
    (h : WeakTendstoW1p Ω p q un gn u g) (hb : Bornology.IsBounded Ω) :
    WeakTendstoL1loc Ω un u := by
  intro K hK hKc φ hφ hφ1
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hmem : MemLp (K.indicator φ) q (volume.restrict Ω) :=
    MemLp.of_bound (hφ.indicator hKc.measurableSet).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_indicator_le_norm_self _ _).trans (hφ1 x))
  have key : ∀ w : E d → ℝ, ∫ x in Ω, w x * K.indicator φ x = ∫ x in K, w x * φ x := by
    intro w
    simp only [← Set.indicator_mul_right K w φ]
    rw [setIntegral_indicator hKc.measurableSet, Set.inter_eq_right.2 hK]
  simpa only [key] using h.tendsto _ hmem

/-- **Theorem 1.1**, second statement: `1 ≤ p < ∞` weakly, and `p = ∞` weakly-∗ (`q = 1`). -/
theorem theorem_1_1_sobolev {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un gn u g} (hun : ∀ n, MemNN N Ω (un n)) (h : WeakTendstoW1p Ω p q un gn u g) :
    MemNN N Ω u :=
  closed_of_weakL1loc hb ho hc hun (h.weakL1loc hb) ⟨g, h.mem.2.2⟩

/-! ## 6. The paper's claim (5.2) is false

`hat n x = n σ(x+1/n) − 2n σ(x) + n σ(x−1/n)` on `(-1,1)`: three neurons, one cluster with limit
`z(x) = x`, and `P_n = 0`, so `A = 0`.  Yet `hat n 0 = 1` for every `n`, while `hat n → 0` in
`L¹`.  So the clusters do *not* converge uniformly to `A σ(z)`. -/

namespace Counterexample

def hat (n : ℕ) (x : ℝ) : ℝ :=
  (n+1) * σ (x + 1/(n+1)) - 2*(n+1) * σ x + (n+1) * σ (x - 1/(n+1))

/-- `P_n = 0`. -/
lemma P_eq_zero (n : ℕ) (x : ℝ) :
    (n+1 : ℝ) * (x + 1/(n+1)) - 2*(n+1) * x + (n+1) * (x - 1/(n+1)) = 0 := by
  field_simp; ring

lemma hat_zero (n : ℕ) : hat n 0 = 1 := by
  have h : (0:ℝ) < 1/(n+1) := by positivity
  simp only [hat, σ, zero_add, zero_sub, max_eq_left h.le,
    max_eq_right (neg_nonpos.2 h.le), max_self]
  field_simp; ring

lemma hat_eq_zero (n : ℕ) (x : ℝ) (hx : 1/(n+1) ≤ |x|) : hat n x = 0 := by
  have h : (0:ℝ) < 1/(n+1) := by positivity
  rcases le_abs.1 hx with hx | hx
  · simp only [hat, σ, max_eq_left (show 0 ≤ x + 1/(n+1) by linarith),
      max_eq_left (show 0 ≤ x by linarith), max_eq_left (show 0 ≤ x - 1/(n+1) by linarith)]
    exact P_eq_zero n x
  · simp only [hat, σ, max_eq_right (show x + 1/(n+1) ≤ 0 by linarith),
      max_eq_right (show x ≤ 0 by linarith), max_eq_right (show x - 1/(n+1) ≤ 0 by linarith)]
    ring

/-- Pointwise convergence to zero everywhere except at the kink. -/
lemma tendsto_hat (x : ℝ) (hx : x ≠ 0) : Tendsto (fun n => hat n x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (abs_pos.2 hx)] with n hn
  exact (hat_eq_zero n x hn.le).symm

lemma abs_hat_le (n : ℕ) (x : ℝ) : |hat n x| ≤ 1 := by
  rcases le_or_gt (1/(n+1) : ℝ) |x| with h | h
  · simp [hat_eq_zero n x h]
  have hn : (0:ℝ) < n+1 := by positivity
  have e : (n+1 : ℝ) * (1/(n+1)) = 1 := by field_simp
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hm : x - 1/(n+1) ≤ 0 := by linarith
  have hp : 0 ≤ x + 1/(n+1) := by linarith
  have l1 := mul_lt_mul_of_pos_left h1 hn
  have l2 := mul_lt_mul_of_pos_left h2 hn
  rw [abs_le]
  rcases le_total 0 x with hx | hx
  · simp only [hat, σ, max_eq_left hp, max_eq_left hx, max_eq_right hm]
    have := mul_nonneg hn.le hx
    constructor <;> nlinarith
  · simp only [hat, σ, max_eq_left hp, max_eq_right hx, max_eq_right hm]
    have := mul_nonpos_of_nonneg_of_nonpos hn.le hx
    constructor <;> nlinarith

/-- `hat n → 0` in `L¹(-1,1)`: the hypotheses of Proposition 5.1 hold with `u = 0`. -/
lemma tendsto_hat_L1 : Tendsto (fun n => ∫ x in Ioo (-1:ℝ) 1, |hat n x|) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo (-1:ℝ) 1))
    (F := fun n x => |hat n x|) (f := fun _ => (0:ℝ)) (fun _ => 1)
    (fun n => (by unfold hat σ; fun_prop : Continuous fun x => |hat n x|).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun x => by simpa using abs_hat_le n x)
    (by
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0)] with x hx
      simpa using (tendsto_hat x hx).abs)
  simpa using h

theorem not_uniform :
    ¬ TendstoUniformlyOn hat (fun x => 0 * σ x) atTop (Icc (-(1/2)) (1/2)) := by
  intro h
  rw [Metric.tendstoUniformlyOn_iff] at h
  obtain ⟨n, hn⟩ := (h 1 one_pos).exists
  have := hn 0 (by norm_num)
  simp [hat_zero] at this

end Counterexample

end ShallowReLU

#print axioms ShallowReLU.lemma_2_1
#print axioms ShallowReLU.Counterexample.not_uniform
#print axioms ShallowReLU.Counterexample.tendsto_hat_L1
#print axioms ShallowReLU.theorem_1_1_sobolev
