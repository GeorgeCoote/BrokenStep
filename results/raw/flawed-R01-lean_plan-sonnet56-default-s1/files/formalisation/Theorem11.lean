/-
Blueprint for Theorem 1.1 of "Weak closedness of shallow ReLU networks of fixed width
in Sobolev spaces".

* `sorry`  = a result still to be proved (the work packages of PLAN.md).
* `axiom`  = a literature result not in Mathlib (only Rellich–Kondrachov).
* Everything else is fully proved, including the assembly of Theorem 1.1.

§5 departs from the paper: claim (5.2) there is false (see `Claim52.lean`).
-/
import Mathlib

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ}

/-! ## §0  Definitions -/

def relu (t : ℝ) : ℝ := max t 0

/-- The paper's space `A`: `(v, q)` stands for `x ↦ v·x + q`.
Convergence in `Aff d` is coefficientwise convergence. -/
abbrev Aff (d : ℕ) := E d × ℝ

def Aff.eval (m : Aff d) (x : E d) : ℝ := ⟪m.1, x⟫ + m.2

/-- `θ = (w, b)` with `‖w‖ = 1`. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

namespace Param

def toAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)
/-- `z_θ` -/
def z (θ : Param d) (x : E d) : ℝ := θ.toAff.eval x
/-- `H_θ` -/
def hyperplane (θ : Param d) : Set (E d) := {x | θ.z x = 0}
def Meets (θ : Param d) (Ω : Set (E d)) : Prop := (θ.hyperplane ∩ Ω).Nonempty

end Param

structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval (net : Net d N) (x : E d) : ℝ :=
  (∑ i, net.a i * relu ((net.θ i).z x)) + net.c

/-- `N_N`, as a set of functions modulo a.e. equality on `Ω`. -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ net : Net d N, u =ᵐ[volume.restrict Ω] net.eval}

/-- Convergence in `L¹_loc(Ω)`. (`eLpNorm` is `∞` on non-measurable functions.) -/
def TendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

structure IsTestFunction (U : Set (E d)) (φ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  compactSupport : HasCompactSupport φ
  tsupport_subset : tsupport φ ⊆ U

/-- `g` is the weak derivative of `u` on `U` in the direction `v`. -/
def HasWeakDirDeriv (U : Set (E d)) (u g : E d → ℝ) (v : E d) : Prop :=
  ∀ φ, IsTestFunction U φ →
    ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, g x * φ x

/-- `u ∈ W^{1,1}_loc(U)`. -/
def MemW11loc (U : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u U ∧
    ∀ v : E d, ∃ g, LocallyIntegrableOn g U ∧ HasWeakDirDeriv U u g v

/-- `u ∈ W^{1,p}(Ω)` with weak partial derivatives `g`. -/
def MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∀ i, MemLp (g i) p (volume.restrict Ω) ∧
      HasWeakDirDeriv Ω u (g i) (EuclideanSpace.single i 1)

/-- Testing against every `h ∈ L^q`: weak `L^p` convergence for `p < ∞`,
weak-∗ for `p = ∞`, `q = 1`. -/
def WeakTendstoLp (μ : Measure (E d)) (q : ℝ≥0∞) (fn : ℕ → E d → ℝ) (f : E d → ℝ) :
    Prop :=
  ∀ h, MemLp h q μ →
    Tendsto (fun n => ∫ x, fn n x * h x ∂μ) atTop (𝓝 (∫ x, f x * h x ∂μ))

structure WeakTendstoW1p (Ω : Set (E d)) (p q : ℝ≥0∞)
    (un : ℕ → E d → ℝ) (gn : ℕ → Fin d → E d → ℝ)
    (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop where
  mem : ∀ n, MemW1p Ω p (un n) (gn n)
  mem_lim : MemW1p Ω p u g
  fn : WeakTendstoLp (volume.restrict Ω) q un u
  deriv : ∀ i, WeakTendstoLp (volume.restrict Ω) q (fun n => gn n i) (g i)

/-! ## §1  Literature result not in Mathlib -/

/-- Rellich–Kondrachov, `W^{1,1}(B) ⊂⊂ L¹(B)` for a ball `B`
(Evans, *Partial Differential Equations*, §5.7). -/
axiom rellich_kondrachov_ball (x₀ : E d) {r : ℝ} (hr : 0 < r)
    (u : ℕ → E d → ℝ) (g : ℕ → Fin d → E d → ℝ)
    (hW : ∀ n, MemW1p (ball x₀ r) 1 (u n) (g n))
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ n, eLpNorm (u n) 1 (volume.restrict (ball x₀ r))
        + ∑ i, eLpNorm (g n i) 1 (volume.restrict (ball x₀ r)) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, MemLp v 1 (volume.restrict (ball x₀ r)) ∧
      Tendsto (fun n => eLpNorm (u (φ n) - v) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-! ## §2  Preliminaries (paper §2) -/

/-- Lemma 2.1. -/
theorem affine_closed_L1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm ((l n).eval - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ m : Aff d, Tendsto l atTop (𝓝 m) ∧ g =ᵐ[volume.restrict K] m.eval := by
  set μ := volume.restrict K with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hc : ∀ m : Aff d, Continuous m.eval := fun m => by unfold Aff.eval; fun_prop
  have hm : ∀ m : Aff d, MemLp m.eval 1 μ := fun m =>
    memLp_one_iff_integrable.2 ((hc m).continuousOn.integrableOn_compact hK)
  let T : Aff d →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := fun m => (hm m).toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp only [Aff.eval, Prod.fst_add, Prod.snd_add, inner_add_left, Pi.add_apply]; ring
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp only [Aff.eval, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, Pi.smul_apply,
          smul_eq_mul]; ring }
  have hT : LinearMap.ker T = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun m h0 => ?_
    have h1 : m.eval =ᵐ[μ] 0 :=
      (hm m).coeFn_toLp.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 h0)
    have h2 : EqOn m.eval 0 (interior K) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset h1)
        isOpen_interior (hc m).continuousOn continuousOn_const
    obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
    have h3 : ∀ v : E d, ⟪m.1, v⟫ = 0 := by
      intro v
      set t : ℝ := r / (‖v‖ + 1) / 2 with ht
      have htpos : 0 < t := by positivity
      have hmem : x₀ + t • v ∈ ball x₀ r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
        have : t * (‖v‖ + 1) = r / 2 := by rw [ht]; field_simp
        nlinarith [norm_nonneg v]
      have a := h2 (hsub hmem)
      have b := h2 hx₀
      simp only [Aff.eval, Pi.zero_apply, inner_add_right, real_inner_smul_right] at a b
      have : t * ⟪m.1, v⟫ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left htpos.ne'
    have h4 : m.1 = 0 := inner_self_eq_zero.1 (h3 m.1)
    have h5 := h2 hx₀
    simp only [Aff.eval, h4, inner_zero_left, zero_add, Pi.zero_apply] at h5
    exact Prod.ext h4 h5
  have hg : MemLp g 1 μ := by
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have h1 : MemLp ((l n).eval - g) 1 μ := (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hn
    simpa using (hm (l n)).sub h1
  have hTl : Tendsto (fun n => T (l n)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hm (l n)) _ hg).2 h
  have hemb := LinearMap.isClosedEmbedding_of_injective hT
  obtain ⟨m, hmg⟩ := hemb.isClosed_range.mem_of_tendsto hTl
    (Eventually.of_forall fun n => mem_range_self (l n))
  refine ⟨m, hemb.isInducing.tendsto_nhds_iff.2 (by rw [hmg]; exact hTl), ?_⟩
  exact hg.coeFn_toLp.symm.trans (hmg ▸ (hm m).coeFn_toLp)

/-- Integration by parts on a half-space, in coordinates `x = p + t w`, `p ∈ w^⊥`.
Replaces the surface integral `∫_{H_θ} f dH^{d-1}` of the paper. -/
theorem integral_halfspace_fderiv (θ : Param d) (f : E d → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ x in {x | 0 < θ.z x}, fderiv ℝ f x (θ.1 : E d)
      = - ∫ p : (ℝ ∙ (θ.1 : E d))ᗮ, f ((p : E d) - θ.2 • (θ.1 : E d)) := by
  sorry

/-- Lemma 2.2. -/
theorem affine_indicator_W11 (θ : Param d) (x₀ : E d) {r : ℝ} (hr : 0 < r)
    (hmeet : θ.Meets (ball x₀ r)) (q : Aff d)
    (h : MemW11loc (ball x₀ r) ({x | 0 < θ.z x}.indicator q.eval)) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-! ## §3  Sorting the neurons (paper §3) -/

/-- The data produced by Proposition 3.1. -/
structure Sorting (Ω : Set (E d)) (net : ℕ → Net d N) where
  sub : ℕ → ℕ
  sub_mono : StrictMono sub
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  /-- `θ^(k)` -/
  lim : Fin L → Param d
  lim_distinct : Pairwise fun j k => (lim j).hyperplane ≠ (lim k).hyperplane
  /-- `θ_{i,n}` after the changes of sign -/
  θ : ℕ → Fin N → Param d
  ℓ : ℕ → Aff d
  decomp : ∀ n, EqOn (net (sub n)).eval
    (fun x => (∑ k, ∑ i ∈ C k, (net (sub n)).a i * relu ((θ n i).z x)) + (ℓ n).eval x) Ω
  tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (lim k))
  neg_of_not_meets : ∀ k, ¬ (lim k).Meets Ω → ∀ x ∈ Ω, (lim k).z x < 0
  /-- Proposition 3.1(ii). -/
  const_of_full : {k | (lim k).Meets Ω}.ncard = N → ∀ n, (ℓ n).1 = 0

namespace Sorting

variable {Ω : Set (E d)} {net : ℕ → Net d N} (S : Sorting Ω net)

open Classical in
/-- The paper's index set `K`. -/
def active : Finset (Fin S.L) := Finset.univ.filter fun k => (S.lim k).Meets Ω

/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, (net (S.sub n)).a i * relu ((S.θ n i).z x)

/-- `P_{k,n}` -/
def P (k : Fin S.L) (n : ℕ) : Aff d :=
  ∑ i ∈ S.C k, (net (S.sub n)).a i • (S.θ n i).toAff

lemma mem_active {k} : k ∈ S.active ↔ (S.lim k).Meets Ω := by
  classical simp [active]

lemma card_active_le : S.active.card ≤ N := by
  classical
  refine (Finset.card_le_univ _).trans ?_
  choose f hf using S.C_nonempty
  have hinj : Function.Injective f := fun j k h => by
    by_contra hne
    exact Finset.disjoint_left.1 (S.C_disjoint hne) (hf j) (h ▸ hf k)
  simpa using Fintype.card_le_of_injective f hinj

lemma const_of_card (h : S.active.card = N) (n : ℕ) : (S.ℓ n).1 = 0 := by
  have hset : {k | (S.lim k).Meets Ω} = (S.active : Set (Fin S.L)) := by
    ext k
    simp [mem_active]
  exact S.const_of_full ((congrArg Set.ncard hset).trans ((Set.ncard_coe_finset _).trans h)) n

end Sorting

/-- Proposition 3.1. -/
theorem exists_sorting {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (net : ℕ → Net d N) : Nonempty (Sorting Ω net) := by
  sorry

/-! ## §4  The affine function produced by a cluster (paper §4) -/

/-- Some ball centred on `H_{θ k₀}` avoids all the other hyperplanes. -/
theorem exists_generic_ball {Ω : Set (E d)} (hΩ : IsOpen Ω) {L : ℕ} (θ : Fin L → Param d)
    (hθ : Pairwise fun j k => (θ j).hyperplane ≠ (θ k).hyperplane)
    (k₀ : Fin L) (hk : (θ k₀).Meets Ω) :
    ∃ (x₀ : E d) (r : ℝ), 0 < r ∧ x₀ ∈ (θ k₀).hyperplane ∧ closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k₀, Disjoint (closedBall x₀ r) (θ j).hyperplane := by
  sorry

/-- Away from its limit hyperplane, a cluster is eventually `P_{k,n}` or `0`.
(This is the part of the paper's (5.2) that is true, and all that is needed.) -/
theorem Sorting.cluster_eventually_eq {Ω : Set (E d)} {net : ℕ → Net d N}
    (S : Sorting Ω net) (k : Fin S.L) {D : Set (E d)} (hD : IsCompact D)
    (hoff : D ⊆ (S.lim k).hyperplaneᶜ) :
    ∀ᶠ n in atTop, EqOn (S.v k n)
      (fun x => if 0 < (S.lim k).z x then (S.P k n).eval x else 0) D := by
  have hz : ∀ i ∈ S.C k, ∀ᶠ n in atTop, ∀ x ∈ D, 0 < (S.lim k).z x * (S.θ n i).z x := by
    intro i hi
    have key : ∀ x ∈ D, ∀ᶠ q : E d × Param d in 𝓝 x ×ˢ 𝓝 (S.lim k),
        0 < (S.lim k).z q.1 * q.2.z q.1 := by
      intro x hx
      rw [← nhds_prod_eq]
      have hc : Continuous fun q : E d × Param d => (S.lim k).z q.1 * q.2.z q.1 := by
        unfold Param.z Param.toAff Aff.eval
        fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 (hoff hx)))
    have : ∀ᶠ θ in 𝓝 (S.lim k), ∀ x ∈ D, 0 < (S.lim k).z x * θ.z x := by
      refine hD.eventually_forall_of_forall_eventually
        (P := fun (θ : Param d) x => 0 < (S.lim k).z x * θ.z x) fun x hx => ?_
      rw [nhds_prod_eq]
      exact tendsto_prod_swap.eventually (key x hx)
    exact (S.tendsto k i hi).eventually this
  filter_upwards [(eventually_all_finset _).2 hz] with n hn x hx
  unfold Sorting.v Sorting.P
  beta_reduce
  split_ifs with hpos
  · have h1 : ∀ i ∈ S.C k, 0 < (S.θ n i).z x := fun i hi =>
      pos_of_mul_pos_right (hn i hi x hx) hpos.le
    simp only [Aff.eval, Prod.fst_sum, Prod.snd_sum, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 := (h1 i hi).le
    simp only [Param.z, Aff.eval] at h2 ⊢
    simp only [relu, max_eq_left h2, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
      smul_eq_mul]
    ring
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hneg : (S.lim k).z x < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hoff hx)
    have : (S.θ n i).z x < 0 := neg_of_mul_pos_right (hn i hi x hx) hneg.le
    simp [relu, max_eq_right this.le]

/-- Proposition 4.1. -/
theorem cluster_affine_limit {Ω : Set (E d)} (hΩo : IsOpen Ω) {net : ℕ → Net d N}
    (S : Sorting Ω net) {u : E d → ℝ}
    (hlim : TendstoL1loc Ω (fun n => (net n).eval) u) (hu : MemW11loc Ω u)
    (k : Fin S.L) (hk : (S.lim k).Meets Ω) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
  sorry

/-! ## §5  Passing to the limit (paper §5, with the repaired argument) -/

lemma continuous_z (θ : Param d) : Continuous θ.z := by
  unfold Param.z Param.toAff Aff.eval; fun_prop

lemma volume_hyperplane (θ : Param d) : volume θ.hyperplane = 0 := by
  have hw : (θ.1 : E d) ≠ 0 := ne_zero_of_mem_unit_sphere θ.1
  have hww : ⟪(θ.1 : E d), (θ.1 : E d)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  set p : E d := -θ.2 • (θ.1 : E d) with hp
  have hsub : θ.hyperplane = (AffineSubspace.mk' p (ℝ ∙ (θ.1 : E d))ᗮ : Set (E d)) := by
    ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hp,
      real_inner_smul_right, hww]
    simp [Param.hyperplane, Param.z, Param.toAff, Aff.eval]
  rw [hsub]
  refine Measure.addHaar_affineSubspace _ _ fun h => hw ?_
  have h' := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top,
    Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot] at h'
  exact h'

/-- Proposition 5.1. No statement about `v_{k,n}` near `H_k` is needed. -/
theorem representation {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    {net : ℕ → Net d N} (S : Sorting Ω net) {u : E d → ℝ}
    (hlim : TendstoL1loc Ω (fun n => (net n).eval) u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ ℓ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => (∑ k ∈ S.active, A k * relu ((S.lim k).z x)) + ℓ.eval x := by
  classical
  set F : E d → ℝ := fun x => ∑ k ∈ S.active, A k * relu ((S.lim k).z x) with hF
  have hFc : Continuous F := by
    have := fun k => continuous_z (S.lim k)
    unfold F relu; fun_prop
  -- the complement of the limit hyperplanes
  set U : Set (E d) := Ω ∩ ⋂ k, (S.lim k).hyperplaneᶜ with hU
  have hUo : IsOpen U := hΩo.inter <| isOpen_iInter_of_finite fun k =>
    (isClosed_eq (continuous_z _) continuous_const).isOpen_compl
  have hUae : U =ᵐ[volume] Ω := by
    refine inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 ?_)
    rw [compl_iInter]
    exact measure_iUnion_null fun k => by simpa using volume_hyperplane (S.lim k)
  -- the identity on a small closed ball in `U`
  have local_step : ∀ x ∈ U, ∀ r : ℝ, 0 < r → closedBall x r ⊆ U →
      ∃ m : Aff d, Tendsto S.ℓ atTop (𝓝 m) ∧
        ∀ᵐ y ∂volume.restrict (closedBall x r), u y = F y + m.eval y := by
    intro x hx r hr hsub
    set B := closedBall x r
    have hB : IsCompact B := isCompact_closedBall _ _
    have hBΩ : B ⊆ Ω := hsub.trans inter_subset_left
    -- the sign of each `z_k` is constant on `B`
    have hsign : ∀ k, ∀ y ∈ B, (0 < (S.lim k).z y ↔ 0 < (S.lim k).z x) := by
      intro k y hy
      have hne : ∀ w ∈ B, (S.lim k).z w ≠ 0 := fun w hw =>
        mem_iInter.1 (hsub hw).2 k
      have hxB : x ∈ B := mem_closedBall_self hr.le
      have hpc : IsPreconnected ((S.lim k).z '' B) :=
        (convex_closedBall x r).isPreconnected.image _ (continuous_z _).continuousOn
      have key : ∀ a ∈ B, ∀ b ∈ B, 0 < (S.lim k).z a → 0 < (S.lim k).z b := by
        intro a ha b hb hpos
        by_contra hb'
        obtain ⟨w, hw, hw0⟩ := hpc.ordConnected.out (mem_image_of_mem _ hb)
          (mem_image_of_mem _ ha) ⟨not_lt.1 hb', hpos.le⟩
        exact hne w hw hw0
      exact ⟨key y hy x hxB, key x hxB y hy⟩
    set T := S.active.filter fun k => 0 < (S.lim k).z x with hT
    set Q : ℕ → Aff d := fun n => ∑ k ∈ T, S.P k n with hQ
    set Qlim : Aff d := ∑ k ∈ T, A k • (S.lim k).toAff with hQlim
    have hQt : Tendsto Q atTop (𝓝 Qlim) :=
      tendsto_finsetSum _ fun k hk => hA k (Finset.mem_filter.1 hk).1
    have hFQ : ∀ y ∈ B, F y = Qlim.eval y := by
      intro y hy
      have : Qlim.eval y = ∑ k ∈ T, A k * (S.lim k).z y := by
        simp only [Qlim, Aff.eval, Prod.fst_sum, Prod.snd_sum, sum_inner,
          ← Finset.sum_add_distrib, Param.z, Prod.smul_fst, Prod.smul_snd,
          real_inner_smul_left, smul_eq_mul, mul_add]
      rw [this, hT, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · rw [relu, max_eq_left ((hsign k y hy).2 h).le]
      · rw [relu, max_eq_right (not_lt.1 (mt (hsign k y hy).1 h)), mul_zero]
    -- eventually the network is `Q n + ℓ n` on `B`
    have hev : ∀ᶠ n in atTop, EqOn (net (S.sub n)).eval (Q n + S.ℓ n).eval B := by
      have h1 : ∀ᶠ n in atTop, ∀ k, EqOn (S.v k n)
          (fun y => if 0 < (S.lim k).z y then (S.P k n).eval y else 0) B :=
        eventually_all.2 fun k => S.cluster_eventually_eq k hB
          fun y hy => mem_iInter.1 (hsub hy).2 k
      filter_upwards [h1] with n hn y hy
      have h2 : ∀ k, S.v k n y = if k ∈ T then (S.P k n).eval y else 0 := by
        intro k
        rw [hn k hy]
        by_cases hk : k ∈ S.active
        · simp [T, hk, hsign k y hy]
        · have : ¬ 0 < (S.lim k).z y := fun h =>
            lt_asymm h (S.neg_of_not_meets k (mt S.mem_active.2 hk) y (hBΩ hy))
          simp [T, hk, this]
      have h3 : (net (S.sub n)).eval y = (∑ k, S.v k n y) + (S.ℓ n).eval y :=
        S.decomp n (hBΩ hy)
      rw [h3]
      simp only [h2, Finset.sum_ite_mem, Finset.univ_inter]
      simp only [Q, Aff.eval, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
        inner_add_left, sum_inner, Finset.sum_add_distrib]
      ring
    have hL1 : Tendsto (fun n => eLpNorm ((Q n + S.ℓ n).eval - u) 1 (volume.restrict B))
        atTop (𝓝 0) := by
      refine ((hlim B hBΩ hB).comp S.sub_mono.tendsto_atTop).congr' ?_
      filter_upwards [hev] with n hn
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
      simp [hn hy]
    have hint : (interior B).Nonempty :=
      ⟨x, ball_subset_interior_closedBall (mem_ball_self hr)⟩
    obtain ⟨M, hM, hae⟩ := affine_closed_L1 hB hint _ _ hL1
    refine ⟨M - Qlim, ?_, ?_⟩
    · simpa using hM.sub hQt
    · filter_upwards [hae, ae_restrict_mem hB.measurableSet] with y hy hyB
      rw [hy, hFQ y hyB]
      simp only [Aff.eval, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
      ring
  -- `ℓ n` converges
  have hcb : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U := fun x hx =>
    nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx)
  obtain ⟨x₁, hx₁⟩ : U.Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_congr hUae]
    exact (hΩo.measure_pos volume hΩne).ne'
  obtain ⟨r₁, hr₁, hs₁⟩ := hcb x₁ hx₁
  obtain ⟨ℓ, hℓ, -⟩ := local_step x₁ hx₁ r₁ hr₁ hs₁
  refine ⟨ℓ, hℓ, ?_⟩
  rw [← Measure.restrict_congr_set hUae]
  refine ae_restrict_of_ae_restrict_of_subset (s := U) subset_rfl ?_
  rw [ae_restrict_iff' hUo.measurableSet]
  -- glue the local identities
  have : ∀ᵐ y ∂volume, y ∈ U → u y = F y + ℓ.eval y := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxU : x ∈ U := by
      simp only [mem_ofPred_eq, Classical.not_imp] at hx
      exact hx.1
    obtain ⟨r, hr, hs⟩ := hcb x hxU
    obtain ⟨m, hm, hae⟩ := local_step x hxU r hr hs
    obtain rfl := tendsto_nhds_unique hm hℓ
    refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x hr), ?_⟩
    rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at hae
    refine measure_mono_null (fun y hy => ?_) hae
    simp only [mem_inter_iff, mem_ofPred_eq, Classical.not_imp] at hy ⊢
    exact ⟨ball_subset_closedBall hy.2, hy.1.2⟩
  exact this

/-! ## §6  Counting neurons and the first part of Theorem 1.1 -/

/-- End of the proof of Theorem 1.1: (2.2) and the neuron count.
`hne` holds as soon as one network exists (it fails only for `d = 0 < N`). -/
theorem exists_net_of_representation {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    (hne : Nonempty (Net d N)) {L : ℕ} (K : Finset (Fin L)) (θ : Fin L → Param d)
    (A : Fin L → ℝ) (ℓ : Aff d) (hcard : K.card ≤ N) (hfull : K.card = N → ℓ.1 = 0) :
    ∃ net : Net d N,
      EqOn net.eval (fun x => (∑ k ∈ K, A k * relu ((θ k).z x)) + ℓ.eval x) Ω := by
  sorry

/-- **Theorem 1.1**, first statement. -/
theorem closed_L1loc {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hun : ∀ n, un n ∈ NN d N Ω) (hlim : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) :
    u ∈ NN d N Ω := by
  classical
  choose net hnet using hun
  have hlim' : TendstoL1loc Ω (fun n => (net n).eval) u := by
    intro K hKΩ hK
    refine (hlim K hKΩ hK).congr fun n => eLpNorm_congr_ae ?_
    have h1 : un n =ᵐ[volume.restrict K] (net n).eval :=
      ae_restrict_of_ae_restrict_of_subset hKΩ (hnet n)
    exact h1.sub EventuallyEq.rfl
  obtain ⟨S⟩ := exists_sorting hΩo hΩb hΩc net
  have h41 : ∀ k, ∃ A : ℝ, k ∈ S.active →
      Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
    intro k
    by_cases hk : k ∈ S.active
    · obtain ⟨A, hA⟩ := cluster_affine_limit hΩo S hlim' hu k (S.mem_active.1 hk)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using h41
  obtain ⟨ℓ, hℓ, hrep⟩ := representation hΩo hΩc.nonempty S hlim' A hA
  have hfull : S.active.card = N → ℓ.1 = 0 := fun h =>
    tendsto_nhds_unique ((continuous_fst.tendsto ℓ).comp hℓ)
      (tendsto_const_nhds.congr fun n => (S.const_of_card h n).symm)
  obtain ⟨net', hnet'⟩ := exists_net_of_representation hΩb ⟨net 0⟩ S.active S.lim A ℓ
    S.card_active_le hfull
  refine ⟨net', hrep.trans ?_⟩
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
  exact (hnet' hx).symm

/-! ## §7  Weak convergence: the second statement of Theorem 1.1 -/

theorem MemW1p.memW11loc {Ω : Set (E d)} (hΩo : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : E d → ℝ} {g : Fin d → E d → ℝ} (h : MemW1p Ω p u g) : MemW11loc Ω u := by
  sorry

/-- Weak (or weak-∗) `W^{1,p}(Ω)` convergence gives weak `W^{1,1}(B)` convergence. -/
theorem WeakTendstoW1p.restrict_ball {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q] {un : ℕ → E d → ℝ} {gn : ℕ → Fin d → E d → ℝ}
    {u : E d → ℝ} {g : Fin d → E d → ℝ} (h : WeakTendstoW1p Ω p q un gn u g)
    {x₀ : E d} {r : ℝ} (hB : ball x₀ r ⊆ Ω) :
    WeakTendstoW1p (ball x₀ r) 1 ∞ un gn u g := by
  sorry

/-- Uniform boundedness principle in `L¹`. -/
theorem bounded_of_weakTendsto_L1 {μ : Measure (E d)} [IsFiniteMeasure μ]
    {fn : ℕ → E d → ℝ} {f : E d → ℝ} (hfn : ∀ n, MemLp (fn n) 1 μ)
    (h : WeakTendstoLp μ ∞ fn f) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, eLpNorm (fn n) 1 μ ≤ C := by
  sorry

/-- Rellich–Kondrachov plus "every subsequence has a subsequence with limit `u`". -/
theorem strong_L1_of_weak_W11_ball {x₀ : E d} {r : ℝ} (hr : 0 < r)
    {un : ℕ → E d → ℝ} {gn : ℕ → Fin d → E d → ℝ} {u : E d → ℝ} {g : Fin d → E d → ℝ}
    (h : WeakTendstoW1p (ball x₀ r) 1 ∞ un gn u g) :
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0) := by
  sorry

theorem tendstoL1loc_of_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q] {un : ℕ → E d → ℝ} {gn : ℕ → Fin d → E d → ℝ}
    {u : E d → ℝ} {g : Fin d → E d → ℝ} (h : WeakTendstoW1p Ω p q un gn u g) :
    TendstoL1loc Ω un u := by
  sorry

/-- **Theorem 1.1**, second statement: `1 ≤ p < ∞` weakly, `p = ∞` weakly-∗. -/
theorem closed_weak_W1p {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un : ℕ → E d → ℝ} {gn : ℕ → Fin d → E d → ℝ} {u : E d → ℝ} {g : Fin d → E d → ℝ}
    (hun : ∀ n, un n ∈ NN d N Ω) (h : WeakTendstoW1p Ω p q un gn u g) :
    u ∈ NN d N Ω :=
  closed_L1loc hΩo hΩb hΩc hun (tendstoL1loc_of_weak hΩo hΩb h)
    (h.mem_lim.memW11loc hΩo (ENNReal.HolderConjugate.one_le p q))

end ShallowReLU
