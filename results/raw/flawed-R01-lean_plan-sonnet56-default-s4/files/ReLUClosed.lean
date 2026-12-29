/-
Formalisation skeleton for Theorem 1.1 of
"Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

`sorry` marks work still to be done.  See PLAN.md.
The paper's claim (5.2) is false (§7 below); §5 uses a different argument.
-/
import Mathlib

noncomputable section

namespace ReLUClosed

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

/-! ## §0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- θ = (w, b) with |w| = 1.  `Neg` and compactness come from Mathlib. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- Affine functions x ↦ v·x + q, stored by coefficients so that `Tendsto` in
`Aff d` is convergence "in A". -/
abbrev Aff (d : ℕ) := E d × ℝ

variable {d N : ℕ}

def relu (t : ℝ) : ℝ := max t 0

def Aff.eval (A : Aff d) (x : E d) : ℝ := ⟪A.1, x⟫ + A.2

def Param.toAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def z (θ : Param d) (x : E d) : ℝ := θ.toAff.eval x

def hyperplane (θ : Param d) : Set (E d) := {x | z θ x = 0}

structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval (net : Net d N) (x : E d) : ℝ :=
  ∑ i, net.a i * relu (z (net.θ i) x) + net.c

/-- u ∈ NN_N on Ω, as an a.e. class. -/
def MemNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ net : Net d N, u =ᵐ[volume.restrict Ω] net.eval

def TendstoL1Loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - f) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `G` is a weak (distributional) gradient of `f` on the open set `U`. -/
structure HasWeakGradient (U : Set (E d)) (f : E d → ℝ) (G : E d → E d) : Prop where
  locInt : LocallyIntegrableOn f U
  locInt_grad : LocallyIntegrableOn G U
  ibp : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x, f x * fderiv ℝ φ x v = - ∫ x, ⟪G x, v⟫ * φ x

def MemW11Loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ G, HasWeakGradient Ω u G

structure MemW1p (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ) (G : E d → E d) : Prop where
  grad : HasWeakGradient Ω u G
  memLp : MemLp u p (volume.restrict Ω)
  memLp_grad : MemLp G p (volume.restrict Ω)

/-- Weak (p < ∞) resp. weak-∗ (p = ∞, q = 1) convergence in W^{1,p}(Ω). -/
structure WeakTendstoW1p (p q : ℝ≥0∞) (Ω : Set (E d))
    (un : ℕ → E d → ℝ) (Gn : ℕ → E d → E d) (u : E d → ℝ) (G : E d → E d) : Prop where
  mem : ∀ n, MemW1p p Ω (un n) (Gn n)
  mem_lim : MemW1p p Ω u G
  val : ∀ g : E d → ℝ, MemLp g q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x))
  der : ∀ g : E d → ℝ, MemLp g q (volume.restrict Ω) → ∀ v : E d,
    Tendsto (fun n => ∫ x in Ω, ⟪Gn n x, v⟫ * g x) atTop
      (𝓝 (∫ x in Ω, ⟪G x, v⟫ * g x))

/-! ## §1. Standard results not in Mathlib (axioms)

None of these is used for the L¹_loc statement of Theorem 1.1. -/

/-- Rellich–Kondrachov, W^{1,1}(ball) ⊂⊂ L¹(ball)  (Adams–Fournier, Thm 6.3). -/
axiom rellich_kondrachov_W11_ball (c : E d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → E d → ℝ) (G : ℕ → E d → E d)
    (h : ∀ n, MemW1p 1 (ball c r) (u n) (G n))
    (C : ℝ) (hC : ∀ n, (∫ x in ball c r, ‖u n x‖) + (∫ x in ball c r, ‖G n x‖) ≤ C) :
    ∃ v : E d → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IntegrableOn v (ball c r) ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) 1 (volume.restrict (ball c r)))
        atTop (𝓝 0)

/-- Bounded sets of W^{1,p}, 1 < p ≤ ∞, are weakly (weakly-∗) sequentially
compact (reflexivity / Banach–Alaoglu; Brezis, Thms 3.18 and 3.30). -/
axiom weak_seq_compact_W1p (p q : ℝ≥0∞) [p.HolderConjugate q] (hp : 1 < p)
    (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (u : ℕ → E d → ℝ) (G : ℕ → E d → E d) (h : ∀ n, MemW1p p Ω (u n) (G n))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (u n) p (volume.restrict Ω)
              + eLpNorm (G n) p (volume.restrict Ω) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v H,
      WeakTendstoW1p p q Ω (u ∘ φ) (G ∘ φ) v H

/-- Product of a W^{1,1}_loc function and a locally Lipschitz function. -/
axiom memW11Loc_mul_locallyLipschitz (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (f ψ : E d → ℝ) (hf : MemW11Loc Ω f) (hψ : LocallyLipschitzOn Ω ψ) :
    MemW11Loc Ω (fun x => ψ x * f x)

/-! ## §2. Preliminaries -/

/-- Lemma 2.1. -/
lemma affine_tendsto_of_L1 (K : Set (E d)) (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (hg : IntegrableOn g K)
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict K))
          atTop (𝓝 0)) :
    ∃ L : Aff d, Tendsto ℓ atTop (𝓝 L) ∧ g =ᵐ[volume.restrict K] L.eval := by
  sorry

lemma volume_hyperplane (θ : Param d) : volume (hyperplane θ) = 0 := by
  sorry

/-- An affine function vanishing on a piece of H_θ is a multiple of z_θ. -/
lemma affine_eq_smul_of_vanish (θ : Param d) (c : E d) (r : ℝ)
    (hmeet : (hyperplane θ ∩ ball c r).Nonempty) (q : Aff d)
    (h : ∀ x ∈ hyperplane θ ∩ ball c r, q.eval x = 0) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-- The analytic core of Lemma 2.2: the weak-derivative identity forces q = 0
on the hyperplane. -/
lemma vanish_of_weakGradient_indicator (θ : Param d) (c : E d) (r : ℝ) (q : Aff d)
    (G : E d → E d)
    (h : HasWeakGradient (ball c r) ({x | 0 < z θ x}.indicator q.eval) G) :
    ∀ x ∈ hyperplane θ ∩ ball c r, q.eval x = 0 := by
  sorry

/-- Lemma 2.2. -/
lemma affine_of_indicator_memW11 (θ : Param d) (c : E d) (r : ℝ)
    (hmeet : (hyperplane θ ∩ ball c r).Nonempty) (q : Aff d)
    (h : MemW11Loc (ball c r) ({x | 0 < z θ x}.indicator q.eval)) :
    ∃ A : ℝ, q = A • θ.toAff := by
  obtain ⟨G, hG⟩ := h
  exact affine_eq_smul_of_vanish θ c r hmeet q
    (vanish_of_weakGradient_indicator θ c r q G hG)

/-- Glue for Proposition 4.1: turns (4.2) into the hypothesis of Lemma 2.2. -/
lemma memW11Loc_sub_affine (U V : Set (E d)) (hV : IsOpen V) (hVU : V ⊆ U)
    (u f : E d → ℝ) (m : Aff d) (hu : MemW11Loc U u)
    (h : u =ᵐ[volume.restrict V] fun x => m.eval x + f x) :
    MemW11Loc V f := by
  sorry

/-! ## §3. Sorting the neurons -/

/-- The data produced by Proposition 3.1. -/
structure Clustering (Ω : Set (E d)) (net : ℕ → Net d N) where
  sub : ℕ → ℕ
  sub_mono : StrictMono sub
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  /-- the parameters after the sign changes -/
  θ : ℕ → Fin N → Param d
  lim : Fin L → Param d
  lim_distinct : Pairwise fun j k => hyperplane (lim j) ≠ hyperplane (lim k)
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, (net (sub n)).eval x =
    (∑ k, ∑ i ∈ C k, (net (sub n)).a i * relu (z (θ n i) x)) + (ℓ n).eval x
  θ_tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (lim k))
  neg_of_not_meets : ∀ k, ¬ (hyperplane (lim k) ∩ Ω).Nonempty →
    ∀ x ∈ Ω, z (lim k) x < 0

namespace Clustering

variable {Ω : Set (E d)} {net : ℕ → Net d N} (S : Clustering Ω net)

def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, (net (S.sub n)).a i * relu (z (S.θ n i) x)

def P (k : Fin S.L) (n : ℕ) : Aff d :=
  ∑ i ∈ S.C k, (net (S.sub n)).a i • (S.θ n i).toAff

/-- The set K of the paper. -/
def meeting : Finset (Fin S.L) := by
  classical exact Finset.univ.filter fun k => (hyperplane (S.lim k) ∩ Ω).Nonempty

end Clustering

/-- Proposition 3.1, including (ii).  Part (i) is `neg_of_not_meets`. -/
lemma exists_clustering (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (net : ℕ → Net d N) :
    ∃ S : Clustering Ω net, S.meeting.card = N → ∀ n, (S.ℓ n).1 = 0 := by
  sorry

/-! ## §4. The affine function produced by a cluster -/

/-- A point of H_k ∩ Ω on no other limit hyperplane, with a ball around it. -/
lemma exists_generic_ball {Ω : Set (E d)} (hΩ : IsOpen Ω) {net : ℕ → Net d N}
    (S : Clustering Ω net) (k : Fin S.L) (hk : k ∈ S.meeting) :
    ∃ x₀ ∈ hyperplane (S.lim k), ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyperplane (S.lim j)) := by
  sorry

/-- On a compact set which misses H_j, cluster j is eventually 0 or P_{j,n}.
Used in Proposition 4.1 and in the repaired Proposition 5.1. -/
lemma cluster_eventually_eq {Ω : Set (E d)} {net : ℕ → Net d N}
    (S : Clustering Ω net) (j : Fin S.L) (D : Set (E d)) (hD : IsCompact D)
    (hDj : Disjoint D (hyperplane (S.lim j))) :
    ∀ᶠ n in atTop, ∀ x ∈ D,
      S.v j n x = if 0 < z (S.lim j) x then (S.P j n).eval x else 0 := by
  sorry

/-- Proposition 4.1. -/
lemma tendsto_P {Ω : Set (E d)} (hΩ : IsOpen Ω) {net : ℕ → Net d N}
    (S : Clustering Ω net) (u : E d → ℝ)
    (hu : TendstoL1Loc Ω (fun n => (net n).eval) u) (hw : MemW11Loc Ω u)
    (k : Fin S.L) (hk : k ∈ S.meeting) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
  sorry

/-! ## §5. Passing to the limit (repaired: nothing is claimed near the H_k) -/

/-- If u_n → u in L¹(D), and u_n = F_n + ℓ_n on D with F_n → F uniformly,
then ℓ_n converges and u = F + lim ℓ_n a.e. on D. -/
lemma limit_on_compact (D : Set (E d)) (hD : IsCompact D)
    (hDi : (interior D).Nonempty) (un F_n : ℕ → E d → ℝ) (u F : E d → ℝ)
    (ℓ : ℕ → Aff d) (hu : IntegrableOn u D)
    (hcont : ∀ n, ContinuousOn (F_n n) D)
    (hconv : Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict D)) atTop (𝓝 0))
    (hunif : TendstoUniformlyOn F_n F atTop D)
    (heq : ∀ᶠ n in atTop, ∀ x ∈ D, un n x = F_n n x + (ℓ n).eval x) :
    ∃ L : Aff d, Tendsto ℓ atTop (𝓝 L) ∧
      u =ᵐ[volume.restrict D] fun x => F x + L.eval x := by
  sorry

/-- Replacement for (5.2): uniform convergence away from all limit hyperplanes. -/
lemma cluster_sum_tendstoUniformlyOn {Ω : Set (E d)} {net : ℕ → Net d N}
    (S : Clustering Ω net) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.meeting, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff)))
    (D : Set (E d)) (hDΩ : D ⊆ Ω) (hD : IsCompact D)
    (hDH : ∀ k, Disjoint D (hyperplane (S.lim k))) :
    TendstoUniformlyOn (fun n x => ∑ k, S.v k n x)
      (fun x => ∑ k ∈ S.meeting, A k * relu (z (S.lim k) x)) atTop D := by
  sorry

/-- Proposition 5.1. -/
lemma limit_representation {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {net : ℕ → Net d N} (S : Clustering Ω net) (u : E d → ℝ)
    (hu : TendstoL1Loc Ω (fun n => (net n).eval) u)
    (hui : LocallyIntegrableOn u Ω) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.meeting, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ L : Aff d, Tendsto S.ℓ atTop (𝓝 L) ∧ u =ᵐ[volume.restrict Ω]
      fun x => (∑ k ∈ S.meeting, A k * relu (z (S.lim k) x)) + L.eval x := by
  -- the complement of the limit hyperplanes
  set U : Set (E d) := Ω ∩ ⋂ k, (hyperplane (S.lim k))ᶜ with hU
  have hclosed : ∀ k, IsClosed (hyperplane (S.lim k)) := fun k =>
    isClosed_eq (by unfold z Aff.eval; fun_prop) continuous_const
  have hUo : IsOpen U :=
    hΩ.inter (isOpen_iInter_of_finite fun k => (hclosed k).isOpen_compl)
  have hnull : volume (⋃ k, hyperplane (S.lim k)) = 0 :=
    measure_iUnion_null fun k => volume_hyperplane _
  have hUne : U.Nonempty := by
    by_contra h
    have hsub : Ω ⊆ ⋃ k, hyperplane (S.lim k) := by
      intro x hx
      by_contra hx'
      refine h ⟨x, hx, mem_iInter.2 fun k hk => hx' (mem_iUnion.2 ⟨k, hk⟩)⟩
    exact (hΩ.measure_pos volume hne).ne' (measure_mono_null hsub hnull)
  have key : ∀ D ⊆ U, IsCompact D → (interior D).Nonempty →
      ∃ L : Aff d, Tendsto S.ℓ atTop (𝓝 L) ∧ u =ᵐ[volume.restrict D]
        fun x => (∑ k ∈ S.meeting, A k * relu (z (S.lim k) x)) + L.eval x := by
    intro D hDU hD hDi
    have hDΩ : D ⊆ Ω := hDU.trans inter_subset_left
    have hDH : ∀ k, Disjoint D (hyperplane (S.lim k)) := fun k =>
      Set.disjoint_left.2 fun x hx => mem_iInter.1 (hDU hx).2 k
    refine limit_on_compact D hD hDi (fun n => (net (S.sub n)).eval)
      (fun n x => ∑ k, S.v k n x) u _ S.ℓ (hui.integrableOn_compact_subset hDΩ hD)
      (fun n => ?_) ((hu D hDΩ hD).comp S.sub_mono.tendsto_atTop)
      (cluster_sum_tendstoUniformlyOn S A hA D hDΩ hD hDH)
      (Eventually.of_forall fun n x hx => S.decomp n x (hDΩ hx))
    unfold Clustering.v relu z Aff.eval
    fun_prop
  -- one ball fixes the limit of ℓ_n
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx₀)
  have hint : ∀ (x : E d) {s : ℝ}, 0 < s → (interior (closedBall x s)).Nonempty :=
    fun x s hs => ⟨x, ball_subset_interior_closedBall (mem_ball_self hs)⟩
  obtain ⟨L, hL, -⟩ := key _ hrU (isCompact_closedBall _ _) (hint x₀ hr)
  refine ⟨L, hL, ?_⟩
  have hUae : u =ᵐ[volume.restrict U]
      fun x => (∑ k ∈ S.meeting, A k * relu (z (S.lim k) x)) + L.eval x := by
    refine (ae_restrict_iff' hUo.measurableSet).2 ?_
    have hloc : ∀ x ∈ U, ∃ V ∈ 𝓝[U] x, ∀ᵐ y ∂volume, y ∈ V → y ∈ U →
        u y = (∑ k ∈ S.meeting, A k * relu (z (S.lim k) y)) + L.eval y := by
      intro x hx
      obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx)
      obtain ⟨L', hL', hae⟩ := key _ hsU (isCompact_closedBall _ _) (hint x hs)
      obtain rfl := tendsto_nhds_unique hL' hL
      refine ⟨closedBall x s, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hs), ?_⟩
      filter_upwards [(ae_restrict_iff' measurableSet_closedBall).1 hae] with y hy h1 _
      exact hy h1
    choose! V hV hVae using hloc
    obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hV
    have := (ae_ball_iff htc).2 fun x hx => hVae x (htU hx)
    filter_upwards [this] with y hy hyU
    obtain ⟨x, hxt, hyV⟩ := mem_iUnion₂.1 (hcov hyU)
    exact hy x hxt hyV hyU
  -- U has full measure in Ω
  have hUΩ : U =ᵐ[volume] Ω := by
    have h : ∀ᵐ x : E d, x ∉ ⋃ k, hyperplane (S.lim k) :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h] with x hx
    exact ⟨fun h => h.1, fun h =>
      ⟨h, mem_iInter.2 fun k hk => hx (mem_iUnion.2 ⟨k, hk⟩)⟩⟩
  rwa [Measure.restrict_congr_set hUΩ] at hUae

/-! ## §6. Theorem 1.1 -/

/-- Neuron counting, including (2.2). -/
lemma memNN_of_representation [NeZero d] (Ω : Set (E d))
    (hΩb : Bornology.IsBounded Ω) (u : E d → ℝ) {ι : Type*} (s : Finset ι)
    (A : ι → ℝ) (θ : ι → Param d) (L : Aff d)
    (h : u =ᵐ[volume.restrict Ω]
      fun x => (∑ k ∈ s, A k * relu (z (θ k) x)) + L.eval x)
    (hcard : s.card < N ∨ s.card ≤ N ∧ L.1 = 0) :
    MemNN N Ω u := by
  sorry

/-- Theorem 1.1, first statement.  (N = 0 needs no separate hypothesis.) -/
theorem memNN_of_tendsto_L1Loc [NeZero d] (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, MemNN N Ω (un n))
    (hconv : TendstoL1Loc Ω un u) (hu : MemW11Loc Ω u) :
    MemNN N Ω u := by
  choose net hnet using hun
  have hconv' : TendstoL1Loc Ω (fun n => (net n).eval) u := by
    intro K hKΩ hK
    refine (hconv K hKΩ hK).congr fun n => eLpNorm_congr_ae ?_
    exact Filter.EventuallyEq.sub (ae_restrict_of_ae_restrict_of_subset hKΩ (hnet n))
      EventuallyEq.rfl
  obtain ⟨S, hS⟩ := exists_clustering Ω hΩb hΩc net
  have hA' := fun k hk => tendsto_P hΩ S u hconv' hu k hk
  choose! A hA using hA'
  obtain ⟨G, hG⟩ := hu
  obtain ⟨L, hL, hrep⟩ :=
    limit_representation hΩ hΩc.nonempty S u hconv' hG.locInt A hA
  refine memNN_of_representation Ω hΩb u S.meeting A S.lim L hrep ?_
  have hle : S.meeting.card ≤ N := by
    have h1 : S.meeting.card ≤ S.L := by
      simpa using S.meeting.card_le_univ
    have h2 : S.L ≤ N := by
      -- the clusters are disjoint non-empty subsets of Fin N
      choose f hf using S.C_nonempty
      have : Function.Injective f := fun j k hjk => by
        by_contra hne
        exact Finset.disjoint_left.1 (S.C_disjoint hne) (hf j) (hjk ▸ hf k)
      simpa using Fintype.card_le_of_injective f this
    exact h1.trans h2
  rcases hle.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h.le, ?_⟩
    have h0 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 (0 : E d)) := by
      simp only [hS h]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ((continuous_fst.tendsto L).comp hL) h0

/-- Weak (weak-∗) convergence in W^{1,p} gives L¹_loc convergence.
Banach–Steinhaus + Rellich–Kondrachov + subsequence principle. -/
lemma tendstoL1Loc_of_weak (p q : ℝ≥0∞) [p.HolderConjugate q]
    (Ω : Set (E d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (un : ℕ → E d → ℝ) (Gn : ℕ → E d → E d) (u : E d → ℝ) (G : E d → E d)
    (h : WeakTendstoW1p p q Ω un Gn u G) : TendstoL1Loc Ω un u := by
  sorry

/-- Theorem 1.1, second statement (1 ≤ p ≤ ∞). -/
theorem memNN_of_weak_tendsto [NeZero d] (p q : ℝ≥0∞) [p.HolderConjugate q]
    (Ω : Set (E d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (Gn : ℕ → E d → E d) (u : E d → ℝ) (G : E d → E d)
    (hun : ∀ n, MemNN N Ω (un n)) (h : WeakTendstoW1p p q Ω un Gn u G) :
    MemNN N Ω u :=
  memNN_of_tendsto_L1Loc Ω hΩ hΩb hΩc un u hun
    (tendstoL1Loc_of_weak p q Ω hΩ hΩb un Gn u G h) ⟨G, h.mem_lim.grad⟩

/-! ## §6'. Consequences -/

/-- Networks are Lipschitz, hence in every W^{1,p} of a bounded set. -/
lemma net_memW1p (Ω : Set (E d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (net : Net d N) : ∃ G, MemW1p p Ω net.eval G := by
  sorry

/-- Corollary 6.1.  `En u G` is E at the class with values u and gradient G. -/
theorem exists_minimiser [NeZero d] (hN : 1 ≤ N) (p q : ℝ≥0∞) [p.HolderConjugate q]
    (hp : 1 < p) (Ω : Set (E d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω)
    (En : (E d → ℝ) → (E d → E d) → EReal)
    (hbot : ∀ u G, En u G ≠ ⊥)
    (hcongr : ∀ u u' G G', u =ᵐ[volume.restrict Ω] u' →
      G =ᵐ[volume.restrict Ω] G' → En u G = En u' G')
    (hcoer : ∀ M : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u G, MemW1p p Ω u G → En u G ≤ M →
      eLpNorm u p (volume.restrict Ω) + eLpNorm G p (volume.restrict Ω) ≤ C)
    (hlsc : ∀ un Gn u G, WeakTendstoW1p p q Ω un Gn u G →
      En u G ≤ liminf (fun n => En (un n) (Gn n)) atTop) :
    ∃ u G, MemNN N Ω u ∧ MemW1p p Ω u G ∧
      ∀ v H, MemNN N Ω v → MemW1p p Ω v H → En u G ≤ En v H := by
  sorry

/-- Corollary 6.2. -/
theorem memNN_hard_constraint [NeZero d] (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (φ : E d → ℝ) (hφ : LocallyLipschitzOn Ω φ) (hpos : ∀ x ∈ Ω, 0 < φ x)
    (vn : ℕ → E d → ℝ) (hvn : ∀ n, MemNN N Ω (vn n)) (u : E d → ℝ)
    (hconv : TendstoL1Loc Ω (fun n x => φ x * vn n x) u) (hu : MemW11Loc Ω u) :
    ∃ v, MemNN N Ω v ∧ u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

/-! ## §7. The paper's claim (5.2) is false

d = 1, Ω = (-1, 1), N = 3.  With m = n + 1,
  u_n = m^{3/2} (σ(x + 1/m) - 2 σ(x) + σ(x - 1/m))
is a hat of height √m and width 2/m.  The three neurons form one cluster at
x = 0, P_n = 0 (so A = 0) and u_n → 0 in L¹, but u_n(0) = √m → ∞. -/

namespace Counterexample

def e : sphere (0 : E 1) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

def h (n : ℕ) : ℝ := 1 / (n + 1)

def amp (n : ℕ) : ℝ := (n + 1) * Real.sqrt (n + 1)

def net (n : ℕ) : Net 1 3 where
  a := ![amp n, -2 * amp n, amp n]
  θ := ![(e, h n), (e, 0), (e, -h n)]
  c := 0

lemma h_pos (n : ℕ) : 0 < h n := by unfold h; positivity

lemma eval_eq (n : ℕ) (x : E 1) :
    (net n).eval x = amp n *
      (relu (z (e, 0) x + h n) - 2 * relu (z (e, 0) x) + relu (z (e, 0) x - h n)) := by
  have h1 : ∀ b : ℝ, z (e, b) x = z (e, 0) x + b := fun b => by
    simp [z, Aff.eval, Param.toAff]
  simp only [Net.eval, net, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [h1 (h n), h1 (-h n), ← sub_eq_add_neg]
  ring

/-- All three limit parameters coincide: a single cluster. -/
lemma tendsto_params (i : Fin 3) :
    Tendsto (fun n => (net n).θ i) atTop (𝓝 (e, 0)) := by
  have h0 : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  fin_cases i
  · exact tendsto_const_nhds.prodMk_nhds h0
  · exact tendsto_const_nhds
  · simpa [net] using tendsto_const_nhds.prodMk_nhds h0.neg

/-- P_n = 0 for every n, so A = 0 in Proposition 4.1. -/
lemma P_eq_zero (n : ℕ) : ∑ i, (net n).a i • ((net n).θ i).toAff = 0 := by
  simp only [net, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Param.toAff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_zero]; module
  · simp only [Prod.snd_zero]; ring

lemma value_at_zero (n : ℕ) : (net n).eval 0 = Real.sqrt (n + 1) := by
  have hz : z (e, 0) (0 : E 1) = 0 := by simp [z, Aff.eval, Param.toAff]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eval_eq, hz]
  simp only [relu, zero_add, zero_sub, max_self, mul_zero, sub_zero,
    max_eq_left (h_pos n).le, max_eq_right (neg_nonpos.2 (h_pos n).le), add_zero]
  unfold amp h
  field_simp

/-- (5.2) fails: no uniform convergence to A σ(z) = 0 on a compact D ⊂ Ω. -/
theorem not_uniform :
    ¬ TendstoUniformlyOn (fun n => (net n).eval) (fun _ => 0) atTop
      (closedBall (0 : E 1) (1 / 2)) := by
  intro H
  have := H.tendsto_at (x := 0) (mem_closedBall_self (by norm_num))
  obtain ⟨n, hn⟩ := (this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  rw [value_at_zero] at hn
  have : (1 : ℝ) ≤ Real.sqrt (n + 1) := Real.one_le_sqrt.2 (by simp)
  linarith

lemma abs_eval_le (n : ℕ) (x : E 1) :
    ‖(net n).eval x‖ ≤ (ball (0 : E 1) (h n)).indicator (fun _ => Real.sqrt (n + 1)) x := by
  have hz : z (e, 0) x = x 0 := by
    simp [z, Aff.eval, Param.toAff, e, EuclideanSpace.inner_single_left]
  have hnorm : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  have hamp : amp n * h n = Real.sqrt (n + 1) := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold amp h; field_simp
  have ha : 0 ≤ amp n := by unfold amp; positivity
  have hp := h_pos n
  -- the hat lies between 0 and h
  have hat : ∀ t : ℝ, 0 ≤ relu (t + h n) - 2 * relu t + relu (t - h n) ∧
      relu (t + h n) - 2 * relu t + relu (t - h n) ≤ h n ∧
      (h n ≤ |t| → relu (t + h n) - 2 * relu t + relu (t - h n) = 0) := by
    intro t
    simp only [relu, max_def]
    split_ifs <;> refine ⟨by linarith, by linarith, fun ht => ?_⟩ <;>
      rcases le_abs.1 ht with h4 | h4 <;> linarith
  obtain ⟨h0, h1, h2⟩ := hat (x 0)
  rw [eval_eq, hz, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha h0)]
  by_cases hx : x ∈ ball (0 : E 1) (h n)
  · rw [indicator_of_mem hx, ← hamp]
    exact mul_le_mul_of_nonneg_left h1 ha
  · rw [indicator_of_notMem hx, h2, mul_zero]
    rwa [mem_ball_zero_iff, not_lt, hnorm] at hx

/-- ... although u_n → 0 in L¹(ℝ), so every hypothesis of the theorem holds. -/
theorem tendsto_L1 (Ω : Set (E 1)) : TendstoL1Loc Ω (fun n => (net n).eval) 0 := by
  intro K _ _
  have hbound : ∀ n : ℕ, eLpNorm ((net n).eval - 0) 1 (volume.restrict K) ≤
      ENNReal.ofReal (Real.sqrt (h n)) * volume (ball (0 : E 1) 1) := by
    intro n
    rw [sub_zero]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hm : Continuous (net n).eval := by
      unfold Net.eval relu z Aff.eval; fun_prop
    refine (eLpNorm_mono_real hm.aestronglyMeasurable (abs_eval_le n)).trans ?_
    rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
      Measure.addHaar_ball_of_pos (volume : Measure (E 1)) (0 : E 1) (h_pos n)]
    simp only [finrank_euclideanSpace, Fintype.card_fin, pow_one, ENNReal.toReal_one,
      div_one, ENNReal.rpow_one]
    rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine le_of_eq (congrArg (fun t => ENNReal.ofReal t * _) ?_)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hs : Real.sqrt (n + 1) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
    unfold h
    rw [one_div, Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt hn.le]
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (h n)) * volume (ball (0 : E 1) 1))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => Real.sqrt (h n)) atTop (𝓝 0) := by
      simpa [h] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0)
      (b := volume (ball (0 : E 1) 1)) (Or.inr measure_ball_lt_top.ne)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hbound

end Counterexample

#print axioms Counterexample.not_uniform
#print axioms Counterexample.tendsto_L1
#print axioms memNN_of_tendsto_L1Loc

end ReLUClosed
