import Mathlib

/-!
Skeleton for "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".
`sorry` = still to be proved.  The only `axiom` is Rellich–Kondrachov on a ball.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ShallowReLU

variable {d N : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## §1  Definitions -/

def relu (t : ℝ) : ℝ := max t 0

/-- θ = (w, b) with |w| = 1.  `-θ`, the topology and compactness come from Mathlib. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- Affine functions `x ↦ ⟪v, x⟫ + q`, as their coefficients (the space `A` of the paper). -/
abbrev Aff (d : ℕ) := E d × ℝ

def Aff.eval (p : Aff d) (x : E d) : ℝ := ⟪p.1, x⟫ + p.2

def Param.toAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def z (θ : Param d) (x : E d) : ℝ := θ.toAff.eval x

def hyperplane (θ : Param d) : Set (E d) := {x | z θ x = 0}

structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval (ν : Net d N) (x : E d) : ℝ := ∑ i, ν.a i * relu (z (ν.θ i) x) + ν.c

/-- `NN Ω N`: functions agreeing a.e. on `Ω` with a network of width `N`. -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ ν : Net d N, u =ᵐ[volume.restrict Ω] ν.eval}

def TendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ D ⊆ Ω, IsCompact D →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict D)) atTop (𝓝 0)

/-- `g` is the weak derivative of `f` on `Ω` in direction `v`. -/
def HasWeakDirDeriv (Ω : Set (E d)) (v : E d) (f g : E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x v = - ∫ x, g x * φ x

def MemW11loc (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧
    ∀ v : E d, ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakDirDeriv Ω v f g

/-- `f ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
structure MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) (G : Fin d → E d → ℝ) : Prop where
  memLp : MemLp f p (volume.restrict Ω)
  memLp_grad : ∀ i, MemLp (G i) p (volume.restrict Ω)
  weak : ∀ i, HasWeakDirDeriv Ω (EuclideanSpace.single i 1) f (G i)

/-- Tested against the conjugate exponent: weak convergence in `L^p` if `p < ∞`,
weak-* convergence if `p = ∞`. -/
def WeakTendstoLp (Ω : Set (E d)) (p : ℝ≥0∞) (fn : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, fn n x * h x) atTop (𝓝 (∫ x in Ω, f x * h x))

/-! ## Standard result not in Mathlib -/

axiom rellich_kondrachov_ball (c : E d) (r : ℝ) (hr : 0 < r)
    (f : ℕ → E d → ℝ) (G : ℕ → Fin d → E d → ℝ)
    (hW : ∀ n, MemW1p (ball c r) 1 (f n) (G n)) (C : ℝ≥0)
    (hf : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball c r)) ≤ C)
    (hG : ∀ n i, eLpNorm (G n i) 1 (volume.restrict (ball c r)) ≤ C) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : E d → ℝ, MemLp g 1 (volume.restrict (ball c r)) ∧
      Tendsto (fun n => eLpNorm (f (s n) - g) 1 (volume.restrict (ball c r))) atTop (𝓝 0)

/-! ## §2  Preliminaries -/

/-- (2.1) -/
lemma relu_flip (a : ℝ) (θ : Param d) (x : E d) :
    a * relu (z θ x) = a * relu (z (-θ) x) + a * z θ x := by
  have h : z (-θ) x = - z θ x := by
    simp [z, Param.toAff, Aff.eval, inner_neg_left]; ring
  have key : ∀ t : ℝ, max t 0 = max (-t) 0 + t := fun t => by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.2 ht)]; ring
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.2 ht)]; ring
  rw [h, relu, relu, key (z θ x)]; ring

lemma hyperplane_eq_iff [NeZero d] (θ θ' : Param d) :
    hyperplane θ = hyperplane θ' ↔ θ' = θ ∨ θ' = -θ := by sorry

lemma abs_offset_le {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) (θ : Param d)
    (h : (hyperplane θ ∩ Ω).Nonempty) : |θ.2| ≤ ρ := by sorry

lemma const_sign_of_disjoint {Ω : Set (E d)} (hΩ : IsPreconnected Ω) (θ : Param d)
    (h : Disjoint (hyperplane θ) Ω) : (∀ x ∈ Ω, z θ x < 0) ∨ (∀ x ∈ Ω, 0 < z θ x) := by sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {D : Set (E d)} (hD : IsCompact D) (hint : (interior D).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict D))
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict D)) atTop (𝓝 0)) :
    ∃ l : Aff d, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict D] l.eval := by sorry

/-- Parametrisation of the hyperplane of `θ` by `wᗮ`. -/
def plane (θ : Param d) (y : (ℝ ∙ (θ.1 : E d))ᗮ) : E d := (-θ.2) • (θ.1 : E d) + (y : E d)

/-- Fubini + FTC in direction `w`.  Replaces the surface integral in Lemma 2.2. -/
lemma integral_halfspace_dirDeriv (θ : Param d) (F : E d → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ∫ x in {x | 0 < z θ x}, fderiv ℝ F x (θ.1 : E d) = - ∫ y, F (plane θ y) := by sorry

/-- (2.3) together with the cut-off limit `m → ∞`. -/
lemma integral_plane_eq_zero (θ : Param d) (c : E d) (r : ℝ) (q : Aff d)
    (h : MemW11loc (ball c r) ({x | 0 < z θ x}.indicator q.eval))
    (ψ : E d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball c r) :
    ∫ y, q.eval (plane θ y) * ψ (plane θ y) = 0 := by sorry

/-- Lemma 2.2 -/
lemma eq_smul_of_jump_memW11 (θ : Param d) (c : E d) (r : ℝ)
    (hmeet : (hyperplane θ ∩ ball c r).Nonempty) (q : Aff d)
    (h : MemW11loc (ball c r) ({x | 0 < z θ x}.indicator q.eval)) :
    ∃ A : ℝ, q = A • θ.toAff := by sorry

/-! ## §3  Sorting the neurons -/

def cluster (a : Fin N → ℝ) (θ : Fin N → Param d) (C : Finset (Fin N)) (x : E d) : ℝ :=
  ∑ i ∈ C, a i * relu (z (θ i) x)

/-- `P_{k,n}` of (4.1). -/
def clusterAff (a : Fin N → ℝ) (θ : Fin N → Param d) (C : Finset (Fin N)) : Aff d :=
  ∑ i ∈ C, a i • (θ i).toAff

/-- The output of Proposition 3.1 without (i), (ii). -/
structure Decomp (Ω : Set (E d)) (ν : ℕ → Net d N) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  lim : Fin L → Param d
  hyp_injective : Function.Injective fun k => hyperplane (lim k)
  θ : ℕ → Fin N → Param d
  ℓ : ℕ → Aff d
  eq_on : ∀ n, ∀ x ∈ Ω,
    (ν n).eval x = ∑ k, cluster (ν n).a (θ n) (C k) x + (ℓ n).eval x
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (lim k))

open Classical in
/-- The index set `K` of the paper. -/
def Decomp.active {Ω : Set (E d)} {ν : ℕ → Net d N} (P : Decomp Ω ν) : Finset (Fin P.L) :=
  Finset.univ.filter fun k => (hyperplane (P.lim k) ∩ Ω).Nonempty

structure Clustering (Ω : Set (E d)) (ν : ℕ → Net d N) extends Decomp Ω ν where
  /-- Proposition 3.1(i) -/
  vanish : ∀ k ∉ toDecomp.active, ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, cluster (ν n).a (θ n) (C k) x = 0
  /-- Proposition 3.1(ii) -/
  const : toDecomp.active.card = N → ∀ n, (ℓ n).1 = 0

/-- Proposition 3.1 -/
theorem exists_clustering [NeZero d] {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (ν : ℕ → Net d N) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Clustering Ω (ν ∘ s)) := by sorry

lemma Decomp.card_active_le {Ω : Set (E d)} {ν : ℕ → Net d N} (P : Decomp Ω ν) :
    P.active.card ≤ N := by
  have hL : P.L ≤ N := by
    choose f hf using P.C_nonempty
    have : Function.Injective f := fun j k h => by
      by_contra hjk
      exact Finset.disjoint_left.1 (P.C_disjoint hjk) (hf j) (h ▸ hf k)
    simpa using Fintype.card_le_of_injective f this
  exact (Finset.card_le_univ _).trans (by simpa using hL)

/-! ## §4  The affine function produced by a cluster -/

lemma exists_isolating_ball [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) {ν : ℕ → Net d N}
    (P : Decomp Ω ν) {k} (hk : k ∈ P.active) :
    ∃ x₀ ∈ hyperplane (P.lim k), ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyperplane (P.lim j)) := by sorry

/-- (4.2) -/
lemma local_form {Ω : Set (E d)} {ν : ℕ → Net d N} (P : Decomp Ω ν) {u : E d → ℝ}
    (hu : LocallyIntegrableOn u Ω) (hlim : TendstoL1loc Ω (fun n => (ν n).eval) u)
    (k : Fin P.L) (x₀ : E d) (hx₀ : x₀ ∈ hyperplane (P.lim k)) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall x₀ r ⊆ Ω)
    (hiso : ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyperplane (P.lim j))) :
    ∃ m q : Aff d,
      Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => m.eval x + {x | 0 < z (P.lim k) x}.indicator q.eval x := by sorry

/-- Proposition 4.1 -/
theorem cluster_limit [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) {ν : ℕ → Net d N}
    (P : Decomp Ω ν) {u : E d → ℝ} (hu : MemW11loc Ω u)
    (hlim : TendstoL1loc Ω (fun n => (ν n).eval) u) {k} (hk : k ∈ P.active) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop
      (𝓝 (A • (P.lim k).toAff)) := by sorry

/-! ## §5  Passage to the limit -/

/-- (5.2) -/
lemma cluster_tendstoUniformlyOn {Ω : Set (E d)} {ν : ℕ → Net d N} (P : Decomp Ω ν)
    (k : Fin P.L) (A : ℝ)
    (hA : Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop (𝓝 (A • (P.lim k).toAff)))
    (D : Set (E d)) (hD : IsCompact D) (ε : ℝ) (hε : 0 < ε) :
    TendstoUniformlyOn (fun n => cluster (ν n).a (P.θ n) (P.C k))
      (fun x => A * relu (z (P.lim k) x)) atTop (D ∩ {x | ε ≤ |z (P.lim k) x|}) := by sorry

/-- Proposition 5.1 -/
theorem limit_representation [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {ν : ℕ → Net d N} (P : Clustering Ω ν) {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hlim : TendstoL1loc Ω (fun n => (ν n).eval) u) (A : Fin P.L → ℝ)
    (hA : ∀ k ∈ P.toDecomp.active,
      Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop (𝓝 (A k • (P.lim k).toAff))) :
    ∃ l : Aff d, Tendsto P.ℓ atTop (𝓝 l) ∧ u =ᵐ[volume.restrict Ω]
      fun x => ∑ k ∈ P.toDecomp.active, A k * relu (z (P.lim k) x) + l.eval x := by sorry

/-! ## Neuron count and Theorem 1.1, first statement -/

/-- A network indexed by any type of size `≤ N`, plus a constant, has width `N`. -/
lemma exists_net_of_card_le [NeZero d] {ι : Type*} [Fintype ι] (h : Fintype.card ι ≤ N)
    (a : ι → ℝ) (θ : ι → Param d) (c : ℝ) :
    ∃ ν : Net d N, ∀ x, ν.eval x = ∑ i, a i * relu (z (θ i) x) + c := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  let θ₀ : Param d := (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  refine ⟨⟨Function.extend e a 0, Function.extend e θ fun _ => θ₀, c⟩, fun x => ?_⟩
  simp only [Net.eval]
  congr 1
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · have : ¬ ∃ i, e i = j := hj
    simp [Function.extend_apply' _ _ _ this]
  · simp [e.injective.extend_apply]

/-- (2.2) and the count at the end of §5. -/
lemma mem_NN_of_representation [NeZero d] {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {ι : Type*} (S : Finset ι) (hS : S.card ≤ N)
    (A : ι → ℝ) (θ : ι → Param d) (l : Aff d) (hl : S.card = N → l.1 = 0) :
    (fun x => ∑ k ∈ S, A k * relu (z (θ k) x) + l.eval x) ∈ NN Ω N := by
  by_cases h0 : l.1 = 0
  · obtain ⟨ν, hν⟩ := exists_net_of_card_le (ι := S) (N := N) (by simpa using hS)
      (fun k => A k) (fun k => θ k) l.2
    refine ⟨ν, .of_forall fun x => ?_⟩
    simp only [hν, Aff.eval, h0, inner_zero_left, zero_add]
    rw [← Finset.sum_coe_sort S]
  · have hlt : S.card < N := lt_of_le_of_ne hS (mt hl h0)
    obtain ⟨ρ, hρ⟩ := hb.exists_norm_le
    have hn : ‖l.1‖ ≠ 0 := norm_ne_zero_iff.2 h0
    let θ' : Param d := (⟨‖l.1‖⁻¹ • l.1, by simp [norm_smul, hn]⟩, ρ)
    obtain ⟨ν, hν⟩ := exists_net_of_card_le (ι := Option S) (N := N) (by simp; omega)
      (fun o => o.elim ‖l.1‖ fun k => A k) (fun o => o.elim θ' fun k => θ k)
      (l.2 - ‖l.1‖ * ρ)
    refine ⟨ν, (ae_restrict_iff' hΩ).2 (.of_forall fun x hx => ?_)⟩
    have hz : z θ' x = ‖l.1‖⁻¹ * ⟪l.1, x⟫ + ρ := by
      simp [z, θ', Param.toAff, Aff.eval, real_inner_smul_left]
    have hpos : 0 ≤ z θ' x := by
      have h1 : |⟪l.1, x⟫| ≤ ‖l.1‖ * ρ :=
        (abs_real_inner_le_norm _ _).trans (by gcongr; exact hρ x hx)
      have h2 : ‖l.1‖⁻¹ * -(‖l.1‖ * ρ) ≤ ‖l.1‖⁻¹ * ⟪l.1, x⟫ :=
        mul_le_mul_of_nonneg_left (abs_le.1 h1).1 (by positivity)
      rw [mul_neg, inv_mul_cancel_left₀ hn] at h2
      linarith
    have hr : ‖l.1‖ * relu (z θ' x) = ⟪l.1, x⟫ + ‖l.1‖ * ρ := by
      rw [relu, max_eq_left hpos, hz, mul_add, mul_inv_cancel_left₀ hn]
    rw [hν, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [hr, ← Finset.sum_coe_sort S, Aff.eval]
    ring

/-- **Theorem 1.1**, first statement. -/
theorem NN_closed_L1loc [NeZero d] {Ω : Set (E d)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N)
    (hlim : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) : u ∈ NN Ω N := by
  choose ν hν using hun
  obtain ⟨s, hs, ⟨P⟩⟩ := exists_clustering hb hc ν
  have hlim' : TendstoL1loc Ω (fun n => ((ν ∘ s) n).eval) u := fun D hD hDc => by
    refine ((hlim D hD hDc).comp hs.tendsto_atTop).congr fun n => ?_
    exact eLpNorm_congr_ae
      (((hν (s n)).filter_mono (ae_mono (Measure.restrict_mono hD le_rfl))).sub .rfl)
  have hA : ∀ k, ∃ A : ℝ, k ∈ P.toDecomp.active →
      Tendsto (fun n => clusterAff ((ν ∘ s) n).a (P.θ n) (P.C k)) atTop
        (𝓝 (A • (P.lim k).toAff)) := fun k => by
    by_cases hk : k ∈ P.toDecomp.active
    · obtain ⟨A, h⟩ := cluster_limit ho P.toDecomp hu hlim' hk
      exact ⟨A, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA
  obtain ⟨l, hl, hrep⟩ := limit_representation ho hc.nonempty P hu.1 hlim' A hA
  have hconst : P.toDecomp.active.card = N → l.1 = 0 := fun h =>
    tendsto_nhds_unique ((continuous_fst.tendsto l).comp hl)
      (tendsto_const_nhds.congr fun n => (P.const h n).symm)
  obtain ⟨μ, hμ⟩ := mem_NN_of_representation ho.measurableSet hb P.toDecomp.active
    P.toDecomp.card_active_le A P.lim l hconst
  exact ⟨μ, hrep.trans hμ⟩

/-! ## Theorem 1.1, "in particular" -/

/-- Uniform boundedness principle. -/
lemma bounded_L1_of_weak {Ω B : Set (E d)} (hB : B ⊆ Ω) (hBm : MeasurableSet B)
    (hBfin : volume B ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) (fn : ℕ → E d → ℝ) (f : E d → ℝ)
    (hmem : ∀ n, MemLp (fn n) p (volume.restrict Ω)) (h : WeakTendstoLp Ω p fn f) :
    ∃ C : ℝ≥0, ∀ n, eLpNorm (fn n) 1 (volume.restrict B) ≤ C := by sorry

/-- Identification of the strong limit with the weak limit. -/
lemma ae_eq_of_weak_of_strong {Ω B : Set (E d)} (hB : B ⊆ Ω) (hBo : IsOpen B)
    (hBfin : volume B ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) (fn : ℕ → E d → ℝ) (f g : E d → ℝ)
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp g 1 (volume.restrict B))
    (hmem : ∀ n, MemLp (fn n) p (volume.restrict Ω))
    (hw : WeakTendstoLp Ω p fn f)
    (hs : Tendsto (fun n => eLpNorm (fn n - g) 1 (volume.restrict B)) atTop (𝓝 0)) :
    g =ᵐ[volume.restrict B] f := by sorry

lemma MemW1p.restrict_ball {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {f G}
    (h : MemW1p Ω p f G) {c r} (hB : ball c r ⊆ Ω) : MemW1p (ball c r) 1 f G := by sorry

lemma tendstoL1loc_of_balls {Ω : Set (E d)} (ho : IsOpen Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (un n - u) (volume.restrict Ω))
    (h : ∀ c r, 0 < r → closedBall c r ⊆ Ω →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball c r))) atTop (𝓝 0)) :
    TendstoL1loc Ω un u := by sorry

lemma MemW1p.memW11loc {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {f G}
    (h : MemW1p Ω p f G) : MemW11loc Ω f := by sorry

lemma tendstoL1loc_of_weak {Ω : Set (E d)} (ho : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (Gn : ℕ → Fin d → E d → ℝ) (G : Fin d → E d → ℝ)
    (hun : ∀ n, MemW1p Ω p (un n) (Gn n)) (hu : MemW1p Ω p u G)
    (hw : WeakTendstoLp Ω p un u) (hwG : ∀ i, WeakTendstoLp Ω p (fun n => Gn n i) (G i)) :
    TendstoL1loc Ω un u := by
  refine tendstoL1loc_of_balls ho un u
    (fun n => (hun n).memLp.aestronglyMeasurable.sub hu.memLp.aestronglyMeasurable)
    fun c r hr hcl => ?_
  have hB : ball c r ⊆ Ω := ball_subset_closedBall.trans hcl
  have hfin : volume (ball c r) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨C₀, h₀⟩ := bounded_L1_of_weak hB measurableSet_ball hfin hp un u
    (fun n => (hun n).memLp) hw
  have h₁ := fun i => bounded_L1_of_weak hB measurableSet_ball hfin hp (fun n => Gn n i) (G i)
    (fun n => (hun n).memLp_grad i) (hwG i)
  choose C₁ h₁ using h₁
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨s, hs, g, hg, hlim⟩ := rellich_kondrachov_ball c r hr (fun n => un (ns n))
    (fun n => Gn (ns n)) (fun n => (hun _).restrict_ball hp hB) (C₀ + ∑ i, C₁ i)
    (fun n => (h₀ _).trans (by exact_mod_cast le_self_add))
    (fun n i => (h₁ i _).trans (by
      exact_mod_cast le_add_left (Finset.single_le_sum (f := C₁) (fun _ _ => zero_le) (Finset.mem_univ i))))
  refine ⟨s, ?_⟩
  have hsub : Tendsto (fun n => ns (s n)) atTop atTop := hns.comp hs.tendsto_atTop
  have hgu : g =ᵐ[volume.restrict (ball c r)] u :=
    ae_eq_of_weak_of_strong hB isOpen_ball hfin hp (fun n => un (ns (s n))) u g hu.memLp hg
      (fun n => (hun _).memLp) (fun q hq h hh => (hw q hq h hh).comp hsub) hlim
  exact hlim.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub hgu)

/-- **Theorem 1.1**, second statement (`p < ∞`: weak; `p = ∞`: weak-*). -/
theorem NN_weakly_closed [NeZero d] {Ω : Set (E d)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (Gn : ℕ → Fin d → E d → ℝ) (G : Fin d → E d → ℝ)
    (hNN : ∀ n, un n ∈ NN Ω N) (hun : ∀ n, MemW1p Ω p (un n) (Gn n)) (hu : MemW1p Ω p u G)
    (hw : WeakTendstoLp Ω p un u) (hwG : ∀ i, WeakTendstoLp Ω p (fun n => Gn n i) (G i)) :
    u ∈ NN Ω N :=
  NN_closed_L1loc ho hb hc un u hNN
    (tendstoL1loc_of_weak ho hp un u Gn G hun hu hw hwG) (hu.memW11loc hp)

/-! ## The gap in the paper's proof of Proposition 3.1(i) -/

/-- The paper claims: `z_θ < 0` on `Ω` and `θ_n → θ` force `z_{θ_n} < 0` on all of `Ω` for
large `n`.  False: `Ω = (-1,0)`, `z_θn x = x + 1/(n+1)`. -/
example (n : ℕ) : ∃ x ∈ Ioo (-1 : ℝ) 0, ¬ x + 1 / (n + 2 : ℝ) < 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h2 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
  exact ⟨-(1 / (n + 2 : ℝ)), ⟨by linarith, by linarith⟩, by simp⟩

/-- The statement actually needed, on compact sets. -/
lemma eventually_neg_on_compact {D : Set (E d)} (hD : IsCompact D) (θ : ℕ → Param d)
    (θ₀ : Param d) (h : Tendsto θ atTop (𝓝 θ₀)) (hneg : ∀ x ∈ D, z θ₀ x < 0) :
    ∀ᶠ n in atTop, ∀ x ∈ D, z (θ n) x < 0 := by
  refine h.eventually (p := fun θ => ∀ x ∈ D, z θ x < 0)
    (hD.eventually_forall_of_forall_eventually fun x hx => ?_)
  have cont : Continuous fun p : Param d × E d => z p.1 p.2 := by
    unfold z Aff.eval Param.toAff; fun_prop
  exact cont.continuousAt.eventually_lt continuousAt_const (hneg x hx)

end ShallowReLU

#print axioms ShallowReLU.NN_weakly_closed
#print axioms ShallowReLU.mem_NN_of_representation
#print axioms ShallowReLU.eventually_neg_on_compact
