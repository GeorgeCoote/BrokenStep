import Mathlib

/-!
Blueprint for Theorem 1.1 of "Weak closedness of shallow ReLU networks of fixed width
in Sobolev spaces".  Every `sorry` is a proof obligation; the only `axiom` is
Rellich–Kondrachov.
-/

open MeasureTheory Metric Filter Set Bornology
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ShallowReLU

variable {d N : ℕ}

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `θ = (w, b)` with `‖w‖ = 1`. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- The space `𝒜` of affine functions, stored as coefficients `(v, q)`. -/
abbrev Aff (d : ℕ) := E d × ℝ

def aff (l : Aff d) (x : E d) : ℝ := ⟪l.1, x⟫ + l.2

def toAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def zed (θ : Param d) (x : E d) : ℝ := aff (toAff θ) x

def relu (t : ℝ) : ℝ := max t 0

def Meets (Ω : Set (E d)) (θ : Param d) : Prop := ∃ x ∈ Ω, zed θ x = 0

def netFun (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  (∑ i, a i * relu (zed (θ i) x)) + c

/-- `𝒩_N` on `Ω`, closed under a.e. equality. -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ), u =ᵐ[volume.restrict Ω] netFun a θ c}

def TendstoL1On (s : Set (E d)) (f : ℕ → E d → ℝ) (g : E d → ℝ) : Prop :=
  Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict s)) atTop (𝓝 0)

def TendstoL1Loc (Ω : Set (E d)) (f : ℕ → E d → ℝ) (g : E d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω → TendstoL1On K f g

/-- `G` is the weak gradient of `u` on `Ω`, with `u, G ∈ L¹_loc(Ω)`. -/
structure HasWeakGradient (Ω : Set (E d)) (u : E d → ℝ) (G : E d → E d) : Prop where
  locInt : LocallyIntegrableOn u Ω
  locInt_grad : LocallyIntegrableOn G Ω
  ibp : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪G x, v⟫ * φ x

def MemW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ G, HasWeakGradient Ω u G

structure MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (G : E d → E d) : Prop where
  grad : HasWeakGradient Ω u G
  memLp : MemLp u p (volume.restrict Ω)
  memLp_grad : MemLp G p (volume.restrict Ω)

/-- Weak (`p < ∞`) and weak-∗ (`p = ∞`) convergence in `W^{1,p}(Ω)`, tested against `L^q`,
where `q` is the conjugate exponent. -/
structure TendstoWeakW1p (Ω : Set (E d)) (p q : ℝ≥0∞)
    (un : ℕ → E d → ℝ) (Gn : ℕ → E d → E d) (u : E d → ℝ) (G : E d → E d) : Prop where
  mem : ∀ n, MemW1p Ω p (un n) (Gn n)
  mem_lim : MemW1p Ω p u G
  tendsto_fun : ∀ g : E d → ℝ, MemLp g q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x))
  tendsto_grad : ∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪Gn n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪G x, h x⟫))

/-! ## 1. Literature axiom -/

/-- Rellich–Kondrachov, `W^{1,1}(B) ⊂⊂ L¹(B)` on a ball
(Adams–Fournier, Sobolev Spaces, Theorem 6.3). Not in Mathlib. -/
axiom rellich_kondrachov_ball (x₀ : E d) {r : ℝ} (hr : 0 < r)
    (f : ℕ → E d → ℝ) (G : ℕ → E d → E d)
    (hG : ∀ n, HasWeakGradient (ball x₀ r) (f n) (G n)) (C : ℝ≥0)
    (hf : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball x₀ r)) ≤ C)
    (hGC : ∀ n, eLpNorm (G n) 1 (volume.restrict (ball x₀ r)) ≤ C) :
    ∃ (g : E d → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g 1 (volume.restrict (ball x₀ r)) ∧
      TendstoL1On (ball x₀ r) (fun k => f (φ k)) g

/-! ## 2. Preliminaries -/

/-- (2.1) -/
lemma relu_flip (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), zero_add]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), neg_add_cancel]

lemma zed_neg (θ : Param d) (x : E d) : zed (-θ) x = -zed θ x := by
  simp [zed, aff, toAff, inner_neg_left]; ring

/-- Lemma 2.1 -/
lemma affine_limit {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → Aff d) {g : E d → ℝ} (hg : MemLp g 1 (volume.restrict K))
    (h : TendstoL1On K (fun n => aff (l n)) g) :
    ∃ l₀, Tendsto l atTop (𝓝 l₀) ∧ g =ᵐ[volume.restrict K] aff l₀ := by
  sorry

/-- Lemma 2.2 (the hypothesis `W^{1,1}(B)` is weakened to `W^{1,1}_loc(B)`). -/
lemma no_jump {x₀ : E d} {r : ℝ} (θ : Param d) (hθ : Meets (ball x₀ r) θ) (q : Aff d)
    (h : MemW11loc (ball x₀ r) ({x | 0 < zed θ x}.indicator (aff q))) :
    ∃ A : ℝ, q = A • toAff θ := by
  sorry

lemma MemW11loc.mono {Ω Ω' : Set (E d)} {u : E d → ℝ} (h : MemW11loc Ω u) (hs : Ω' ⊆ Ω) :
    MemW11loc Ω' u := by
  sorry

lemma MemW11loc.congr_ae {Ω : Set (E d)} {u u' : E d → ℝ} (h : MemW11loc Ω u)
    (he : u =ᵐ[volume.restrict Ω] u') : MemW11loc Ω u' := by
  sorry

lemma MemW11loc.sub_aff {Ω : Set (E d)} {u : E d → ℝ} (h : MemW11loc Ω u) (m : Aff d) :
    MemW11loc Ω (fun x => u x - aff m x) := by
  sorry

/-- A limit of negative affine arguments is eventually negative, uniformly on compacta. -/
lemma eventually_neg {K : Set (E d)} (hK : IsCompact K) {θn : ℕ → Param d} {θ : Param d}
    (h : Tendsto θn atTop (𝓝 θ)) (hneg : ∀ x ∈ K, zed θ x < 0) :
    ∀ᶠ n in atTop, ∀ x ∈ K, zed (θn n) x < 0 := by
  sorry

/-! ## 3. Sorting the neurons -/

open scoped Classical in
/-- The index set `𝒦`. -/
def meeting {L : ℕ} (Ω : Set (E d)) (lim : Fin L → Param d) : Finset (Fin L) :=
  Finset.univ.filter fun k => Meets Ω (lim k)

/-- The conclusion of Proposition 3.1. `ϑ` are the parameters after the sign changes. -/
structure Clustering (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (c : ℕ → ℝ) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  lim : Fin L → Param d
  lim_distinct : Pairwise fun j k => lim j ≠ lim k ∧ lim j ≠ -lim k
  ϑ : ℕ → Fin N → Param d
  l : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, netFun (a n) (θ n) (c n) x =
    (∑ k, ∑ i ∈ C k, a n i * relu (zed (ϑ n i) x)) + aff (l n) x
  tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => ϑ n i) atTop (𝓝 (lim k))
  /-- (i), stated on compact sets only. -/
  vanish : ∀ k, ¬Meets Ω (lim k) → ∀ D, IsCompact D → D ⊆ Ω →
    ∀ᶠ n in atTop, ∀ i ∈ C k, ∀ x ∈ D, zed (ϑ n i) x < 0
  /-- (ii) -/
  full : (meeting Ω lim).card = N → ∀ n, (l n).1 = 0

namespace Clustering

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
  (S : Clustering Ω a θ c)

/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ := ∑ i ∈ S.C k, a n i * relu (zed (S.ϑ n i) x)

/-- `P_{k,n}`, (4.1) -/
def P (k : Fin S.L) (n : ℕ) : Aff d := ∑ i ∈ S.C k, a n i • toAff (S.ϑ n i)

lemma L_le : S.L ≤ N := by
  sorry

end Clustering

/-- Proposition 3.1 -/
theorem exists_clustering {Ω : Set (E d)} (hb : IsBounded Ω) (hc : IsPreconnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Clustering Ω (a ∘ φ) (θ ∘ φ) (c ∘ φ)) := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- A point of `H_k ∩ Ω` on no other limiting hyperplane, with a ball around it. -/
lemma exists_generic_ball {Ω : Set (E d)} (ho : IsOpen Ω) {L : ℕ} (lim : Fin L → Param d)
    (hd : Pairwise fun j k => lim j ≠ lim k ∧ lim j ≠ -lim k)
    (k : Fin L) (hk : Meets Ω (lim k)) :
    ∃ x₀ r, 0 < r ∧ zed (lim k) x₀ = 0 ∧ closedBall x₀ r ⊆ Ω ∧
      ∀ j, j ≠ k → ∀ x ∈ closedBall x₀ r, zed (lim j) x ≠ 0 := by
  sorry

/-- (4.2), together with the convergence of `P_{k,n}`. -/
lemma two_sided_limit {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d}
    {c : ℕ → ℝ} (S : Clustering Ω a θ c) {u : E d → ℝ} (hW : MemW11loc Ω u)
    (hu : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (k : Fin S.L) {x₀ : E d} {r : ℝ} (hr : 0 < r) (h0 : zed (S.lim k) x₀ = 0)
    (hB : closedBall x₀ r ⊆ Ω)
    (havoid : ∀ j, j ≠ k → ∀ x ∈ closedBall x₀ r, zed (S.lim j) x ≠ 0) :
    ∃ m q : Aff d, Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => aff m x + {x | 0 < zed (S.lim k) x}.indicator (aff q) x := by
  sorry

/-- Proposition 4.1 -/
theorem cluster_limit {Ω : Set (E d)} (ho : IsOpen Ω) {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ} (S : Clustering Ω a θ c) {u : E d → ℝ}
    (hW : MemW11loc Ω u) (hu : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (k : Fin S.L) (hk : Meets Ω (S.lim k)) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • toAff (S.lim k))) := by
  obtain ⟨x₀, r, hr, h0, hB, havoid⟩ := exists_generic_ball ho S.lim S.lim_distinct k hk
  obtain ⟨m, q, hP, hae⟩ := two_sided_limit S hW hu k hr h0 hB havoid
  have h1 : MemW11loc (ball x₀ r) (fun x => u x - aff m x) :=
    (hW.mono (ball_subset_closedBall.trans hB)).sub_aff m
  have h2 : MemW11loc (ball x₀ r) ({x | 0 < zed (S.lim k) x}.indicator (aff q)) := by
    refine h1.congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, add_sub_cancel_left]
  obtain ⟨A, hA⟩ := no_jump (S.lim k) ⟨x₀, mem_ball_self hr, h0⟩ q h2
  exact ⟨A, hA ▸ hP⟩

/-! ## 5. Proof of the main theorem -/

/-- (5.2) -/
lemma cluster_uniform {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d}
    {c : ℕ → ℝ} (S : Clustering Ω a θ c) (k : Fin S.L) (A : ℝ)
    (hA : Tendsto (S.P k) atTop (𝓝 (A • toAff (S.lim k))))
    {D : Set (E d)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (S.v k) (fun x => A * relu (zed (S.lim k) x)) atTop
      (D ∩ {x | ε ≤ |zed (S.lim k) x|}) := by
  sorry

/-- Proposition 5.1 -/
theorem decomposition_limit {Ω : Set (E d)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ} (S : Clustering Ω a θ c)
    {u : E d → ℝ} (hW : MemW11loc Ω u)
    (hu : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ meeting Ω S.lim, Tendsto (S.P k) atTop (𝓝 (A k • toAff (S.lim k)))) :
    ∃ l₀, Tendsto S.l atTop (𝓝 l₀) ∧ u =ᵐ[volume.restrict Ω]
      fun x => (∑ k ∈ meeting Ω S.lim, A k * relu (zed (S.lim k) x)) + aff l₀ x := by
  sorry

/-- Neuron count, including (2.2). -/
lemma mem_NN_of_sum (hd : 0 < d) {Ω : Set (E d)} (hb : IsBounded Ω) {ι : Type*}
    (K : Finset ι) (A : ι → ℝ) (θ : ι → Param d) (l : Aff d)
    (hle : K.card ≤ N) (hfull : K.card = N → l.1 = 0) :
    (fun x => (∑ k ∈ K, A k * relu (zed (θ k) x)) + aff l x) ∈ NN Ω N := by
  sorry

/-- The core of Theorem 1.1, for explicit parameter sequences. -/
theorem closed_netFun (hd : 0 < d) {Ω : Set (E d)} (ho : IsOpen Ω) (hb : IsBounded Ω)
    (hc : IsConnected Ω) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ)
    {u : E d → ℝ} (hu : TendstoL1Loc Ω (fun n => netFun (a n) (θ n) (c n)) u)
    (hW : MemW11loc Ω u) : u ∈ NN Ω N := by
  obtain ⟨φ, hφ, ⟨S⟩⟩ := exists_clustering hb hc.isPreconnected a θ c
  have hu' : TendstoL1Loc Ω (fun n => netFun ((a ∘ φ) n) ((θ ∘ φ) n) ((c ∘ φ) n)) u :=
    fun K hK hKΩ => (hu K hK hKΩ).comp hφ.tendsto_atTop
  have hA : ∀ k, ∃ A : ℝ, Meets Ω (S.lim k) →
      Tendsto (S.P k) atTop (𝓝 (A • toAff (S.lim k))) := by
    intro k
    by_cases hk : Meets Ω (S.lim k)
    · obtain ⟨A, h⟩ := cluster_limit ho S hW hu' k hk
      exact ⟨A, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA
  obtain ⟨l₀, hl, hae⟩ := decomposition_limit ho hc.nonempty S hW hu' A
    (fun k hk => hA k (by classical exact (Finset.mem_filter.1 hk).2))
  have hle : (meeting Ω S.lim).card ≤ N :=
    le_trans (by simpa using Finset.card_le_univ (meeting Ω S.lim)) S.L_le
  have hfull : (meeting Ω S.lim).card = N → l₀.1 = 0 := by
    intro h
    refine tendsto_nhds_unique ((continuous_fst.tendsto l₀).comp hl) ?_
    exact tendsto_const_nhds.congr fun n => (S.full h n).symm
  obtain ⟨a', θ', c', h'⟩ := mem_NN_of_sum hd hb _ A S.lim l₀ hle hfull
  exact ⟨a', θ', c', hae.trans h'⟩

/-- **Theorem 1.1**, first statement. -/
theorem closed_L1loc (hd : 0 < d) {Ω : Set (E d)} (ho : IsOpen Ω) (hb : IsBounded Ω)
    (hc : IsConnected Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ} (hun : ∀ n, un n ∈ NN Ω N)
    (hu : TendstoL1Loc Ω un u) (hW : MemW11loc Ω u) : u ∈ NN Ω N := by
  choose a θ c h using hun
  refine closed_netFun hd ho hb hc a θ c (fun K hK hKΩ => ?_) hW
  refine (hu K hK hKΩ).congr fun n => eLpNorm_congr_ae ?_
  have hn : un n =ᵐ[volume.restrict K] netFun (a n) (θ n) (c n) :=
    ae_restrict_of_ae_restrict_of_subset hKΩ (h n)
  exact hn.sub EventuallyEq.rfl

/-! ## 6. From weak convergence to `L¹_loc` -/

/-- Banach–Steinhaus: weakly convergent sequences are bounded in `W^{1,1}(B)`. -/
lemma weak_bounded {Ω : Set (E d)} (hb : IsBounded Ω) {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un Gn u G} (h : TendstoWeakW1p Ω p q un Gn u G) {B : Set (E d)} (hB : MeasurableSet B)
    (hBΩ : B ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ n, eLpNorm (un n) 1 (volume.restrict B) ≤ C ∧
      eLpNorm (Gn n) 1 (volume.restrict B) ≤ C := by
  sorry

/-- Compactness plus identification of the limit. -/
lemma weak_tendsto_L1_ball {Ω : Set (E d)} (hb : IsBounded Ω) {p q : ℝ≥0∞}
    [p.HolderConjugate q] {un Gn u G} (h : TendstoWeakW1p Ω p q un Gn u G)
    {x₀ : E d} {r : ℝ} (hr : 0 < r) (hBΩ : ball x₀ r ⊆ Ω) :
    TendstoL1On (ball x₀ r) un u := by
  sorry

/-- Finite covering of a compact set by balls. -/
lemma tendstoL1Loc_of_balls {Ω : Set (E d)} (ho : IsOpen Ω) {f : ℕ → E d → ℝ} {g : E d → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω))
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (h : ∀ x₀ r, 0 < r → ball x₀ r ⊆ Ω → TendstoL1On (ball x₀ r) f g) :
    TendstoL1Loc Ω f g := by
  sorry

/-- **Theorem 1.1**, second statement. -/
theorem closed_weak (hd : 0 < d) {Ω : Set (E d)} (ho : IsOpen Ω) (hb : IsBounded Ω)
    (hc : IsConnected Ω) {p q : ℝ≥0∞} [p.HolderConjugate q] {un Gn u G}
    (hun : ∀ n, un n ∈ NN Ω N) (h : TendstoWeakW1p Ω p q un Gn u G) : u ∈ NN Ω N := by
  refine closed_L1loc hd ho hb hc hun ?_ ⟨G, h.mem_lim.grad⟩
  exact tendstoL1Loc_of_balls ho (fun n => (h.mem n).memLp.aestronglyMeasurable)
    h.mem_lim.memLp.aestronglyMeasurable
    fun x₀ r hr hB => weak_tendsto_L1_ball hb h hr hB

/-! ## 7. The slip in the proof of Proposition 3.1(i)

`Ω = (0,1)`, `z_n x = 1/(n+2) - x → -x`.  The limit is negative on all of `Ω`, but no `z_n` is.
So the neurons need not vanish on `Ω`; they do vanish on each compact `D ⊆ Ω`. -/
example : (∀ x ∈ Ioo (0 : ℝ) 1, -x < 0) ∧
    ∀ n : ℕ, ∃ x ∈ Ioo (0 : ℝ) 1, 0 < 1 / ((n : ℝ) + 2) - x := by
  refine ⟨fun x hx => neg_neg_of_pos hx.1, fun n => ⟨1 / (2 * ((n : ℝ) + 2)), ⟨?_, ?_⟩, ?_⟩⟩
  · positivity
  · rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have : (0 : ℝ) < n + 2 := by positivity
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt this (by linarith)

end ShallowReLU

#print axioms ShallowReLU.closed_L1loc
#print axioms ShallowReLU.closed_weak
