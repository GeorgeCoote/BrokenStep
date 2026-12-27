/-
Skeleton for "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces",
Theorem 1.1.  `sorry` marks planned work.  The assembly of Theorem 1.1 from the
intermediate results is already proved.  There is one axiom (Rellich–Kondrachov).
-/
import Mathlib

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace ShallowReLU

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## Definitions -/

/-- The affine function `x ↦ ⟪v, x⟫ + q` with coefficients `l = (v, q)`.
The same type is used for neuron parameters `θ = (w, b)`, so `ev θ` is `z_θ`
and `-θ` is the paper's `-θ`. -/
def ev (l : E × ℝ) (x : E) : ℝ := ⟪l.1, x⟫ + l.2

def relu (t : ℝ) : ℝ := max t 0

/-- The hyperplane `H_θ` meets `Ω`. -/
def Meets (Ω : Set E) (θ : E × ℝ) : Prop := ∃ x ∈ Ω, ev θ x = 0

/-- Parameters of a network (1.1). -/
structure Network (E : Type*) [Norm E] (N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → E × ℝ
  c : ℝ
  unit : ∀ i, ‖(θ i).1‖ = 1

def Network.eval {N : ℕ} (net : Network E N) (x : E) : ℝ :=
  ∑ i, net.a i * relu (ev (net.θ i) x) + net.c

/-- `NN Ω N`: functions agreeing a.e. on `Ω` with a network of width `N`. -/
def NN (Ω : Set E) (N : ℕ) : Set (E → ℝ) :=
  {u | ∃ net : Network E N, u =ᵐ[volume.restrict Ω] net.eval}

def TendstoL1loc (Ω : Set E) (un : ℕ → E → ℝ) (u : E → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is the weak derivative of `f` on `Ω` in direction `v`. -/
def HasWeakDirDerivOn (Ω : Set E) (f : E → ℝ) (v : E) (g : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * fderiv ℝ φ x v = - ∫ x in Ω, g x * φ x

def HasWeakGradientOn (Ω : Set E) (f : E → ℝ) (G : E → E) : Prop :=
  ∀ v : E, HasWeakDirDerivOn Ω f v (fun x => ⟪G x, v⟫)

def MemW11loc (Ω : Set E) (f : E → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧
    ∃ G : E → E, LocallyIntegrableOn G Ω ∧ HasWeakGradientOn Ω f G

/-- `f ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
def MemW1p (Ω : Set E) (p : ℝ≥0∞) (f : E → ℝ) (G : E → E) : Prop :=
  MemLp f p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω) ∧
    HasWeakGradientOn Ω f G

/-- Weak (`p < ∞`) or weak-∗ (`p = ∞`) convergence in `W^{1,p}(Ω)`: function and
gradient converge when tested against `L^q`, where `1/p + 1/q = 1`. -/
structure WeakTendstoW1p (Ω : Set E) (p q : ℝ≥0∞)
    (un : ℕ → E → ℝ) (Gn : ℕ → E → E) (u : E → ℝ) (G : E → E) : Prop where
  mem : ∀ n, MemW1p Ω p (un n) (Gn n)
  mem_lim : MemW1p Ω p u G
  fn : ∀ h : E → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))
  grad : ∀ h : E → E, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪Gn n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪G x, h x⟫))

/-! ## The one literature axiom -/

/-- Rellich–Kondrachov on a ball, `W^{1,1}(B) ⊂⊂ L^1(B)`, all dimensions.
Adams–Fournier, *Sobolev Spaces*, 2nd ed., Theorem 6.3. -/
axiom rellich_kondrachov_ball (x₀ : E) (r : ℝ) (hr : 0 < r)
    (f : ℕ → E → ℝ) (G : ℕ → E → E) (hf : ∀ n, MemW1p (ball x₀ r) 1 (f n) (G n))
    (M : ℝ≥0) (hM : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball x₀ r)) +
      eLpNorm (G n) 1 (volume.restrict (ball x₀ r)) ≤ M) :
    ∃ (s : ℕ → ℕ) (g : E → ℝ), StrictMono s ∧ MemLp g 1 (volume.restrict (ball x₀ r)) ∧
      Tendsto (fun n => eLpNorm (f (s n) - g) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-! ## Section 2: preliminaries -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Equation (2.1). -/
lemma relu_neg_param (a : ℝ) (θ : E × ℝ) (x : E) :
    a * relu (ev θ x) = a * relu (ev (-θ) x) + a * ev θ x := by
  have h : ev (-θ) x = - ev θ x := by
    simp [ev, inner_neg_left]; ring
  rw [h, ← mul_add]
  congr 1
  rcases le_total (ev θ x) 0 with hz | hz <;> simp [relu, hz]

/-- Lemma 2.1. -/
lemma affine_tendsto_of_L1 {K : Set E} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E × ℝ) (g : E → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm (ev (ℓ n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict K] ev l := by
  sorry

/-- The limit used in the new proof of Lemma 2.2: rescale in the normal direction
by `x ↦ x + (1/m - 1) z_θ(x) w`, which has determinant `1/m`. -/
lemma tendsto_boundary_layer (θ : E × ℝ) (hθ : ‖θ.1‖ = 1)
    (χ' : ℝ → ℝ) (hχ : Continuous χ') (hχs : HasCompactSupport χ')
    (F : E → ℝ) (hF : Continuous F) (hFs : HasCompactSupport F) :
    Tendsto (fun m : ℕ => ∫ x in {x | 0 < ev θ x},
        (m + 1 : ℝ) * χ' ((m + 1) * ev θ x) * F x) atTop
      (𝓝 (∫ x in {x | 0 < ev θ x}, χ' (ev θ x) * F (x - ev θ x • θ.1))) := by
  sorry

/-- Lemma 2.2. Only the weak derivative in the normal direction is needed. -/
lemma eq_smul_of_hasWeakDirDeriv_indicator (x₀ : E) (r : ℝ) (θ : E × ℝ)
    (hθ : ‖θ.1‖ = 1) (hH : Meets (ball x₀ r) θ) (q : E × ℝ) (g : E → ℝ)
    (hg : IntegrableOn g (ball x₀ r))
    (hweak : HasWeakDirDerivOn (ball x₀ r)
      ({x | 0 < ev θ x}.indicator (ev q)) θ.1 g) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## Section 3: sorting the neurons -/

/-- The conclusion of Proposition 3.1, as data. -/
structure Clustering (Ω : Set E) {N : ℕ} (net : ℕ → Network E N) where
  sub : ℕ → ℕ
  sub_strictMono : StrictMono sub
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise (Disjoint on C)
  lim : Fin L → E × ℝ
  lim_unit : ∀ k, ‖(lim k).1‖ = 1
  lim_distinct : Pairwise fun j k => lim j ≠ lim k ∧ lim j ≠ -lim k
  /-- parameters after the sign changes -/
  θ : ℕ → Fin N → E × ℝ
  θ_sign : ∀ n i, θ n i = (net (sub n)).θ i ∨ θ n i = -(net (sub n)).θ i
  θ_tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (lim k))
  ℓ : ℕ → E × ℝ
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (net (sub n)).eval x =
    (∑ k, ∑ i ∈ C k, (net (sub n)).a i * relu (ev (θ n i) x)) + ev (ℓ n) x
  /-- Proposition 3.1 (i) -/
  outside : ∀ k, ¬ Meets Ω (lim k) → ∀ D, IsCompact D → D ⊆ Ω →
    ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, (net (sub n)).a i * relu (ev (θ n i) x) = 0
  /-- Proposition 3.1 (ii) -/
  full : ∀ S : Finset (Fin L), (∀ k ∈ S, Meets Ω (lim k)) → S.card = N →
    ∀ n, (ℓ n).1 = 0

namespace Clustering

variable {Ω : Set E} {N : ℕ} {net : ℕ → Network E N} (S : Clustering Ω net)

/-- The cluster function `v_{k,n}`. -/
def v (k : Fin S.L) (n : ℕ) (x : E) : ℝ :=
  ∑ i ∈ S.C k, (net (S.sub n)).a i * relu (ev (S.θ n i) x)

/-- (4.1): the coefficients of `P_{k,n}`. -/
def P (k : Fin S.L) (n : ℕ) : E × ℝ :=
  ∑ i ∈ S.C k, (net (S.sub n)).a i • S.θ n i

open Classical in
/-- The set `K` of clusters whose limit hyperplane meets `Ω`. -/
def K : Finset (Fin S.L) := Finset.univ.filter fun k => Meets Ω (S.lim k)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma mem_K {k : Fin S.L} : k ∈ S.K ↔ Meets Ω (S.lim k) := by
  classical
  simp [K]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- There are at most `N` clusters, as they are disjoint and non-empty. -/
lemma card_K_le : S.K.card ≤ N := by
  calc S.K.card = ∑ _k ∈ S.K, 1 := by simp
    _ ≤ ∑ k ∈ S.K, (S.C k).card :=
        Finset.sum_le_sum fun k _ => (S.C_nonempty k).card_pos
    _ = (S.K.biUnion S.C).card :=
        (Finset.card_biUnion fun j _ k _ h => S.C_disjoint h).symm
    _ ≤ N := by simpa using Finset.card_le_univ (S.K.biUnion S.C)

end Clustering

/-- Proposition 3.1. -/
theorem exists_clustering {Ω : Set E} (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsPreconnected Ω) {N : ℕ} (net : ℕ → Network E N) :
    Nonempty (Clustering Ω net) := by
  sorry

/-! ## Section 4: the affine function produced by a cluster -/

/-- A point of `H_θ ∩ Ω` lying on none of the other hyperplanes. -/
lemma exists_point_on_single_hyperplane {Ω : Set E} (hΩ : IsOpen Ω) {ι : Type*}
    (s : Finset ι) (η : ι → E × ℝ) (θ : E × ℝ) (hθ : ‖θ.1‖ = 1)
    (hη : ∀ j ∈ s, ‖(η j).1‖ = 1) (hne : ∀ j ∈ s, η j ≠ θ ∧ η j ≠ -θ)
    (hH : Meets Ω θ) :
    ∃ x ∈ Ω, ev θ x = 0 ∧ ∀ j ∈ s, ev (η j) x ≠ 0 := by
  sorry

/-- (4.2): near such a point, `u = m + q · 1_{z_k > 0}` and `P_{k,n} → q`. -/
lemma local_form {Ω : Set E} (hΩ : IsOpen Ω) {N : ℕ} {net : ℕ → Network E N}
    (S : Clustering Ω net) (u : E → ℝ) (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1loc Ω (fun n => (net n).eval) u)
    (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ (x₀ : E) (r : ℝ) (m q : E × ℝ),
      closedBall x₀ r ⊆ Ω ∧ Meets (ball x₀ r) (S.lim k) ∧
      Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => ev m x + {y | 0 < ev (S.lim k) y}.indicator (ev q) x := by
  sorry

/-- Proposition 4.1. -/
theorem cluster_limit {Ω : Set E} (hΩ : IsOpen Ω) {N : ℕ} {net : ℕ → Network E N}
    (S : Clustering Ω net) (u : E → ℝ) (hu : MemW11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (net n).eval) u)
    (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • S.lim k)) := by
  sorry

/-! ## Section 5: proof of the main theorem -/

/-- Proposition 5.1. `Ω.Nonempty` is necessary: otherwise `ℓ` is unconstrained. -/
theorem affine_part_limit {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {N : ℕ} {net : ℕ → Network E N} (S : Clustering Ω net) (u : E → ℝ)
    (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1loc Ω (fun n => (net n).eval) u)
    (A : Fin S.L → ℝ) (hA : ∀ k ∈ S.K, Tendsto (S.P k) atTop (𝓝 (A k • S.lim k))) :
    ∃ l, Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => (∑ k ∈ S.K, A k * relu (ev (S.lim k) x)) + ev l x := by
  sorry

/-- Counting neurons, including (2.2). `Nontrivial E` is the paper's `d ≥ 1`. -/
lemma mem_NN_of_repr [Nontrivial E] {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → ℝ) (θ : ι → E × ℝ) (hθ : ∀ k ∈ s, ‖(θ k).1‖ = 1) (l : E × ℝ)
    (h : s.card < N ∨ s.card = N ∧ l.1 = 0) :
    (fun x => (∑ k ∈ s, A k * relu (ev (θ k) x)) + ev l x) ∈ NN Ω N := by
  sorry

/-- Theorem 1.1 for representatives which are networks everywhere. -/
theorem closed_of_networks [Nontrivial E] {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ}
    (net : ℕ → Network E N) (u : E → ℝ)
    (hconv : TendstoL1loc Ω (fun n => (net n).eval) u) (hu : MemW11loc Ω u) :
    u ∈ NN Ω N := by
  obtain ⟨S⟩ := exists_clustering hΩb hΩc.isPreconnected net
  choose! A hA using fun k (hk : k ∈ S.K) => cluster_limit hΩo S u hu hconv k hk
  obtain ⟨l, hl, hrepr⟩ := affine_part_limit hΩo hΩc.nonempty S u hu.1 hconv A hA
  have hcount : S.K.card < N ∨ S.K.card = N ∧ l.1 = 0 := by
    rcases S.card_K_le.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h0 : ∀ n, (S.ℓ n).1 = 0 := S.full S.K (fun k hk => S.mem_K.1 hk) h
      have h1 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 l.1) :=
        (continuous_fst.tendsto l).comp hl
      simp only [h0] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨net', hnet'⟩ := mem_NN_of_repr hΩo.measurableSet hΩb S.K A S.lim
    (fun k _ => S.lim_unit k) l hcount
  exact ⟨net', hrepr.trans hnet'⟩

/-- **Theorem 1.1**, first statement. The planned proof needs no literature axiom. -/
theorem theorem_1_1 [Nontrivial E] {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ}
    (un : ℕ → E → ℝ) (u : E → ℝ) (hun : ∀ n, un n ∈ NN Ω N)
    (hconv : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) :
    u ∈ NN Ω N := by
  choose net hnet using hun
  refine closed_of_networks hΩo hΩb hΩc net u (fun K hK hKΩ => ?_) hu
  refine (hconv K hK hKΩ).congr fun n => eLpNorm_congr_ae ?_
  have h : un n =ᵐ[volume.restrict K] (net n).eval :=
    ae_restrict_of_ae_restrict_of_subset hKΩ (hnet n)
  exact h.sub EventuallyEq.rfl

/-- Weak or weak-∗ convergence in `W^{1,p}` implies `L¹_loc` convergence.
Banach–Steinhaus, then Rellich–Kondrachov on balls, then a finite cover. -/
lemma tendstoL1loc_of_weak {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) [p.HolderConjugate q] {un : ℕ → E → ℝ} {Gn : ℕ → E → E}
    {u : E → ℝ} {G : E → E} (h : WeakTendstoW1p Ω p q un Gn u G) :
    TendstoL1loc Ω un u := by
  sorry

lemma memW11loc_of_memW1p {Ω : Set E} {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ} {G : E → E}
    (h : MemW1p Ω p u G) : MemW11loc Ω u := by
  sorry

/-- **Theorem 1.1**, second statement (`1 ≤ p ≤ ∞`). -/
theorem theorem_1_1_weak [Nontrivial E] {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ}
    (p q : ℝ≥0∞) [p.HolderConjugate q] (hp : 1 ≤ p)
    (un : ℕ → E → ℝ) (Gn : ℕ → E → E) (u : E → ℝ) (G : E → E)
    (hun : ∀ n, un n ∈ NN Ω N) (h : WeakTendstoW1p Ω p q un Gn u G) :
    u ∈ NN Ω N :=
  theorem_1_1 hΩo hΩb hΩc un u hun (tendstoL1loc_of_weak hΩo hΩb p q h)
    (memW11loc_of_memW1p hp h.mem_lim)

end ShallowReLU

#print axioms ShallowReLU.theorem_1_1
#print axioms ShallowReLU.theorem_1_1_weak
