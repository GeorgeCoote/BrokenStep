/-
Blueprint for Theorem 1.1 of
"Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

* `sorry` marks a result still to be proved (see PLAN.md).
* The only `axiom` is Rellich–Kondrachov on a ball (standard, not in Mathlib).
* The top-level theorems are proved from the intermediate statements.
-/
import Mathlib

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal RealInnerProductSpace ContDiff

namespace ShallowReLU

noncomputable section

variable {d N : ℕ}

/-! ## 0. Definitions -/

/-- The ambient space `ℝ^d` with its Euclidean structure. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A pair `(w, b)`. It is used both for a neuron's parameters `θ` and for an affine
function `x ↦ w·x + b`, so that "convergence in `A`" is convergence in `E d × ℝ`. -/
abbrev Param (d : ℕ) := E d × ℝ

/-- `z_θ(x) = w·x + b`. -/
def aff (θ : Param d) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2

/-- The ReLU function `σ`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- The network `∑ aᵢ σ(z_{θᵢ}) + c`. The weights are not normalised. -/
def net (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) : E d → ℝ :=
  fun x => ∑ i, a i * relu (aff (θ i) x) + c

/-- `f` is a network with at most `N` neurons. -/
def IsNet (N : ℕ) (f : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ), f = net a θ c

/-- `u ∈ 𝒩_N`: `u` agrees a.e. on `Ω` with a network. -/
def MemNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ f : E d → ℝ, IsNet N f ∧ u =ᵐ[volume.restrict Ω] f

/-- Convergence in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `φ ∈ C_c^∞(U)`. -/
def IsTestFn (U : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- `G` is the weak gradient of `f` on the open set `U`. -/
structure HasWeakGrad (U : Set (E d)) (f : E d → ℝ) (G : E d → E d) : Prop where
  locInt : LocallyIntegrableOn f U
  locInt_grad : LocallyIntegrableOn G U
  ibp : ∀ φ : E d → ℝ, IsTestFn U φ → ∀ v : E d,
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, ⟪G x, v⟫ * φ x

/-- `f ∈ W^{1,1}_loc(U)`. -/
def MemW11loc (U : Set (E d)) (f : E d → ℝ) : Prop := ∃ G, HasWeakGrad U f G

/-- `f ∈ W^{1,p}(U)`. -/
def MemW1p (U : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) : Prop :=
  ∃ G, HasWeakGrad U f G ∧ MemLp f p (volume.restrict U) ∧ MemLp G p (volume.restrict U)

/-- `un ⇀ u` in `W^{1,p}(Ω)` for `p < ∞`, and `un ⇀* u` for `p = ∞`: functions and all
directional derivatives converge when tested against `L^q`, `1/p + 1/q = 1`. -/
structure TendstoWeakW1p (Ω : Set (E d)) (p : ℝ≥0∞)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop where
  mem : MemW1p Ω p u
  mem_seq : ∀ n, MemW1p Ω p (un n)
  weak : ∀ (Gn : ℕ → E d → E d) (G : E d → E d),
    (∀ n, HasWeakGrad Ω (un n) (Gn n)) → HasWeakGrad Ω u G →
    ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ g : E d → ℝ, MemLp g q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x)) ∧
      ∀ v : E d, Tendsto (fun n => ∫ x in Ω, ⟪Gn n x, v⟫ * g x) atTop
        (𝓝 (∫ x in Ω, ⟪G x, v⟫ * g x))

/-! ## 1. Axiom from the literature -/

/-- Rellich–Kondrachov: `W^{1,1}(B) ↪ L¹(B)` is compact for a ball `B`. -/
axiom rellich_kondrachov_ball (c : E d) (r : ℝ) (f : ℕ → E d → ℝ) (G : ℕ → E d → E d)
    (hG : ∀ n, HasWeakGrad (ball c r) (f n) (G n)) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hbd : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball c r))
      + eLpNorm (G n) 1 (volume.restrict (ball c r)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E d → ℝ, MemLp g 1 (volume.restrict (ball c r)) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) 1 (volume.restrict (ball c r))) atTop (𝓝 0)

/-! ## 2. Preliminaries -/

/-- The hyperplane `H_θ`. -/
def zeroSet (θ : Param d) : Set (E d) := {x | aff θ x = 0}

/-- `H_θ ∩ Ω ≠ ∅`. -/
def Meets (Ω : Set (E d)) (θ : Param d) : Prop := (Ω ∩ zeroSet θ).Nonempty

/-- (2.1) -/
lemma relu_flip (θ : Param d) (x : E d) :
    relu (aff θ x) = relu (aff (-θ) x) + aff θ x := by
  have h : aff (-θ) x = -aff θ x := by
    simp only [aff, Prod.fst_neg, Prod.snd_neg, inner_neg_left]; ring
  rw [h, relu, relu]
  rcases le_total (aff θ x) 0 with h' | h'
  · rw [max_eq_right h', max_eq_left (neg_nonneg.2 h')]; ring
  · rw [max_eq_left h', max_eq_right (neg_nonpos.2 h')]; ring

/-- Positive homogeneity: a nonzero weight can be normalised. -/
lemma relu_normalise (θ : Param d) (h : θ.1 ≠ 0) (x : E d) :
    relu (aff θ x) = ‖θ.1‖ * relu (aff (‖θ.1‖⁻¹ • θ) x) := by
  sorry

/-- For `d ≥ 1` our networks are exactly the paper's normalised ones (1.1). -/
lemma isNet_iff_normalised (hd : 0 < d) (f : E d → ℝ) :
    IsNet N f ↔ ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
      (∀ i, ‖(θ i).1‖ = 1) ∧ f = net a θ c := by
  sorry

/-- (2.2) and the neuron count used at the end of Section 5. -/
lemma exists_isNet_of_limit_form {ι : Type*} {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    (S : Finset ι) (A : ι → ℝ) (θ : ι → Param d) (l : Param d)
    (hcard : S.card ≤ N) (hfull : S.card = N → l.1 = 0) :
    ∃ f : E d → ℝ, IsNet N f ∧
      EqOn (fun x => ∑ k ∈ S, A k * relu (aff (θ k) x) + aff l x) f Ω := by
  sorry

/-- Lemma 2.1. -/
lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Param d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm (aff (ℓ n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l : Param d, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict K] aff l := by
  sorry

/-- `σ ∘ z_θ` is weakly differentiable. -/
lemma memW11loc_relu_aff (U : Set (E d)) (θ : Param d) :
    MemW11loc U (fun x => relu (aff θ x)) := by
  sorry

/-- Integration over a half space in the normal direction. This replaces the surface
integral over `H_θ` in the paper. -/
lemma integral_halfspace_fderiv (θ : Param d) (hθ : ‖θ.1‖ = 1) (Φ : E d → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hs : HasCompactSupport Φ) :
    ∫ x in {x | 0 < aff θ x}, fderiv ℝ Φ x θ.1
      = -∫ y : (ℝ ∙ θ.1)ᗮ, Φ ((y : E d) - θ.2 • θ.1) := by
  sorry

/-- The core of Lemma 2.2: `q` is constant in the normal direction. -/
lemma eq_zero_of_jump_memW11loc (c : E d) (r : ℝ) (θ : Param d) (hθ : ‖θ.1‖ = 1)
    (hmeet : Meets (ball c r) θ) (q : Param d) (horth : ⟪q.1, θ.1⟫ = 0)
    (h : MemW11loc (ball c r) (fun x => if 0 < aff θ x then aff q x else 0)) :
    q = 0 := by
  sorry

/-- Lemma 2.2. The constant `A` is `⟪q.1, θ.1⟫`. -/
lemma lemma_2_2 (c : E d) (r : ℝ) (θ : Param d) (hθ : ‖θ.1‖ = 1)
    (hmeet : Meets (ball c r) θ) (q : Param d)
    (h : MemW11loc (ball c r) (fun x => if 0 < aff θ x then aff q x else 0)) :
    q = ⟪q.1, θ.1⟫ • θ := by
  sorry

/-! ## 3. Sorting the neurons -/

/-- `v_{k} = ∑_{i ∈ C} aᵢ σ(zᵢ)`. -/
def cluster (C : Finset (Fin N)) (a : Fin N → ℝ) (θ : Fin N → Param d) (x : E d) : ℝ :=
  ∑ i ∈ C, a i * relu (aff (θ i) x)

/-- `P_k = ∑_{i ∈ C} aᵢ zᵢ` (4.1), as an element of `A`. -/
def clusterAff (C : Finset (Fin N)) (a : Fin N → ℝ) (θ : Fin N → Param d) : Param d :=
  ∑ i ∈ C, a i • θ i

/-- The conclusion of Proposition 3.1 for a (sub)sequence `g`. -/
structure Decomposition (Ω : Set (E d)) (N : ℕ) (g : ℕ → E d → ℝ) where
  L : ℕ
  L_le : L ≤ N
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  lim : Fin L → Param d
  lim_unit : ∀ k, ‖(lim k).1‖ = 1
  /-- The limiting hyperplanes are pairwise different. -/
  lim_ne : Pairwise fun j k => lim j ≠ lim k ∧ lim j ≠ -lim k
  /-- Orientation of hyperplanes that miss `Ω`. -/
  neg_of_not_meets : ∀ k, ¬ Meets Ω (lim k) → ∀ x ∈ Ω, aff (lim k) x < 0
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Param d
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (lim k))
  ℓ : ℕ → Param d
  /-- (3.2) -/
  eq : ∀ n, ∀ x ∈ Ω, g n x = ∑ k, cluster (C k) (a n) (θ n) x + aff (ℓ n) x
  /-- Proposition 3.1 (ii): here `|K| = N` is written as `L = N` and `K = univ`. -/
  const_of_full : L = N → (∀ k, Meets Ω (lim k)) → ∀ n, (ℓ n).1 = 0

open Classical in
/-- The set `K` of clusters whose limiting hyperplane meets `Ω`. -/
noncomputable def Decomposition.K {Ω : Set (E d)} {g : ℕ → E d → ℝ}
    (D : Decomposition Ω N g) : Finset (Fin D.L) :=
  Finset.univ.filter fun k => Meets Ω (D.lim k)

lemma abs_snd_le_of_meets {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (θ : Param d) (hθ : ‖θ.1‖ = 1) (h : Meets Ω θ) : |θ.2| ≤ ρ := by
  sorry

lemma const_sign_of_not_meets {Ω : Set (E d)} (hc : IsPreconnected Ω) (θ : Param d)
    (h : ¬ Meets Ω θ) : (∀ x ∈ Ω, 0 < aff θ x) ∨ (∀ x ∈ Ω, aff θ x < 0) := by
  sorry

/-- Proposition 3.1. -/
theorem prop_3_1 {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (g : ℕ → E d → ℝ) (hg : ∀ n, IsNet N (g n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Decomposition Ω N (g ∘ φ)) := by
  sorry

/-- Proposition 3.1 (i). -/
lemma cluster_eventually_zero {Ω : Set (E d)} {g : ℕ → E d → ℝ} (D : Decomposition Ω N g)
    (k : Fin D.L) (hk : ¬ Meets Ω (D.lim k)) {S : Set (E d)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ S, cluster (D.C k) (D.a n) (D.θ n) x = 0 := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- A point of `H_k ∩ Ω` lying on no other limiting hyperplane, with a ball around it. -/
lemma exists_isolating_ball {Ω : Set (E d)} (hΩ : IsOpen Ω) {g : ℕ → E d → ℝ}
    (D : Decomposition Ω N g) (k : Fin D.L) (hk : Meets Ω (D.lim k)) :
    ∃ (x₀ : E d) (r : ℝ), 0 < r ∧ closedBall x₀ r ⊆ Ω ∧ aff (D.lim k) x₀ = 0 ∧
      ∀ j ≠ k, ∀ x ∈ closedBall x₀ r, aff (D.lim j) x ≠ 0 := by
  sorry

/-- Formula (4.2), together with the convergence of `P_{k,n}`. -/
lemma local_jump_form {Ω : Set (E d)} {g : ℕ → E d → ℝ} (D : Decomposition Ω N g)
    {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω) (hconv : TendstoL1loc Ω g u)
    (k : Fin D.L) (x₀ : E d) (r : ℝ) (hr : 0 < r) (hsub : closedBall x₀ r ⊆ Ω)
    (hx₀ : aff (D.lim k) x₀ = 0)
    (hiso : ∀ j ≠ k, ∀ x ∈ closedBall x₀ r, aff (D.lim j) x ≠ 0) :
    ∃ m q : Param d,
      Tendsto (fun n => clusterAff (D.C k) (D.a n) (D.θ n)) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => aff m x + if 0 < aff (D.lim k) x then aff q x else 0 := by
  sorry

/-- Proposition 4.1. -/
theorem prop_4_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) {g : ℕ → E d → ℝ} (D : Decomposition Ω N g)
    {u : E d → ℝ} (hu : MemW11loc Ω u) (hconv : TendstoL1loc Ω g u)
    (k : Fin D.L) (hk : Meets Ω (D.lim k)) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff (D.C k) (D.a n) (D.θ n)) atTop (𝓝 (A • D.lim k)) := by
  sorry

/-! ## 5. Proof of the main theorem -/

/-- (5.2) -/
lemma cluster_tendstoUniformlyOn {Ω : Set (E d)} {g : ℕ → E d → ℝ} (D : Decomposition Ω N g)
    (k : Fin D.L) (A : ℝ)
    (hA : Tendsto (fun n => clusterAff (D.C k) (D.a n) (D.θ n)) atTop (𝓝 (A • D.lim k)))
    {S : Set (E d)} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε)
    (hfar : ∀ x ∈ S, ε ≤ |aff (D.lim k) x|) :
    TendstoUniformlyOn (fun n x => cluster (D.C k) (D.a n) (D.θ n) x)
      (fun x => A * relu (aff (D.lim k) x)) atTop S := by
  sorry

/-- Proposition 5.1. -/
theorem prop_5_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {g : ℕ → E d → ℝ}
    (D : Decomposition Ω N g) {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1loc Ω g u) (A : Fin D.L → ℝ)
    (hA : ∀ k ∈ D.K, Tendsto (fun n => clusterAff (D.C k) (D.a n) (D.θ n)) atTop
      (𝓝 (A k • D.lim k))) :
    ∃ l : Param d, Tendsto D.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ D.K, A k * relu (aff (D.lim k) x) + aff l x := by
  sorry

/-! ### Assembly of the first statement (proved) -/

lemma MemW11loc.locallyIntegrableOn {U : Set (E d)} {f : E d → ℝ} (h : MemW11loc U f) :
    LocallyIntegrableOn f U :=
  let ⟨_, hG⟩ := h
  hG.locInt

/-- Theorem 1.1, first statement, for network representatives. -/
theorem closed_L1loc_of_isNet {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (g : ℕ → E d → ℝ) (hg : ∀ n, IsNet N (g n))
    (u : E d → ℝ) (hconv : TendstoL1loc Ω g u) (hu : MemW11loc Ω u) :
    MemNN N Ω u := by
  classical
  obtain ⟨φ, hφ, ⟨D⟩⟩ := prop_3_1 hb hc.isPreconnected g hg
  have hconv' : TendstoL1loc Ω (g ∘ φ) u := fun K hK hKc =>
    (hconv K hK hKc).comp hφ.tendsto_atTop
  have h41 : ∀ k, ∃ A : ℝ, Meets Ω (D.lim k) →
      Tendsto (fun n => clusterAff (D.C k) (D.a n) (D.θ n)) atTop (𝓝 (A • D.lim k)) := by
    intro k
    by_cases hk : Meets Ω (D.lim k)
    · obtain ⟨A, hA⟩ := prop_4_1 hΩ D hu hconv' k hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using h41
  obtain ⟨l, hl, hrep⟩ := prop_5_1 hΩ hc.nonempty D hu.locallyIntegrableOn hconv' A
    (fun k hk => hA k (by simpa [Decomposition.K] using hk))
  have hKL : D.K.card ≤ D.L := by simpa using D.K.card_le_univ
  have hfull : D.K.card = N → l.1 = 0 := by
    intro h
    have hLN : D.L = N := by have := D.L_le; omega
    have hall : ∀ k, Meets Ω (D.lim k) := by
      have huniv : D.K = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; have := D.L_le; omega)
      intro k
      have hk : k ∈ D.K := huniv ▸ Finset.mem_univ k
      simpa [Decomposition.K] using hk
    have h0 : Tendsto (fun n => (D.ℓ n).1) atTop (𝓝 0) := by
      simp [D.const_of_full hLN hall]
    exact tendsto_nhds_unique ((continuous_fst.tendsto l).comp hl) h0
  obtain ⟨f, hf, heq⟩ := exists_isNet_of_limit_form (N := N) hb D.K A D.lim l
    (hKL.trans D.L_le) hfull
  exact ⟨f, hf, hrep.trans ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => heq hx)⟩

/-- **Theorem 1.1**, first statement. -/
theorem theorem_1_1_L1loc {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, MemNN N Ω (un n))
    (u : E d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) :
    MemNN N Ω u := by
  choose g hg hae using hun
  refine closed_L1loc_of_isNet hΩ hb hc g hg u (fun K hK hKc => ?_) hu
  refine (hconv K hK hKc).congr fun n => eLpNorm_congr_ae ?_
  have h1 : un n =ᵐ[volume.restrict K] g n := ae_restrict_of_ae_restrict_of_subset hK (hae n)
  exact h1.sub EventuallyEq.rfl

/-! ## 6. From weak convergence to `L¹_loc` convergence -/

/-- Weak convergence gives a uniform `W^{1,1}(B)` bound (Banach–Steinhaus). -/
lemma weak_bounded_on_ball {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {un : ℕ → E d → ℝ}
    {u : E d → ℝ} (h : TendstoWeakW1p Ω p un u) (c : E d) (r : ℝ) (hB : closedBall c r ⊆ Ω)
    (Gn : ℕ → E d → E d) (hG : ∀ n, HasWeakGrad Ω (un n) (Gn n)) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ n, eLpNorm (un n) 1 (volume.restrict (ball c r))
      + eLpNorm (Gn n) 1 (volume.restrict (ball c r)) ≤ M := by
  sorry

/-- Weak convergence in `W^{1,p}(Ω)` gives strong `L¹` convergence on interior balls.
Uses `rellich_kondrachov_ball`. -/
lemma tendsto_L1_ball_of_weak {Ω : Set (E d)} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {un : ℕ → E d → ℝ} {u : E d → ℝ} (h : TendstoWeakW1p Ω p un u)
    (c : E d) (r : ℝ) (hB : closedBall c r ⊆ Ω) :
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball c r))) atTop (𝓝 0) := by
  sorry

/-- Compact sets are covered by finitely many interior balls. -/
lemma tendstoL1loc_of_balls {Ω : Set (E d)} (hΩ : IsOpen Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (un n - u) (volume.restrict Ω))
    (h : ∀ c r, closedBall c r ⊆ Ω →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball c r))) atTop (𝓝 0)) :
    TendstoL1loc Ω un u := by
  sorry

/-- `W^{1,p}(Ω) ⊆ W^{1,1}_loc(Ω)`. -/
lemma MemW1p.memW11loc {Ω : Set (E d)} {p : ℝ≥0∞} {f : E d → ℝ} (h : MemW1p Ω p f) :
    MemW11loc Ω f :=
  let ⟨G, hG, _⟩ := h
  ⟨G, hG⟩

/-- **Theorem 1.1**, second statement (weak for `p < ∞`, weak-∗ for `p = ∞`). -/
theorem theorem_1_1_weak {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (un : ℕ → E d → ℝ)
    (hun : ∀ n, MemNN N Ω (un n)) (u : E d → ℝ) (h : TendstoWeakW1p Ω p un u) :
    MemNN N Ω u := by
  have hmeas : ∀ n, AEStronglyMeasurable (un n - u) (volume.restrict Ω) := fun n => by
    obtain ⟨_, _, hn, _⟩ := h.mem_seq n
    obtain ⟨_, _, hu, _⟩ := h.mem
    exact hn.aestronglyMeasurable.sub hu.aestronglyMeasurable
  exact theorem_1_1_L1loc hΩ hb hc un hun u
    (tendstoL1loc_of_balls hΩ hmeas fun c r hB => tendsto_L1_ball_of_weak hΩ hp h c r hB)
    h.mem.memW11loc

end

end ShallowReLU

#print axioms ShallowReLU.theorem_1_1_weak
