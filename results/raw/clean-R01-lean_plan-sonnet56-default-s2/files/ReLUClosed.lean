/-
Skeleton for Theorem 1.1 of "Weak closedness of shallow ReLU networks of fixed
width in Sobolev spaces".

See PLAN.md.  `sorry` = still to be proved.  The only `axiom` is Rellich–Kondrachov on a ball.
The two forms of Theorem 1.1 are proved here from the intermediate statements.
-/
import Mathlib

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace ReLUClosed

/-! ## 0. Definitions -/

/-- `ℝ^d` with the Euclidean norm. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Coefficients `(v, q)` of `x ↦ ⟪v, x⟫ + q`: the paper's space `𝒜`.
A neuron parameter `θ = (w, b)` is such a pair with `‖w‖ = 1`, so that `z_θ = θ.eval`. -/
abbrev Aff (d : ℕ) := E d × ℝ

variable {d N : ℕ}

def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

def relu (t : ℝ) : ℝ := max t 0

def hyperplane (θ : Aff d) : Set (E d) := {x | θ.eval x = 0}

def Meets (θ : Aff d) (Ω : Set (E d)) : Prop := (hyperplane θ ∩ Ω).Nonempty

/-- Parameters of a network (1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Aff d
  c : ℝ
  unit : ∀ i, ‖(θ i).1‖ = 1

def net (p : Params d N) (x : E d) : ℝ :=
  (∑ i, p.a i * relu ((p.θ i).eval x)) + p.c

/-- The class `𝒩_N` on `Ω`: functions a.e. equal on `Ω` to a network. -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, u =ᵐ[volume.restrict Ω] net p}

def TendstoL1loc (Ω : Set (E d)) (f : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω →
    Tendsto (fun n => eLpNorm (f n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is the distributional gradient of `f` on `Ω`, and both are in `L¹_loc(Ω)`. -/
structure HasWeakGradient (Ω : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop where
  locInt : LocallyIntegrableOn f Ω
  locInt_grad : LocallyIntegrableOn g Ω
  integral_eq : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x, fderiv ℝ φ x v * f x = -∫ x, φ x * ⟪g x, v⟫

def MemW11loc (Ω : Set (E d)) (f : E d → ℝ) : Prop := ∃ g, HasWeakGradient Ω f g

/-- `f ∈ W^{1,p}(Ω)` with weak gradient `g`. -/
structure MemSobolev (p : ℝ≥0∞) (Ω : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop
    extends HasWeakGradient Ω f g where
  memLp : MemLp f p (volume.restrict Ω)
  memLp_grad : MemLp g p (volume.restrict Ω)

/-- Weak convergence in `W^{1,p}(Ω)` for `p < ∞`, weak-* convergence for `p = ∞`:
functions and gradients are tested against `L^q`, `q` the conjugate exponent. -/
structure WeakTendstoSobolev (p : ℝ≥0∞) (Ω : Set (E d))
    (f : ℕ → E d → ℝ) (gf : ℕ → E d → E d) (u : E d → ℝ) (gu : E d → E d) : Prop where
  mem : ∀ n, MemSobolev p Ω (f n) (gf n)
  mem_lim : MemSobolev p Ω u gu
  tendsto_fun : ∀ q : ℝ≥0∞, ENNReal.HolderConjugate p q → ∀ h : E d → ℝ,
    MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, f n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))
  tendsto_grad : ∀ q : ℝ≥0∞, ENNReal.HolderConjugate p q → ∀ h : E d → E d,
    MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪gf n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪gu x, h x⟫))

/-! ## 1. Literature result not in Mathlib -/

/-- Rellich–Kondrachov: `W^{1,1}(B) ↪ L¹(B)` is compact for a ball `B`. -/
axiom rellich_kondrachov_ball (x₀ : E d) (r : ℝ)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hg : ∀ n, HasWeakGradient (ball x₀ r) (f n) (g n)) (C : ℝ≥0)
    (hf1 : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball x₀ r)) ≤ C)
    (hg1 : ∀ n, eLpNorm (g n) 1 (volume.restrict (ball x₀ r)) ≤ C) :
    ∃ (F : E d → ℝ) (s : ℕ → ℕ), StrictMono s ∧ Integrable F (volume.restrict (ball x₀ r)) ∧
      Tendsto (fun n => eLpNorm (f (s n) - F) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-! ## Weak gradient API (implicit in the paper) -/

lemma HasWeakGradient.mono {Ω Ω' : Set (E d)} {f g} (h : HasWeakGradient Ω f g)
    (hs : Ω' ⊆ Ω) : HasWeakGradient Ω' f g :=
  ⟨h.locInt.mono_set hs, h.locInt_grad.mono_set hs,
    fun φ h1 h2 h3 => h.integral_eq φ h1 h2 (h3.trans hs)⟩

theorem HasWeakGradient.congr_ae {Ω : Set (E d)} {f f' g} (h : HasWeakGradient Ω f g)
    (hf : f =ᵐ[volume.restrict Ω] f') : HasWeakGradient Ω f' g := by
  sorry

theorem HasWeakGradient.sub_affine {Ω : Set (E d)} {f g} (h : HasWeakGradient Ω f g)
    (m : Aff d) : HasWeakGradient Ω (fun x => f x - m.eval x) (fun x => g x - m.1) := by
  sorry

/-! ## 2. Preliminaries (paper §2) -/

/-- Lemma 2.1. -/
theorem lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ m : Aff d, Tendsto ℓ atTop (𝓝 m) ∧ g =ᵐ[volume.restrict K] m.eval := by
  sorry

/-- Lemma 2.2 (the key analytic step): a `W^{1,1}_loc` function cannot jump across a
hyperplane.  Assumes only `W^{1,1}_loc(B)`, slightly less than the paper. -/
theorem lemma_2_2 (θ : Aff d) (hθ : ‖θ.1‖ = 1) (x₀ : E d) (r : ℝ)
    (hmeet : Meets θ (ball x₀ r)) (q : Aff d)
    (hq : MemW11loc (ball x₀ r) ({x | 0 < θ.eval x}.indicator q.eval)) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-- Test of the definition of weak gradient (cf. Example 6.3): a step is not `W^{1,1}_loc`. -/
theorem step_not_memW11loc (θ : Aff d) (hθ : ‖θ.1‖ = 1) (x₀ : E d) (r : ℝ)
    (hmeet : Meets θ (ball x₀ r)) :
    ¬ MemW11loc (ball x₀ r) ({x | 0 < θ.eval x}.indicator (Aff.eval (0, 1))) := by
  intro h
  obtain ⟨A, hA⟩ := lemma_2_2 θ hθ x₀ r hmeet (0, 1) h
  have h1 : (0 : E d) = A • θ.1 := congrArg Prod.fst hA
  have h2 : (1 : ℝ) = A * θ.2 := congrArg Prod.snd hA
  have hθ0 : θ.1 ≠ 0 := by
    rw [← norm_ne_zero_iff, hθ]; exact one_ne_zero
  rcases smul_eq_zero.mp h1.symm with h0 | h0
  · simp [h0] at h2
  · exact hθ0 h0

/-- Test that the hypotheses of the weak statement are not vacuous. -/
theorem net_memSobolev {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : Params d N) (q : ℝ≥0∞) : ∃ g, MemSobolev q Ω (net p) g := by
  sorry

/-! ## 3. Sorting the neurons (paper §3) -/

/-- The conclusion of Proposition 3.1. -/
structure Clustering (Ω : Set (E d)) (p : ℕ → Params d N) where
  /-- the subsequence -/
  sub : ℕ → ℕ
  strictMono : StrictMono sub
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  /-- limit parameters `θ^(k)` -/
  θlim : Fin L → Aff d
  unit_lim : ∀ k, ‖(θlim k).1‖ = 1
  distinct : Pairwise fun j k => hyperplane (θlim j) ≠ hyperplane (θlim k)
  /-- re-oriented parameters `±θ_{i,n}` -/
  θ : ℕ → Fin N → Aff d
  unit : ∀ n i, ‖(θ n i).1‖ = 1
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (θlim k))
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, net (p (sub n)) x =
    (∑ k, ∑ i ∈ C k, (p (sub n)).a i * relu ((θ n i).eval x)) + (ℓ n).eval x
  neg_outside : ∀ k, ¬ Meets (θlim k) Ω → ∀ x ∈ Ω, (θlim k).eval x < 0
  /-- Proposition 3.1(ii): if `N` limit hyperplanes meet `Ω`, then `ℓ n` is constant. -/
  const_of_full : Nat.card {k // Meets (θlim k) Ω} = N → ∀ n, (ℓ n).1 = 0

namespace Clustering

variable {Ω : Set (E d)} {p : ℕ → Params d N} (S : Clustering Ω p)

open Classical in
/-- The paper's index set `K`. -/
def K : Finset (Fin S.L) := Finset.univ.filter fun k => Meets (S.θlim k) Ω

/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, (p (S.sub n)).a i * relu ((S.θ n i).eval x)

/-- `P_{k,n}` -/
def P (k : Fin S.L) (n : ℕ) : Aff d := ∑ i ∈ S.C k, (p (S.sub n)).a i • S.θ n i

lemma L_le : S.L ≤ N := by
  have h1 : ∑ _k : Fin S.L, 1 ≤ ∑ k, (S.C k).card :=
    Finset.sum_le_sum fun k _ => (S.C_nonempty k).card_pos
  have h2 : ∑ k, (S.C k).card = (Finset.univ.biUnion S.C).card :=
    (Finset.card_biUnion fun j _ k _ h => S.C_disjoint h).symm
  have h3 := Finset.card_le_univ (Finset.univ.biUnion S.C)
  simp at h1 h3
  omega

lemma card_K_le : S.K.card ≤ N :=
  le_trans (by simpa using Finset.card_le_univ S.K) S.L_le

lemma const_of_card_K (h : S.K.card = N) (n : ℕ) : (S.ℓ n).1 = 0 := by
  classical
  refine S.const_of_full ?_ n
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

/-- Proposition 3.1(i). -/
theorem v_eventually_zero {k : Fin S.L} (hk : k ∉ S.K) {D : Set (E d)}
    (hD : IsCompact D) (hDΩ : D ⊆ Ω) : ∀ᶠ n in atTop, EqOn (S.v k n) 0 D := by
  sorry

end Clustering

/-- Proposition 3.1.  No convergence of the functions is needed here. -/
theorem prop_3_1 {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (p : ℕ → Params d N) : Nonempty (Clustering Ω p) := by
  sorry

/-! ## 4. The affine function produced by a cluster (paper §4) -/

section Cluster

variable {Ω : Set (E d)} {p : ℕ → Params d N} (S : Clustering Ω p)

/-- A ball centred on `H_k` which avoids all other limit hyperplanes. -/
theorem exists_isolating_ball (hΩ : IsOpen Ω) {k : Fin S.L} (hk : k ∈ S.K) :
    ∃ x₀ r, 0 < r ∧ closedBall x₀ r ⊆ Ω ∧ (S.θlim k).eval x₀ = 0 ∧
      ∀ j ≠ k, Disjoint (hyperplane (S.θlim j)) (closedBall x₀ r) := by
  sorry

/-- Formula (4.2). -/
theorem local_representation {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hlim : TendstoL1loc Ω (fun n => net (p (S.sub n))) u)
    (k : Fin S.L) {x₀ : E d} {r : ℝ} (hr : 0 < r) (hsub : closedBall x₀ r ⊆ Ω)
    (hx₀ : (S.θlim k).eval x₀ = 0)
    (hiso : ∀ j ≠ k, Disjoint (hyperplane (S.θlim j)) (closedBall x₀ r)) :
    ∃ m q : Aff d, Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => m.eval x + {y | 0 < (S.θlim k).eval y}.indicator q.eval x := by
  sorry

/-- Proposition 4.1. -/
theorem prop_4_1 (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : MemW11loc Ω u)
    (hlim : TendstoL1loc Ω (fun n => net (p (S.sub n))) u)
    {k : Fin S.L} (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • S.θlim k)) := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨x₀, r, hr, hsub, hx₀, hiso⟩ := exists_isolating_ball S hΩ hk
  obtain ⟨m, q, hq, hrep⟩ := local_representation S hg.locInt hlim k hr hsub hx₀ hiso
  have hB := (hg.mono (ball_subset_closedBall.trans hsub)).sub_affine m
  have hw : MemW11loc (ball x₀ r)
      ({x | 0 < (S.θlim k).eval x}.indicator q.eval) := by
    refine ⟨_, hB.congr_ae ?_⟩
    filter_upwards [hrep] with x hx
    simp [hx]
  obtain ⟨A, hA⟩ := lemma_2_2 _ (S.unit_lim k) x₀ r ⟨x₀, hx₀, mem_ball_self hr⟩ q hw
  exact ⟨A, hA ▸ hq⟩

/-! ## 5. Passage to the limit and neuron count (paper §5) -/

/-- Formula (5.2). -/
theorem v_tendstoUniformlyOn {k : Fin S.L} (hk : k ∈ S.K) {A : ℝ}
    (hA : Tendsto (S.P k) atTop (𝓝 (A • S.θlim k)))
    {D : Set (E d)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (S.v k) (fun x => A * relu ((S.θlim k).eval x)) atTop
      {x ∈ D | ∀ j ∈ S.K, ε ≤ |(S.θlim j).eval x|} := by
  sorry

/-- Proposition 5.1. -/
theorem prop_5_1 (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hlim : TendstoL1loc Ω (fun n => net (p (S.sub n))) u)
    (A : Fin S.L → ℝ) (hA : ∀ k ∈ S.K, Tendsto (S.P k) atTop (𝓝 (A k • S.θlim k))) :
    ∃ m : Aff d, Tendsto S.ℓ atTop (𝓝 m) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => (∑ k ∈ S.K, A k * relu ((S.θlim k).eval x)) + m.eval x := by
  sorry

end Cluster

/-- Neuron count: (2.2) and padding with zero neurons (needs `d ≥ 1`). -/
theorem mem_NN_of_representation [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {ι : Type*} (K : Finset ι) (A : ι → ℝ) (θ : ι → Aff d)
    (hθ : ∀ k ∈ K, ‖(θ k).1‖ = 1) (m : Aff d)
    (hcount : K.card < N ∨ K.card = N ∧ m.1 = 0) :
    (fun x => (∑ k ∈ K, A k * relu ((θ k).eval x)) + m.eval x) ∈ NN Ω N := by
  sorry

/-! ## 6. Theorem 1.1 -/

lemma NN_congr {Ω : Set (E d)} {u w : E d → ℝ} (h : u =ᵐ[volume.restrict Ω] w)
    (hw : w ∈ NN Ω N) : u ∈ NN Ω N := by
  obtain ⟨p, hp⟩ := hw
  exact ⟨p, h.trans hp⟩

/-- Theorem 1.1, first statement. -/
theorem theorem_1_1_L1loc [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (f : ℕ → E d → ℝ) (hf : ∀ n, f n ∈ NN Ω N)
    (u : E d → ℝ) (hu : MemW11loc Ω u) (hlim : TendstoL1loc Ω f u) :
    u ∈ NN Ω N := by
  choose p hp using hf
  obtain ⟨S⟩ := prop_3_1 hb hc.isPreconnected p
  have hlim' : TendstoL1loc Ω (fun n => net (p (S.sub n))) u := by
    intro K hK hKΩ
    refine ((hlim K hK hKΩ).comp S.strictMono.tendsto_atTop).congr fun n => ?_
    have h : f (S.sub n) =ᵐ[volume.restrict K] net (p (S.sub n)) :=
      ae_restrict_of_ae_restrict_of_subset hKΩ (hp (S.sub n))
    exact eLpNorm_congr_ae (h.sub (ae_eq_refl u))
  have h41 : ∀ k, ∃ A : ℝ, k ∈ S.K → Tendsto (S.P k) atTop (𝓝 (A • S.θlim k)) := by
    intro k
    by_cases hk : k ∈ S.K
    · obtain ⟨A, hA⟩ := prop_4_1 S hΩ hu hlim' hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using h41
  have huloc : LocallyIntegrableOn u Ω := hu.choose_spec.locInt
  obtain ⟨m, hm, hrep⟩ := prop_5_1 S hΩ hc.nonempty huloc hlim' A hA
  refine NN_congr hrep (mem_NN_of_representation hΩ hb S.K A S.θlim
    (fun k _ => S.unit_lim k) m ?_)
  rcases S.card_K_le.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, tendsto_nhds_unique hm.fst_nhds ?_⟩
    simp only [S.const_of_card_K h]
    exact tendsto_const_nhds

/-! ### The weak (weak-*) statement -/

/-- Uniform boundedness: test with `L^q`, then with `sign (f n)` and `gf n / ‖gf n‖`. -/
theorem weak_bounded {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (E d)}
    {f : ℕ → E d → ℝ} {gf : ℕ → E d → E d} {u : E d → ℝ} {gu : E d → E d}
    (h : WeakTendstoSobolev p Ω f gf u gu) {B : Set (E d)} (hB : MeasurableSet B)
    (hBΩ : B ⊆ Ω) (hBfin : volume B ≠ ⊤) :
    ∃ C : ℝ≥0, (∀ n, eLpNorm (f n) 1 (volume.restrict B) ≤ C) ∧
      ∀ n, eLpNorm (gf n) 1 (volume.restrict B) ≤ C := by
  sorry

/-- Uses `rellich_kondrachov_ball`, identification of the limit, subsequence principle. -/
theorem weak_tendsto_L1_ball {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (E d)}
    {f : ℕ → E d → ℝ} {gf : ℕ → E d → E d} {u : E d → ℝ} {gu : E d → E d}
    (h : WeakTendstoSobolev p Ω f gf u gu) {x₀ : E d} {r : ℝ} (hsub : closedBall x₀ r ⊆ Ω) :
    Tendsto (fun n => eLpNorm (f n - u) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0) := by
  sorry

/-- Finite covering of compact sets by balls. -/
theorem tendstoL1loc_of_balls {Ω : Set (E d)} (hΩ : IsOpen Ω) {f : ℕ → E d → ℝ}
    {u : E d → ℝ}
    (h : ∀ x₀ r, closedBall x₀ r ⊆ Ω →
      Tendsto (fun n => eLpNorm (f n - u) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)) :
    TendstoL1loc Ω f u := by
  sorry

/-- Theorem 1.1, "in particular": `1 ≤ p < ∞` weak, `p = ∞` weak-*. -/
theorem theorem_1_1_weak [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → E d → ℝ} {gf : ℕ → E d → E d} {u : E d → ℝ} {gu : E d → E d}
    (h : WeakTendstoSobolev p Ω f gf u gu) (hf : ∀ n, f n ∈ NN Ω N) :
    u ∈ NN Ω N :=
  theorem_1_1_L1loc hΩ hb hc f hf u ⟨gu, h.mem_lim.toHasWeakGradient⟩
    (tendstoL1loc_of_balls hΩ fun _ _ hsub => weak_tendsto_L1_ball hp h hsub)

end ReLUClosed
