import Mathlib

/-!
# Weak closedness of shallow ReLU networks: formalisation skeleton

`sorry` marks a result of the paper (or routine glue) still to be proved.
The only `axiom` is Rellich–Kondrachov on a ball.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace ReLUClosed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-! ## 1. Networks -/

def relu (t : ℝ) : ℝ := max t 0

/-- Affine functions `x ↦ ⟪v, x⟫ + q`, stored by coefficients: the space `A` of the paper. -/
abbrev Aff (E : Type*) := E × ℝ

def affEval (ℓ : Aff E) (x : E) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- `θ = (w, b)` with `‖w‖ = 1`. -/
abbrev Param (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1 × ℝ

def toAff (θ : Param E) : Aff E := ((θ.1 : E), θ.2)

def z (θ : Param E) (x : E) : ℝ := affEval (toAff θ) x

def hyper (θ : Param E) : Set E := {x | z θ x = 0}

structure Net (E : Type*) [NormedAddCommGroup E] (N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param E
  c : ℝ

def Net.eval {N : ℕ} (p : Net E N) (x : E) : ℝ := ∑ i, p.a i * relu (z (p.θ i) x) + p.c

/-- `N_N`: functions agreeing a.e. on `Ω` with a network of width `N`. -/
def NN (Ω : Set E) (N : ℕ) : Set (E → ℝ) :=
  {u | ∃ p : Net E N, u =ᵐ[volume.restrict Ω] p.eval}

/-! ## 2. Convergence and weak derivatives -/

def TendstoL1Loc (Ω : Set E) (f : ℕ → E → ℝ) (g : E → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is the weak derivative of `f` in direction `v` on `Ω`. -/
def HasWeakDirDeriv (Ω : Set E) (v : E) (f g : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * fderiv ℝ φ x v = -∫ x in Ω, g x * φ x

def MemW11loc (Ω : Set E) (f : E → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧
    ∀ v : E, ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakDirDeriv Ω v f g

/-- `f ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
structure HasWeakGrad (Ω : Set E) (p : ℝ≥0∞) (f : E → ℝ) (G : E → E) : Prop where
  memLp : MemLp f p (volume.restrict Ω)
  memLp_grad : MemLp G p (volume.restrict Ω)
  weak : ∀ v : E, HasWeakDirDeriv Ω v f (fun x => ⟪G x, v⟫)

/-- Testing against `L^q`. With `q` conjugate to `p` this is weak convergence in `L^p`
for `p < ∞`, and weak-∗ convergence for `p = ∞`. -/
def WeakTendstoLp (Ω : Set E) (q : ℝ≥0∞) (f : ℕ → E → ℝ) (g : E → ℝ) : Prop :=
  ∀ h : E → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, f n x * h x) atTop (𝓝 (∫ x in Ω, g x * h x))

/-! ## Literature result not in Mathlib -/

/-- Rellich–Kondrachov, `W^{1,1}(B) ⊂⊂ L^1(B)` for a ball `B`
(e.g. Evans, *Partial Differential Equations*, §5.7). -/
axiom rellich_kondrachov_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (x₀ : E) (r : ℝ) (hr : 0 < r) (f : ℕ → E → ℝ) (G : ℕ → E → E) (C : ℝ≥0)
    (hf : ∀ n, HasWeakGrad (ball x₀ r) 1 (f n) (G n))
    (hfC : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball x₀ r)) ≤ C)
    (hGC : ∀ n, eLpNorm (G n) 1 (volume.restrict (ball x₀ r)) ≤ C) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : E → ℝ, MemLp g 1 (volume.restrict (ball x₀ r)) ∧
      Tendsto (fun n => eLpNorm (f (s n) - g) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-! ## 3. Preliminaries (paper §2) -/

lemma z_neg (θ : Param E) (x : E) : z (-θ) x = -z θ x := by
  simp [z, affEval, toAff, inner_neg_left]; ring

/-- (2.1) -/
lemma relu_flip (a : ℝ) (θ : Param E) (x : E) :
    a * relu (z θ x) = a * relu (z (-θ) x) + a * z θ x := by
  have h : relu (z θ x) = relu (-z θ x) + z θ x := by
    rcases le_total (z θ x) 0 with h | h <;> simp [relu, h]
  rw [z_neg, h]; ring

lemma hyper_eq_iff (θ θ' : Param E) : hyper θ = hyper θ' ↔ θ' = θ ∨ θ' = -θ := by
  sorry

lemma volume_hyper (θ : Param E) : volume (hyper θ) = 0 := by
  sorry

/-- (2.2), including the case of a constant: an affine function costs at most one neuron. -/
lemma affine_one_neuron {Ω : Set E} (hb : Bornology.IsBounded Ω) (ℓ : Aff E) :
    ∃ (a : ℝ) (θ : Param E) (c : ℝ), ∀ x ∈ Ω, affEval ℓ x = a * relu (z θ x) + c := by
  obtain ⟨ρ, hρ⟩ := hb.exists_norm_le
  obtain ⟨v, q⟩ := ℓ
  by_cases hv : v = 0
  · obtain ⟨w, hw⟩ := exists_norm_eq E zero_le_one
    exact ⟨0, (⟨w, by simpa using hw⟩, 0), q, fun x _ => by simp [affEval, hv]⟩
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨‖v‖, (⟨‖v‖⁻¹ • v, by simp [norm_smul, hv']⟩, ρ), q - ‖v‖ * ρ, fun x hx => ?_⟩
  have hin : |⟪‖v‖⁻¹ • v, x⟫| ≤ ρ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa [norm_smul, hv'] using hρ x hx
  have h0 : 0 ≤ ⟪‖v‖⁻¹ • v, x⟫ + ρ := by linarith [(abs_le.1 hin).1]
  simp only [affEval, z, toAff, relu]
  rw [max_eq_left h0, real_inner_smul_left]
  field_simp
  ring

/-- Lemma 2.1 -/
theorem lemma_2_1 {K : Set E} (hK : IsCompact K) (hK' : (interior K).Nonempty)
    (ℓ : ℕ → Aff E) (g : E → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => eLpNorm (affEval (ℓ n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff E, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] affEval ℓ₀ := by
  sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 (θ : Param E) (x₀ : E) (r : ℝ) (hH : (hyper θ ∩ ball x₀ r).Nonempty)
    (q : Aff E) (hq : MemW11loc (ball x₀ r) ({x | 0 < z θ x}.indicator (affEval q))) :
    ∃ A : ℝ, q = A • toAff θ := by
  sorry

/-! ## 4. Sorting the neurons (paper §3) -/

lemma constant_sign {Ω : Set E} (hΩ : IsPreconnected Ω) (θ : Param E) (h : hyper θ ∩ Ω = ∅) :
    (∀ x ∈ Ω, 0 < z θ x) ∨ (∀ x ∈ Ω, z θ x < 0) := by
  sorry

lemma tendsto_z_uniformlyOn {D : Set E} (hD : Bornology.IsBounded D)
    {θ : ℕ → Param E} {θ₀ : Param E} (h : Tendsto θ atTop (𝓝 θ₀)) :
    TendstoUniformlyOn (fun n => z (θ n)) (z θ₀) atTop D := by
  sorry

/-- The conclusion of Proposition 3.1, as data. -/
structure Clustering {N : ℕ} (Ω : Set E) (p : ℕ → Net E N) where
  /-- the subsequence -/
  s : ℕ → ℕ
  s_mono : StrictMono s
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise (fun j k => Disjoint (C j) (C k))
  θlim : Fin L → Param E
  hyper_injective : Function.Injective (fun k => hyper (θlim k))
  /-- reoriented inner parameters -/
  θ : ℕ → Fin N → Param E
  orient : ∀ i, (∀ n, θ n i = (p (s n)).θ i) ∨ (∀ n, θ n i = -(p (s n)).θ i)
  ℓ : ℕ → Aff E
  decomp : ∀ n, ∀ x ∈ Ω, (p (s n)).eval x =
    (∑ k, ∑ i ∈ C k, (p (s n)).a i * relu (z (θ n i) x)) + affEval (ℓ n) x
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (θlim k))

namespace Clustering

variable {N : ℕ} {Ω : Set E} {p : ℕ → Net E N} (c : Clustering Ω p)

/-- `v_{k,n}` -/
def v (k : Fin c.L) (n : ℕ) (x : E) : ℝ :=
  ∑ i ∈ c.C k, (p (c.s n)).a i * relu (z (c.θ n i) x)

/-- `P_{k,n}`, (4.1) -/
def P (k : Fin c.L) (n : ℕ) : Aff E :=
  ∑ i ∈ c.C k, (p (c.s n)).a i • toAff (c.θ n i)

open Classical in
/-- The index set `K`: limit hyperplanes meeting `Ω`. -/
def K : Finset (Fin c.L) := Finset.univ.filter fun k => (hyper (c.θlim k) ∩ Ω).Nonempty

lemma card_K_le : c.K.card ≤ N := by
  have hL : c.L ≤ N := by
    choose f hf using c.C_nonempty
    have hinj : Function.Injective f := fun j k h => by
      by_contra hne
      exact Finset.disjoint_left.1 (c.C_disjoint hne) (hf j) (h ▸ hf k)
    simpa using Fintype.card_le_of_injective f hinj
  exact (Finset.card_le_univ _).trans (by simpa using hL)

end Clustering

/-- Proposition 3.1, including (i) and (ii). -/
theorem prop_3_1 {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    {N : ℕ} (p : ℕ → Net E N) :
    ∃ c : Clustering Ω p,
      (∀ k ∉ c.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, c.v k n x = 0) ∧
      (c.K.card = N → ∀ n, (c.ℓ n).1 = 0) := by
  sorry

/-! ## 5. The affine function produced by a cluster (paper §4) -/

/-- A ball around a point of `H_k` that meets no other limit hyperplane. -/
lemma exists_good_ball {Ω : Set E} (hΩ : IsOpen Ω) {N : ℕ} {p : ℕ → Net E N}
    (c : Clustering Ω p) {k : Fin c.L} (hk : k ∈ c.K) :
    ∃ x₀ : E, ∃ r > 0, x₀ ∈ hyper (c.θlim k) ∧ closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyper (c.θlim j)) := by
  sorry

/-- (4.2): on a good ball, `P_{k,n}` converges and the limit `u` jumps by its limit. -/
lemma local_jump {Ω : Set E} {N : ℕ} {p : ℕ → Net E N} (c : Clustering Ω p)
    {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1Loc Ω (fun n => (p (c.s n)).eval) u)
    {k : Fin c.L} {x₀ : E} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ hyper (c.θlim k))
    (hB : closedBall x₀ r ⊆ Ω)
    (hsep : ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyper (c.θlim j))) :
    ∃ m q : Aff E, Tendsto (c.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => affEval m x + {y | 0 < z (c.θlim k) y}.indicator (affEval q) x := by
  sorry

/-- Proposition 4.1 -/
theorem prop_4_1 {Ω : Set E} (hΩ : IsOpen Ω) {N : ℕ} {p : ℕ → Net E N} (c : Clustering Ω p)
    {u : E → ℝ} (hu : MemW11loc Ω u)
    (hconv : TendstoL1Loc Ω (fun n => (p (c.s n)).eval) u) :
    ∀ k ∈ c.K, ∃ A : ℝ, Tendsto (c.P k) atTop (𝓝 (A • toAff (c.θlim k))) := by
  -- `exists_good_ball`, `local_jump`, restriction of `hu` to the ball, `lemma_2_2`
  sorry

/-! ## 6. Proof of the main theorem (paper §5) -/

/-- (5.2) -/
lemma cluster_uniform_limit {Ω : Set E} (hb : Bornology.IsBounded Ω) {N : ℕ}
    {p : ℕ → Net E N} (c : Clustering Ω p) {k : Fin c.L} {A : ℝ}
    (hA : Tendsto (c.P k) atTop (𝓝 (A • toAff (c.θlim k))))
    {D : Set E} (hD : D ⊆ Ω) (hDc : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (c.v k) (fun x => A * relu (z (c.θlim k) x)) atTop
      {x ∈ D | ε ≤ |z (c.θlim k) x|} := by
  sorry

/-- Proposition 5.1 -/
theorem prop_5_1 {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) {N : ℕ}
    {p : ℕ → Net E N} (c : Clustering Ω p) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1Loc Ω (fun n => (p (c.s n)).eval) u)
    (hout : ∀ k ∉ c.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, c.v k n x = 0)
    (A : Fin c.L → ℝ) (hA : ∀ k ∈ c.K, Tendsto (c.P k) atTop (𝓝 (A k • toAff (c.θlim k)))) :
    ∃ ℓ₀ : Aff E, Tendsto c.ℓ atTop (𝓝 ℓ₀) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => (∑ k ∈ c.K, A k * relu (z (c.θlim k) x)) + affEval ℓ₀ x := by
  sorry

/-! ### Assembly (proved) -/

/-- A network with at most `N` neurons is in `N_N`. -/
lemma mem_NN_of_sum {ι : Type*} {Ω : Set E} {N : ℕ} (S : Finset ι) (hS : S.card ≤ N)
    (a : ι → ℝ) (θ : ι → Param E) (c : ℝ) {u : E → ℝ}
    (hu : u =ᵐ[volume.restrict Ω] fun x => (∑ i ∈ S, a i * relu (z (θ i) x)) + c) :
    u ∈ NN Ω N := by
  obtain ⟨w, hw⟩ := exists_norm_eq E zero_le_one
  let θ₀ : Param E := (⟨w, by simpa using hw⟩, 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hS
  refine ⟨⟨Fin.append (fun j => a (S.equivFin.symm j)) (fun _ : Fin m => 0),
    Fin.append (fun j => θ (S.equivFin.symm j)) (fun _ : Fin m => θ₀), c⟩,
    hu.trans (ae_of_all _ fun x => ?_)⟩
  simp only [Net.eval, Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_coe_sort S,
    ← S.equivFin.symm.sum_comp (fun i => a i * relu (z (θ i) x))]

/-- Theorem 1.1, first statement. -/
theorem theorem_1_1 {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) {N : ℕ} {un : ℕ → E → ℝ} {u : E → ℝ}
    (hun : ∀ n, un n ∈ NN Ω N) (hu : MemW11loc Ω u) (hconv : TendstoL1Loc Ω un u) :
    u ∈ NN Ω N := by
  choose p hp using hun
  obtain ⟨c, hout, hfull⟩ := prop_3_1 hΩ hb hc p
  have hconv' : TendstoL1Loc Ω (fun n => (p (c.s n)).eval) u := by
    intro D hD hDc
    refine ((hconv D hD hDc).comp c.s_mono.tendsto_atTop).congr fun n => ?_
    have h : un (c.s n) =ᵐ[volume.restrict D] (p (c.s n)).eval :=
      ae_restrict_of_ae_restrict_of_subset hD (hp (c.s n))
    exact eLpNorm_congr_ae (h.sub EventuallyEq.rfl)
  have h41 := prop_4_1 hΩ c hu hconv'
  choose! A hA using h41
  obtain ⟨ℓ₀, hℓ, hrep⟩ := prop_5_1 hΩ hc.nonempty hb c hu.1 hconv' hout A hA
  rcases c.card_K_le.lt_or_eq with hlt | heq
  · -- a spare neuron pays for the affine function
    classical
    obtain ⟨a, θ, q, haff⟩ := affine_one_neuron hb ℓ₀
    refine mem_NN_of_sum c.K.insertNone (by simpa using hlt)
      (fun o => o.elim a A) (fun o => o.elim θ c.θlim) q ?_
    filter_upwards [hrep, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    rw [hx, haff x hxΩ, Finset.sum_insertNone]
    simp only [Option.elim]; ring
  · -- no spare neuron, but then `ℓ₀` is constant
    have h0 : ℓ₀.1 = 0 := by
      have h1 : Tendsto (fun n => (c.ℓ n).1) atTop (𝓝 ℓ₀.1) := hℓ.fst_nhds
      simp only [hfull heq] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    refine mem_NN_of_sum c.K heq.le A c.θlim ℓ₀.2 (hrep.trans (ae_of_all _ fun x => ?_))
    simp [affEval, h0]

/-! ## 7. Second statement of Theorem 1.1 -/

/-- Non-vacuity check: networks do belong to `W^{1,p}(Ω)` on bounded `Ω`. -/
lemma net_hasWeakGrad {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {N : ℕ} (net : Net E N) (p : ℝ≥0∞) : ∃ G, HasWeakGrad Ω p net.eval G := by
  sorry

lemma memW11loc_of_hasWeakGrad {Ω : Set E} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} {G : E → E}
    (h : HasWeakGrad Ω p f G) : MemW11loc Ω f := by
  sorry

/-- Weak (weak-∗) convergence in `W^{1,p}` implies `L^1_loc` convergence. -/
lemma tendstoL1Loc_of_weak {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un : ℕ → E → ℝ} {Gn : ℕ → E → E} {u : E → ℝ} {G : E → E}
    (hn : ∀ n, HasWeakGrad Ω p (un n) (Gn n)) (h : HasWeakGrad Ω p u G)
    (hw : WeakTendstoLp Ω q un u)
    (hwG : ∀ v : E, WeakTendstoLp Ω q (fun n x => ⟪Gn n x, v⟫) (fun x => ⟪G x, v⟫)) :
    TendstoL1Loc Ω un u := by
  -- on balls: Banach–Steinhaus for the bounds, then `rellich_kondrachov_ball`
  sorry

/-- Theorem 1.1, second statement: `1 ≤ p < ∞` (weak) and `p = ∞` (weak-∗). -/
theorem theorem_1_1_weak {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) {N : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un : ℕ → E → ℝ} {Gn : ℕ → E → E} {u : E → ℝ} {G : E → E}
    (hun : ∀ n, un n ∈ NN Ω N)
    (hn : ∀ n, HasWeakGrad Ω p (un n) (Gn n)) (h : HasWeakGrad Ω p u G)
    (hw : WeakTendstoLp Ω q un u)
    (hwG : ∀ v : E, WeakTendstoLp Ω q (fun n x => ⟪Gn n x, v⟫) (fun x => ⟪G x, v⟫)) :
    u ∈ NN Ω N :=
  theorem_1_1 hΩ hb hc hun
    (memW11loc_of_hasWeakGrad (ENNReal.HolderConjugate.one_le p q) h)
    (tendstoL1Loc_of_weak hΩ hb hn h hw hwG)

end ReLUClosed

#print axioms ReLUClosed.theorem_1_1
#print axioms ReLUClosed.mem_NN_of_sum
#print axioms ReLUClosed.affine_one_neuron
