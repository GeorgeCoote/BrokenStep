/-
Formalisation skeleton for Theorem 1.1 of
"Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

`sorry`  = still to be proved (see PLAN.md).
`axiom`  = standard literature result that is not in Mathlib (only Rellich–Kondrachov).
The assembly of the main theorem from the intermediate results is proved.
-/
import Mathlib

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace ReLUClosed

variable {d N : ℕ}

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- A neuron parameter `θ = (w, b)` with `‖w‖ = 1`. Negation `-θ` and the product
topology are inherited from the instances on the sphere and on `ℝ`. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- The space `A` of affine functions, as coefficient pairs `(v, q)`. -/
abbrev Aff (d : ℕ) := E d × ℝ

def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

namespace Param

def z (θ : Param d) (x : E d) : ℝ := ⟪(θ.1 : E d), x⟫ + θ.2

def hyp (θ : Param d) : Set (E d) := {x | θ.z x = 0}

def Meets (θ : Param d) (Ω : Set (E d)) : Prop := (θ.hyp ∩ Ω).Nonempty

def toAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

end Param

/-- Parameters of a network with `N` neurons, formula (1.1). -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval (f : Net d N) (x : E d) : ℝ := (∑ i, f.a i * relu ((f.θ i).z x)) + f.c

/-- `u ∈ N_N`: `u` agrees a.e. on `Ω` with a network. Values of `u` outside `Ω` are irrelevant. -/
def MemNN (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ f : Net d N, u =ᵐ[volume.restrict Ω] f.eval

/-- Convergence in `L¹_loc(Ω)`. Uses `eLpNorm` (value in `ℝ≥0∞`) and not the Bochner
integral, which would be `0` on non-integrable differences. -/
def TendstoL1Loc (Ω : Set (E d)) (f : ℕ → E d → ℝ) (g : E d → ℝ) : Prop :=
  ∀ D ⊆ Ω, IsCompact D →
    Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict D)) atTop (𝓝 0)

structure IsTestFunction (U : Set (E d)) (φ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ U

/-- `g` is the weak gradient of `u` on `U`. -/
structure HasWeakGradient (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop where
  locInt : LocallyIntegrableOn u U
  locInt_grad : LocallyIntegrableOn g U
  integral_eq : ∀ φ, IsTestFunction U φ → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x

/-- `u ∈ W^{1,1}_loc(U)`. -/
def MemW11loc (U : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGradient U u g

/-- `u ∈ W^{1,p}(U)` with gradient `g`. -/
structure MemW1p (U : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : Prop where
  weak : HasWeakGradient U u g
  memLp : MemLp u p (volume.restrict U)
  memLp_grad : MemLp g p (volume.restrict U)

/-- Weak convergence in `W^{1,p}(U)` for `1 ≤ p < ∞`, weak-∗ convergence for `p = ∞`:
in both cases one tests `u` and `∇u` against `L^q`, `1/p + 1/q = 1`. -/
structure WeakTendstoW1p (U : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u' : E d → ℝ) (g' : E d → E d) : Prop where
  mem : ∀ n, MemW1p U p (u n) (g n)
  mem_lim : MemW1p U p u' g'
  tendsto : ∀ q, p.HolderConjugate q → ∀ h : E d → ℝ, MemLp h q (volume.restrict U) →
    Tendsto (fun n => ∫ x in U, u n x * h x) atTop (𝓝 (∫ x in U, u' x * h x))
  tendsto_grad : ∀ q, p.HolderConjugate q → ∀ H : E d → E d, MemLp H q (volume.restrict U) →
    Tendsto (fun n => ∫ x in U, ⟪g n x, H x⟫) atTop (𝓝 (∫ x in U, ⟪g' x, H x⟫))

/-! ## 1. Preliminaries (Section 2) -/

/-- (2.1) -/
lemma relu_neuron_flip (a : ℝ) (θ : Param d) (x : E d) :
    a * relu (θ.z x) = a * relu ((-θ).z x) + a * θ.z x := by
  have h : (-θ).z x = -θ.z x := by
    simp only [Param.z, Prod.fst_neg, Prod.snd_neg, coe_neg_sphere, inner_neg_left]; ring
  rw [h, relu, relu]
  rcases le_total (θ.z x) 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]; ring
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]; ring

/-- Lemma 2.1. -/
lemma aff_tendsto_of_L1 {D : Set (E d)} (hD : IsCompact D) (hint : (interior D).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict D)) atTop (𝓝 0)) :
    ∃ l : Aff d, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict D] l.eval := by
  sorry

/-- Analytic core of Lemma 2.2. Replaces the surface measure `dH^{d-1}` of the paper by
Lebesgue measure on `wᗮ`; proved by Fubini in the splitting `ℝ w ⊕ wᗮ`. -/
lemma tendsto_slab (θ : Param d) (F : E d → ℝ) (hF : Continuous F) (hFc : HasCompactSupport F)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun m : ℝ => ∫ x in {x | 0 < θ.z x}, F x * (m * deriv χ (m * θ.z x))) atTop
      (𝓝 (-χ 0 * ∫ y : (ℝ ∙ (θ.1 : E d))ᗮ, F ((y : E d) - θ.2 • (θ.1 : E d)))) := by
  sorry

/-- (2.3) with `φ = ψ χ(m z)` and `m → ∞`: the trace of `q` on the hyperplane vanishes. -/
lemma integral_hyp_eq_zero {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (hW : MemW11loc (ball c r) ({x | 0 < θ.z x}.indicator q.eval))
    (ψ : E d → ℝ) (hψ : IsTestFunction (ball c r) ψ) :
    ∫ y : (ℝ ∙ (θ.1 : E d))ᗮ,
      q.eval ((y : E d) - θ.2 • (θ.1 : E d)) * ψ ((y : E d) - θ.2 • (θ.1 : E d)) = 0 := by
  sorry

/-- An affine function vanishing on a non-empty open piece of `H_θ` is a multiple of `z_θ`. -/
lemma aff_eq_smul_of_vanish {U : Set (E d)} (hU : IsOpen U) (θ : Param d) (hθ : θ.Meets U)
    (q : Aff d) (hq : ∀ ψ, IsTestFunction U ψ →
      ∫ y : (ℝ ∙ (θ.1 : E d))ᗮ,
        q.eval ((y : E d) - θ.2 • (θ.1 : E d)) * ψ ((y : E d) - θ.2 • (θ.1 : E d)) = 0) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-- Lemma 2.2 (stated with the weaker hypothesis `W^{1,1}_loc(B)`). -/
lemma eq_smul_of_indicator_memW11 {c : E d} {r : ℝ} (θ : Param d) (hθ : θ.Meets (ball c r))
    (q : Aff d) (hW : MemW11loc (ball c r) ({x | 0 < θ.z x}.indicator q.eval)) :
    ∃ A : ℝ, q = A • θ.toAff :=
  aff_eq_smul_of_vanish isOpen_ball θ hθ q (integral_hyp_eq_zero θ q hW)

/-! ## 2. Sorting the neurons (Section 3) -/

/-- The data and conclusions of Proposition 3.1 for a sequence of networks. -/
structure Decomposition (Ω : Set (E d)) (net : ℕ → Net d N) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise (Function.onFun Disjoint C)
  /-- the limit parameters `θ^(k)` -/
  lim : Fin L → Param d
  hyp_injective : Function.Injective fun k => (lim k).hyp
  /-- the parameters `θ_{i,n}` after re-orientation -/
  θ : ℕ → Fin N → Param d
  orient : ∀ n i, θ n i = (net n).θ i ∨ θ n i = -(net n).θ i
  ℓ : ℕ → Aff d
  tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (lim k))
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (net n).eval x =
    (∑ k, ∑ i ∈ C k, (net n).a i * relu ((θ n i).z x)) + (ℓ n).eval x
  /-- Proposition 3.1 (i). Only on compact `D ⊆ Ω`; it is false on all of `Ω`. -/
  vanish : ∀ k, ¬ (lim k).Meets Ω → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, (net n).a i * relu ((θ n i).z x) = 0
  /-- Proposition 3.1 (ii) -/
  const : open Classical in
    (Finset.univ.filter fun k => (lim k).Meets Ω).card = N → ∀ n, (ℓ n).1 = 0

namespace Decomposition

variable {Ω : Set (E d)} {net : ℕ → Net d N} (S : Decomposition Ω net)

/-- The cluster `v_{k,n}`. -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, (net n).a i * relu ((S.θ n i).z x)

/-- (4.1) -/
def P (k : Fin S.L) (n : ℕ) : Aff d := ∑ i ∈ S.C k, (net n).a i • (S.θ n i).toAff

open Classical in
/-- The set `K` of clusters whose limit hyperplane meets `Ω`. -/
def K : Finset (Fin S.L) := Finset.univ.filter fun k => (S.lim k).Meets Ω

lemma mem_K {k : Fin S.L} : k ∈ S.K ↔ (S.lim k).Meets Ω := by
  classical simp [K]

lemma L_le : S.L ≤ N := by
  choose i hi using S.C_nonempty
  have hinj : Function.Injective i := by
    intro j k hjk
    by_contra hne
    exact Finset.disjoint_left.1 (S.C_disjoint hne) (hi j) (hjk ▸ hi k)
  simpa using Fintype.card_le_of_injective i hinj

lemma card_K_le : S.K.card ≤ N :=
  (Finset.card_le_univ _).trans (by simpa using S.L_le)

end Decomposition

/-- Proposition 3.1. -/
theorem prop_3_1 {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (net : ℕ → Net d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Decomposition Ω (net ∘ φ)) := by
  sorry

/-! ## 3. The affine function produced by a cluster (Section 4) -/

section
variable {Ω : Set (E d)} {net : ℕ → Net d N} (S : Decomposition Ω net)

/-- A ball on the `k`-th limit hyperplane, away from all the others. -/
lemma exists_isolating_ball (hΩ : IsOpen Ω) {k : Fin S.L} (hk : k ∈ S.K) :
    ∃ x₀ r, 0 < r ∧ x₀ ∈ (S.lim k).hyp ∧ closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (S.lim j).hyp := by
  sorry

/-- (4.2): the local form of the limit near `x₀`. -/
lemma local_form {u : E d → ℝ} (hconv : TendstoL1Loc Ω (fun n => (net n).eval) u)
    {k : Fin S.L} {x₀ : E d} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ (S.lim k).hyp)
    (hsub : closedBall x₀ r ⊆ Ω)
    (hiso : ∀ j ≠ k, Disjoint (closedBall x₀ r) (S.lim j).hyp) :
    ∃ m q : Aff d, Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => m.eval x + {x | 0 < (S.lim k).z x}.indicator q.eval x := by
  sorry

/-- Subtracting an affine function preserves `W^{1,1}_loc`. -/
lemma memW11loc_sub_aff {U : Set (E d)} (hU : IsOpen U) {u : E d → ℝ} (h : MemW11loc U u)
    (m : Aff d) : MemW11loc U (fun x => u x - m.eval x) := by
  sorry

/-- Restriction and a.e. congruence for `W^{1,1}_loc`. -/
lemma memW11loc_congr_mono {U V : Set (E d)} (hV : IsOpen V) (hVU : V ⊆ U) {u u' : E d → ℝ}
    (h : MemW11loc U u) (he : u =ᵐ[volume.restrict V] u') : MemW11loc V u' := by
  sorry

/-- Proposition 4.1. -/
theorem prop_4_1 (hΩ : IsOpen Ω) {u : E d → ℝ}
    (hconv : TendstoL1Loc Ω (fun n => (net n).eval) u) (hu : MemW11loc Ω u)
    {k : Fin S.L} (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
  obtain ⟨x₀, r, hr, hx₀, hsub, hiso⟩ := exists_isolating_ball S hΩ hk
  obtain ⟨m, q, hq, hform⟩ := local_form S hconv hr hx₀ hsub hiso
  have hball : ball x₀ r ⊆ Ω := ball_subset_closedBall.trans hsub
  have h1 : MemW11loc (ball x₀ r) (fun x => u x - m.eval x) :=
    memW11loc_sub_aff isOpen_ball
      (memW11loc_congr_mono isOpen_ball hball hu (Filter.EventuallyEq.refl _ u)) m
  have h2 : MemW11loc (ball x₀ r) ({x | 0 < (S.lim k).z x}.indicator q.eval) :=
    memW11loc_congr_mono isOpen_ball Subset.rfl h1 (by
      filter_upwards [hform] with x hx
      rw [hx]; ring)
  obtain ⟨A, hA⟩ := eq_smul_of_indicator_memW11 (S.lim k) ⟨x₀, hx₀, mem_ball_self hr⟩ q h2
  exact ⟨A, hA ▸ hq⟩

/-! ## 4. Passing to the limit (Section 5) -/

/-- (5.2). Only the distance to the `k`-th hyperplane matters. -/
lemma cluster_tendstoUniformlyOn {D : Set (E d)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε)
    {k : Fin S.L} {A : ℝ} (hA : Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff))) :
    TendstoUniformlyOn (S.v k) (fun x => A * relu ((S.lim k).z x)) atTop
      {x ∈ D | ε ≤ |(S.lim k).z x|} := by
  sorry

/-- Proposition 5.1. Needs `Ω` non-empty, otherwise `ℓ_n` need not converge. -/
theorem prop_5_1 (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {u : E d → ℝ}
    (hconv : TendstoL1Loc Ω (fun n => (net n).eval) u) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.K, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ l : Aff d, Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω] fun x => (∑ k ∈ S.K, A k * relu ((S.lim k).z x)) + l.eval x := by
  sorry

end

/-! ## 5. Counting neurons and the main theorem -/

/-- At most `N` neurons can be padded to exactly `N` by zero output weights. -/
lemma exists_net_of_card_le {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ N)
    (a : ι → ℝ) (θ : ι → Param d) (c : ℝ) (θ₀ : Param d) :
    ∃ f : Net d N, ∀ x, f.eval x = (∑ j, a j * relu ((θ j).z x)) + c := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin N) (by simpa using hι)
  refine ⟨⟨Function.extend e a 0, Function.extend e θ (fun _ => θ₀), c⟩, fun x => ?_⟩
  simp only [Net.eval]
  congr 1
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) (fun j => ?_)
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
  · rw [e.injective.extend_apply, e.injective.extend_apply]

/-- The neuron count, including (2.2). -/
lemma exists_net_of_limit {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) {ι : Type*}
    (K : Finset ι) (hK : K.card ≤ N) (A : ι → ℝ) (θ : ι → Param d) (l : Aff d)
    (hfull : K.card = N → l.1 = 0) (θ₀ : Param d) :
    ∃ f : Net d N, ∀ x ∈ Ω, f.eval x = (∑ k ∈ K, A k * relu ((θ k).z x)) + l.eval x := by
  by_cases hv : l.1 = 0
  · obtain ⟨f, hf⟩ := exists_net_of_card_le (N := N) (ι := K) (by simpa using hK)
      (fun k => A k) (fun k => θ k) l.2 θ₀
    refine ⟨f, fun x _ => ?_⟩
    rw [hf, Finset.sum_coe_sort K (fun k => A k * relu ((θ k).z x))]
    simp [Aff.eval, hv]
  · have hlt : K.card < N := lt_of_le_of_ne hK fun h => hv (hfull h)
    obtain ⟨ρ, hρ⟩ := hΩb.exists_norm_le
    have hn : ‖l.1‖ ≠ 0 := norm_ne_zero_iff.2 hv
    let w : sphere (0 : E d) 1 := ⟨‖l.1‖⁻¹ • l.1, by simp [norm_smul, hn]⟩
    obtain ⟨f, hf⟩ := exists_net_of_card_le (N := N) (ι := K ⊕ Unit)
      (by simp; omega) (Sum.elim (fun k => A k) fun _ => ‖l.1‖)
      (Sum.elim (fun k => θ k) fun _ => (w, ρ)) (l.2 - ‖l.1‖ * ρ) θ₀
    refine ⟨f, fun x hx => ?_⟩
    have hz : Param.z (w, ρ) x = ‖l.1‖⁻¹ * ⟪l.1, x⟫ + ρ := by
      simp [Param.z, w, real_inner_smul_left]
    have hpos : 0 ≤ Param.z (w, ρ) x := by
      have h1 : |⟪(w : E d), x⟫| ≤ ρ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_eq_of_mem_sphere w, one_mul]; exact hρ x hx
      have := (abs_le.1 h1).1
      simp only [Param.z]; linarith
    have hr : relu (Param.z (w, ρ) x) = ‖l.1‖⁻¹ * ⟪l.1, x⟫ + ρ := by
      rw [relu, max_eq_left hpos, hz]
    rw [hf, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, hr]
    rw [Finset.sum_coe_sort K (fun k => A k * relu ((θ k).z x))]
    simp only [Aff.eval]
    field_simp
    ring

/-- **Theorem 1.1**, first statement. -/
theorem theorem_1_1 {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, MemNN Ω N (un n)) (hconv : TendstoL1Loc Ω un u) (hu : MemW11loc Ω u) :
    MemNN Ω N u := by
  choose net hnet using hun
  obtain ⟨φ, hφ, ⟨S⟩⟩ := prop_3_1 hΩb hΩc net
  have hconv' : TendstoL1Loc Ω (fun n => ((net ∘ φ) n).eval) u := by
    intro D hD hDc
    refine ((hconv D hD hDc).comp hφ.tendsto_atTop).congr fun n => ?_
    have he : un (φ n) =ᵐ[volume.restrict D] (net (φ n)).eval :=
      ae_restrict_of_ae_restrict_of_subset hD (hnet (φ n))
    exact eLpNorm_congr_ae (he.sub (Filter.EventuallyEq.refl _ u))
  have hAex : ∀ k, ∃ A : ℝ, k ∈ S.K → Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
    intro k
    by_cases hk : k ∈ S.K
    · obtain ⟨A, hA⟩ := prop_4_1 S hΩo hconv' hu hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hAex
  obtain ⟨l, hl, hlim⟩ := prop_5_1 S hΩo hΩc.nonempty hconv' A hA
  have hfull : S.K.card = N → l.1 = 0 := by
    classical
    intro h
    have h0 : ∀ n, (S.ℓ n).1 = 0 := S.const h
    have h1 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 l.1) := (continuous_fst.tendsto l).comp hl
    simp only [h0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨f, hf⟩ := exists_net_of_limit hΩb S.K S.card_K_le A S.lim l hfull
    ((net 0).θ ⟨0, hN⟩)
  refine ⟨f, hlim.trans ?_⟩
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
  exact (hf x hx).symm

/-! ## 6. The second statement: weak and weak-∗ convergence -/

/-- **Rellich–Kondrachov** on a ball: `W^{1,1}(B) ↪ L¹(B)` is compact.
(Evans, *PDE*, §5.7; Adams–Fournier, Thm. 6.3.) Not in Mathlib. -/
axiom rellich_kondrachov_W11_ball {d : ℕ} (c : E d) {r : ℝ} (hr : 0 < r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hu : ∀ n, MemW1p (ball c r) 1 (u n) (g n))
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hbd : ∀ n, eLpNorm (u n) 1 (volume.restrict (ball c r))
      + eLpNorm (g n) 1 (volume.restrict (ball c r)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E d → ℝ, MemLp v 1 (volume.restrict (ball c r)) ∧
      Tendsto (fun n => eLpNorm (u (φ n) - v) 1 (volume.restrict (ball c r))) atTop (𝓝 0)

/-- Weak(-∗) convergence in `W^{1,p}(Ω)` gives weak convergence in `W^{1,1}(B)`. -/
lemma weakTendsto_one_ball {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {un u g' g}
    (h : WeakTendstoW1p Ω p un g' u g) {c : E d} {r : ℝ} (hB : closedBall c r ⊆ Ω) :
    WeakTendstoW1p (ball c r) 1 un g' u g := by
  sorry

/-- Uniform boundedness principle (`banach_steinhaus` on `L^∞(B)`). -/
lemma bounded_of_weakTendsto {c : E d} {r : ℝ} {un u g' g}
    (h : WeakTendstoW1p (ball c r) 1 un g' u g) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n, eLpNorm (un n) 1 (volume.restrict (ball c r))
      + eLpNorm (g' n) 1 (volume.restrict (ball c r)) ≤ M := by
  sorry

/-- Compactness plus identification of the limit, by the subsequence principle. -/
lemma tendsto_L1_ball {c : E d} {r : ℝ} (hr : 0 < r) {un u g' g}
    (h : WeakTendstoW1p (ball c r) 1 un g' u g) :
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball c r))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨M, hM, hbd⟩ := bounded_of_weakTendsto h
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, v, hv, hlim⟩ := rellich_kondrachov_W11_ball c hr (fun n => un (ns n))
    (fun n => g' (ns n)) (fun n => h.mem (ns n)) M hM (fun n => hbd (ns n))
  refine ⟨φ, ?_⟩
  have hu : MemLp u 1 (volume.restrict (ball c r)) := h.mem_lim.memLp
  have huv : u =ᵐ[volume.restrict (ball c r)] v := by
    have hzero : ∀ᵐ x, x ∈ ball c r → (u - v) x = 0 := by
      refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (IntegrableOn.locallyIntegrableOn ((hu.sub hv).integrable le_rfl)) fun ψ hψ hψc _ => ?_
      obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ.continuous
      have hψtop : MemLp ψ ∞ (volume.restrict (ball c r)) :=
        MemLp.of_bound hψ.continuous.aestronglyMeasurable C (ae_of_all _ hC)
      have hint : ∀ f : E d → ℝ, MemLp f 1 (volume.restrict (ball c r)) →
          Integrable (fun x => f x * ψ x) (volume.restrict (ball c r)) := fun f hf =>
        (hf.integrable le_rfl).mul_bdd hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have hweak := (h.tendsto ∞ inferInstance ψ hψtop).comp (hns.comp hφ.tendsto_atTop)
      have hstrong : Tendsto (fun n => ∫ x in ball c r, un (ns (φ n)) x * ψ x) atTop
          (𝓝 (∫ x in ball c r, v x * ψ x)) := by
        refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n => hint _ (h.mem _).memLp) ?_
        have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
          (Or.inr ENNReal.ofReal_ne_top)
        rw [mul_zero] at hmul
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
          (fun _ => zero_le) fun n => ?_
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((hint _ (h.mem _).memLp).sub (hint v hv)).aestronglyMeasurable
          (ae_of_all _ fun x => ?_) 1
        simp only [Pi.sub_apply]
        rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
      have heq := tendsto_nhds_unique hweak hstrong
      have hsupp : ∀ x ∉ ball c r, ψ x • (u - v) x = 0 := fun x hx => by
        have : x ∉ tsupport ψ := fun hc => hx (by solve_by_elim)
        simp [image_eq_zero_of_notMem_tsupport this]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have hfun : (fun x => ψ x • (u - v) x) = fun x => u x * ψ x - v x * ψ x := by
        funext x; simp only [Pi.sub_apply, smul_eq_mul]; ring
      rw [hfun, integral_sub (hint u hu) (hint v hv), heq, sub_self]
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem measurableSet_ball] with x hx hxm
    exact sub_eq_zero.1 (hx hxm)
  refine hlim.congr fun n => ?_
  exact eLpNorm_congr_ae ((Filter.EventuallyEq.refl _ _).sub huv.symm)

/-- Cover a compact subset of `Ω` by finitely many balls. -/
lemma tendstoL1Loc_of_balls {Ω : Set (E d)} (hΩ : IsOpen Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (h : ∀ c r, 0 < r → closedBall c r ⊆ Ω →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball c r))) atTop (𝓝 0)) :
    TendstoL1Loc Ω un u := by
  sorry

/-- **Theorem 1.1**, second statement: weak (`p < ∞`) and weak-∗ (`p = ∞`) closedness. -/
theorem theorem_1_1_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hun : ∀ n, MemNN Ω N (un n)) (hconv : WeakTendstoW1p Ω p un gn u g) :
    MemNN Ω N u :=
  theorem_1_1 hΩo hΩb hΩc hN un u hun
    (tendstoL1Loc_of_balls hΩo fun _ _ hr hB =>
      tendsto_L1_ball hr (weakTendsto_one_ball hp hconv hB))
    ⟨g, hconv.mem_lim.weak⟩

end ReLUClosed

#print axioms ReLUClosed.theorem_1_1
#print axioms ReLUClosed.theorem_1_1_weak
#print axioms ReLUClosed.exists_net_of_limit
