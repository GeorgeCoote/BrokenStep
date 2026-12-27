/-
Skeleton for Theorem 1.1 of "Weak closedness of shallow ReLU networks of fixed width
in Sobolev spaces". Section numbers refer to the paper. See PLAN.md.

`sorry` marks work still to be done. The assembly in the last two sections is proved
from the intermediate statements.
-/
import Mathlib

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ReLUClosed

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ}

/-- `θ = (w, b)` with `‖w‖ = 1`. Negation is componentwise. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- `z_θ x = w ⬝ x + b`. -/
def z (θ : Param d) (x : E d) : ℝ := ⟪(θ.1 : E d), x⟫ + θ.2

/-- `H_θ`. -/
def hyperplane (θ : Param d) : Set (E d) := {x | z θ x = 0}

/-- `H_θ` meets `Ω`. -/
def Meets (θ : Param d) (Ω : Set (E d)) : Prop := (hyperplane θ ∩ Ω).Nonempty

def relu (t : ℝ) : ℝ := max t 0

/-- The space `A` of affine functions, as coefficients `(v, q)`.
Convergence in `A` is convergence in the product. -/
abbrev Aff (d : ℕ) := E d × ℝ

def Aff.eval (l : Aff d) (x : E d) : ℝ := ⟪l.1, x⟫ + l.2

/-- `z_θ` as an element of `A`. -/
def affOf (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

/-- The function (1.1). -/
def netFun (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- `u ∈ N_N`, as an a.e. class on `Ω`. -/
def InNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ), u =ᵐ[volume.restrict Ω] netFun a θ c

/-- `g` is the weak derivative of `f` on `Ω` in the direction `v`. -/
structure HasWeakDeriv (Ω : Set (E d)) (v : E d) (f g : E d → ℝ) : Prop where
  locInt : LocallyIntegrableOn f Ω
  locInt_deriv : LocallyIntegrableOn g Ω
  integral_eq : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x v = - ∫ x, g x * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def MemW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ v : E d, ∃ g, HasWeakDeriv Ω v u g

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1Loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
def MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (G : Fin d → E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ ∀ i, MemLp (G i) p (volume.restrict Ω) ∧
    HasWeakDeriv Ω (EuclideanSpace.single i 1) u (G i)

/-- `f_n → f` tested against every `h ∈ L^q`, where `q` is conjugate to `p`.
This is weak convergence in `L^p` for `p < ∞` and weak-∗ convergence for `p = ∞`. -/
def TendstoWeakLp (μ : Measure (E d)) (p : ℝ≥0∞) (fn : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, ENNReal.HolderConjugate p q → ∀ h : E d → ℝ, MemLp h q μ →
    Tendsto (fun n => ∫ x, fn n x * h x ∂μ) atTop (𝓝 (∫ x, f x * h x ∂μ))

/-- Weak (`p < ∞`) or weak-∗ (`p = ∞`) convergence in `W^{1,p}(Ω)`. -/
def TendstoWeakW1p (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (Gn : ℕ → Fin d → E d → ℝ) (G : Fin d → E d → ℝ),
    (∀ n, MemW1p Ω p (un n) (Gn n)) ∧ MemW1p Ω p u G ∧
    TendstoWeakLp (volume.restrict Ω) p un u ∧
    ∀ i, TendstoWeakLp (volume.restrict Ω) p (fun n => Gn n i) (G i)

/-! ## Axiom: the only imported result that is not in Mathlib -/

/-- Rellich–Kondrachov: `W^{1,1}(B) ↪ L¹(B)` is compact for a ball `B`. -/
axiom rellich_kondrachov_ball (c : E d) {r : ℝ} (hr : 0 < r)
    (f : ℕ → E d → ℝ) (G : ℕ → Fin d → E d → ℝ)
    (hf : ∀ n, IntegrableOn (f n) (ball c r))
    (hG : ∀ n i, IntegrableOn (G n i) (ball c r))
    (hD : ∀ n i, HasWeakDeriv (ball c r) (EuclideanSpace.single i 1) (f n) (G n i))
    (C : ℝ)
    (hC : ∀ n, (∫ x in ball c r, |f n x|) + ∑ i, ∫ x in ball c r, |G n i x| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E d → ℝ, IntegrableOn g (ball c r) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) 1 (volume.restrict (ball c r))) atTop (𝓝 0)

/-! ## 2. Preliminaries -/

lemma continuous_z (θ : Param d) : Continuous (z θ) := by
  unfold z; fun_prop

lemma hyperplane_eq_iff (θ θ' : Param d) :
    hyperplane θ = hyperplane θ' ↔ θ' = θ ∨ θ' = -θ := by
  sorry

lemma volume_hyperplane (θ : Param d) : volume (hyperplane θ) = 0 := by
  sorry

/-- (2.1) -/
lemma relu_neg_param (a : ℝ) (θ : Param d) (x : E d) :
    a * relu (z θ x) = a * relu (z (-θ) x) + a * z θ x := by
  have h : z (-θ) x = -(z θ x) := by
    simp [z, inner_neg_left]; ring
  rw [h, ← mul_add]
  congr 1
  unfold relu
  rcases le_total (z θ x) 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]; ring
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]; ring

/-- (2.2): a non-constant affine function costs one neuron. -/
lemma affine_eq_neuron {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    (l : Aff d) (hv : l.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), EqOn l.eval (fun x => a * relu (z θ x) + c) Ω := by
  sorry

/-- Lemma 2.1. -/
lemma affine_L1_limit {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm ((l n).eval - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ m : Aff d, Tendsto l atTop (𝓝 m) ∧ g =ᵐ[volume.restrict K] m.eval := by
  sorry

/-- Lemma 2.2. Only the derivative normal to the hyperplane is needed. -/
lemma affine_jump (θ : Param d) (c : E d) (r : ℝ) (hH : Meets θ (ball c r))
    (q : Aff d) (g : E d → ℝ)
    (hg : HasWeakDeriv (ball c r) (θ.1 : E d) ({x | 0 < z θ x}.indicator q.eval) g) :
    ∃ A : ℝ, q = A • affOf θ := by
  sorry

/-! ## 3. Sorting the neurons -/

/-- The conclusion of Proposition 3.1. -/
structure Clustering (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (c : ℕ → ℝ) where
  /-- the subsequence -/
  ψ : ℕ → ℕ
  ψ_mono : StrictMono ψ
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun k k' => Disjoint (C k) (C k')
  /-- the parameters `θ_{i,ψ n}` after the changes of sign -/
  θ' : ℕ → Fin N → Param d
  θ'_eq : ∃ s : Fin N → Bool, ∀ n i, θ' n i = if s i then -θ (ψ n) i else θ (ψ n) i
  /-- the limits `θ^(k)` -/
  θlim : Fin L → Param d
  hyperplanes_ne : Pairwise fun k k' => hyperplane (θlim k) ≠ hyperplane (θlim k')
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))
  ℓ : ℕ → Aff d
  /-- (3.2) -/
  decomp : ∀ n, EqOn (netFun (a (ψ n)) (θ (ψ n)) (c (ψ n)))
    (fun x => (∑ k, ∑ i ∈ C k, a (ψ n) i * relu (z (θ' n i) x)) + (ℓ n).eval x) Ω
  /-- 3.1(i) -/
  vanish : ∀ k, ¬ Meets (θlim k) Ω → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, a (ψ n) i * relu (z (θ' n i) x) = 0
  /-- 3.1(ii). `Nat.card` of the set `K` of clusters whose hyperplane meets `Ω`. -/
  const : Nat.card {k // Meets (θlim k) Ω} = N → ∀ n, (ℓ n).1 = 0

namespace Clustering

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
  (S : Clustering Ω a θ c)

/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, a (S.ψ n) i * relu (z (S.θ' n i) x)

/-- `P_{k,n}`, (4.1) -/
def P (k : Fin S.L) (n : ℕ) : Aff d :=
  ∑ i ∈ S.C k, a (S.ψ n) i • affOf (S.θ' n i)

/-- the subsequence of networks -/
def un (n : ℕ) : E d → ℝ := netFun (a (S.ψ n)) (θ (S.ψ n)) (c (S.ψ n))

lemma L_le : S.L ≤ N := by
  have h1 : ∑ k, 1 ≤ ∑ k, (S.C k).card :=
    Finset.sum_le_sum fun k _ => (S.C_nonempty k).card_pos
  have h2 : (Finset.univ.biUnion S.C).card = ∑ k, (S.C k).card :=
    Finset.card_biUnion fun k _ k' _ h => S.C_disjoint h
  have h3 := Finset.card_le_univ (Finset.univ.biUnion S.C)
  simp at h1 h3
  omega

end Clustering

/-- Proposition 3.1. -/
theorem exists_clustering {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    Nonempty (Clustering Ω a θ c) := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

section Cluster

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}

/-- The local representation (4.2), together with `P_{k,n} → q`. -/
lemma local_representation (hΩ : IsOpen Ω) (S : Clustering Ω a θ c) {u : E d → ℝ}
    (hu : LocallyIntegrableOn u Ω) (hlim : TendstoL1Loc Ω S.un u)
    (k : Fin S.L) (hk : Meets (S.θlim k) Ω) :
    ∃ (x₀ : E d) (r : ℝ) (m q : Aff d),
      closedBall x₀ r ⊆ Ω ∧ Meets (S.θlim k) (ball x₀ r) ∧
      Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => m.eval x + {y | 0 < z (S.θlim k) y}.indicator q.eval x := by
  sorry

/-- Proposition 4.1. -/
theorem cluster_limit (hΩ : IsOpen Ω) (S : Clustering Ω a θ c) {u : E d → ℝ}
    (hu : MemW11loc Ω u) (hlim : TendstoL1Loc Ω S.un u)
    (k : Fin S.L) (hk : Meets (S.θlim k) Ω) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • affOf (S.θlim k))) := by
  sorry

/-! ## 5. Passage to the limit -/

/-- (5.2) -/
lemma cluster_tendstoUniformlyOn (S : Clustering Ω a θ c) (k : Fin S.L) (A : ℝ)
    (hA : Tendsto (S.P k) atTop (𝓝 (A • affOf (S.θlim k))))
    {D : Set (E d)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (S.v k) (fun x => A * relu (z (S.θlim k) x)) atTop
      {x ∈ D | ε ≤ |z (S.θlim k) x|} := by
  sorry

open scoped Classical in
/-- Proposition 5.1. `A k` is irrelevant when `H_k` does not meet `Ω`. -/
theorem limit_representation (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (S : Clustering Ω a θ c) {u : E d → ℝ}
    (hu : LocallyIntegrableOn u Ω) (hlim : TendstoL1Loc Ω S.un u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k, Meets (S.θlim k) Ω → Tendsto (S.P k) atTop (𝓝 (A k • affOf (S.θlim k)))) :
    ∃ l : Aff d, Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        (∑ k ∈ Finset.univ.filter (fun k => Meets (S.θlim k) Ω),
          A k * relu (z (S.θlim k) x)) + l.eval x := by
  sorry

end Cluster

/-! ## 5. Theorem 1.1, first statement -/

/-- At most `N` neurons is a network with `N` neurons; `pad` supplies unused parameters. -/
lemma exists_netFun_of_card_le {ι : Type*} [Fintype ι] (h : Fintype.card ι ≤ N)
    (pad : Fin N → Param d) (a : ι → ℝ) (θ : ι → Param d) (c : ℝ) :
    ∃ (a' : Fin N → ℝ) (θ' : Fin N → Param d),
      netFun a' θ' c = fun x => ∑ i, a i * relu (z (θ i) x) + c := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨Function.extend e a 0, Function.extend e θ pad, ?_⟩
  funext x
  unfold netFun
  congr 1
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · rw [Function.extend_apply' _ _ _ (by simpa using hj)]; simp
  · simp [e.injective.extend_apply]

theorem closed_L1loc {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, InNN N Ω (un n)) (hlim : TendstoL1Loc Ω un u) (hu : MemW11loc Ω u) :
    InNN N Ω u := by
  classical
  choose a θ c hae using hun
  obtain ⟨S⟩ := exists_clustering hΩb hΩc.isPreconnected a θ c
  have hlimS : TendstoL1Loc Ω S.un u := by
    intro K hK hKc
    refine ((hlim K hK hKc).comp S.ψ_mono.tendsto_atTop).congr fun n => ?_
    have h' : un (S.ψ n) =ᵐ[volume.restrict K] S.un n :=
      ae_restrict_of_ae_restrict_of_subset hK (hae (S.ψ n))
    exact eLpNorm_congr_ae (h'.sub (EventuallyEq.refl _ u))
  have hA : ∀ k, ∃ A : ℝ, Meets (S.θlim k) Ω →
      Tendsto (S.P k) atTop (𝓝 (A • affOf (S.θlim k))) := by
    intro k
    by_cases hk : Meets (S.θlim k) Ω
    · obtain ⟨A, h⟩ := cluster_limit hΩo S hu hlimS k hk
      exact ⟨A, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA
  obtain ⟨l, hl, hrep⟩ := limit_representation hΩo hΩc.nonempty S hu.1 hlimS A hA
  set K := Finset.univ.filter (fun k => Meets (S.θlim k) Ω) with hKdef
  have hKN : K.card ≤ N :=
    (Finset.card_le_univ K).trans (by simpa using S.L_le)
  have hsum : ∀ x, ∑ k ∈ K, A k * relu (z (S.θlim k) x)
      = ∑ k : K, A k * relu (z (S.θlim k) x) := fun x =>
    (Finset.sum_coe_sort K (fun k => A k * relu (z (S.θlim k) x))).symm
  by_cases hv : l.1 = 0
  · -- `l` is constant
    obtain ⟨a', θ', h⟩ := exists_netFun_of_card_le (ι := K) (by simpa using hKN) (θ 0)
      (fun k => A k) (fun k => S.θlim k) l.2
    refine ⟨a', θ', l.2, hrep.trans (Eventually.of_forall fun x => ?_)⟩
    rw [h]
    simp [hsum, Aff.eval, hv]
  · -- `l` costs one neuron, and there is room for it
    have hlt : K.card < N := by
      refine lt_of_le_of_ne hKN fun heq => hv ?_
      have hcard : Nat.card {k // Meets (S.θlim k) Ω} = N := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hKdef, heq]
      have h0 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 0) := by
        simp [S.const hcard]
      exact tendsto_nhds_unique ((continuous_fst.tendsto l).comp hl) h0
    obtain ⟨a₀, θ₀, c₀, h₀⟩ := affine_eq_neuron hΩb l hv
    obtain ⟨a', θ', h⟩ := exists_netFun_of_card_le (ι := Option K)
      (by simpa using hlt) (θ 0)
      (fun o => o.elim a₀ fun k => A k) (fun o => o.elim θ₀ fun k => S.θlim k) c₀
    refine ⟨a', θ', c₀, hrep.trans ?_⟩
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    rw [h, h₀ hx]
    simp [hsum, Fintype.sum_option]
    ring

/-! ## 5. Theorem 1.1, second statement -/

lemma MemW1p.memW11loc {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    {u : E d → ℝ} {G : Fin d → E d → ℝ} (h : MemW1p Ω p u G) : MemW11loc Ω u := by
  sorry

/-- Banach–Steinhaus, Rellich–Kondrachov, and a subsequence argument. -/
theorem tendstoL1Loc_of_tendstoWeakW1p {Ω : Set (E d)} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {un : ℕ → E d → ℝ} {u : E d → ℝ} (h : TendstoWeakW1p Ω p un u) :
    TendstoL1Loc Ω un u := by
  sorry

/-- `p = ∞` is the weak-∗ case. -/
theorem closed_weak_W1p {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, InNN N Ω (un n)) (h : TendstoWeakW1p Ω p un u) :
    InNN N Ω u := by
  have hL := tendstoL1Loc_of_tendstoWeakW1p hΩo hp h
  obtain ⟨_, G, _, hG, _⟩ := h
  exact closed_L1loc hΩo hΩb hΩc un u hun hL (hG.memW11loc hp hΩo)

end ReLUClosed

#print axioms ReLUClosed.closed_weak_W1p
