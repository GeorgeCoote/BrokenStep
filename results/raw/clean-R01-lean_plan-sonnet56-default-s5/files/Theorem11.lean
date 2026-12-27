/-
Skeleton for "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces",
Theorem 1.1.  Section and result numbers refer to the paper.  See PLAN.md.

`sorry` = still to be proved.  The only `axiom` is Rellich–Kondrachov on a ball.
-/
import Mathlib

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ShallowReLU

variable {d N : ℕ}

/-! ## §0  Basic objects -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `(v, q)` stands for `x ↦ ⟪v, x⟫ + q`.  This one type serves both for the space `A` of
affine functions and for neuron parameters `θ = (w, b)` (the latter with `‖w‖ = 1`).
Convergence in `A` is convergence in the product topology. -/
abbrev Aff (d : ℕ) := E d × ℝ

/-- Evaluation; for a parameter `θ` this is `z_θ`. -/
def aff (θ : Aff d) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2

/-- The hyperplane `H_θ`. -/
def hyp (θ : Aff d) : Set (E d) := {x | aff θ x = 0}

/-- `H_θ` meets `Ω`. -/
def Meets (Ω : Set (E d)) (θ : Aff d) : Prop := (Ω ∩ hyp θ).Nonempty

def relu (t : ℝ) : ℝ := max t 0

/-- Parameters of a network (1.1). -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Aff d
  c : ℝ

def Net.eval (p : Net d N) (x : E d) : ℝ := ∑ i, p.a i * relu (aff (p.θ i) x) + p.c

def Net.Normalised (p : Net d N) : Prop := ∀ i, ‖(p.θ i).1‖ = 1

/-- `u ∈ N_N`: `u` agrees a.e. on `Ω` with a network with at most `N` neurons. -/
def MemNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ p : Net d N, p.Normalised ∧ u =ᵐ[volume.restrict Ω] p.eval

/-! ### Convergence and Sobolev notions (not in Mathlib for domains) -/

/-- `g` is the weak derivative of `f` on `U` in the direction `v`. -/
structure HasWeakDirDeriv (U : Set (E d)) (v : E d) (f g : E d → ℝ) : Prop where
  locInt : LocallyIntegrableOn f U
  locInt_deriv : LocallyIntegrableOn g U
  integral_eq : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x in U, f x * fderiv ℝ φ x v = -∫ x in U, g x * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`, for open `Ω`. -/
def MemW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∀ v : E d, ∃ g, HasWeakDirDeriv Ω v u g

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `u ∈ W^{1,p}(Ω)` with weak partial derivatives `Du`. -/
def MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∀ j, MemLp (Du j) p (volume.restrict Ω) ∧
      HasWeakDirDeriv Ω (EuclideanSpace.single j 1) u (Du j)

/-- Weak convergence in `W^{1,p}(Ω)` (`p < ∞`), weak-∗ convergence for `p = ∞`: the function
and its partial derivatives converge when tested against `L^q`, `q` the conjugate exponent.
For `p < ∞` this is the usual weak topology by the Riesz representation of `(L^p)^*`. -/
def WeaklyTendstoW1p (Ω : Set (E d)) (p q : ℝ≥0∞) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (Dun : ℕ → Fin d → E d → ℝ) (Du : Fin d → E d → ℝ),
    (∀ n, MemW1p Ω p (un n) (Dun n)) ∧ MemW1p Ω p u Du ∧
    (∀ g, MemLp g q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x))) ∧
    (∀ j g, MemLp g q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, Dun n j x * g x) atTop (𝓝 (∫ x in Ω, Du j x * g x)))

/-! ## Standard result assumed (not in Mathlib) -/

/-- Rellich–Kondrachov, `W^{1,1}(B) ⊂⊂ L¹(B)` for a ball `B`. -/
axiom rellich_kondrachov_ball (x₀ : E d) (r : ℝ) (f : ℕ → E d → ℝ)
    (g : ℕ → Fin d → E d → ℝ) (M : ℝ≥0)
    (hfg : ∀ n j, HasWeakDirDeriv (ball x₀ r) (EuclideanSpace.single j 1) (f n) (g n j))
    (hf : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball x₀ r)) ≤ M)
    (hg : ∀ n j, eLpNorm (g n j) 1 (volume.restrict (ball x₀ r)) ≤ M) :
    ∃ (h : E d → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => eLpNorm (f (φ n) - h) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-! ## API for the definitions -/

lemma HasWeakDirDeriv.mono {U V : Set (E d)} {v : E d} {f g : E d → ℝ}
    (h : HasWeakDirDeriv U v f g) (hVU : V ⊆ U) : HasWeakDirDeriv V v f g := by
  refine ⟨h.locInt.mono_set hVU, h.locInt_deriv.mono_set hVU, fun φ hφ hc hs => ?_⟩
  have key : ∀ F : E d → ℝ, (∀ x ∉ tsupport φ, F x = 0) → ∫ x in V, F x = ∫ x in U, F x := by
    intro F hF
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun h' => hx (hs h'),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => hF x fun h' => hx (hVU (hs h'))]
  rw [key, key]
  · exact h.integral_eq φ hφ hc (hs.trans hVU)
  · intro x hx; simp [image_eq_zero_of_notMem_tsupport hx]
  · intro x hx; simp [fderiv_of_notMem_tsupport ℝ hx]

/-- Sanity check on the definition: classical derivatives are weak derivatives. -/
lemma hasWeakDirDeriv_of_contDiff {U : Set (E d)} (hU : IsOpen U) {f : E d → ℝ}
    (hf : ContDiff ℝ 1 f) (v : E d) :
    HasWeakDirDeriv U v f (fun x => fderiv ℝ f x v) := by
  sorry

lemma TendstoL1loc.congr_left {Ω : Set (E d)} {un vn : ℕ → E d → ℝ} {u : E d → ℝ}
    (h : TendstoL1loc Ω un u) (huv : ∀ n, un n =ᵐ[volume.restrict Ω] vn n) :
    TendstoL1loc Ω vn u := by
  intro K hK hKc
  refine (h K hK hKc).congr fun n => eLpNorm_congr_ae ?_
  have h' : un n =ᵐ[volume.restrict K] vn n := ae_restrict_of_ae_restrict_of_subset hK (huv n)
  exact h'.sub EventuallyEq.rfl

/-! ## §2  Preliminaries -/

/-- (2.1) -/
lemma eq_2_1 (a : ℝ) (θ : Aff d) (x : E d) :
    a * relu (aff θ x) = a * relu (aff (-θ) x) + a * aff θ x := by
  have h : aff (-θ) x = -aff θ x := by
    simp only [aff, Prod.fst_neg, Prod.snd_neg, inner_neg_left]; ring
  have h' : relu (aff θ x) = relu (-aff θ x) + aff θ x := by
    unfold relu
    rcases le_total (aff θ x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx)]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]; ring
  rw [h, h']; ring

lemma hyp_eq_iff {θ θ' : Aff d} (h : ‖θ.1‖ = 1) (h' : ‖θ'.1‖ = 1) :
    hyp θ = hyp θ' ↔ θ' = θ ∨ θ' = -θ := by
  sorry

/-- (2.2): on a bounded set an affine function costs at most one neuron. -/
lemma eq_2_2 (hd : 0 < d) {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (l : Aff d) :
    ∃ (a : ℝ) (θ : Aff d) (c : ℝ), ‖θ.1‖ = 1 ∧ ∀ x ∈ Ω, aff l x = a * relu (aff θ x) + c := by
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  by_cases hl : l.1 = 0
  · refine ⟨0, (EuclideanSpace.single ⟨0, hd⟩ 1, 0), l.2, by simp, fun x _ => ?_⟩
    simp [aff, hl]
  have hn : ‖l.1‖ ≠ 0 := norm_ne_zero_iff.2 hl
  refine ⟨‖l.1‖, (‖l.1‖⁻¹ • l.1, R), l.2 - ‖l.1‖ * R, ?_, fun x hx => ?_⟩
  · simp [norm_smul, hn]
  have hw : ‖‖l.1‖⁻¹ • l.1‖ = 1 := by simp [norm_smul, hn]
  have h0 : 0 ≤ ⟪‖l.1‖⁻¹ • l.1, x⟫ + R := by
    have h1 := abs_real_inner_le_norm (‖l.1‖⁻¹ • l.1) x
    rw [hw, one_mul] at h1
    linarith [(abs_le.1 h1).1, hR x hx]
  simp only [aff, relu]
  rw [max_eq_left h0, real_inner_smul_left]
  field_simp
  ring

/-- Lemma 2.1 -/
lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hK' : (interior K).Nonempty)
    (l : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm (aff (l n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l₀, Tendsto l atTop (𝓝 l₀) ∧ g =ᵐ[volume.restrict K] aff l₀ := by
  sorry

/-- Lemma 2.2.  Only the weak derivative in the normal direction `θ.1` is used. -/
lemma lemma_2_2 {θ q : Aff d} (hθ : ‖θ.1‖ = 1) {x₀ : E d} {r : ℝ}
    (hB : Meets (ball x₀ r) θ) {g : E d → ℝ}
    (h : HasWeakDirDeriv (ball x₀ r) θ.1 ({x | 0 < aff θ x}.indicator (aff q)) g) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-- Sanity check (Example 6.3): a jump across a hyperplane meeting `Ω` is not `W^{1,1}_loc`. -/
lemma heaviside_not_memW11loc {Ω : Set (E d)} (hΩ : IsOpen Ω) {θ : Aff d} (hθ : ‖θ.1‖ = 1)
    (hm : Meets Ω θ) :
    ¬ MemW11loc Ω ({x | 0 < aff θ x}.indicator (aff (0, 1))) := by
  intro h
  obtain ⟨x, hxΩ, hx⟩ := hm
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  obtain ⟨g, hg⟩ := h θ.1
  obtain ⟨A, hA⟩ := lemma_2_2 (q := (0, 1)) hθ ⟨x, mem_ball_self hr, hx⟩ (hg.mono hsub)
  have h1 : (0 : E d) = A • θ.1 := congrArg Prod.fst hA
  have h2 : (1 : ℝ) = A * θ.2 := congrArg Prod.snd hA
  have hθ0 : θ.1 ≠ 0 := by rw [← norm_ne_zero_iff, hθ]; exact one_ne_zero
  rcases smul_eq_zero.1 h1.symm with rfl | h3
  · simp at h2
  · exact hθ0 h3

/-! ## §3  Sorting the neurons -/

/-- The data produced by Proposition 3.1 from a sequence of networks `p`. -/
structure Clustering (Ω : Set (E d)) (p : ℕ → Net d N) where
  /-- the subsequence -/
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  /-- number of clusters -/
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  /-- limiting parameters `θ^(k)` -/
  θlim : Fin L → Aff d
  θlim_unit : ∀ k, ‖(θlim k).1‖ = 1
  hyp_ne : Pairwise fun j k => hyp (θlim j) ≠ hyp (θlim k)
  /-- the parameters after the sign changes -/
  θ : ℕ → Fin N → Aff d
  θ_sign : ∀ n i, θ n i = (p (φ n)).θ i ∨ θ n i = -(p (φ n)).θ i
  /-- the affine remainders -/
  ℓ : ℕ → Aff d
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (p (φ n)).eval x =
    (∑ k, ∑ i ∈ C k, (p (φ n)).a i * relu (aff (θ n i) x)) + aff (ℓ n) x
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (θlim k))
  /-- (i) -/
  vanish : ∀ k, ¬ Meets Ω (θlim k) → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, (p (φ n)).a i * relu (aff (θ n i) x) = 0
  /-- (ii): if `N` clusters meet `Ω`, the `ℓ_n` are constants. -/
  const : {k | Meets Ω (θlim k)}.ncard = N → ∀ n, (ℓ n).1 = 0

namespace Clustering

variable {Ω : Set (E d)} {p : ℕ → Net d N} (C' : Clustering Ω p)

/-- `v_{k,n}` -/
def v (n : ℕ) (k : Fin C'.L) (x : E d) : ℝ :=
  ∑ i ∈ C'.C k, (p (C'.φ n)).a i * relu (aff (C'.θ n i) x)

/-- `P_{k,n}`, (4.1) -/
def P (n : ℕ) (k : Fin C'.L) : Aff d := ∑ i ∈ C'.C k, (p (C'.φ n)).a i • C'.θ n i

open Classical in
/-- the clusters whose limiting hyperplane meets `Ω` -/
noncomputable def K : Finset (Fin C'.L) := {k | Meets Ω (C'.θlim k)}

lemma L_le : C'.L ≤ N := by
  choose f hf using C'.C_nonempty
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    exact Finset.disjoint_left.1 (C'.C_disjoint hne) (hf j) (hjk ▸ hf k)
  simpa using Fintype.card_le_of_injective f hinj

end Clustering

/-- Proposition 3.1 -/
theorem prop_3_1 {Ω : Set (E d)} (hΩc : IsPreconnected Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℕ → Net d N) (hp : ∀ n, (p n).Normalised) : Nonempty (Clustering Ω p) := by
  sorry

/-! ## §4  The affine function produced by a cluster -/

section
variable {Ω : Set (E d)} {p : ℕ → Net d N} (C : Clustering Ω p)

/-- A ball around a point of `H_k` which stays away from the other limiting hyperplanes. -/
lemma exists_isolating_ball (hΩ : IsOpen Ω) {k : Fin C.L} (hk : k ∈ C.K) :
    ∃ x₀ r, 0 < r ∧ aff (C.θlim k) x₀ = 0 ∧ closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyp (C.θlim j)) := by
  sorry

/-- On such a ball only cluster `k` is non-affine, for large `n`. -/
lemma eventually_eq_cluster_add_aff {k : Fin C.L} {x₀ : E d} {r : ℝ}
    (hsub : closedBall x₀ r ⊆ Ω)
    (hdisj : ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyp (C.θlim j))) :
    ∀ᶠ n in atTop, ∃ m : Aff d, ∀ x ∈ ball x₀ r,
      (p (C.φ n)).eval x = C.v n k x + aff m x := by
  sorry

/-- (4.2), before using any regularity of `u`. -/
lemma local_limit (hlim : TendstoL1loc Ω (fun n => (p n).eval) u) {k : Fin C.L}
    {x₀ : E d} {r : ℝ} (hr : 0 < r) (h0 : aff (C.θlim k) x₀ = 0) (hsub : closedBall x₀ r ⊆ Ω)
    (hdisj : ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyp (C.θlim j))) :
    ∃ m q : Aff d, Tendsto (fun n => C.P n k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => aff m x + {x | 0 < aff (C.θlim k) x}.indicator (aff q) x := by
  sorry

/-- Proposition 4.1 -/
theorem prop_4_1 (hΩ : IsOpen Ω) {u : E d → ℝ}
    (hlim : TendstoL1loc Ω (fun n => (p n).eval) u) (hu : MemW11loc Ω u) :
    ∀ k ∈ C.K, ∃ A : ℝ, Tendsto (fun n => C.P n k) atTop (𝓝 (A • C.θlim k)) := by
  sorry

/-! ## §5  Passing to the limit -/

/-- (5.2) -/
lemma tendstoUniformlyOn_cluster {k : Fin C.L} {A : ℝ}
    (hA : Tendsto (fun n => C.P n k) atTop (𝓝 (A • C.θlim k)))
    {D : Set (E d)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun n => C.v n k) (fun x => A * relu (aff (C.θlim k) x)) atTop
      {x ∈ D | ε ≤ |aff (C.θlim k) x|} := by
  sorry

/-- Proposition 5.1 -/
theorem prop_5_1 (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {u : E d → ℝ}
    (hlim : TendstoL1loc Ω (fun n => (p n).eval) u) (hu : LocallyIntegrableOn u Ω)
    (A : Fin C.L → ℝ)
    (hA : ∀ k ∈ C.K, Tendsto (fun n => C.P n k) atTop (𝓝 (A k • C.θlim k))) :
    ∃ l : Aff d, Tendsto C.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => (∑ k ∈ C.K, A k * relu (aff (C.θlim k) x)) + aff l x := by
  sorry

end

/-! ## Theorem 1.1 -/

/-- A sum over at most `N` neurons is in `N_N` (pad with `a_i = 0`). -/
lemma memNN_of_sum (hd : 0 < d) {Ω : Set (E d)} (hΩ : MeasurableSet Ω) {u : E d → ℝ}
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ N) (a : ι → ℝ) (θ : ι → Aff d)
    (hθ : ∀ i, ‖(θ i).1‖ = 1) (c : ℝ)
    (h : ∀ᵐ x ∂volume.restrict Ω, u x = ∑ i, a i * relu (aff (θ i) x) + c) :
    MemNN N Ω u := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hι)
  let θ₀ : Aff d := (EuclideanSpace.single ⟨0, hd⟩ 1, 0)
  refine ⟨⟨Function.extend e a 0, Function.extend e θ fun _ => θ₀, c⟩, fun i => ?_, ?_⟩
  · by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      simp [e.injective.extend_apply, hθ]
    · simp [Function.extend_apply' _ _ _ hi, θ₀]
  filter_upwards [h] with x hx
  rw [hx]
  simp only [Net.eval]
  congr 1
  refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun j => ?_
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
  · simp [e.injective.extend_apply]

/-- **Theorem 1.1**, first statement. -/
theorem theorem_1_1 (hd : 0 < d) {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hun : ∀ n, MemNN N Ω (un n)) (hlim : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) :
    MemNN N Ω u := by
  choose p hp hae using hun
  have hlim' : TendstoL1loc Ω (fun n => (p n).eval) u := hlim.congr_left hae
  obtain ⟨C⟩ := prop_3_1 hΩc.isPreconnected hΩb p hp
  choose! A hA using prop_4_1 C hΩo hlim' hu
  have huloc : LocallyIntegrableOn u Ω := (hu 0).choose_spec.locInt
  obtain ⟨l, hl, hrep⟩ := prop_5_1 C hΩo hΩc.nonempty hlim' huloc A hA
  have hKN : C.K.card ≤ N :=
    le_trans (by simpa using Finset.card_le_univ C.K) C.L_le
  rcases hKN.lt_or_eq with hlt | heq
  · -- fewer than `N` active clusters: one neuron is free for the affine part
    obtain ⟨a₀, θ₀, c₀, hθ₀, h22⟩ := eq_2_2 hd hΩb l
    refine memNN_of_sum (ι := Option C.K) hd hΩo.measurableSet (by simpa using hlt)
      (fun o => o.elim a₀ fun k => A k) (fun o => o.elim θ₀ fun k => C.θlim k)
      (fun o => by cases o <;> simp [hθ₀, C.θlim_unit]) c₀ ?_
    filter_upwards [hrep, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    rw [hx, h22 x hxΩ, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [Finset.sum_coe_sort C.K fun k => A k * relu (aff (C.θlim k) x)]
    ring
  · -- exactly `N`: the affine part is constant
    have hcard : {k | Meets Ω (C.θlim k)}.ncard = N := by
      have hset : {k | Meets Ω (C.θlim k)} = (C.K : Set (Fin C.L)) := by
        ext k
        simp [Clustering.K]
      rw [hset, Set.ncard_coe_finset]
      exact heq
    have hl0 : l.1 = 0 := by
      refine tendsto_nhds_unique ((continuous_fst.tendsto l).comp hl) ?_
      exact tendsto_const_nhds.congr fun n => (C.const hcard n).symm
    refine memNN_of_sum (ι := C.K) hd hΩo.measurableSet (by simpa using hKN)
      (fun k => A k) (fun k => C.θlim k) (fun k => C.θlim_unit k) l.2 ?_
    filter_upwards [hrep] with x hx
    rw [hx, Finset.sum_coe_sort C.K fun k => A k * relu (aff (C.θlim k) x)]
    simp [aff, hl0]

/-! ### The "in particular" statement -/

lemma memW11loc_of_weaklyTendsto {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q] {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (h : WeaklyTendstoW1p Ω p q un u) : MemW11loc Ω u := by
  sorry

/-- Uses `rellich_kondrachov_ball` and Banach–Steinhaus. -/
lemma tendstoL1loc_of_weaklyTendsto {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un : ℕ → E d → ℝ} {u : E d → ℝ} (h : WeaklyTendstoW1p Ω p q un u) :
    TendstoL1loc Ω un u := by
  sorry

/-- **Theorem 1.1**, second statement: `1 ≤ p < ∞` weakly, `p = ∞` weakly-∗. -/
theorem theorem_1_1_weak (hd : 0 < d) {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (p q : ℝ≥0∞) [p.HolderConjugate q]
    {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hun : ∀ n, MemNN N Ω (un n)) (hlim : WeaklyTendstoW1p Ω p q un u) :
    MemNN N Ω u :=
  theorem_1_1 hd hΩo hΩc hΩb hun (tendstoL1loc_of_weaklyTendsto hΩo hΩb hlim)
    (memW11loc_of_weaklyTendsto hΩb hlim)

end ShallowReLU

end

#print axioms ShallowReLU.theorem_1_1
#print axioms ShallowReLU.theorem_1_1_weak
