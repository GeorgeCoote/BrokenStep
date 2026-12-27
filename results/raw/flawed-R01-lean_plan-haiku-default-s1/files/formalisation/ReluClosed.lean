import Mathlib

/-!
# Formal skeleton: weak closedness of shallow ReLU networks (paper: Theorem 1.1)

This file contains **statements** (definitions, intermediate results, main theorem) with
`sorry` proofs, plus a small list of standard results stated as `axiom`s.
No result proved in the paper is an axiom. See `PLAN.md` for the proof architecture.

Conventions
* `Rd d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure `volume`.
* W^{1,p}(Ω) is not in Mathlib for open Ω (Mathlib only has Bessel-potential spaces on
  the whole space), so weak gradients are defined by test functions, and weak convergence
  in W^{1,p}(Ω) is defined by pairing against L^q × L^q, q the conjugate exponent.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace ReluClosed

variable {d : ℕ}

/-! ## 1. Basic objects -/

/-- ℝ^d with its Euclidean structure. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation σ(t) = max(t, 0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- Neuron parameters θ = (w, b) with |w| = 1. -/
abbrev Theta (d : ℕ) : Type := {θ : Rd d × ℝ // ‖θ.1.1‖ = 1}

/-- The affine function z_θ(x) = w·x + b. -/
def zf (θ : Theta d) (x : Rd d) : ℝ := inner ℝ θ.1.1 x + θ.1.2

/-- The hyperplane H_θ = {z_θ = 0}. -/
def hyperplane (θ : Theta d) : Set (Rd d) := {x | zf θ x = 0}

/-- −θ = (−w, −b). -/
def negTheta (θ : Theta d) : Theta d :=
  ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩

/-- Affine functions x ↦ v·x + q on ℝ^d. -/
def IsAffine (ℓ : Rd d → ℝ) : Prop :=
  ∃ (v : Rd d) (q : ℝ), ∀ x, ℓ x = inner ℝ v x + q

/-- A global one-hidden-layer ReLU network with at most `N` neurons (formula (1.1)). -/
def ReluNet (N : ℕ) (g : Rd d → ℝ) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℝ) (θ : Fin m → Theta d) (c : ℝ),
    m ≤ N ∧ ∀ x, g x = ∑ i, a i * relu (zf (θ i) x) + c

/-- The set 𝒩_N on Ω: functions agreeing a.e. on Ω with a network with at most N neurons. -/
def NNset (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ g, ReluNet N g ∧ u =ᵐ[volume.restrict Ω] g}

/-- A network with `N` neurons in parameter form, as a sequence indexed by n. -/
structure NetSeq (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Theta d
  c : ℕ → ℝ

/-- The function computed by the n-th network of a sequence. -/
def NetSeq.fn {N : ℕ} (S : NetSeq d N) (n : ℕ) : Rd d → ℝ :=
  fun x => ∑ i, S.a n i * relu (zf (S.θ n i) x) + S.c n

/-- Cluster sum v_{k,n} = Σ_{i ∈ C} a_i σ(z_i). -/
def clusterFn {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Theta d) (C : Finset (Fin N))
    (x : Rd d) : ℝ :=
  ∑ i ∈ C, a i * relu (zf (θ i) x)

/-- Linear cluster sum P_{k,n} = Σ_{i ∈ C} a_i z_i (eq. (4.1)). -/
def clusterLin {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Theta d) (C : Finset (Fin N))
    (x : Rd d) : ℝ :=
  ∑ i ∈ C, a i * zf (θ i) x

/-! ### Sobolev layer (defined by hand; Mathlib lacks W^{1,p}(Ω) for open Ω) -/

/-- Smooth compactly supported functions with support in Ω. -/
def TestFn (Ω : Set (Rd d)) (φ : Rd d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `G` is the weak gradient of `u` on Ω: ∫ u ∇φ = − ∫ G φ for all test functions φ. -/
def HasWeakGrad (Ω : Set (Rd d)) (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn G Ω ∧
    ∀ φ, TestFn Ω φ → ∫ x, u x • gradient φ x = -∫ x, φ x • G x

/-- u ∈ W^{1,1}_loc(Ω). -/
def W11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  ∃ G, HasWeakGrad Ω u G

/-- u ∈ W^{1,p}(Ω). -/
def W1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∃ G : Rd d → Rd d, MemLp G p (volume.restrict Ω) ∧ HasWeakGrad Ω u G

/-- Convergence in L^1_loc(Ω): on each compact K ⊆ Ω. -/
def L1locConv (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K : Set (Rd d), K ⊆ Ω → IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Weak convergence in W^{1,p}(Ω) (weak-* if p = ∞), with q the conjugate exponent
(p⁻¹ + q⁻¹ = 1): pairing against all (ψ, Ψ) ∈ L^q × L^q(Ω; ℝ^d) converges. -/
def WeakConvW1p (Ω : Set (Rd d)) (p q : ℝ≥0∞) (un : ℕ → Rd d → ℝ)
    (Gn : ℕ → Rd d → Rd d) (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  ∀ (ψ : Rd d → ℝ) (Ψ : Rd d → Rd d),
    MemLp ψ q (volume.restrict Ω) → MemLp Ψ q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, (un n x * ψ x + inner ℝ (Gn n x) (Ψ x))) atTop
        (𝓝 (∫ x in Ω, (u x * ψ x + inner ℝ (G x) (Ψ x))))

/-- Bounded in W^{1,p}(Ω). -/
def BddW1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n,
    eLpNorm (un n) p (volume.restrict Ω) + eLpNorm (Gn n) p (volume.restrict Ω) ≤ C

/-! ## 2. Standard results from the literature (not in Mathlib) -/

/-- Rellich–Kondrachov on balls + covering argument: weakly convergent sequences in W^{1,p}(Ω),
Ω bounded open, converge in L^1_loc(Ω). (Needs no regularity of ∂Ω.) -/
axiom rellich_kondrachov_weak
    (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (p q : ℝ≥0∞) (hp : 1 ≤ p)
    (hpq : p⁻¹ + q⁻¹ = 1) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d)
    (u : Rd d → ℝ) (G : Rd d → Rd d)
    (hun : ∀ n, MemLp (un n) p (volume.restrict Ω)) (hGn : ∀ n, HasWeakGrad Ω (un n) (Gn n))
    (hu : MemLp u p (volume.restrict Ω)) (hG : HasWeakGrad Ω u G)
    (hw : WeakConvW1p Ω p q un Gn u G) :
    L1locConv Ω un u

/-- Sequential weak (weak-*) compactness of bounded sets in W^{1,p}(Ω), 1 < p ≤ ∞
(reflexivity for p < ∞; separable predual W^{1,1} for p = ∞). -/
axiom weak_compactness_W1p
    (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (p q : ℝ≥0∞) (hp : 1 < p)
    (hpq : p⁻¹ + q⁻¹ = 1) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d)
    (hGn : ∀ n, HasWeakGrad Ω (un n) (Gn n)) (hbdd : BddW1p Ω p un Gn) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (u : Rd d → ℝ) (G : Rd d → Rd d),
      HasWeakGrad Ω u G ∧ MemLp u p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω) ∧
      WeakConvW1p Ω p q (fun n => un (φ n)) (fun n => Gn (φ n)) u G

/-- Gauss–Green on a half-space for C¹ compactly supported F:
∫_{z>0} ∂_w F dx = −∫_H F dH^{d−1}, with w = θ.1.1 and H = {z_θ = 0}. -/
axiom gauss_green_halfspace (θ : Theta d) (F : Rd d → ℝ)
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∫ x in {x | 0 < zf θ x}, inner ℝ θ.1.1 (gradient F x)
      = -∫ x in hyperplane θ, F x ∂(μH[(d : ℝ) - 1])

/-- Networks are Lipschitz and Ω is bounded, so they lie in W^{1,∞}(Ω)
(gradient a.e. given by Σ a_i 1{z_i>0} w_i). -/
axiom relu_net_W1top (Ω : Set (Rd d)) (hΩb : Bornology.IsBounded Ω) (N : ℕ) (g : Rd d → ℝ)
    (hg : ReluNet N g) : W1p Ω ⊤ g

/-- Product rule: u ∈ W^{1,1}_loc(Ω) and φ locally Lipschitz on Ω ⇒ φu ∈ W^{1,1}_loc(Ω),
and φ⁻¹ u (when φ is locally bounded away from 0) too. -/
axiom W11loc_mul_lipschitz (Ω : Set (Rd d)) (φ u : Rd d → ℝ)
    (hφ : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ L : NNReal, LipschitzOnWith L φ U)
    (hφpos : ∀ x, 0 < φ x) (hu : W11loc Ω u) : W11loc Ω (fun x => u x / φ x)

/-! ## 3. Paper, Section 2: preliminaries -/

/-- z_{−θ} = −z_θ. -/
lemma zf_negTheta (θ : Theta d) (x : Rd d) : zf (negTheta θ) x = - zf θ x := by
  simp [zf, negTheta, inner_neg_left]; ring

/-- Identity (2.1): a σ(z_θ) = a σ(z_{−θ}) + a z_θ. -/
lemma sign_flip (a : ℝ) (θ : Theta d) (x : Rd d) :
    a * relu (zf θ x) = a * relu (zf (negTheta θ) x) + a * zf θ x := by
  rw [zf_negTheta]
  unfold relu
  rcases le_total 0 (zf θ x) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Lemma 2.1: an L^1(K)-convergent sequence of affine functions (K compact, nonempty interior)
converges in the finite-dimensional space of affine functions; the limit is the L^1 limit a.e. -/
theorem lemma_2_1 {K : Set (Rd d)} (hK : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓ : ℕ → Rd d → ℝ) (hℓ : ∀ n, IsAffine (ℓ n)) (g : Rd d → ℝ)
    (hconv : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |ℓ n x - g x|) atTop (𝓝 0)) :
    ∃ ℓlim : Rd d → ℝ, IsAffine ℓlim ∧ (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (ℓlim x))) ∧
      g =ᵐ[volume.restrict K] ℓlim := by
  sorry

/-- Lemma 2.2: if B is open, H_θ ∩ B ≠ ∅, q affine and q·1{z_θ>0} ∈ W^{1,1}(B),
then q = A z_θ for some A ∈ ℝ. -/
theorem lemma_2_2 (θ : Theta d) (B : Set (Rd d)) (hB : IsOpen B) (hBH : (hyperplane θ ∩ B).Nonempty)
    (q : Rd d → ℝ) (hq : IsAffine q)
    (hW : W1p B 1 (fun x => q x * ({x | 0 < zf θ x}.indicator (fun _ => (1 : ℝ)) x))) :
    ∃ A : ℝ, ∀ x, q x = A * zf θ x := by
  sorry

/-- Lemma 2.3 (affine functions cost one neuron on a bounded Ω), eq. (2.2). -/
theorem lemma_2_3 (Ω : Set (Rd d)) (hΩb : Bornology.IsBounded Ω) (ℓ : Rd d → ℝ) (hℓ : IsAffine ℓ) :
    ∃ g, ReluNet 1 g ∧ ∀ x ∈ Ω, ℓ x = g x := by
  sorry

/-! ## 4. Paper, Section 3: sorting the neurons -/

/-- The output of Proposition 3.1: after passing to a subsequence φ, neurons are grouped into
L clusters C_k; the parameters within a cluster converge to θ'_k (after possibly replacing
θ by −θ, which is recorded by `θt`); the identity (3.2) holds on Ω with affine ℓ_n. -/
structure SortedDecomp (Ω : Set (Rd d)) {N : ℕ} (S : NetSeq d N) where
  φ : ℕ → ℕ
  φ_strictMono : StrictMono φ
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun k l => Disjoint (C k) (C l)
  θ' : Fin L → Theta d
  θ'_distinct : Pairwise fun k l => hyperplane (θ' k) ≠ hyperplane (θ' l)
  θt : ℕ → Fin N → Theta d
  θt_sign : ∀ n i, θt n i = S.θ (φ n) i ∨ θt n i = negTheta (S.θ (φ n) i)
  θt_lim : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θt n i) atTop (𝓝 (θ' k))
  ℓ : ℕ → Rd d → ℝ
  ℓ_affine : ∀ n, IsAffine (ℓ n)
  decomp : ∀ n, ∀ x ∈ Ω,
    S.fn (φ n) x = ∑ k, clusterFn (S.a (φ n)) (θt n) (C k) x + ℓ n x

/-- The set K of clusters whose limiting hyperplane meets Ω. -/
def SortedDecomp.K {Ω : Set (Rd d)} {N : ℕ} {S : NetSeq d N} (D : SortedDecomp Ω S) :
    Set (Fin D.L) :=
  {k | (hyperplane (D.θ' k) ∩ Ω).Nonempty}

/-- Proposition 3.1 (existence of the sorting). Uses only that Ω is bounded, open, connected
(connectedness: a neuron with no kink in Ω has constant sign on Ω). -/
theorem prop_3_1 (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    {N : ℕ} (S : NetSeq d N) : Nonempty (SortedDecomp Ω S) := by
  sorry

/-- Proposition 3.1(i): clusters with limiting hyperplane missing Ω vanish on compacts. -/
theorem prop_3_1_i {Ω : Set (Rd d)} {N : ℕ} {S : NetSeq d N} (D : SortedDecomp Ω S)
    (k : Fin D.L) (hk : k ∉ D.K) (K : Set (Rd d)) (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x ∈ K, clusterFn (S.a (D.φ n)) (D.θt n) (D.C k) x = 0 := by
  sorry

/-- Proposition 3.1(ii): if all N classes meet Ω, the affine remainders ℓ_n are constant. -/
theorem prop_3_1_ii {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {N : ℕ} {S : NetSeq d N}
    (D : SortedDecomp Ω S) (hN : D.K.ncard = N) :
    ∀ n, ∃ c : ℝ, ∀ x, D.ℓ n x = c := by
  sorry

/-! ## 5. Paper, Section 4: the affine function produced by a cluster -/

/-- Proposition 4.1. For k ∈ K, the linear cluster sums P_{k,n} converge (in A) to A_k z_k.
Uses u ∈ W^{1,1}_loc(Ω) (this excludes a jump across H_k, cf. Example 6.3). -/
theorem prop_4_1 {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {N : ℕ}
    {S : NetSeq d N} (D : SortedDecomp Ω S) (u : Rd d → ℝ)
    (hconv : L1locConv Ω (fun n => S.fn (D.φ n)) u) (hu : W11loc Ω u)
    (k : Fin D.L) (hk : k ∈ D.K) :
    ∃ A : ℝ, ∀ x, Tendsto (fun n => clusterLin (S.a (D.φ n)) (D.θt n) (D.C k) x) atTop
      (𝓝 (A * zf (D.θ' k) x)) := by
  sorry

/-! ## 6. Paper, Section 5: limit of the decomposition and main theorem -/

/-- Lemma 5.1a (repair of the uniform bound (5.2) in the paper, see PLAN.md §4): the
affine remainders ℓ_n are bounded in A, hence a subsequence converges pointwise to an affine ℓ.
Proof uses only: a ball B₁ ⊂⊂ Ω avoiding all H_k, k ∈ K, on which each z_k has constant sign,
Prop. 4.1, and u_n → u in L^1(B₁). -/
theorem lemma_5_1a {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {N : ℕ}
    {S : NetSeq d N} (D : SortedDecomp Ω S) (u : Rd d → ℝ)
    (hconv : L1locConv Ω (fun n => S.fn (D.φ n)) u) (hu : W11loc Ω u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ℓlim : Rd d → ℝ, IsAffine ℓlim ∧
      ∀ x, Tendsto (fun n => D.ℓ (ψ n) x) atTop (𝓝 (ℓlim x)) := by
  sorry

/-- Proposition 5.1 (repaired, see PLAN.md §4). There are A ∈ ℝ^L with A_k = 0 for k ∉ K and an
affine ℓ with u = Σ_k A_k σ(z_k) + ℓ a.e. on Ω. -/
theorem prop_5_1 {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {N : ℕ}
    {S : NetSeq d N} (D : SortedDecomp Ω S) (u : Rd d → ℝ)
    (hconv : L1locConv Ω (fun n => S.fn (D.φ n)) u) (hu : W11loc Ω u) :
    ∃ (A : Fin D.L → ℝ) (ℓ : Rd d → ℝ), IsAffine ℓ ∧ (∀ k, k ∉ D.K → A k = 0) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k, A k * relu (zf (D.θ' k) x) + ℓ x := by
  sorry

/-- **Theorem 1.1 (first statement).** Ω bounded, open, connected; u_n ∈ 𝒩_N, u_n → u in
L^1_loc(Ω), u ∈ W^{1,1}_loc(Ω) ⇒ u ∈ 𝒩_N. -/
theorem main_thm (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, un n ∈ NNset Ω N) (hconv : L1locConv Ω un u) (hu : W11loc Ω u) :
    u ∈ NNset Ω N := by
  sorry

/-- **Theorem 1.1 (second statement).** Weak convergence in W^{1,p}(Ω) (p < ∞) or weak-* in
W^{1,∞}(Ω) of networks with N neurons has a limit in 𝒩_N. Proof: Rellich gives L^1_loc
convergence, then `main_thm`. -/
theorem main_thm_weak (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p⁻¹ + q⁻¹ = 1)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d) (u : Rd d → ℝ) (G : Rd d → Rd d)
    (hun : ∀ n, un n ∈ NNset Ω N) (hunp : ∀ n, MemLp (un n) p (volume.restrict Ω))
    (hGn : ∀ n, HasWeakGrad Ω (un n) (Gn n))
    (hu : MemLp u p (volume.restrict Ω)) (hG : HasWeakGrad Ω u G)
    (hw : WeakConvW1p Ω p q un Gn u G) :
    u ∈ NNset Ω N :=
  main_thm Ω hΩ hΩb hΩc N un u hun
    (rellich_kondrachov_weak Ω hΩ hΩb p q hp hpq un Gn u G hunp hGn hu hG hw) ⟨G, hG⟩

/-! ## 7. Paper, Section 6: consequences and examples -/

/-- Corollary 6.1: existence of minimisers over 𝒩_N for coercive, weakly sequentially
lower semicontinuous energies on W^{1,p}(Ω), 1 < p ≤ ∞. -/
theorem cor_6_1 (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (N : ℕ)
    (p q : ℝ≥0∞) (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) (E : (Rd d → ℝ) → EReal)
    (hcoer : ∀ C : EReal, ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ v : Rd d → ℝ, E v ≤ C →
      ∀ G, HasWeakGrad Ω v G →
        eLpNorm v p (volume.restrict Ω) + eLpNorm G p (volume.restrict Ω) ≤ R)
    (hlsc : ∀ (vn : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d) (v : Rd d → ℝ) (G : Rd d → Rd d),
      (∀ n, HasWeakGrad Ω (vn n) (Gn n)) → HasWeakGrad Ω v G →
      WeakConvW1p Ω p q vn Gn v G → E v ≤ liminf (fun n => E (vn n)) atTop)
    (hfin : ∃ v ∈ NNset Ω N, E v ≠ ⊤) :
    ∃ u ∈ NNset Ω N, ∀ v ∈ NNset Ω N, E u ≤ E v := by
  sorry

/-- Corollary 6.2: multiplying the networks by a locally Lipschitz positive φ does not
destroy closedness. -/
theorem cor_6_2 (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (φ : Rd d → ℝ) (hφpos : ∀ x, 0 < φ x)
    (hφlip : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ L : NNReal, LipschitzOnWith L φ U)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, ∃ vn ∈ NNset Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * vn x)
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u) :
    ∃ v ∈ NNset Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

/-- Remark 5.2: |x| ∈ 𝒩_2 \ 𝒩_1 on Ω = (−1,1) ⊂ ℝ^1. -/
theorem remark_5_2 :
    (fun x : Rd 1 => |x 0|) ∈ NNset {x : Rd 1 | |x 0| < 1} 2 ∧
      (fun x : Rd 1 => |x 0|) ∉ NNset {x : Rd 1 | |x 0| < 1} 1 := by
  sorry

/-- Example 6.4: connectedness cannot be dropped. Ω = (−1,0) ∪ (0,1) ⊂ ℝ^1,
u_n(x) = (n+2) σ(x + 1/(n+1)) − (n+1) σ(x) (indices shifted so that n starts at 0). -/
theorem example_6_4 :
    let Ω : Set (Rd 1) := {x | -1 < x 0 ∧ x 0 < 1 ∧ x 0 ≠ 0}
    let un : ℕ → Rd 1 → ℝ := fun n x =>
      (((n + 1 : ℕ) : ℝ) + 1) * relu (x 0 + 1 / ((n + 1 : ℕ) : ℝ))
        - ((n + 1 : ℕ) : ℝ) * relu (x 0)
    let u : Rd 1 → ℝ := fun x => if x 0 < 0 then 0 else x 0 + 1
    L1locConv Ω un u ∧ W11loc Ω u ∧ ∀ M : ℕ, u ∉ NNset Ω M := by
  sorry

end ReluClosed
