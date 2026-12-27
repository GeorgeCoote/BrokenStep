import Mathlib

/-!
# Formalisation plan: Theorem 1.1 (closedness of width-N shallow ReLU networks)

Source: `paper.pdf` ("Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces").

Conventions used in this file
* `sorry` on a `theorem`/`lemma` = a result proved in the paper that still has to be formalised.
  Its statement is the deliverable; its proof is the work to do (see PLAN.md for the proof outline).
* `axiom` = a standard result from the literature that is not in Mathlib (allowed by the brief).
* `opaque` = an abstract predicate for a Sobolev-space notion whose full construction is not needed
  for the argument; only the axioms below about it are used.
* Everything else is a definition.
-/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Classical

namespace ReLUClosed

variable {d : ℕ}

/-! ## 0. Basic objects (Section 2 of the paper) -/

/-- The ambient space ℝ^d. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- σ(t) = max(t, 0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- A neuron direction θ = (w, b) with |w| = 1. Paper: z_θ(x) = w·x + b, H_θ = {z_θ = 0}. -/
structure Neuron (d : ℕ) where
  w : Rd d
  b : ℝ
  unit : ‖w‖ = 1

namespace Neuron

/-- z_θ(x) = w·x + b. -/
def z (θ : Neuron d) (x : Rd d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane H_θ. -/
def hyp (θ : Neuron d) : Set (Rd d) := {x | θ.z x = 0}

/-- −θ = (−w, −b). -/
def neg (θ : Neuron d) : Neuron d := ⟨-θ.w, -θ.b, by simp [θ.unit]⟩

/-- Coefficients of θ in the parameter space ℝ^d × ℝ. -/
def coeff (θ : Neuron d) : Rd d × ℝ := (θ.w, θ.b)

end Neuron

/-- The affine function x ↦ v·x + q with coefficients ξ = (v, q). The space 𝒜 of the paper
is identified with `Rd d × ℝ`; "convergence in 𝒜" is convergence of coefficients. -/
def affFun (ξ : Rd d × ℝ) : Rd d → ℝ := fun x => inner ℝ ξ.1 x + ξ.2

/-- The network x ↦ Σ a_i σ(z_{θ_i}(x)) + c of (1.1), with N neurons. -/
def netFun {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Neuron d) (c : ℝ) : Rd d → ℝ :=
  fun x => ∑ i, a i * relu ((θ i).z x) + c

/-- 𝒩_N(Ω): L¹_loc-classes which agree a.e. on Ω with a network of width at most N. -/
def NNset (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Neuron d) (c : ℝ),
        ∀ᵐ x ∂(volume.restrict Ω), u x = netFun a θ c x}

/-- u_n → u in L¹_loc(Ω): L¹ convergence on every compact K ⊆ Ω. -/
def L1locConv (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- Weak directional derivative: ∫ f ∂_v φ = −∫ g φ for all φ ∈ C¹_c(Ω). -/
def HasWeakDirDeriv (Ω : Set (Rd d)) (f g : Rd d → ℝ) (v : Rd d) : Prop :=
  ∀ φ : Rd d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, g x * φ x

/-- G is a weak gradient of f on Ω. -/
def IsWeakGrad (Ω : Set (Rd d)) (f : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  ∀ v : Rd d, HasWeakDirDeriv Ω f (fun x => inner ℝ (G x) v) v

/-- f ∈ W^{1,1}(U) (U open). -/
def IsW11 (U : Set (Rd d)) (f : Rd d → ℝ) : Prop :=
  ∃ G : Rd d → Rd d, IntegrableOn f U ∧ IntegrableOn G U ∧ IsWeakGrad U f G

/-- f ∈ W^{1,1}_loc(Ω). -/
def IsW11loc (Ω : Set (Rd d)) (f : Rd d → ℝ) : Prop :=
  ∃ G : Rd d → Rd d,
    (∀ K ⊆ Ω, IsCompact K → IntegrableOn f K ∧ IntegrableOn G K) ∧ IsWeakGrad Ω f G

/-- Standing hypotheses of Theorem 1.1 on the domain. -/
def Admissible (Ω : Set (Rd d)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω

/-! ## Sobolev interface (used only in the weak-convergence part)

These are abstract on purpose: the paper only uses the properties stated in the axioms below. -/

/-- u ∈ W^{1,p}(Ω), 1 ≤ p ≤ ∞. -/
opaque MemW1p : ℝ≥0∞ → Set (Rd d) → (Rd d → ℝ) → Prop

/-- Weak convergence in W^{1,p}(Ω) (weak-* if p = ∞). -/
opaque WeakConvW1p : ℝ≥0∞ → Set (Rd d) → (ℕ → Rd d → ℝ) → (Rd d → ℝ) → Prop

/-- Boundedness of a sequence in W^{1,p}(Ω). -/
opaque BoundedW1p : ℝ≥0∞ → Set (Rd d) → (ℕ → Rd d → ℝ) → Prop

/-- Weak convergence in W^{1,1}(B) (the weak topology of the Banach space W^{1,1}(B)). -/
opaque WeakConvW11 : Set (Rd d) → (ℕ → Rd d → ℝ) → (Rd d → ℝ) → Prop

/-! ### Literature results (axioms; not in Mathlib) -/

/-- [Rellich–Kondrachov on a ball] W^{1,1}(B) ↪ L¹(B) is compact, so weak convergence in
W^{1,1}(B) implies strong L¹(B) convergence. Used in the proof of Theorem 1.1(b). -/
axiom rellich_ball (x : Rd d) (r : ℝ) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) :
    WeakConvW11 (ball x r) un u →
      Tendsto (fun n => ∫⁻ y in ball x r, ‖un n y - u y‖ₑ) atTop (𝓝 0)

/-- [Restriction] For 1 ≤ p ≤ ∞, restriction W^{1,p}(Ω) → W^{1,1}(B) is continuous and linear
when closure B ⊆ Ω, so weak (weak-*) convergence in W^{1,p}(Ω) gives weak convergence in W^{1,1}(B). -/
axiom weak_W1p_restrict_ball {p : ℝ≥0∞} {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (x : Rd d) (r : ℝ) (hp : 1 ≤ p) (hB : closure (ball x r) ⊆ Ω) :
    WeakConvW1p p Ω un u → WeakConvW11 (ball x r) un u

/-- [Sobolev inclusion] W^{1,p}(Ω) ⊆ W^{1,1}_loc(Ω) for p ≥ 1. -/
axiom memW1p_imp_W11loc {p : ℝ≥0∞} {Ω : Set (Rd d)} {u : Rd d → ℝ} (hp : 1 ≤ p) :
    MemW1p p Ω u → IsW11loc Ω u

/-- [Weak sequential compactness] Bounded sequences in W^{1,p}(Ω), 1 < p ≤ ∞, have a weakly
(weak-* for p = ∞) convergent subsequence. Reflexivity for p < ∞; for p = ∞ use Banach–Alaoglu
plus separability of the predual W^{1,1}. -/
axiom weak_subseq_W1p {p : ℝ≥0∞} {Ω : Set (Rd d)} (hp : 1 < p) (hp' : p ≤ ⊤)
    (s : ℕ → Rd d → ℝ) :
    BoundedW1p p Ω s → (∀ n, MemW1p p Ω (s n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Rd d → ℝ,
        MemW1p p Ω v ∧ WeakConvW1p p Ω (fun n => s (φ n)) v

/-- [Networks are Lipschitz] On bounded Ω a network lies in W^{1,p}(Ω), 1 ≤ p ≤ ∞. -/
axiom netFun_memW1p {Ω : Set (Rd d)} (hΩ : Bornology.IsBounded Ω) {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≤ ⊤) (a : Fin N → ℝ) (θ : Fin N → Neuron d) (c : ℝ) :
    MemW1p p Ω (netFun a θ c)

/-- [a.e.-invariance] Membership in W^{1,p}(Ω) only depends on the a.e. class on Ω. -/
axiom memW1p_congr {Ω : Set (Rd d)} {p : ℝ≥0∞} {u v : Rd d → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), u x = v x) : MemW1p p Ω v → MemW1p p Ω u

/-- [Product rule] If f ∈ W^{1,1}_loc(Ω) and g is Lipschitz on each compact K ⊆ Ω, then
f·g ∈ W^{1,1}_loc(Ω). Used in Corollary 6.2 (with g = 1/φ). -/
axiom W11loc_mul_lipschitz {Ω : Set (Rd d)} {f g : Rd d → ℝ} (hf : IsW11loc Ω f)
    (hg : ∀ K ⊆ Ω, IsCompact K → ∃ C : NNReal, LipschitzOnWith C g K) :
    IsW11loc Ω (fun x => f x * g x)

/-! ## 2. Preliminaries -/

/-- σ(t) = σ(−t) + t (basic real identity). -/
lemma relu_neg_identity (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- (2.1): a σ(z_θ) = a σ(z_{−θ}) + a z_θ. -/
lemma neuron_neg_identity (θ : Neuron d) (a : ℝ) (x : Rd d) :
    a * relu (θ.z x) = a * relu (θ.neg.z x) + a * θ.z x := by
  have h1 : θ.neg.z x = -θ.z x := by
    simp [Neuron.z, Neuron.neg, inner_neg_left]; ring
  rw [h1, relu_neg_identity (θ.z x)]
  ring

/-- (2.2): on a bounded Ω, every non-constant affine function is one neuron plus a constant. -/
lemma affine_as_one_neuron {Ω : Set (Rd d)} (hΩ : Bornology.IsBounded Ω)
    (v : Rd d) (q : ℝ) (hv : v ≠ 0) :
    ∃ (θ : Neuron d) (a c : ℝ), ∀ x ∈ Ω, affFun (v, q) x = a * relu (θ.z x) + c := by
  sorry

/-- Lemma 2.1: L¹ convergence of affine functions on a compact set with non-empty interior
forces convergence of coefficients, and the L¹ limit is that affine function a.e. on K. -/
lemma affine_L1_limit {K : Set (Rd d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ξ : ℕ → Rd d × ℝ) (g : Rd d → ℝ)
    (hg : Tendsto (fun n => ∫⁻ x in K, ‖affFun (ξ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ξlim : Rd d × ℝ, Tendsto ξ atTop (𝓝 ξlim) ∧ ∀ᵐ x ∂(volume.restrict K), g x = affFun ξlim x := by
  sorry

/-- Hyperplane identity (2.3): for φ ∈ C¹_c(B),
∫_{H} q φ dH^{d−1} = ∫_B (g − 1{z>0} ∂_w q) φ dx, where f = q·1{z>0} and g = ∂_w f weakly.
(Proof: Gauss–Green on the half-space {z>0}, or Fubini in coordinates adapted to w.) -/
lemma hyperplane_identity (θ : Neuron d) {B : Set (Rd d)} (hB : IsOpen B) (ξ : Rd d × ℝ)
    (g : Rd d → ℝ)
    (hg : HasWeakDirDeriv B (fun x => if 0 < θ.z x then affFun ξ x else 0) g θ.w)
    (φ : Rd d → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) :
    ∫ x in θ.hyp, affFun ξ x * φ x ∂(μH[(d : ℝ) - 1]) =
      ∫ x in B, (g x - if 0 < θ.z x then inner ℝ θ.w ξ.1 else 0) * φ x := by
  sorry

/-- Lemma 2.2: if B is open, meets H_θ, and q·1{z_θ>0} ∈ W^{1,1}(B) for an affine q, then q is a
multiple of z_θ. -/
lemma jump_forces_linear (θ : Neuron d) {B : Set (Rd d)} (hB : IsOpen B)
    (hBH : (B ∩ θ.hyp).Nonempty) (ξ : Rd d × ℝ)
    (hW : IsW11 B (fun x => if 0 < θ.z x then affFun ξ x else 0)) :
    ∃ A : ℝ, ∀ x, affFun ξ x = A * θ.z x := by
  sorry

/-- Helper used in Proposition 3.1: a neuron whose hyperplane misses a connected Ω is affine on Ω. -/
lemma relu_affine_of_no_zero {Ω : Set (Rd d)} (hΩ : IsConnected Ω) (θ : Neuron d)
    (h0 : ∀ x ∈ Ω, θ.z x ≠ 0) :
    ∃ ξ : Rd d × ℝ, ∀ x ∈ Ω, relu (θ.z x) = affFun ξ x := by
  sorry

/-- Helper used in Proposition 5.1: finitely many hyperplanes do not cover a non-empty open set. -/
lemma exists_off_hyperplanes {U : Set (Rd d)} (hU : IsOpen U) (hne : U.Nonempty) {L : ℕ}
    (θ : Fin L → Neuron d) : ∃ x ∈ U, ∀ k, (θ k).z x ≠ 0 := by
  sorry

/-- Helper used in Proposition 4.1: a point of H_{k0} ∩ Ω and a ball around it whose closure
meets no other hyperplane H_j (j ≠ k0). The paper uses "meets no H_j" but needs the closure. -/
lemma exists_ball_on_hyperplane {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {L : ℕ}
    (θ : Fin L → Neuron d) (k0 : Fin L) (hdist : ∀ j, j ≠ k0 → (θ j).hyp ≠ (θ k0).hyp)
    (hne : ((θ k0).hyp ∩ Ω).Nonempty) :
    ∃ (x0 : Rd d) (r : ℝ), 0 < r ∧ x0 ∈ (θ k0).hyp ∧ closure (ball x0 r) ⊆ Ω ∧
      ∀ j, j ≠ k0 → ∀ x ∈ closure (ball x0 r), (θ j).z x ≠ 0 := by
  sorry

/-- Helper for Theorem 1.1(a): an element of NN agrees a.e. on Ω with a network that holds
pointwise on Ω (replace the representative off Ω ∖ (null set)). -/
lemma NNset_pointwise_rep {Ω : Set (Rd d)} {N : ℕ} {u : Rd d → ℝ} (hu : u ∈ NNset Ω N) :
    ∃ u' : Rd d → ℝ, (∀ᵐ x ∂(volume.restrict Ω), u' x = u x) ∧
      ∃ (a : Fin N → ℝ) (θ : Fin N → Neuron d) (c : ℝ), ∀ x ∈ Ω, u' x = netFun a θ c x := by
  sorry

/-- Helper: networks are Lipschitz, hence lie in W^{1,p}(Ω) for bounded Ω. -/
lemma NNset_subset_W1p {Ω : Set (Rd d)} (hΩ : Bornology.IsBounded Ω) {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≤ ⊤) {u : Rd d → ℝ} (hu : u ∈ NNset Ω N) :
    MemW1p p Ω u := by
  obtain ⟨a, θ, c, h⟩ := hu
  exact memW1p_congr h (netFun_memW1p hΩ hp hp' a θ c)

/-! ## 3. Sorting the neurons -/

/-- The data of Proposition 3.1 for a (sub)sequence u_n = Σ_k v_{k,n} + ℓ_n on Ω. -/
structure SortedDecomp (Ω : Set (Rd d)) (N : ℕ) (u : ℕ → Rd d → ℝ) where
  /-- number of clusters L, with L ≤ N -/
  L : ℕ
  hL : L ≤ N
  /-- C_k : index sets of the clusters; non-empty and pairwise disjoint -/
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  /-- θ^{(k)}: limiting parameters, with pairwise different hyperplanes -/
  θlim : Fin L → Neuron d
  θlim_distinct : ∀ k k', k ≠ k' → (θlim k).hyp ≠ (θlim k').hyp
  /-- a_{i,n}, θ_{i,n} (after the sign changes of the paper), ℓ_n ∈ 𝒜 (constants included) -/
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Neuron d
  ell : ℕ → Rd d × ℝ
  /-- (3.2): u_n = Σ_k v_{k,n} + ℓ_n on Ω, pointwise -/
  rep : ∀ n, ∀ x ∈ Ω,
    u n x = ∑ k : Fin L, ∑ i ∈ C k, a n i * relu ((θ n i).z x) + affFun (ell n) x
  /-- θ_{i,n} → θ^{(k)} for all i ∈ C_k -/
  converge : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (θ n i).coeff) atTop (𝓝 (θlim k).coeff)

namespace SortedDecomp

variable {Ω : Set (Rd d)} {N : ℕ} {u : ℕ → Rd d → ℝ}

/-- K = {k : H_{θ^{(k)}} ∩ Ω ≠ ∅}. -/
def K (S : SortedDecomp Ω N u) : Set (Fin S.L) :=
  {k | ∃ x ∈ Ω, (S.θlim k).z x = 0}

/-- P_{k,n} = Σ_{i ∈ C_k} a_{i,n} z_{i,n} ∈ 𝒜, as coefficients. -/
def P (S : SortedDecomp Ω N u) (n : ℕ) (k : Fin S.L) : Rd d × ℝ :=
  (∑ i ∈ S.C k, S.a n i • (S.θ n i).w, ∑ i ∈ S.C k, S.a n i * (S.θ n i).b)

/-- D_ε = {x ∈ D : |z_k(x)| ≥ ε for all k ∈ K}. -/
def Deps (S : SortedDecomp Ω N u) (D : Set (Rd d)) (ε : ℝ) : Set (Rd d) :=
  {x | x ∈ D ∧ ∀ k ∈ S.K, ε ≤ |(S.θlim k).z x|}

end SortedDecomp

/-- Proposition 3.1 (sorting the neurons). After passing to a subsequence, u_n admits a
decomposition of the form (3.2). -/
theorem sorting {Ω : Set (Rd d)} (hΩ : Admissible Ω) (N : ℕ) (u : ℕ → Rd d → ℝ)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Neuron d) (c : ℕ → ℝ)
    (hrep : ∀ n, ∀ x ∈ Ω, u n x = netFun (a n) (θ n) (c n) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (SortedDecomp Ω N (fun n => u (φ n))) := by
  sorry

/-- Proposition 3.1(i): clusters whose limiting hyperplane misses Ω vanish on compacts D ⊆ Ω. -/
theorem sorting_vanish {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} {u : ℕ → Rd d → ℝ}
    (S : SortedDecomp Ω N u) (k : Fin S.L) (hk : k ∉ S.K) {D : Set (Rd d)}
    (hD : IsCompact D) (hDΩ : D ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ S.C k, S.a n i * relu ((S.θ n i).z x) = 0 := by
  sorry

/-- Proposition 3.1(ii): if K has N elements then all ℓ_n are constant (zero linear part). -/
theorem sorting_constant {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} {u : ℕ → Rd d → ℝ}
    (S : SortedDecomp Ω N u) (hK : Nat.card S.K = N) : ∀ n, (S.ell n).1 = 0 := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- Lemma 4.1 (cluster limit, the step that uses u ∈ W^{1,1}_loc to exclude a jump). -/
theorem cluster_affine_limit {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} {u : ℕ → Rd d → ℝ}
    {U : Rd d → ℝ} (hconv : L1locConv Ω u U) (hU : IsW11loc Ω U)
    (S : SortedDecomp Ω N u) (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.P n k) atTop (𝓝 (A • (S.θlim k).coeff)) := by
  sorry

/-! ## 5. Passing to the limit -/

/-- (5.2): on Deps, the cluster function converges uniformly to A_k σ(z_k). -/
theorem cluster_uniform {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} {u : ℕ → Rd d → ℝ}
    (S : SortedDecomp Ω N u) (k : Fin S.L) (hk : k ∈ S.K) (A : ℝ)
    (hA : Tendsto (fun n => S.P n k) atTop (𝓝 (A • (S.θlim k).coeff)))
    {D : Set (Rd d)} (hD : IsCompact D) (hDΩ : D ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun n x => ∑ i ∈ S.C k, S.a n i * relu ((S.θ n i).z x))
      (fun x => A * relu ((S.θlim k).z x)) atTop (S.Deps D ε) := by
  sorry

/-- Proposition 5.1: u = Σ_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω, with ℓ_n → ℓ in 𝒜. -/
theorem limit_representation {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ}
    {u : ℕ → Rd d → ℝ} {U : Rd d → ℝ} (hconv : L1locConv Ω u U) (hU : IsW11loc Ω U)
    (S : SortedDecomp Ω N u) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.K, Tendsto (fun n => S.P n k) atTop (𝓝 (A k • (S.θlim k).coeff))) :
    ∃ ℓ : Rd d × ℝ, Tendsto S.ell atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), U x =
        ∑ k : Fin S.L, (if k ∈ S.K then A k * relu ((S.θlim k).z x) else 0) + affFun ℓ x := by
  sorry

/-! ## 6. Main theorem -/

/-- **Theorem 1.1(a).** Sequential L¹_loc-closedness of 𝒩_N(Ω) under the Sobolev-limit assumption. -/
theorem closedness_L1loc {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} (hN : 1 ≤ N)
    {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hun : ∀ n, un n ∈ NNset Ω N) (hconv : L1locConv Ω un u) (hu : IsW11loc Ω u) :
    u ∈ NNset Ω N := by
  sorry

/-- **Theorem 1.1(b).** Weak (weak-* for p = ∞) sequential closedness in W^{1,p}(Ω), 1 ≤ p ≤ ∞. -/
theorem closedness_weak {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≤ ⊤)
    {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hun : ∀ n, un n ∈ NNset Ω N) (hu : MemW1p p Ω u) (hw : WeakConvW1p p Ω un u) :
    u ∈ NNset Ω N := by
  sorry

/-! ## 6. Consequences and examples -/

/-- Corollary 6.1: existence of minimisers of coercive, weakly sequentially lsc energies. -/
theorem cor_6_1 {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≤ ⊤) (Efun : (Rd d → ℝ) → EReal)
    (hbot : ∀ v, Efun v ≠ ⊥)
    (hcoer : ∀ s : ℕ → Rd d → ℝ, (∀ n, MemW1p p Ω (s n)) →
      (∃ c : EReal, ∀ n, Efun (s n) ≤ c) → BoundedW1p p Ω s)
    (hlsc : ∀ (s : ℕ → Rd d → ℝ) (v : Rd d → ℝ), WeakConvW1p p Ω s v →
      Efun v ≤ liminf (fun n => Efun (s n)) atTop)
    (hfin : ∃ w ∈ NNset Ω N, Efun w ≠ ⊤) :
    ∃ v ∈ NNset Ω N, ∀ w ∈ NNset Ω N, Efun v ≤ Efun w := by
  sorry

/-- Corollary 6.2: closedness of φ·𝒩_N(Ω) for locally Lipschitz, positive φ. -/
theorem cor_6_2 {Ω : Set (Rd d)} (hΩ : Admissible Ω) {N : ℕ} (φ : Rd d → ℝ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφlip : ∀ K ⊆ Ω, IsCompact K → ∃ C : NNReal, LipschitzOnWith C φ K)
    {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hun : ∀ n, ∃ v ∈ NNset Ω N, ∀ᵐ x ∂(volume.restrict Ω), un n x = φ x * v x)
    (hconv : L1locConv Ω un u) (hu : IsW11loc Ω u) :
    ∃ v ∈ NNset Ω N, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := by
  sorry

/-- The one-dimensional interval Ω = (−1, 1). -/
def Iset : Set (Rd 1) := {x | -1 < x 0 ∧ x 0 < 1}

/-- Remark 5.2: |x| ∈ 𝒩_2((−1,1)) but |x| ∉ 𝒩_1((−1,1)). -/
theorem remark_5_2 :
    (fun x : Rd 1 => |x 0|) ∈ NNset Iset 2 ∧ (fun x : Rd 1 => |x 0|) ∉ NNset Iset 1 := by
  sorry

/-- Example 6.3: without u ∈ W^{1,1}_loc the statement fails (limit 1{x>0}, N = 2). -/
theorem example_6_3 :
    ∃ un : ℕ → Rd 1 → ℝ, (∀ n, un n ∈ NNset Iset 2) ∧
      L1locConv Iset un (fun x => if 0 < x 0 then 1 else 0) ∧
      ¬ IsW11loc Iset (fun x => if 0 < x 0 then 1 else 0) := by
  sorry

/-- The disconnected domain (−1,0) ∪ (0,1). -/
def Om64 : Set (Rd 1) := {x | x 0 ≠ 0 ∧ -1 < x 0 ∧ x 0 < 1}

/-- The neuron x ↦ x + 1/(m+1) (direction e_1, bias 1/(m+1)). -/
def shiftNeuron (m : ℕ) : Neuron 1 :=
  ⟨EuclideanSpace.single 0 1, 1 / ((m : ℝ) + 1), by simp⟩

/-- The neuron x ↦ x. -/
def idNeuron : Neuron 1 := ⟨EuclideanSpace.single 0 1, 0, by simp⟩

/-- u_m = (m+2) σ(x + 1/(m+1)) − (m+1) σ(x), i.e. (n+1)σ(x+1/n) − nσ(x) with n = m+1. -/
def un64 (m : ℕ) : Rd 1 → ℝ :=
  netFun ![(m : ℝ) + 2, -((m : ℝ) + 1)] ![shiftNeuron m, idNeuron] 0

/-- The limit u(x) = 0 on (−1,0), x+1 on (0,1). -/
def u64 : Rd 1 → ℝ := fun x => if 0 < x 0 then x 0 + 1 else 0

/-- Example 6.4: connectedness cannot be dropped. -/
theorem example_6_4 :
    (∀ m, un64 m ∈ NNset Om64 2) ∧ L1locConv Om64 un64 u64 ∧ IsW11loc Om64 u64 ∧
      ∀ M : ℕ, u64 ∉ NNset Om64 M := by
  sorry

end ReLUClosed
