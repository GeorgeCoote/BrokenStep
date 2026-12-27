import Mathlib

/-!
# Weak closedness of shallow ReLU networks of fixed width (Theorem 1.1)

Formalisation *skeleton*: definitions and the statements of the key intermediate
results, with proofs left as `sorry`. The file is meant to typecheck; the proof plan
(and the corrections to the paper found while planning) is in `Plan.md`.

Standard results not in Mathlib are listed in the section "Standard results (axioms)".
Everything else from the paper is stated as a lemma to be proved.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace ReLUClosed

/-! ## 1. Basic objects -/

variable {d : ℕ}

/-- Euclidean space ℝ^d. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation σ(t) = max t 0. -/
def relu (t : ℝ) : ℝ := max t 0

/-- An affine function x ↦ ⟪v, x⟫ + q, stored as the coefficient pair (v, q) ∈ ℝ^d × ℝ.
The topology on `AffPar d` is the product topology, which is the topology 𝒜 of the paper
(coefficientwise convergence). -/
abbrev AffPar (d : ℕ) := Euc d × ℝ

/-- Evaluation of an affine function. -/
def affEval (ℓ : AffPar d) (x : Euc d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- The pre-activation z_θ(x) = w·x + b for θ = (w, b). -/
def zf (θ : Euc d × ℝ) (x : Euc d) : ℝ := inner ℝ θ.1 x + θ.2

/-- `IsUnitPar θ` means θ = (w, b) with |w| = 1 (the normalisation of (1.1)). -/
def IsUnitPar (θ : Euc d × ℝ) : Prop := ‖θ.1‖ = 1

/-- The zero set H_θ = {x : z_θ(x) = 0}. -/
def hyp (θ : Euc d × ℝ) : Set (Euc d) := {x | zf θ x = 0}

/-- `IsNet N f`: f is (everywhere) of the form (1.1) with at most N neurons.
Zero output weights are allowed, so "at most N" is "exactly N slots". -/
def IsNet (N : ℕ) (f : Euc d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Euc d × ℝ) (c : ℝ),
    (∀ i, IsUnitPar (θ i)) ∧ ∀ x, f x = ∑ i, a i * relu (zf (θ i) x) + c

/-- 𝒩_N(Ω): functions which agree a.e. on Ω with a network with at most N neurons. -/
def NNset (Ω : Set (Euc d)) (N : ℕ) : Set (Euc d → ℝ) :=
  {u | ∃ f, IsNet N f ∧ u =ᵐ[volume.restrict Ω] f}

/-- Test functions C_c^∞(Ω). -/
def IsTest (Ω : Set (Euc d)) (φ : Euc d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- The partial derivative ∂_i φ. -/
def partialDeriv (i : Fin d) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `IsWeakGrad Ω u g`: g = (g_1, …, g_d) is the weak gradient of u on Ω. -/
def IsWeakGrad (Ω : Set (Euc d)) (u : Euc d → ℝ) (g : Fin d → Euc d → ℝ) : Prop :=
  ∀ i, ∀ φ, IsTest Ω φ → ∫ x, u x * partialDeriv i φ x = -∫ x, g i x * φ x

/-- u ∈ W^{1,1}_loc(Ω). -/
def W11loc (Ω : Set (Euc d)) (u : Euc d → ℝ) : Prop :=
  ∃ g : Fin d → Euc d → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω) ∧
    LocallyIntegrableOn u Ω ∧ IsWeakGrad Ω u g

/-- u ∈ W^{1,1}(Ω). -/
def W11 (Ω : Set (Euc d)) (u : Euc d → ℝ) : Prop :=
  ∃ g : Fin d → Euc d → ℝ, (∀ i, IntegrableOn (g i) Ω) ∧
    IntegrableOn u Ω ∧ IsWeakGrad Ω u g

/-- u ∈ W^{1,p}(Ω) with weak gradient g ∈ L^p. -/
def W1pGrad (Ω : Set (Euc d)) (p : ℝ≥0∞) (u : Euc d → ℝ) (g : Fin d → Euc d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ (∀ i, MemLp (g i) p (volume.restrict Ω)) ∧
    IsWeakGrad Ω u g

/-- L¹_loc(Ω) convergence: integrals of |un - u| over every compact K ⊆ Ω tend to 0. -/
def L1locConv (Ω : Set (Euc d)) (un : ℕ → Euc d → ℝ) (u : Euc d → ℝ) : Prop :=
  ∀ K : Set (Euc d), K ⊆ Ω → IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Weak (resp. weak-∗ when p = ∞) convergence in W^{1,p}(Ω), with 1 ≤ p ≤ ∞ and conjugate q.
Defined by duality: the pairing with every (f₀, f) ∈ L^q(Ω)^{1+d} converges.
Equivalence with the usual notion is standard (Riesz representation + Hahn–Banach). -/
def WeakConvW1p (Ω : Set (Euc d)) (q : ℝ≥0∞) (un : ℕ → Euc d → ℝ)
    (gn : ℕ → Fin d → Euc d → ℝ) (u : Euc d → ℝ) (g : Fin d → Euc d → ℝ) : Prop :=
  ∀ (f0 : Euc d → ℝ) (f : Fin d → Euc d → ℝ), MemLp f0 q (volume.restrict Ω) →
    (∀ i, MemLp (f i) q (volume.restrict Ω)) →
    Tendsto (fun n => ∫ x in Ω, (f0 x * un n x + ∑ i, f i x * gn n i x)) atTop
      (𝓝 (∫ x in Ω, (f0 x * u x + ∑ i, f i x * g i x)))

/-- Convergence of affine coefficients (= convergence in 𝒜). -/
abbrev AffConv (ℓ : ℕ → AffPar d) (ℓlim : AffPar d) : Prop := Tendsto ℓ atTop (𝓝 ℓlim)

/-! ## 2. Clusters -/

/-- Contribution of the neurons of cluster k: v_{k} (x) = Σ_{i : cl i = k} a_i σ(z_i(x)). -/
def clusterSum {N L : ℕ} (a : Fin N → ℝ) (θ : Fin N → Euc d × ℝ)
    (cl : Fin N → Option (Fin L)) (k : Fin L) (x : Euc d) : ℝ :=
  ∑ i, if cl i = some k then a i * relu (zf (θ i) x) else 0

/-- P_k = Σ_{i ∈ C_k} a_i z_i, an affine function (4.1). -/
def clusterP {N L : ℕ} (a : Fin N → ℝ) (θ : Fin N → Euc d × ℝ)
    (cl : Fin N → Option (Fin L)) (k : Fin L) : AffPar d :=
  (∑ i, if cl i = some k then a i • (θ i).1 else 0,
   ∑ i, if cl i = some k then a i * (θ i).2 else 0)

/-- The active clusters K = {k : H_k ∩ Ω ≠ ∅}. -/
def activeSet {L : ℕ} (Ω : Set (Euc d)) (ϑ : Fin L → Euc d × ℝ) : Set (Fin L) :=
  {k | (hyp (ϑ k) ∩ Ω).Nonempty}

/-- A *decomposition* of a sequence of networks g_n on Ω, as produced by Proposition 3.1.
`g n` is the (representative) network; `cl i = none` marks neurons that are affine on Ω
and are absorbed into ℓ_n; `cl i = some k` puts neuron i into cluster k. -/
structure Decomp (Ω : Set (Euc d)) (N : ℕ) (g : ℕ → Euc d → ℝ) where
  L : ℕ
  hL : L ≤ N
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Euc d × ℝ
  cl : Fin N → Option (Fin L)
  ϑ : Fin L → Euc d × ℝ
  ℓ : ℕ → AffPar d
  unit_θ : ∀ n i, IsUnitPar (θ n i)
  unit_ϑ : ∀ k, IsUnitPar (ϑ k)
  /-- the limiting hyperplanes are pairwise different -/
  distinct : ∀ k k', k ≠ k' → hyp (ϑ k) ≠ hyp (ϑ k')
  /-- the rewritten representation: g_n = Σ_k v_{k,n} + ℓ_n on Ω -/
  identity : ∀ n, ∀ x ∈ Ω, g n x = ∑ k, clusterSum (a n) (θ n) cl k x + affEval (ℓ n) x
  /-- cluster neurons converge to their cluster parameter -/
  converge : ∀ i k, cl i = some k → Tendsto (fun n => θ n i) atTop (𝓝 (ϑ k))
  /-- unclustered neurons are affine on Ω -/
  affine_neurons : ∀ i, cl i = none → ∀ n, ∃ m : AffPar d,
    ∀ x ∈ Ω, a n i * relu (zf (θ n i) x) = affEval m x
  /-- sign normalisation for inactive clusters: z_{ϑ k} < 0 on Ω (Prop 3.1 proof) -/
  off_sign : ∀ k, hyp (ϑ k) ∩ Ω = ∅ → ∀ x ∈ Ω, zf (ϑ k) x < 0
  /-- Prop 3.1(i): inactive clusters vanish on compacts for large n -/
  off_vanish : ∀ k, hyp (ϑ k) ∩ Ω = ∅ → ∀ D : Set (Euc d), D ⊆ Ω → IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, clusterSum (a n) (θ n) cl k x = 0
  /-- Prop 3.1(ii): if all N clusters are active, the affine parts are constant -/
  full_const : (activeSet Ω ϑ).ncard = N → ∀ n, (ℓ n).1 = 0

/-! ## 3. Standard results (axioms; not in Mathlib, not proved in the paper) -/

/-- Rellich–Kondrachov on a ball: weak convergence in W^{1,1}(B) implies strong L¹(B)
convergence. (Compactness of W^{1,1}(B) ↪ L¹(B) for a bounded Lipschitz domain.) -/
axiom rellich_kondrachov_ball (x₀ : Euc d) (r : ℝ) (hr : 0 < r)
    (un : ℕ → Euc d → ℝ) (gn : ℕ → Fin d → Euc d → ℝ) (u : Euc d → ℝ) (g : Fin d → Euc d → ℝ)
    (hun : ∀ n, W1pGrad (Metric.ball x₀ r) 1 (un n) (gn n)) (hu : W1pGrad (Metric.ball x₀ r) 1 u g)
    (hweak : WeakConvW1p (Metric.ball x₀ r) (⊤ : ℝ≥0∞) un gn u g) :
    Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-! ## 4. Elementary lemmas (easy; to be proved) -/

/-- (2.1): σ(t) = σ(-t) + t. -/
lemma relu_neg_identity (t : ℝ) : relu t = relu (-t) + t := by
  sorry

/-- (2.2): an affine function is a single neuron on a bounded Ω (one extra neuron). -/
lemma affine_is_one_neuron (Ω : Set (Euc d)) (hΩb : Bornology.IsBounded Ω) (ℓ : AffPar d) :
    ∃ (a : ℝ) (θ : Euc d × ℝ) (c : ℝ), IsUnitPar θ ∧ ∀ x ∈ Ω, affEval ℓ x = a * relu (zf θ x) + c := by
  sorry

/-- A hyperplane is Lebesgue-null (Mathlib: `Measure.addHaar_affineSubspace`). -/
lemma hyperplane_null (θ : Euc d × ℝ) (hθ : IsUnitPar θ) : volume (hyp θ) = 0 := by
  sorry

/-- Finitely many hyperplanes are null, so their union has empty interior issues vanish
for a.e. statements. -/
lemma finite_hyperplanes_null {L : ℕ} (ϑ : Fin L → Euc d × ℝ) (hϑ : ∀ k, IsUnitPar (ϑ k)) :
    volume (⋃ k, hyp (ϑ k)) = 0 := by
  sorry

/-- A nonempty relatively open subset of a hyperplane H is not covered by finitely many
hyperplanes' intersections with H, provided those are different from H.
(Proof: each H_j ∩ H is a proper affine subspace of H, hence null in H ≅ ℝ^{d-1}.) -/
lemma generic_point_on_hyperplane {L : ℕ} (θ : Euc d × ℝ) (hθ : IsUnitPar θ)
    (ϑ : Fin L → Euc d × ℝ) (hϑ : ∀ j, IsUnitPar (ϑ j)) (hne : ∀ j, hyp (ϑ j) ≠ hyp θ)
    (V : Set (Euc d)) (hV : IsOpen V) (hVH : (V ∩ hyp θ).Nonempty) :
    ∃ x₀ ∈ V ∩ hyp θ, ∀ j, x₀ ∉ hyp (ϑ j) := by
  sorry

/-! ## 5. Intermediate results of the paper -/

/-- Lemma 2.1: L¹(K)-limits of affine functions on a compact set with nonempty interior
are affine, and the coefficients converge. -/
theorem affine_L1_limit (K : Set (Euc d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → AffPar d) (g : Euc d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |affEval (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ ℓlim : AffPar d, AffConv ℓ ℓlim ∧ g =ᵐ[volume.restrict K] affEval ℓlim := by
  sorry

/-- Lemma 2.2: if q·1_{z_θ > 0} ∈ W^{1,1}(B) on a ball B meeting H_θ, then q = A·z_θ. -/
theorem affine_times_halfspace (x₀ : Euc d) (r : ℝ) (hr : 0 < r)
    (θ : Euc d × ℝ) (hθ : IsUnitPar θ) (hmeet : (hyp θ ∩ Metric.ball x₀ r).Nonempty)
    (q : AffPar d)
    (hW : W11 (Metric.ball x₀ r) (fun x => affEval q x * (if 0 < zf θ x then 1 else 0))) :
    ∃ A : ℝ, ∀ x, affEval q x = A * zf θ x := by
  sorry

/-- Proposition 3.1 (sorting the neurons). Passing to a subsequence, the neurons split into
L ≤ N clusters with pairwise distinct limiting hyperplanes, plus an affine remainder. -/
theorem sorting {Ω : Set (Euc d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (f : ℕ → Euc d → ℝ) (hf : ∀ n, IsNet N (f n))
    (u : Euc d → ℝ) (hconv : L1locConv Ω f u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Decomp Ω N (fun n => f (φ n))) := by
  sorry

/-- Proposition 4.1: for an active cluster k, the cluster's affine part converges to
A_k · z_k in 𝒜, for some real A_k (uses W^{1,1}_loc of the limit). -/
theorem cluster_limit {Ω : Set (Euc d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (g : ℕ → Euc d → ℝ) (D : Decomp Ω N g)
    (u : Euc d → ℝ) (hconv : L1locConv Ω g u) (hu : W11loc Ω u)
    (k : Fin D.L) (hk : (hyp (D.ϑ k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => clusterP (D.a n) (D.θ n) D.cl k) atTop
      (𝓝 (A • (D.ϑ k).1, A * (D.ϑ k).2)) := by
  sorry

/-- Proposition 5.1 (CORRECTED form). The affine parts converge to some ℓlim and
u = Σ_k A_k σ(z_k) + ℓlim almost everywhere on Ω.
NOTE: the paper's proof of the uniform estimate (5.2) is not valid (coefficients a_{i,n}
are unbounded); the proof in Plan.md only uses L¹ convergence on balls off all hyperplanes. -/
theorem limit_identity {Ω : Set (Euc d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (g : ℕ → Euc d → ℝ) (D : Decomp Ω N g)
    (u : Euc d → ℝ) (hconv : L1locConv Ω g u) (A : Fin D.L → ℝ)
    (hA : ∀ k : Fin D.L, (hyp (D.ϑ k) ∩ Ω).Nonempty →
      Tendsto (fun n => clusterP (D.a n) (D.θ n) D.cl k) atTop
        (𝓝 (A k • (D.ϑ k).1, A k * (D.ϑ k).2))) :
    ∃ ℓlim : AffPar d, AffConv D.ℓ ℓlim ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k, A k * relu (zf (D.ϑ k) x)) + affEval ℓlim x := by
  sorry

/-! ## 6. Proof of Theorem 1.1 -/

/-- **Theorem 1.1, first statement.** If u_n ∈ 𝒩_N(Ω) converge to u in L¹_loc(Ω) and
u ∈ W^{1,1}_loc(Ω), then u ∈ 𝒩_N(Ω). -/
theorem main_L1loc {Ω : Set (Euc d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N)
    (un : ℕ → Euc d → ℝ) (u : Euc d → ℝ)
    (hun : ∀ n, un n ∈ NNset Ω N) (hconv : L1locConv Ω un u) (hu : W11loc Ω u) :
    u ∈ NNset Ω N := by
  sorry

/-- **Theorem 1.1, second statement.** Weak convergence in W^{1,p}(Ω) (1 ≤ p ≤ ∞, conjugate q)
of networks to u ∈ W^{1,p}(Ω) gives u ∈ 𝒩_N(Ω). -/
theorem main_W1p {Ω : Set (Euc d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N)
    (p q : ℝ≥0∞) (hpq : p.HolderConjugate q) (hp : 1 ≤ p)
    (un : ℕ → Euc d → ℝ) (gn : ℕ → Fin d → Euc d → ℝ) (u : Euc d → ℝ) (g : Fin d → Euc d → ℝ)
    (hun : ∀ n, un n ∈ NNset Ω N) (hungrad : ∀ n, W1pGrad Ω p (un n) (gn n))
    (hu : W1pGrad Ω p u g) (hweak : WeakConvW1p Ω q un gn u g) :
    u ∈ NNset Ω N := by
  sorry

/-! ## 7. Consequences (Section 6) -/

/-- Corollary 6.1: existence of minimisers of coercive, weakly sequentially lsc energies
over 𝒩_N(Ω) (for 1 < p < ∞ here; the weak-∗ case p = ∞ is analogous). -/
theorem cor_minimiser {Ω : Set (Euc d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N)
    (p : ℝ≥0∞) (hp1 : 1 < p) (hp : p < (⊤ : ℝ≥0∞)) (q : ℝ≥0∞) (hpq : p.HolderConjugate q)
    (E : (Euc d → ℝ) → EReal)
    (hcoer : ∀ M : EReal, ∃ C : ℝ, ∀ (u : Euc d → ℝ) (g : Fin d → Euc d → ℝ),
      W1pGrad Ω p u g → E u ≤ M →
      ∫ x in Ω, (|u x| ^ p.toReal + ∑ i, |g i x| ^ p.toReal) ≤ C)
    (hlsc : ∀ (un : ℕ → Euc d → ℝ) (gn : ℕ → Fin d → Euc d → ℝ) (u : Euc d → ℝ)
      (g : Fin d → Euc d → ℝ),
      (∀ n, W1pGrad Ω p (un n) (gn n)) → W1pGrad Ω p u g →
      WeakConvW1p Ω q un gn u g →
      E u ≤ Filter.liminf (fun n => E (un n)) atTop) :
    ∃ u ∈ NNset Ω N, ∀ v ∈ NNset Ω N, E u ≤ E v := by
  sorry

/-- Corollary 6.2: multiplicative constraint φ·𝒩_N(Ω) is closed under L¹_loc limits in W^{1,1}_loc. -/
theorem cor_multiplicative {Ω : Set (Euc d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N)
    (φ : Euc d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφloc : LocallyLipschitzOn Ω φ)
    (un : ℕ → Euc d → ℝ) (u : Euc d → ℝ)
    (hun : ∀ n, ∃ v ∈ NNset Ω N, ∀ᵐ x ∂(volume.restrict Ω), un n x = φ x * v x)
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u) :
    ∃ v ∈ NNset Ω N, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := by
  sorry

end ReLUClosed

end
