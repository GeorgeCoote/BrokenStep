/-
  Formalisation plan for Theorem 1.1 of
    "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

  Status of this file: STATEMENTS ONLY. Every `theorem`/`lemma` proved here is
  marked `sorry` (a planned proof step); the `axiom`s are the only standard
  results from the literature that are assumed. Elementary identities that are
  needed for the definitions to make sense are proved.

  Conventions
  * Rd d := EuclideanSpace ℝ (Fin d); Lebesgue measure is `volume`.
  * An affine function v·x + q is stored as a pair `(v, q) : Rd d × ℝ`; the
    space 𝒜 of the paper is this product with its product topology, which is
    exactly coefficientwise convergence.
  * A neuron θ = (w,b) is a structure with ‖w‖ = 1; z_θ(x) = ⟪w,x⟫ + b.
  * Weak derivatives are defined with C¹_c test functions (standard; equivalent
    to C^∞_c by mollification). This is what Lemma 2.2 needs.
  * "u ∈ 𝒩_N" for u ∈ L¹_loc(Ω) means: u agrees a.e. on Ω with a network.
  * Convergence in L¹_loc is phrased with lintegrals, so no integrability
    side-conditions are needed.
  * Weak convergence in W^{1,p}(Ω) (1 ≤ p ≤ ∞) is: un ⇀ u weakly in L^p(Ω)
    (tested against L^{p'}(Ω); weak-* tested against L¹ when p = ∞) and the
    weak gradients converge weakly in L^p. This equals weak convergence in
    W^{1,p}(Ω) for sequences, since W^{1,p} embeds isometrically as a closed
    subspace of L^p × (L^p)^d.
-/
import Mathlib

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open Classical

noncomputable section

namespace ReLUClosed

variable {d : ℕ}

/-! ## 0. Basic objects -/

/-- Euclidean space ℝ^d. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation σ(t) = max(t, 0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- A normalised neuron parameter θ = (w, b) with ‖w‖ = 1. -/
structure Neuron (d : ℕ) where
  w : Rd d
  b : ℝ
  hw : ‖w‖ = 1

namespace Neuron

/-- z_θ(x) = w·x + b. -/
def z (θ : Neuron d) (x : Rd d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane H_θ = {z_θ = 0}. -/
def H (θ : Neuron d) : Set (Rd d) := {x | θ.z x = 0}

/-- −θ = (−w, −b). -/
def neg (θ : Neuron d) : Neuron d :=
  ⟨-θ.w, -θ.b, by rw [norm_neg]; exact θ.hw⟩

/-- The pair (w, b) viewed as an affine function. -/
def toAff (θ : Neuron d) : Rd d × ℝ := (θ.w, θ.b)

end Neuron

/-- Evaluation of an affine function (v, q) ∈ 𝒜 at x: x ↦ v·x + q. -/
def affEval (ℓ : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- θ ↦ −θ or θ, used for the sign normalisation of Proposition 3.1. -/
def sgnNeuron (θ : Neuron d) (s : Bool) : Neuron d := if s then θ.neg else θ

/-- e_i, the i-th standard basis vector. -/
def e (i : Fin d) : Rd d := EuclideanSpace.single i (1 : ℝ)

/-- Networks with at most N neurons, as functions on all of ℝ^d (formula (1.1)). -/
def IsNetFun (N : ℕ) (f : Rd d → ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (θ : Fin n → Neuron d) (c : ℝ),
    n ≤ N ∧ ∀ x, f x = (∑ i, a i * relu ((θ i).z x)) + c

/-- u ∈ 𝒩_N as an element of L¹_loc(Ω): u agrees a.e. on Ω with a network. -/
def IsNetAE (Ω : Set (Rd d)) (N : ℕ) (u : Rd d → ℝ) : Prop :=
  ∃ f : Rd d → ℝ, IsNetFun N f ∧ u =ᵐ[volume.restrict Ω] f

/-! ## 1. Sobolev-type notions -/

/-- `HasWeakDeriv Ω u v g` : the weak derivative ∂_v u = g on Ω,
    tested against C¹ functions with compact support in Ω. -/
def HasWeakDeriv (Ω : Set (Rd d)) (u : Rd d → ℝ) (v : Rd d) (g : Rd d → ℝ) : Prop :=
  ∀ φ : Rd d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, g x * φ x

/-- W^{1,1}(Ω) (global integrability on Ω). -/
def W11 (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  IntegrableOn u Ω ∧
    ∃ G : Fin d → Rd d → ℝ, (∀ i, IntegrableOn (G i) Ω) ∧
      ∀ i, HasWeakDeriv Ω u (e i) (G i)

/-- W^{1,1}_loc(Ω). -/
def W11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∃ G : Fin d → Rd d → ℝ, (∀ i, LocallyIntegrableOn (G i) Ω) ∧
      ∀ i, HasWeakDeriv Ω u (e i) (G i)

/-- W^{1,p}(Ω), 1 ≤ p ≤ ∞. -/
def W1p (p : ℝ≥0∞) (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∃ G : Fin d → Rd d → ℝ, (∀ i, MemLp (G i) p (volume.restrict Ω)) ∧
      ∀ i, HasWeakDeriv Ω u (e i) (G i)

/-- Weak convergence in L^p(Ω): pairing against L^{p'}(Ω)
    (for p = ∞ this is weak-* convergence, tested against L¹). -/
def WeakLp (p : ℝ≥0∞) (Ω : Set (Rd d)) (fn : ℕ → Rd d → ℝ) (f : Rd d → ℝ) : Prop :=
  ∀ g : Rd d → ℝ, MemLp g (ENNReal.conjExponent p) (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, fn n x * g x) atTop (𝓝 (∫ x in Ω, f x * g x))

/-- Weak convergence in W^{1,p}(Ω): values and all weak partial derivatives
    converge weakly in L^p(Ω). -/
def WeakW1p (p : ℝ≥0∞) (Ω : Set (Rd d)) (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  WeakLp p Ω fn u ∧
    ∃ (Gn : ℕ → Fin d → Rd d → ℝ) (G : Fin d → Rd d → ℝ),
      (∀ n i, HasWeakDeriv Ω (fn n) (e i) (Gn n i)) ∧
      (∀ i, HasWeakDeriv Ω u (e i) (G i)) ∧
      (∀ i, WeakLp p Ω (fun n => Gn n i) (G i))

/-- Convergence in L¹_loc(Ω). -/
def ConvL1loc (Ω : Set (Rd d)) (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K : Set (Rd d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |fn n x - u x|) atTop (𝓝 0)

/-! ## 2. Elementary facts (Section 2 of the paper) -/

/-- σ(t) = σ(−t) + t. Used in (2.1). -/
lemma relu_eq_relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total 0 t with h | h <;> simp [max_def] <;> split_ifs <;> linarith

/-- (2.1): a σ(z_θ) = a σ(z_{−θ}) + a z_θ. -/
lemma relu_flip (θ : Neuron d) (a : ℝ) (x : Rd d) :
    a * relu (θ.z x) = a * relu ((θ.neg).z x) + a * θ.z x := by
  have hz : (θ.neg).z x = -θ.z x := by
    simp [Neuron.z, Neuron.neg, inner_neg_left]; ring
  rw [hz, relu_eq_relu_neg_add (θ.z x)]
  ring

/-- (2.2): on a bounded Ω, every non-constant affine function is one neuron
    plus a constant. -/
lemma affine_one_neuron (Ω : Set (Rd d)) (hΩ : Bornology.IsBounded Ω)
    (ℓ : Rd d × ℝ) (hv : ℓ.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Neuron d) (c : ℝ), ∀ x ∈ Ω, affEval ℓ x = a * relu (θ.z x) + c := by
  -- Proof: ρ := bound on |x| over Ω; w := ℓ.1/|ℓ.1|, a := |ℓ.1|, b := ρ,
  -- c := ℓ.2 − |ℓ.1| ρ. The argument w·x + ρ is ≥ 0 on Ω, so relu is the identity.
  sorry

/-- Lemma 2.1 (finite-dimensional compactness of 𝒜 in L¹(K)). -/
lemma lemma_2_1 (K : Set (Rd d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓn : ℕ → Rd d × ℝ) (g : Rd d → ℝ)
    (hL1 : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |affEval (ℓn n) x - g x|)
      atTop (𝓝 0)) :
    ∃ ℓ : Rd d × ℝ, Tendsto ℓn atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = affEval ℓ x := by
  -- Proof plan:
  -- (a) An affine function vanishing a.e. on K vanishes on the open set `interior K`,
  --     hence is zero. So ℓ ↦ ∫_K |affEval ℓ − 0| is a norm on the finite-dim space 𝒜.
  -- (b) All norms on a finite-dim space are equivalent (Mathlib:
  --     `LinearMap.continuous_of_finiteDimensional`, `FiniteDimensional` norm
  --     equivalence), so (ℓn) is Cauchy for the sup-norm-type topology, hence
  --     converges to some ℓ in 𝒜 (complete).
  -- (c) ∫_K |affEval ℓn − affEval ℓ| → 0 and ∫_K |affEval ℓn − g| → 0 give g = affEval ℓ
  --     a.e. on K.
  sorry

/-- Lemma 2.2: if q·1{z_θ>0} ∈ W^{1,1}(B) and H_θ meets B, then q = A z_θ.
    (Ball B = Metric.ball c₀ r.) The weak derivative in direction w is a linear
    combination of the partials, so the hypothesis gives it. -/
lemma lemma_2_2 (θ : Neuron d) (c₀ : Rd d) (r : ℝ) (hr : 0 < r)
    (hHB : (θ.H ∩ Metric.ball c₀ r).Nonempty) (q : Rd d × ℝ)
    (hW : W11 (Metric.ball c₀ r) (fun x => if 0 < θ.z x then affEval q x else 0)) :
    ∃ A : ℝ, q = A • θ.toAff := by
  -- Proof plan (paper, Lemma 2.2):
  -- 1. Divergence identity on the half-space {z>0} for F = qφ, φ ∈ C¹_c(B):
  --      ∫_{z>0} ∂_w(qφ) = −∫_{H} qφ dH^{d−1}          (uses ‖w‖ = 1)
  --    Formalising this needs a half-space divergence theorem. Recommended route:
  --    rotate so that w = e_1 (orthogonal change of variables, Mathlib
  --    `LinearIsometryEquiv.measurePreserving`), then use Fubini and the 1-D
  --    fundamental theorem of calculus on each slice.
  --    Represent the hyperplane measure as the push-forward of Lebesgue measure on
  --    ℝ^{d−1} (avoids Hausdorff measure).
  -- 2. Hence ∫_H qφ = ∫_B (g − 1_{z>0} ∂_w q) φ   (2.3).
  -- 3. Take φ = ψ·χ(m z_θ) with χ ∈ C¹_c(ℝ), χ(0)=1. LHS is independent of m;
  --    RHS → 0 by dominated convergence (χ(m z) → 0 for z ≠ 0).
  -- 4. So q = 0 on H ∩ B (an open nonempty subset of H), hence on all of H,
  --    hence q = A·z_θ.
  sorry

/-! ## 3. Sorting the neurons (Proposition 3.1) -/

/-- The output of Proposition 3.1, after passing to a subsequence φ.
    The paper's cluster index sets C_k are `{i | cls i = some k}`; neurons with
    `cls i = none` are the ones whose hyperplane misses Ω, and they are absorbed
    into ℓ. -/
structure SortingData (Ω : Set (Rd d)) (N : ℕ)
    (f : ℕ → Rd d → ℝ) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Neuron d) (c : ℕ → ℝ) where
  /-- the subsequence (the paper passes to subsequences silently) -/
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  /-- number of clusters L ≤ N -/
  L : ℕ
  L_le : L ≤ N
  /-- which neurons have their parameter replaced by its negative -/
  flip : Fin N → Bool
  /-- cluster membership: `cls i = some k` iff i ∈ C_k -/
  cls : Fin N → Option (Fin L)
  cls_nonempty : ∀ k : Fin L, ∃ i, cls i = some k
  /-- a sign change happens only in a cluster with at least two elements
      (this is what makes (ii) of Prop 3.1 work) -/
  flip_singleton : ∀ i k, flip i = true → cls i = some k → ∃ j, j ≠ i ∧ cls j = some k
  /-- limiting parameters θ^{(k)}, with pairwise distinct hyperplanes -/
  lim : Fin L → Neuron d
  lim_distinct : ∀ k k', k ≠ k' → lim k ≠ lim k' ∧ lim k ≠ (lim k').neg
  /-- a limit hyperplane missing Ω has z < 0 on Ω (normalisation) -/
  lim_sign : ∀ k, (lim k).H ∩ Ω = ∅ → ∀ x ∈ Ω, (lim k).z x < 0
  /-- cluster members converge to their limit -/
  cluster_conv : ∀ i k, cls i = some k →
    Tendsto (fun n => (sgnNeuron (θ (φ n) i) (flip i)).toAff) atTop (𝓝 (lim k).toAff)
  /-- neurons outside all clusters have constant sign on Ω, hence are affine on Ω -/
  none_sign : ∀ i, cls i = none → ∀ n,
    (∀ x ∈ Ω, 0 ≤ (sgnNeuron (θ (φ n) i) (flip i)).z x) ∨
    (∀ x ∈ Ω, (sgnNeuron (θ (φ n) i) (flip i)).z x ≤ 0)
  /-- the affine remainder ℓ_n and the decomposition (3.2) -/
  ℓ : ℕ → Rd d × ℝ
  identity : ∀ n, ∀ x ∈ Ω,
    f (φ n) x =
      (∑ i : Fin N, if cls i = none then 0
        else a (φ n) i * relu ((sgnNeuron (θ (φ n) i) (flip i)).z x)) +
      affEval (ℓ n) x

/-- Proposition 3.1: such data exists for every sequence of networks on a
    connected bounded open Ω. (The proof uses only compactness of S^{d−1}×[−ρ,ρ]
    and `IsCompact.tendsto_subseq`; no convergence of f is needed.) -/
theorem sorting_exists (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (f : ℕ → Rd d → ℝ)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Neuron d) (c : ℕ → ℝ)
    (hf : ∀ n, ∀ x ∈ Ω, f n x = (∑ i, a n i * relu ((θ n i).z x)) + c n) :
    Nonempty (SortingData Ω N f a θ c) := by
  -- Proof plan (paper, Prop 3.1):
  -- 1. Neurons whose H_{i,n} misses Ω (for all n) have constant sign on connected Ω,
  --    so a σ(z) is affine on Ω; move them into ℓ_n with c_n.
  -- 2. For the rest, |b_{i,n}| ≤ ρ (a zero of z lies in Ω), so θ_{i,n} is bounded;
  --    pass to a subsequence with θ_{i,n} → θ_i  (IsCompact.tendsto_subseq on
  --    S^{d−1} × [−ρ, ρ]).
  -- 3. Classes of θ_i = ±θ_j give the clusters; pick a representative θ^{(k)}.
  --    Replace θ_{i,n} by −θ_{i,n} where θ_i = −θ^{(k)}, using relu_flip (2.1).
  -- 4. Parts (i),(ii) of the proposition follow as in the paper (see below).
  sorry

/-- Proposition 3.1 (i): a cluster whose limit hyperplane misses Ω vanishes on
    compact subsets of Ω for large n. -/
lemma sorting_i {Ω : Set (Rd d)} {N : ℕ} {f : ℕ → Rd d → ℝ} {a θ c}
    (S : SortingData Ω N f a θ c) (k : Fin S.L)
    (hk : (S.lim k).H ∩ Ω = ∅) (D : Set (Rd d)) (hD : IsCompact D) (hDΩ : D ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ D,
      (∑ i : Fin N, if S.cls i = some k then
        a (S.φ n) i * relu ((sgnNeuron (θ (S.φ n) i) (S.flip i)).z x) else 0) = 0 := by
  sorry

/-- Proposition 3.1 (ii): if |K| = N then ℓ_n is constant (zero linear part). -/
lemma sorting_ii {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) {N : ℕ}
    {f : ℕ → Rd d → ℝ} {a θ c}
    (S : SortingData Ω N f a θ c)
    (hK : (Finset.univ.filter (fun k : Fin S.L => ((S.lim k).H ∩ Ω).Nonempty)).card = N) :
    ∀ n, (S.ℓ n).1 = 0 := by
  -- Paper: |K| = N ⇒ L = N, all clusters are singletons, every neuron is clustered,
  -- and no flips occur (flip_singleton). Then the identity gives ℓ_n = c_n on Ω,
  -- and an affine function constant on an open nonempty set has zero linear part.
  sorry

/-! ## 4. The affine function produced by a cluster (Proposition 4.1) -/

/-- P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n} ∈ 𝒜 (formula (4.1)). -/
def SortingData.P {Ω : Set (Rd d)} {N : ℕ} {f : ℕ → Rd d → ℝ} {a θ c}
    (S : SortingData Ω N f a θ c) (k : Fin S.L) (n : ℕ) : Rd d × ℝ :=
  ∑ i : Fin N, if S.cls i = some k then
    a (S.φ n) i • (sgnNeuron (θ (S.φ n) i) (S.flip i)).toAff else 0

/-- Proposition 4.1: for every cluster meeting Ω, P_{k,n} → A_k z_k in 𝒜. -/
theorem cluster_affine_limit {Ω : Set (Rd d)} (hΩo : IsOpen Ω) {N : ℕ}
    {f : ℕ → Rd d → ℝ} {a θ c} (S : SortingData Ω N f a θ c)
    (u : Rd d → ℝ) (hconv : ConvL1loc Ω (fun n => f (S.φ n)) u)
    (hu : W11loc Ω u) (k : Fin S.L) (hk : ((S.lim k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (A • (S.lim k).toAff)) := by
  -- Paper, Prop 4.1. Key steps:
  -- (a) choose x0 ∈ H_k ∩ Ω avoiding every H_j, j ≠ k (finitely many proper
  --     affine subspaces of H_k cannot cover a nonempty relatively open subset).
  -- (b) choose an open ball B around x0 with CLOSURE inside Ω and disjoint from
  --     all H_j, j ≠ k.  [Paper says "meets no H_j": must be closure, for |z_j| ≥ c > 0.]
  -- (c) on B, un = v_{k,n} + m_n with m_n affine (other clusters are affine on B).
  -- (d) on K⁻ ⊂ B⁻, un = m_n; Lemma 2.1 gives m_n → m and u = m a.e. on B⁻.
  -- (e) on K⁺ ⊂ B⁺, v_{k,n} = P_{k,n}; Lemma 2.1 gives P_{k,n} → q and u = m + q a.e. on B⁺.
  -- (f) so u = m + q·1{z_k>0} a.e. on B; W^{1,1}(B) via hu; Lemma 2.2 gives q = A z_k.
  sorry

/-! ## 5. Passing to the limit (Proposition 5.1) -/

/-- The index set K = {k : H_k ∩ Ω ≠ ∅} as a Finset. -/
def SortingData.Kfin {Ω : Set (Rd d)} {N : ℕ} {f : ℕ → Rd d → ℝ} {a θ c}
    (S : SortingData Ω N f a θ c) : Finset (Fin S.L) :=
  Finset.univ.filter (fun k => ((S.lim k).H ∩ Ω).Nonempty)

/-- Proposition 5.1: ℓ_n converges in 𝒜 to some ℓ, and
    u = Σ_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω. -/
theorem limit_decomposition {Ω : Set (Rd d)} (hΩo : IsOpen Ω) {N : ℕ}
    {f : ℕ → Rd d → ℝ} {a θ c} (S : SortingData Ω N f a θ c)
    (u : Rd d → ℝ) (hconv : ConvL1loc Ω (fun n => f (S.φ n)) u)
    (hu : W11loc Ω u) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.Kfin, Tendsto (fun n => S.P k n) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ ℓ : Rd d × ℝ, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k ∈ S.Kfin, A k * relu ((S.lim k).z x)) + affEval ℓ x := by
  -- Paper, Prop 5.1. Key steps:
  -- (a) For compact D ⊂ Ω with interior, D_ε := {x ∈ D : |z_k(x)| ≥ ε ∀k∈K}.
  -- (b) v_{k,n} → A_k σ(z_k) uniformly on D_ε (Prop 4.1 + sign argument).
  -- (c) v_{k,n} = 0 on D for k ∉ K and large n (sorting_i).
  -- (d) ℓ_n = u_n − Σ v_{k,n} → u − Σ A_k σ(z_k) in L¹(D_ε); Lemma 2.1 ⇒ ℓ_n → ℓ.
  -- (e) D_ε has nonempty interior for small ε; the D_ε exhaust Ω up to a null set.
  sorry

/-! ## 6. Consequences: the bookkeeping for Theorem 1.1 -/

/-- The number of neurons in (5.1): |K| clusters plus at most one for ℓ. -/
lemma card_Kfin_le {Ω : Set (Rd d)} {N : ℕ} {f : ℕ → Rd d → ℝ} {a θ c}
    (S : SortingData Ω N f a θ c) : S.Kfin.card ≤ N := by
  -- K ⊆ Fin S.L and S.L ≤ N.
  have h1 : S.Kfin.card ≤ S.L := by
    simpa using Finset.card_le_univ S.Kfin
  have h2 : S.L ≤ N := S.L_le
  omega

/-! ## 7. Standard results from the literature (assumed, not in Mathlib) -/

/-- Rellich–Kondrachov in its compact-operator form: on a ball B, weakly convergent
    sequences in W^{1,1}(B) converge strongly in L¹(B). Standard; holds on any
    bounded Lipschitz domain. -/
axiom rellich_ball (c₀ : Rd d) (r : ℝ) (hr : 0 < r) (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hfn : ∀ n, W11 (Metric.ball c₀ r) (fn n)) (hu : W11 (Metric.ball c₀ r) u)
    (hw : WeakW1p 1 (Metric.ball c₀ r) fn u) :
    Tendsto (fun n => ∫ x in Metric.ball c₀ r, |fn n x - u x|) atTop (𝓝 0)

/-! ## 8. Reductions used in the proof of Theorem 1.1 -/

/-- Changing each fn n on a null set does not change the L¹_loc convergence. -/
lemma ConvL1loc_congr {Ω : Set (Rd d)} {fn gn : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (h : ∀ n, fn n =ᵐ[volume.restrict Ω] gn n) :
    ConvL1loc Ω fn u ↔ ConvL1loc Ω gn u := by
  sorry

/-- Subsequences of L¹_loc-convergent sequences converge. -/
lemma ConvL1loc.comp {Ω : Set (Rd d)} {fn : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (h : ConvL1loc Ω fn u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvL1loc Ω (fun n => fn (φ n)) u := by
  intro K hK hKΩ
  exact (h K hK hKΩ).comp hφ.tendsto_atTop

/-- W^{1,p}(Ω) ⊆ W^{1,1}_loc(Ω) for p ≥ 1 (Hölder on compact subsets). -/
lemma W11loc_of_W1p {Ω : Set (Rd d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {u : Rd d → ℝ}
    (h : W1p p Ω u) : W11loc Ω u := by
  sorry

/-- Weak W^{1,p}(Ω)-convergence (p ≥ 1, Ω bounded) gives weak W^{1,1}(B)-convergence
    on every ball B with closure in Ω. Proof: test functions g ∈ L^∞(B) extended by 0
    lie in L^{p'}(Ω); the derivatives are handled the same way. -/
lemma weakW1p_to_ball {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {fn : ℕ → Rd d → ℝ} {u : Rd d → ℝ} (hw : WeakW1p p Ω fn u)
    (c₀ : Rd d) (r : ℝ) (hB : closure (Metric.ball c₀ r) ⊆ Ω) :
    WeakW1p 1 (Metric.ball c₀ r) fn u := by
  sorry

/-! ## 9. Theorem 1.1 -/

/-- **Theorem 1.1, first statement.** Networks of width N converging in L¹_loc to a
    W^{1,1}_loc limit have a limit that is again a network of width N. -/
theorem main_theorem (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hnet : ∀ n, IsNetAE Ω N (fn n))
    (hconv : ConvL1loc Ω fn u) (hu : W11loc Ω u) :
    IsNetAE Ω N u := by
  -- Step 0. Replace fn n by a network representative on Ω (ConvL1loc_congr).
  -- Step 1. Sorting (sorting_exists) for the representatives; pass to subsequence
  --         φ (ConvL1loc.comp).
  -- Step 2. For k ∈ K take A_k from cluster_affine_limit.
  -- Step 3. limit_decomposition: u = Σ_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω.
  -- Step 4. Counting:
  --   (a) If ℓ.1 = 0 (ℓ constant): u = Σ_{k∈K} A_k σ(z_k) + ℓ.2 has |K| ≤ N neurons.
  --   (b) If ℓ.1 ≠ 0: affine_one_neuron gives one more neuron. Here |K| ≤ N−1 must hold.
  --       If |K| = N, then (sorting_ii) gives ℓ.1 = 0, so case (b) does not occur.
  --       So in case (b) we have |K| < N, i.e. |K|+1 ≤ N.
  --       [|K| = N ⇒ ℓ_n constant ⇒ ℓ constant, so the case split is exhaustive.]
  -- Step 5. Assemble the IsNetFun witness (over all of ℝ^d) and conclude.
  sorry

/-- **Theorem 1.1, second statement.** Weak convergence in W^{1,p}(Ω) (1 ≤ p ≤ ∞),
    with the limit in W^{1,p}(Ω), gives a network limit. -/
theorem main_theorem_weak (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hnet : ∀ n, IsNetAE Ω N (fn n)) (hfn : ∀ n, W1p p Ω (fn n))
    (hu : W1p p Ω u) (hw : WeakW1p p Ω fn u) :
    IsNetAE Ω N u := by
  -- Step 1. W1p p Ω u ⇒ W11loc Ω u (W11loc_of_W1p).
  -- Step 2. For each compact K ⊂ Ω cover by finitely many balls with closure in Ω;
  --         on each ball use weakW1p_to_ball and rellich_ball; sum the L¹ errors
  --         (lintegral subadditivity) to get ConvL1loc Ω fn u.
  --         Note: the Bochner integral on a ball converts to a lintegral of
  --         ENNReal.ofReal |·| via integral_eq_lintegral_of_nonneg_ae.
  -- Step 3. Apply main_theorem.
  sorry

end ReLUClosed
