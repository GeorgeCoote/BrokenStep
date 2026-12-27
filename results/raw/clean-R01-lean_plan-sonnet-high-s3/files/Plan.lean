import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace ContDiff

noncomputable section
namespace ShallowReLU

/-! ## 0. Basic objects -/

/-- ℝ^d with its Euclidean structure and Lebesgue measure `volume`. -/
abbrev Ev (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Parameter space `Aff d = ℝ^d × ℝ` of affine functions `x ↦ v • x + q`.  This one space
serves both as the space `A` of the paper and as the space of neuron parameters `θ = (w,b)`
(so `z_θ = aff θ`).  Convergence "in `A`" is then convergence in the product topology. -/
abbrev Aff (d : ℕ) := Ev d × ℝ

def aff {d} (θ : Aff d) (x : Ev d) : ℝ := ⟪θ.1, x⟫_ℝ + θ.2

/-- The hyperplane `H_θ`. -/
def hyp {d} (θ : Aff d) : Set (Ev d) := {x | aff θ x = 0}

/-- Parameters of a shallow network of width `N`, with the normalisation `|w_i| = 1`. -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Aff d
  c : ℝ
  unit : ∀ i, ‖(θ i).1‖ = 1

def Net.eval {d N} (f : Net d N) (x : Ev d) : ℝ :=
  ∑ i, f.a i * relu (aff (f.θ i) x) + f.c

/-- `N_N`: functions (mod a.e. equality on `Ω`) of the form (1.1). -/
def NN (d N : ℕ) (Ω : Set (Ev d)) : Set (Ev d → ℝ) :=
  {u | ∃ f : Net d N, u =ᵐ[volume.restrict Ω] f.eval}

/-! ## 1. Sobolev spaces (not in Mathlib: defined through weak derivatives) -/

/-- test functions `C_c^∞(Ω)` -/
def IsTest {d} (Ω : Set (Ev d)) (φ : Ev d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak derivative of `u` in direction `v` on `Ω`. -/
def IsWeakDeriv {d} (Ω : Set (Ev d)) (u : Ev d → ℝ) (v : Ev d) (g : Ev d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ, IsTest Ω φ → ∫ x, u x * fderiv ℝ φ x v = - ∫ x, g x * φ x

/-- `g : Ω → ℝ^d` is the weak gradient of `u`. -/
def IsWeakGrad {d} (Ω : Set (Ev d)) (u : Ev d → ℝ) (g : Ev d → Ev d) : Prop :=
  ∀ i : Fin d, IsWeakDeriv Ω u (EuclideanSpace.single i 1) (fun x => g x i)

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def W11loc {d} (Ω : Set (Ev d)) (u : Ev d → ℝ) : Prop := ∃ g, IsWeakGrad Ω u g

/-- Norm of `W^{1,p}(Ω)` (`⊤` if `u ∉ W^{1,p}`); the infimum is over weak gradients
(unique a.e.). -/
def W1pNorm {d} (Ω : Set (Ev d)) (p : ℝ≥0∞) (u : Ev d → ℝ) : ℝ≥0∞ :=
  ⨅ (g : Ev d → Ev d) (_ : IsWeakGrad Ω u g),
    eLpNorm u p (volume.restrict Ω) + ∑ i, eLpNorm (fun x => g x i) p (volume.restrict Ω)

def InW1p {d} (Ω : Set (Ev d)) (p : ℝ≥0∞) (u : Ev d → ℝ) : Prop := W1pNorm Ω p u < ⊤

/-- Convergence in `L¹_loc(Ω)`. -/
def L1locConv {d} (Ω : Set (Ev d)) (u : ℕ → Ev d → ℝ) (u₀ : Ev d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- Weak convergence `u n ⇀ u₀` in `W^{1,p}(Ω)` (weak-* if `p = ∞`).  By Hahn–Banach, and
since `W^{1,p}(Ω) ↪ L^p(Ω)^{1+d}` is an isometric embedding onto a closed subspace, this is
equivalent to weak convergence of `(u n, ∇ u n)` in `L^p(Ω)^{1+d}`, i.e. testing against `L^q`,
`q` the conjugate exponent (`q = 1` for `p = ∞`, `q = ∞` for `p = 1`). -/
def WeaklyConvW1 {d} (Ω : Set (Ev d)) (p : ℝ≥0∞) (u : ℕ → Ev d → ℝ) (u₀ : Ev d → ℝ) : Prop :=
  ∃ (g : ℕ → Ev d → Ev d) (g₀ : Ev d → Ev d),
    (∀ n, IsWeakGrad Ω (u n) (g n)) ∧ IsWeakGrad Ω u₀ g₀ ∧
    (∀ n, MemLp (u n) p (volume.restrict Ω) ∧ ∀ i, MemLp (fun x => g n x i) p (volume.restrict Ω)) ∧
    (MemLp u₀ p (volume.restrict Ω) ∧ ∀ i, MemLp (fun x => g₀ x i) p (volume.restrict Ω)) ∧
    ∀ q : ℝ≥0∞, ENNReal.HolderConjugate p q → ∀ h : Ev d → ℝ,
      MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, u₀ x * h x)) ∧
        ∀ i, Tendsto (fun n => ∫ x in Ω, g n x i * h x) atTop (𝓝 (∫ x in Ω, g₀ x i * h x))

/-! ## 2. Standard results used as axioms (all outside Mathlib, none proved in the paper) -/

/-- Rellich–Kondrachov on a ball for `W^{1,1}`: weak convergence in `W^{1,1}(B)` implies strong
convergence in `L¹(B)` (compact operators map weakly convergent sequences to norm-convergent
ones). -/
axiom rellich_kondrachov {d : ℕ} (x₀ : Ev d) (r : ℝ) (u : ℕ → Ev d → ℝ) (u₀ : Ev d → ℝ) :
  WeaklyConvW1 (Metric.ball x₀ r) 1 u u₀ →
  Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- Sequential weak(-*) compactness of bounded sets in `W^{1,p}(Ω)`, `1 < p ≤ ∞`
(reflexivity + Eberlein–Šmulian for `p<∞`; Banach–Alaoglu + separability of `L¹` for `p=∞`). -/
axiom W1p_seq_compact {d : ℕ} (Ω : Set (Ev d)) (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 < p)
    (u : ℕ → Ev d → ℝ) (R : ℝ≥0) (hR : ∀ n, W1pNorm Ω p (u n) ≤ R) :
  ∃ (φ : ℕ → ℕ) (u₀ : Ev d → ℝ), StrictMono φ ∧ InW1p Ω p u₀ ∧ WeaklyConvW1 Ω p (u ∘ φ) u₀

/-- Product of a `W^{1,1}_loc` function and a locally Lipschitz one is `W^{1,1}_loc`. -/
axiom W11loc_mul_locLipschitz {d : ℕ} (Ω : Set (Ev d)) (hΩ : IsOpen Ω) (u ψ : Ev d → ℝ)
    (hu : W11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : W11loc Ω (fun x => ψ x * u x)

/-! ## 3. Elementary lemmas on networks -/

/-- (2.1) -/
lemma relu_neg_add {d} (θ : Aff d) (a x) :
    a * relu (aff θ x) = a * relu (aff (-θ) x) + a * aff θ x := by
  sorry

/-- (2.2) + neuron count: `Σ_{i<m} A_i σ(z_{θ_i}) + ℓ` with `m < N`, or `m ≤ N` and `ℓ` constant,
is in `N_N` on a bounded `Ω`. -/
lemma mem_NN_of_cluster_form {d N : ℕ} {Ω : Set (Ev d)} (hΩ : Bornology.IsBounded Ω)
    (m : ℕ) (hm : m ≤ N) (A : Fin m → ℝ) (θ : Fin m → Aff d) (hθ : ∀ i, ‖(θ i).1‖ = 1)
    (ℓ : Aff d) (hℓ : m < N ∨ ℓ.1 = 0) :
    (fun x => ∑ i, A i * relu (aff (θ i) x) + aff ℓ x) ∈ NN d N Ω := by
  sorry

/-- Networks are in `W^{1,p}(Ω)` for bounded `Ω` (weak gradient of `σ ∘ z_θ` is `1_{z_θ>0} w`;
proof by the same half-space integration by parts as Lemma 2.2, or Lipschitz + Rademacher). -/
lemma NN_subset_W1p {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) : ∀ u ∈ NN d N Ω, InW1p Ω p u := by
  sorry

/-- Weak convergence on `Ω` restricts to weak convergence in `W^{1,1}(B)` for bounded open
`B ⊆ Ω` (extend `L^∞(B)` test functions by zero; `B` bounded so Hölder gives `L^p(B) ⊆ L^1(B)`). -/
lemma WeaklyConvW1.restrict_ball {d} {Ω : Set (Ev d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℕ → Ev d → ℝ} {u₀ : Ev d → ℝ} (h : WeaklyConvW1 Ω p u u₀)
    (x₀ : Ev d) (r : ℝ) (hB : Metric.ball x₀ r ⊆ Ω) :
    WeaklyConvW1 (Metric.ball x₀ r) 1 u u₀ := by
  sorry

/-! ## 4. Lemma 2.1 and Lemma 2.2 -/

/-- Lemma 2.1.  (Proof: `ℓ ↦ [aff ℓ] ∈ L¹(K)` is a linear injective map from a finite-dim space,
injective because a continuous function vanishing a.e. on a set with non-empty interior vanishes
on that interior (`Continuous.ae_eq_iff_eq`, `IsOpen.measure_pos`) and an affine function
vanishing on an open set is `0`.  Then `LinearMap.isClosedEmbedding_of_injective` gives that
the image is closed and the inverse continuous.) -/
lemma lemma_2_1 {d} {K : Set (Ev d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : Ev d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := by
  sorry

/-- Lemma 2.2: if `q 1_{z_θ>0} ∈ W^{1,1}(B)` and `H_θ` meets `B`, then `q = A z_θ`.
(Proof: rotate so `w = e₀` (`LinearIsometryEquiv.measurePreserving`), split
`ℝ^d ≅ ℝ × ℝ^{d-1}` (`MeasureTheory.volume_preserving_piFinSuccAbove`), Fubini and the 1-D FTC
on `(0,∞)` give `∫_{z>0} ∂_w(qφ) = -∫_{H_θ} qφ`; avoids `ℋ^{d-1}`.  Then (2.3) with
`φ = ψ · χ(m z_θ)` and dominated convergence as in the paper.) -/
lemma lemma_2_2 {d} (x₀ : Ev d) (r : ℝ) (θ : Aff d) (hθ : ‖θ.1‖ = 1)
    (hB : (hyp θ ∩ Metric.ball x₀ r).Nonempty) (q : Aff d)
    (hf : ∃ g, IntegrableOn g (Metric.ball x₀ r) ∧
      IsWeakDeriv (Metric.ball x₀ r)
        (fun x => aff q x * Set.indicator {x | 0 < aff θ x} 1 x) θ.1 g) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## 5. Section 3: sorting the neurons -/

/-- The conclusion (3.2) of Proposition 3.1 as a structure, for a sequence of functions `u`.
Here `θ n i` are the parameters *after* the sign changes (`−θ`) of the paper, `a n i` the output
weights, `C k` the clusters, `θlim k = θ^{(k)}`, and `ℓ n` the affine remainder. -/
structure ClusterDecomp (d N : ℕ) (Ω : Set (Ev d)) (u : ℕ → Ev d → ℝ) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Aff d
  θlim : Fin L → Aff d
  ℓ : ℕ → Aff d
  unit : ∀ n i, ‖(θ n i).1‖ = 1
  unit_lim : ∀ k, ‖(θlim k).1‖ = 1
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise (Function.onFun Disjoint C)
  hyp_ne : Pairwise fun k j => hyp (θlim k) ≠ hyp (θlim j)
  tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (θlim k))
  /-- normalisation of the sign of `z_k` when `H_k ∩ Ω = ∅` -/
  neg_of_disjoint : ∀ k, hyp (θlim k) ∩ Ω = ∅ → ∀ x ∈ Ω, aff (θlim k) x < 0
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω,
    u n x = ∑ k, (∑ i ∈ C k, a n i * relu (aff (θ n i) x)) + aff (ℓ n) x

namespace ClusterDecomp
variable {d N : ℕ} {Ω : Set (Ev d)} {u : ℕ → Ev d → ℝ} (D : ClusterDecomp d N Ω u)

/-- `v_{k,n}` -/
def v (n : ℕ) (k : Fin D.L) (x : Ev d) : ℝ := ∑ i ∈ D.C k, D.a n i * relu (aff (D.θ n i) x)

/-- `K = {k : H_k ∩ Ω ≠ ∅}` -/
def K : Finset (Fin D.L) := by classical exact Finset.univ.filter fun k => (hyp (D.θlim k) ∩ Ω).Nonempty

/-- `P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n}` as an element of `Aff d`. -/
def P (n : ℕ) (k : Fin D.L) : Aff d := ∑ i ∈ D.C k, D.a n i • D.θ n i

lemma L_le : D.L ≤ N := by sorry   -- disjoint non-empty subsets of `Fin N`
lemma K_card_le : D.K.card ≤ N := by sorry

/-- Proposition 3.1 (i). -/
lemma v_eventually_zero {k : Fin D.L} (hk : k ∉ D.K) {S : Set (Ev d)} (hS : IsCompact S)
    (hSΩ : S ⊆ Ω) : ∀ᶠ n in atTop, ∀ x ∈ S, D.v n k x = 0 := by
  sorry

/-- At a point where all `z_{i,n}`, `i ∈ C_k`, are positive, `v_{k,n} = P_{k,n}`; where all are
negative, `v_{k,n} = 0`. -/
lemma v_eq_P {n k x} (h : ∀ i ∈ D.C k, 0 < aff (D.θ n i) x) : D.v n k x = aff (D.P n k) x := by
  sorry
lemma v_eq_zero {n k x} (h : ∀ i ∈ D.C k, aff (D.θ n i) x < 0) : D.v n k x = 0 := by
  sorry
end ClusterDecomp

/-- Proposition 3.1. -/
theorem prop_3_1 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (f : ℕ → Net d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ D : ClusterDecomp d N Ω (fun n => (f (φ n)).eval),
        (D.K.card = N → ∀ n, (D.ℓ n).1 = 0) := by
  /- Sketch: pass to a subsequence so that `H_{i,n} ∩ Ω ≠ ∅` for all `n` or for none (per `i`);
     neurons with no zero in the connected `Ω` have constant sign, hence are affine, so go into `ℓ`
     (`IsPreconnected.eq_or_eq_of_...`/IVT); remaining `|b_{i,n}| ≤ sup_Ω |x|`, so parameters
     lie in a compact set: `IsCompact.tendsto_subseq` (finitely many times, `Fin N` is finite);
     classes of `θ_i = ± θ_j`; flip signs via `relu_neg_add`. -/
  sorry

/-! ## 6. Section 4: the affine function produced by a cluster -/

/-- Geometric lemma used in Prop 4.1: a point of `H_k ∩ Ω` lying on no other `H_j` together with a
ball around it.  (Proof: `H_k ∩ H_j` is a proper closed affine subspace of `H_k`, hence nowhere
dense in `H_k`; a finite union of nowhere dense sets (`IsNowhereDense.union`) cannot contain the
non-empty relatively open set `H_k ∩ Ω`.) -/
lemma exists_isolated_point {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) {u : ℕ → Ev d → ℝ}
    (D : ClusterDecomp d N Ω u) {k : Fin D.L} (hk : k ∈ D.K) :
    ∃ (x₀ : Ev d) (r : ℝ), 0 < r ∧ x₀ ∈ hyp (D.θlim k) ∧ Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (Metric.closedBall x₀ r) (hyp (D.θlim j)) := by
  sorry

/-- Step in Prop 4.1: on such a ball, for large `n`, all other clusters are affine, so
`u_n = v_{k,n} + m_n` there with `m_n ∈ A`. -/
lemma local_decomposition {d N : ℕ} {Ω : Set (Ev d)} {u : ℕ → Ev d → ℝ}
    (D : ClusterDecomp d N Ω u) (k : Fin D.L) (x₀ : Ev d) (r : ℝ) (hr : 0 < r)
    (hBΩ : Metric.closedBall x₀ r ⊆ Ω)
    (hdis : ∀ j ≠ k, Disjoint (Metric.closedBall x₀ r) (hyp (D.θlim j))) :
    ∃ m : ℕ → Aff d, ∀ᶠ n in atTop, ∀ x ∈ Metric.ball x₀ r,
      u n x = D.v n k x + aff (m n) x := by
  sorry

/-- Proposition 4.1. -/
theorem prop_4_1 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) {u : ℕ → Ev d → ℝ}
    {u₀ : Ev d → ℝ} (D : ClusterDecomp d N Ω u) (hconv : L1locConv Ω u u₀)
    (hu₀ : W11loc Ω u₀) :
    ∀ k ∈ D.K, ∃ A : ℝ, Tendsto (fun n => D.P n k) atTop (𝓝 (A • D.θlim k)) := by
  /- Sketch (paper): `exists_isolated_point`, `local_decomposition`; on `B⁻` use `lemma_2_1`
     with `K ⊆ B⁻` and `u_n = m_n` there, get `m_n → m`; on `B⁺` get `P_{k,n} → q`;
     `u = m + q 1_{z_k>0}` a.e. on `B`; `u ∈ W^{1,1}(B)` (relatively compact in `Ω`) so
     `q 1_{z_k>0} = u - m ∈ W^{1,1}(B)`; conclude with `lemma_2_2`.
     (Need: ball exhausted by compact `K ⊆ B^±` with non-empty interior; `m` independent of `K`.) -/
  sorry

/-! ## 7. Section 5: passing to the limit -/

/-- Proposition 5.1. -/
theorem prop_5_1 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {u : ℕ → Ev d → ℝ} {u₀ : Ev d → ℝ} (D : ClusterDecomp d N Ω u)
    (hconv : L1locConv Ω u u₀) (hu₀ : W11loc Ω u₀) :
    ∃ (ℓ : Aff d) (A : Fin D.L → ℝ),
      Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      u₀ =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ D.K, A k * relu (aff (D.θlim k) x) + aff ℓ x := by
  /- Sketch: `A` from `prop_4_1`.  For `D ⊆ Ω` compact with non-empty interior and
     `D_ε = {x ∈ D | ∀ k ∈ K, ε ≤ |z_k x|}`, show (5.2) `v_{k,n} → A_k σ(z_k)` uniformly on `D_ε`
     (uniform convergence of `z_{i,n} → z_k` on `D`, `v_eq_P`, `v_eq_zero`); `v_eventually_zero`
     for `k ∉ K`; `lemma_2_1` on `D_ε` for `ℓ_n = u_n - Σ v_{k,n}`; exhaustion of `Ω` by
     countably many `D`, of `D` by `D_ε` up to the null set `⋃ H_k` (`hyperplane null`:
     `Measure.addHaar_affineSubspace`).  Use `ae_restrict_iUnion_iff`. -/
  sorry

/-! ## 8. Main theorem -/

/-- Theorem 1.1, first statement. -/
theorem theorem_1_1 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {u : ℕ → Ev d → ℝ} {u₀ : Ev d → ℝ}
    (hN : ∀ n, u n ∈ NN d N Ω) (hconv : L1locConv Ω u u₀) (hu₀ : W11loc Ω u₀) :
    u₀ ∈ NN d N Ω := by
  /- Sketch: pick representatives `f n : Net d N` (`u n =ᵐ (f n).eval`; L1locConv is invariant
     under a.e. changes).  Apply `prop_3_1`; the subsequence still converges to `u₀`
     (`L1locConv` composed with `StrictMono`); `prop_5_1`; conclude by
     `mem_NN_of_cluster_form` with `m = D.K.card ≤ N` (`K_card_le`), using `ℓ` constant when
     `K.card = N` since `ℓ n` constant ⇒ limit constant (`Prod.tendsto_iff`, `tendsto_nhds_unique`). -/
  sorry

/-- Theorem 1.1, second statement: weak limits in `W^{1,p}(Ω)` (weak-* for `p = ∞`). -/
theorem theorem_1_1_weak {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → Ev d → ℝ}
    {u₀ : Ev d → ℝ} (hN : ∀ n, u n ∈ NN d N Ω) (hw : WeaklyConvW1 Ω p u u₀) :
    u₀ ∈ NN d N Ω := by
  /- Sketch: for each ball `B` with `closedBall ⊆ Ω`: `WeaklyConvW1.restrict_ball` +
     `rellich_kondrachov` give `L¹(B)` convergence; a compact `K ⊆ Ω` is covered by finitely many
     such balls (`IsCompact.elim_finite_subcover`), so `L1locConv`; `u₀ ∈ W^{1,p}(Ω)` gives
     `W11loc Ω u₀` (from the `IsWeakGrad` field of `hw`); apply `theorem_1_1`. -/
  sorry

/-! ## 9. Consequences -/

/-- Corollary 6.1.  `E` is defined on functions and assumed a.e.-invariant (so it is a functional
on equivalence classes). -/
theorem corollary_6_1 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 < p)
    (E : (Ev d → ℝ) → EReal)
    (hE_ae : ∀ u v, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (hE_coercive : ∀ M : ℝ, ∃ R : ℝ≥0, ∀ u, InW1p Ω p u → E u ≤ M → W1pNorm Ω p u ≤ R)
    (hE_lsc : ∀ (u : ℕ → Ev d → ℝ) (u₀ : Ev d → ℝ), (∀ n, InW1p Ω p (u n)) →
      WeaklyConvW1 Ω p u u₀ → E u₀ ≤ liminf (fun n => E (u n)) atTop) :
    ∃ u₀ ∈ NN d N Ω, ∀ v ∈ NN d N Ω, E u₀ ≤ E v := by
  /- Sketch: direct method; `NN_subset_W1p`, `W1p_seq_compact`, `theorem_1_1_weak`.
     (Case `E ≡ ⊤` on `NN` trivial.) -/
  sorry

/-- Corollary 6.2: `φ N_N = {φ v | v ∈ N_N}`. -/
def phiNN {d} (N : ℕ) (Ω : Set (Ev d)) (φ : Ev d → ℝ) : Set (Ev d → ℝ) :=
  {u | ∃ v ∈ NN d N Ω, u =ᵐ[volume.restrict Ω] fun x => φ x * v x}

theorem corollary_6_2 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (φ : Ev d → ℝ) (hφ : LocallyLipschitzOn Ω φ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x) {u : ℕ → Ev d → ℝ} {u₀ : Ev d → ℝ}
    (hN : ∀ n, u n ∈ phiNN N Ω φ) (hconv : L1locConv Ω u u₀) (hu₀ : W11loc Ω u₀) :
    u₀ ∈ phiNN N Ω φ := by
  /- Sketch: `1/φ` locally Lipschitz on `Ω` (`LocallyLipschitzOn.inv₀`-style, positivity),
     `W11loc_mul_locLipschitz`; `u n / φ → u₀ / φ` in `L1locConv` since `1/φ` is bounded on
     compacts; apply `theorem_1_1`. -/
  sorry

/-! ## 10. Optional: sharpness remarks and examples (statements only) -/

/-- Remark 5.2: `|x| ∈ N_2 \ N_1` on `(-1,1)`, `d = 1`. -/
example : (fun x : Ev 1 => |x 0|) ∈ NN 1 2 (Metric.ball 0 1) ∧
    (fun x : Ev 1 => |x 0|) ∉ NN 1 1 (Metric.ball 0 1) := by sorry

/-- Example 6.3: the Heaviside function is an `L¹_loc` limit of `N_2` networks but is not in any
`N_M`; (`W11loc` fails). -/
example : ∃ u : ℕ → Ev 1 → ℝ, (∀ n, u n ∈ NN 1 2 (Metric.ball 0 1)) ∧
    L1locConv (Metric.ball 0 1) u (fun x => if 0 < x 0 then 1 else 0) ∧
    ∀ M, (fun x : Ev 1 => if 0 < x 0 then (1:ℝ) else 0) ∉ NN 1 M (Metric.ball 0 1) := by sorry

end ShallowReLU
