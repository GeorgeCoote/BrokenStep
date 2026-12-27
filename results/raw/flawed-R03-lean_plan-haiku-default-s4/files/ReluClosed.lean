import Mathlib

/-!
# Lean skeleton for Theorem 1.1 (closedness of shallow ReLU networks in L¹_loc ∩ W^{1,1}_loc)

Source: `paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).

Status of this file:
* Definitions are complete (intended to be the final definitions).
* Standard results from the literature that are NOT in Mathlib are stated as `axiom`s
  (Section A). Nothing proved in the paper is an axiom.
* Every intermediate result of the paper is stated as a `theorem` with proof `sorry`.
* `cluster_L1_gap` (Section 5) is a step the paper does NOT prove correctly. See the comment there.
  The uniform version (5.2) of the paper is false; a counterexample is `tent_counterexample`.
-/

open MeasureTheory Set Filter Topology Classical Metric
open scoped ENNReal ContDiff

noncomputable section

namespace ReluClosed

/-! ## 0. Basic objects -/

/-- The Euclidean space ℝ^d. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- σ(t) = max(t, 0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- For θ = (w, b): z_θ(x) = w·x + b. -/
def zf {d : ℕ} (θ : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ θ.1 x + θ.2

/-- The hyperplane H_θ = {z_θ = 0}. -/
def hyper {d : ℕ} (θ : Rd d × ℝ) : Set (Rd d) := {x | zf θ x = 0}

/-- The affine function x ↦ v·x + q, identified with its coefficient pair (v, q) ∈ ℝ^d × ℝ.
The space 𝒜 of the paper is `Rd d × ℝ`; convergence in 𝒜 is convergence of coefficient pairs. -/
def affFun {d : ℕ} (p : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ p.1 x + p.2

/-- NN (everywhere-defined form): functions of the form (1.1) with at most `N` neurons,
unit-norm weights, and a_i = 0 allowed. -/
def NNfun (d N : ℕ) : Set (Rd d → ℝ) :=
  {f | ∃ (a : Fin N → ℝ) (θ : Fin N → Rd d × ℝ) (c : ℝ),
        (∀ i, ‖(θ i).1‖ = 1) ∧ ∀ x, f x = ∑ i, a i * relu (zf (θ i) x) + c}

/-- NN as a set of L¹_loc(Ω)-classes: functions agreeing a.e. on Ω with a network. -/
def NNae (d N : ℕ) (Ω : Set (Rd d)) : Set (Rd d → ℝ) :=
  {u | ∃ f ∈ NNfun d N, u =ᵐ[volume.restrict Ω] f}

/-- Test functions φ ∈ C_c^∞(Ω). -/
def IsTestFn {d : ℕ} (Ω : Set (Rd d)) (φ : Rd d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `G = (G_1, …, G_d)` is the weak gradient of `u` on `Ω`:
  ∫ u ∂_j φ = − ∫ G_j φ for all test functions φ and all j. -/
def WeakGrad (d : ℕ) (Ω : Set (Rd d)) (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : Prop :=
  ∀ φ : Rd d → ℝ, IsTestFn Ω φ → ∀ j : Fin d,
    ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single j 1) = -∫ x, G j x * φ x

/-- Local integrability: integrable on every compact subset of Ω. -/
def LocInt {d : ℕ} (Ω : Set (Rd d)) (f : Rd d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → IntegrableOn f K

/-- u ∈ W^{1,1}_loc(Ω). -/
def IsW11loc {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocInt Ω u ∧ ∃ G : Fin d → Rd d → ℝ, (∀ j, LocInt Ω (G j)) ∧ WeakGrad d Ω u G

/-- u ∈ W^{1,1}(Ω) (global integrability of u and its weak gradient). Used for balls B. -/
def IsW11 {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ G : Fin d → Rd d → ℝ, (∀ j, IntegrableOn (G j) Ω) ∧ WeakGrad d Ω u G

/-- `u ∈ W^{1,p}(Ω)` together with a weak gradient `G` in `L^p`. -/
def HasWeakGrad {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ)
    (G : Fin d → Rd d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ (∀ j, MemLp (G j) p (volume.restrict Ω)) ∧ WeakGrad d Ω u G

/-- `u ∈ W^{1,p}(Ω)`. -/
def IsW1p {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) : Prop :=
  ∃ G, HasWeakGrad Ω p u G

/-- Strong convergence in L¹_loc(Ω): ∫_K |f_n − u| → 0 for each compact K ⊆ Ω. -/
def TendstoL1loc {d : ℕ} (Ω : Set (Rd d)) (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖fn n x - u x‖ₑ) atTop (𝓝 0)

/-- Weak convergence in L^p(Ω), 1 ≤ p ≤ ∞: test against L^{p'}(Ω).
For p = ∞ this is weak-∗ convergence (tests against L¹). -/
def WeakLp {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (fn : ℕ → Rd d → ℝ) (f : Rd d → ℝ) : Prop :=
  ∀ g : Rd d → ℝ, MemLp g (ENNReal.conjExponent p) (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, fn n x * g x) atTop (𝓝 (∫ x in Ω, f x * g x))

/-- Weak convergence in W^{1,p}(Ω): the functions converge weakly in L^p together with their
weak gradients. (Equivalent to weak convergence in the Banach space W^{1,p}(Ω), since
W^{1,p}(Ω) embeds isometrically into L^p(Ω)^{d+1}.) -/
def WeakW1p {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∃ (Gn : ℕ → Fin d → Rd d → ℝ) (G : Fin d → Rd d → ℝ),
    (∀ n, HasWeakGrad Ω p (fn n) (Gn n)) ∧ HasWeakGrad Ω p u G ∧
    WeakLp Ω p fn u ∧ ∀ j, WeakLp Ω p (fun n => Gn n j) (G j)

/-- A set S of W^{1,p} functions is bounded in W^{1,p}(Ω). -/
def W1pBounded {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (S : Set (Rd d → ℝ)) : Prop :=
  ∃ R : ℝ≥0∞, ∀ f ∈ S, ∃ G, HasWeakGrad Ω p f G ∧
    eLpNorm f p (volume.restrict Ω) ≤ R ∧ ∀ j, eLpNorm (G j) p (volume.restrict Ω) ≤ R

/-- The clusters in the decomposition of Proposition 3.1 (for the subsequence `φ`).

Input: `un n = ∑ i, a n i * relu (zf (θ n i) x) + c n` on Ω, with `‖(θ n i).1‖ = 1`.
Output: a subsequence φ, clusters C k ⊆ Fin N, limit parameters θ0 k, sign flips `sgn n i ∈ {±1}`
(replacing θ_i by −θ_i), and an affine remainder ℓ n, such that on Ω the decomposition (3.2) holds.
Here `sgn n i • θ (φ n) i` is the sign-adjusted parameter θ_{i,n}. -/
structure Sorting (d N : ℕ) (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Rd d × ℝ) (c : ℕ → ℝ) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  L_le : L ≤ N
  C : Fin L → Finset (Fin N)
  C_disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  C_nonempty : ∀ k, (C k).Nonempty
  /-- limit parameters θ(k) of the clusters -/
  θ0 : Fin L → Rd d × ℝ
  θ0_unit : ∀ k, ‖(θ0 k).1‖ = 1
  /-- pairwise different hyperplanes: θ(k') ≠ ±θ(k) -/
  θ0_distinct : ∀ k k', k ≠ k' → θ0 k' ≠ θ0 k ∧ θ0 k' ≠ -θ0 k
  sgn : ℕ → Fin N → ℝ
  sgn_pm : ∀ n i, sgn n i = 1 ∨ sgn n i = -1
  /-- each cluster has a member whose sign is never flipped (θ(k) is one of the θ_i) -/
  rep_choice : ∀ k, ∃ i ∈ C k, ∀ n, sgn n i = 1
  /-- neurons outside all clusters are affine on Ω (their hyperplanes miss Ω) -/
  noncluster : ∀ i, (∀ k, i ∉ C k) → ∀ n, hyper (θ (φ n) i) ∩ Ω = ∅
  /-- the affine remainder ℓ_n ∈ 𝒜 -/
  ℓ : ℕ → Rd d × ℝ
  /-- the decomposition (3.2) on Ω -/
  rep : ∀ n, ∀ x ∈ Ω,
    un (φ n) x = ∑ k, ∑ i ∈ C k, a (φ n) i * relu (zf (sgn n i • θ (φ n) i) x) + affFun (ℓ n) x
  /-- θ_{i,n} → θ(k) for i ∈ C_k -/
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => sgn n i • θ (φ n) i) atTop (𝓝 (θ0 k))
  /-- if H_{θ(k)} misses Ω then z_{θ(k)} < 0 on Ω -/
  sign_normal : ∀ k, hyper (θ0 k) ∩ Ω = ∅ → ∀ x ∈ Ω, zf (θ0 k) x < 0

variable {d N : ℕ}

/-- The index set K = {k : H_{θ(k)} ∩ Ω ≠ ∅} of active clusters. -/
def activeSet {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c) : Finset (Fin S.L) :=
  Finset.univ.filter (fun k => (hyper (S.θ0 k) ∩ Ω).Nonempty)

/-- The k-th cluster sum v_{k,n} = ∑_{i∈C_k} a_{i,n} σ(z_{i,n}) (as a function on Rd d). -/
def clusterFun {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c) (n : ℕ) (k : Fin S.L)
    (x : Rd d) : ℝ :=
  ∑ i ∈ S.C k, a (S.φ n) i * relu (zf (S.sgn n i • θ (S.φ n) i) x)

/-- P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} ∈ 𝒜 (coefficient pair). -/
def Pcoef {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c) (n : ℕ) (k : Fin S.L) :
    Rd d × ℝ :=
  ∑ i ∈ S.C k, a (S.φ n) i • (S.sgn n i • θ (S.φ n) i)

/-! ## Section A. Standard results not in Mathlib (axioms) -/

/-- Rellich–Kondrachov on a ball: W^{1,1}(B) embeds compactly in L¹(B), so weak convergence in
W^{1,1}(B) of a sequence implies strong L¹(B) convergence. (Standard.) -/
axiom rellich_kondrachov_ball (x0 : Rd d) (r : ℝ) (hr : 0 < r) (fn : ℕ → Rd d → ℝ)
    (u : Rd d → ℝ) (h : WeakW1p (ball x0 r) 1 fn u) :
    Tendsto (fun n => ∫⁻ x in ball x0 r, ‖fn n x - u x‖ₑ) atTop (𝓝 0)

/-- Divergence theorem on a half-space, for a C¹ function with compact support:
∫_{z>0} ∂_θ f = −∫_{H_θ} f dH^{d−1}, where θ = (w,b) is a unit normal. (Standard.) -/
axiom gauss_green_halfspace (θ : Rd d × ℝ) (hθ : ‖θ.1‖ = 1) (f : Rd d → ℝ)
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    ∫ x in {x | 0 < zf θ x}, fderiv ℝ f x θ.1
      = -∫ x in hyper θ, f x ∂(Measure.hausdorffMeasure ((d : ℝ) - 1))

/-- Product rule: multiplying a W^{1,1}_loc function by a locally Lipschitz function keeps it in
W^{1,1}_loc. (Standard.) -/
axiom W11loc_mul_lipschitz (Ω : Set (Rd d)) (g u : Rd d → ℝ) (hg : LocallyLipschitzOn Ω g)
    (hu : IsW11loc Ω u) : IsW11loc Ω (fun x => g x * u x)

/-- Lipschitz functions on a bounded open set are in W^{1,p}(Ω) for 1 ≤ p ≤ ∞, with the a.e.
gradient as weak gradient (Rademacher + standard). Applies to networks. (Standard.) -/
axiom network_in_W1p (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f : Rd d → ℝ) (hf : f ∈ NNfun d N) : IsW1p Ω p f

/-- Bounded sequences in W^{1,p}(Ω), 1 < p ≤ ∞, have a weakly (weak-∗ if p = ∞) convergent
subsequence with limit in W^{1,p}(Ω). Reflexivity of L^p (Eberlein–Šmulian) / Banach–Alaoglu.
(Standard.) -/
axiom W1p_weak_subsequence (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp : 1 < p) (fn : ℕ → Rd d → ℝ) (hb : W1pBounded Ω p (Set.range fn)) :
    ∃ (ψ : ℕ → ℕ) (u : Rd d → ℝ), StrictMono ψ ∧ IsW1p Ω p u ∧ WeakW1p Ω p (fun n => fn (ψ n)) u

/-! ## Section 2. Preliminaries -/

/-- Lemma 2.1. Convergence in L¹(K) of affine functions (K compact, nonempty interior)
gives convergence of coefficients in 𝒜, and the limit is the L¹ limit a.e. on K. -/
theorem lemma2_1 (K : Set (Rd d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Rd d × ℝ) (g : Rd d → ℝ)
    (hconv : Tendsto (fun n => ∫⁻ x in K, ‖affFun (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ0 : Rd d × ℝ, Tendsto ℓ (atTop) (𝓝 ℓ0) ∧ g =ᵐ[volume.restrict K] affFun ℓ0 := by
  sorry

/-- Trace identity (2.3), the core of Lemma 2.2. `g` is the weak derivative in direction w of
f = q·1{z_θ > 0}. The identity holds for every test function φ supported in the ball B. -/
theorem lemma2_3 (θ : Rd d × ℝ) (hθ : ‖θ.1‖ = 1) (x0 : Rd d) (r : ℝ) (q : Rd d × ℝ)
    (g : Rd d → ℝ) (hg : IntegrableOn g (ball x0 r))
    (hweak : ∀ φ : Rd d → ℝ, IsTestFn (ball x0 r) φ →
      ∫ x, (if 0 < zf θ x then affFun q x else 0) * fderiv ℝ φ x θ.1 = -∫ x, g x * φ x)
    (φ : Rd d → ℝ) (hφ : IsTestFn (ball x0 r) φ) :
    ∫ x in hyper θ, affFun q x * φ x ∂(Measure.hausdorffMeasure ((d : ℝ) - 1))
      = ∫ x in ball x0 r, (g x - (if 0 < zf θ x then inner ℝ q.1 θ.1 else 0)) * φ x := by
  sorry

/-- Lemma 2.2. If H_θ meets the ball B and q·1{z_θ>0} ∈ W^{1,1}(B), then q = A·θ for some A ∈ ℝ,
i.e. q = A z_θ as affine functions. -/
theorem lemma2_2 (θ : Rd d × ℝ) (hθ : ‖θ.1‖ = 1) (x0 : Rd d) (r : ℝ) (hr : 0 < r)
    (hmeet : (hyper θ ∩ ball x0 r).Nonempty) (q : Rd d × ℝ)
    (hW : IsW11 (ball x0 r) (fun x => if 0 < zf θ x then affFun q x else 0)) :
    ∃ A : ℝ, q = (A • θ.1, A * θ.2) := by
  sorry

/-- Equation (2.2): on a bounded set Ω ⊆ {‖x‖ ≤ ρ}, an affine function with v ≠ 0 is one ReLU
neuron plus a constant. -/
theorem lemma2_2_one_neuron (Ω : Set (Rd d)) (ρ : ℝ) (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : Rd d) (hv : v ≠ 0) (q : ℝ) :
    ∀ x ∈ Ω, affFun (v, q) x
      = ‖v‖ * relu (zf (‖v‖⁻¹ • v, ρ) x) + (q - ‖v‖ * ρ) := by
  sorry

/-- W^{1,p}(Ω) ⊂ W^{1,1}_loc(Ω) for bounded open Ω, 1 ≤ p. -/
theorem W1p_to_W11loc (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (u : Rd d → ℝ) (hu : IsW1p Ω p u) : IsW11loc Ω u := by
  sorry

/-! ## Section 3. Sorting the neurons -/

/-- Proposition 3.1 (existence). Passing to a subsequence, the neurons can be sorted into clusters
as in the structure `Sorting`. -/
theorem prop3_1_exists (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (un : ℕ → Rd d → ℝ) (a : ℕ → Fin N → ℝ)
    (θ : ℕ → Fin N → Rd d × ℝ) (c : ℕ → ℝ)
    (hunit : ∀ n i, ‖(θ n i).1‖ = 1)
    (hrep : ∀ n, ∀ x ∈ Ω, un n x = ∑ i, a n i * relu (zf (θ n i) x) + c n) :
    Nonempty (Sorting d N Ω un a θ c) := by
  sorry

/-- Proposition 3.1(i): clusters with H_{θ(k)} ∩ Ω = ∅ vanish on compact subsets of Ω, eventually. -/
theorem prop3_1_i {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c)
    (k : Fin S.L) (hk : k ∉ activeSet S) :
    ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun S n k x = 0 := by
  sorry

/-- Proposition 3.1(ii): if all N clusters are active, the affine remainder is constant. -/
theorem prop3_1_ii {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c)
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hrep : ∀ n, ∀ x ∈ Ω, un (S.φ n) x = ∑ i, a (S.φ n) i * relu (zf (θ (S.φ n) i) x) + c (S.φ n))
    (hK : (activeSet S).card = N) :
    ∀ n, (S.ℓ n).1 = 0 := by
  sorry

/-! ## Section 4. The affine function produced by a cluster -/

/-- Proposition 4.1 (the key step, uses u ∈ W^{1,1}_loc): P_{k,n} converges in 𝒜 to A_k·θ(k). -/
theorem prop4_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c)
    (u : Rd d → ℝ) (hu : IsW11loc Ω u) (hconv : TendstoL1loc Ω un u)
    (k : Fin S.L) (hk : k ∈ activeSet S) :
    ∃ A : ℝ, Tendsto (fun n => Pcoef S n k) atTop (𝓝 (A • S.θ0 k)) := by
  sorry

/-- Equation (4.2): near a point of H_{θ(k)} lying on no other hyperplane, u is an affine
function plus A_k σ(z_k) on a ball. -/
theorem prop4_1_local {Ω : Set (Rd d)} (hΩo : IsOpen Ω)
    {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c)
    (u : Rd d → ℝ) (hu : IsW11loc Ω u) (hconv : TendstoL1loc Ω un u)
    (k : Fin S.L) (hk : k ∈ activeSet S) :
    ∃ (x0 : Rd d) (r : ℝ) (m : Rd d × ℝ) (A : ℝ), 0 < r ∧ ball x0 r ⊆ Ω ∧
      u =ᵐ[volume.restrict (ball x0 r)]
        fun x => affFun m x + A * relu (zf (S.θ0 k) x) := by
  sorry

/-! ## Section 5. Passing to the limit -/

/-- **GAP (not proved in the paper).** Needed in Proposition 5.1. The paper claims the
uniform convergence v_{k,n} → A_k σ(z_k) on D (its (5.2)). That claim is FALSE (see
`tent_counterexample`). The argument given (monotonicity of each neuron along a segment, then
"the sum lies between the endpoint values") is also invalid, since a sum of monotone functions with
mixed-sign coefficients is not monotone. What Proposition 5.1 actually uses is the weaker L¹
statement below. Whether it holds, and how to prove it, is not settled by the paper. It needs a
new argument, possibly using the L¹ convergence of u_n across all clusters. -/
theorem cluster_L1_gap {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c)
    (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ activeSet S, Tendsto (fun n => Pcoef S n k) atTop (𝓝 (A k • S.θ0 k)))
    (u : Rd d → ℝ) (hconv : TendstoL1loc Ω un u)
    (k : Fin S.L) (hk : k ∈ activeSet S) (D : Set (Rd d)) (hD : D ⊆ Ω) (hDc : IsCompact D) :
    Tendsto (fun n => ∫⁻ x in D, ‖clusterFun S n k x - A k * relu (zf (S.θ0 k) x)‖ₑ)
      atTop (𝓝 0) := by
  sorry

/-- Proposition 5.1: u = ∑_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω, with ℓ_n → ℓ in 𝒜.
Its proof uses `cluster_L1_gap`. -/
theorem prop5_1 {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting d N Ω un a θ c)
    (u : Rd d → ℝ) (hconv : TendstoL1loc Ω un u) (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ activeSet S, Tendsto (fun n => Pcoef S n k) atTop (𝓝 (A k • S.θ0 k))) :
    ∃ ℓ0 : Rd d × ℝ, Tendsto (fun n => S.ℓ n) atTop (𝓝 ℓ0) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        (∑ k ∈ activeSet S, A k * relu (zf (S.θ0 k) x)) + affFun ℓ0 x := by
  sorry

/-! ## Section 1. Main theorem -/

/-- **Theorem 1.1, first statement.** The set NN of one-hidden-layer ReLU networks with at most N
neurons is closed under L¹_loc convergence whenever the limit lies in W^{1,1}_loc(Ω). -/
theorem theorem1_1 (hd : 1 ≤ d) (Ω : Set (Rd d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, un n ∈ NNfun d N) (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    u ∈ NNae d N Ω := by
  sorry
  -- Proof outline (matches the paper, Section 5):
  --  1. prop3_1_exists gives a Sorting S (after passing to a subsequence φ; the limit of the
  --     subsequence is still u, so TendstoL1loc passes to it).
  --  2. prop4_1 gives A_k for each k ∈ activeSet S.
  --  3. prop5_1 gives u = ∑_{k∈K} A_k σ(z_k) + ℓ0 a.e. on Ω.
  --  4. Counting. |K| ≤ L ≤ N.
  --     If |K| ≤ N−1: write ℓ0 by lemma2_2_one_neuron (or it is constant), total ≤ |K|+1 ≤ N neurons.
  --     If |K| = N: prop3_1_ii gives ℓ_n constant, so ℓ0 is constant, and u has N neurons.

/-- **Theorem 1.1, second statement.** Weak convergence in W^{1,p}(Ω), 1 ≤ p ≤ ∞ (weak-∗ for
p = ∞), of networks to u gives u ∈ NN. -/
theorem theorem1_1_weak (hd : 1 ≤ d) (Ω : Set (Rd d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, un n ∈ NNfun d N) (hweak : WeakW1p Ω p un u) :
    u ∈ NNae d N Ω := by
  sorry
  -- Proof outline: restrict to balls B with closure ⊆ Ω. Weak W^{1,p}(Ω) convergence gives weak
  -- W^{1,1}(B) convergence (test functions restricted to B, extended by 0; Ω is bounded),
  -- so rellich_kondrachov_ball gives L¹(B) convergence. Cover each compact K ⊆ Ω by finitely many
  -- such balls. Then TendstoL1loc Ω un u. Also u ∈ W^{1,1}_loc by W1p_to_W11loc. Apply theorem1_1.

/-! ## Section 6. Consequences and examples -/

/-- Corollary 6.1 (existence of minimisers). E is a.e.-invariant, coercive on W^{1,p}, and
weakly sequentially lower semicontinuous. Then E attains its infimum over NN. -/
theorem corollary6_1 (hd : 1 ≤ d) (Ω : Set (Rd d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (p : ℝ≥0∞) (hp1 : 1 < p)
    (E : (Rd d → ℝ) → EReal)
    (hae : ∀ f g : Rd d → ℝ, f =ᵐ[volume.restrict Ω] g → E f = E g)
    (hcoer : ∀ S : Set (Rd d → ℝ), (∀ f ∈ S, IsW1p Ω p f) → (∃ M : EReal, ∀ f ∈ S, E f ≤ M) →
      W1pBounded Ω p S)
    (hlsc : ∀ (fn : ℕ → Rd d → ℝ) (u : Rd d → ℝ), WeakW1p Ω p fn u →
      E u ≤ Filter.liminf (fun n => E (fn n)) atTop)
    (hfin : ∃ f ∈ NNfun d N, E f ≠ ⊤) :
    ∃ f ∈ NNfun d N, ∀ g ∈ NNfun d N, E f ≤ E g := by
  sorry

/-- Corollary 6.2. Multiplying networks by a positive, locally Lipschitz φ: the set φ·NN is
closed under L¹_loc convergence to W^{1,1}_loc limits. -/
theorem corollary6_2 (hd : 1 ≤ d) (Ω : Set (Rd d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (φ : Rd d → ℝ) (hφ : LocallyLipschitzOn Ω φ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, ∃ f ∈ NNfun d N, un n =ᵐ[volume.restrict Ω] fun x => φ x * f x)
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    ∃ f ∈ NNfun d N, u =ᵐ[volume.restrict Ω] fun x => φ x * f x := by
  sorry
  -- Proof: vn := un / φ → u / φ in L¹_loc (1/φ is bounded and Lipschitz on compacts). u/φ ∈
  -- W^{1,1}_loc by W11loc_mul_lipschitz with the locally Lipschitz 1/φ. Apply theorem1_1.

/-! ### Examples (d = 1, stated on ℝ) -/

/-- One-dimensional networks with M neurons, written directly as functions ℝ → ℝ. -/
def NN1 (M : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ (a w b : Fin M → ℝ) (c : ℝ), (∀ i, w i = 1 ∨ w i = -1) ∧
        ∀ x, f x = ∑ i, a i * relu (w i * x + b i) + c}

/-- Example 6.4: connectedness cannot be dropped. On Ω = (−1,0) ∪ (0,1), the networks
u_n(x) = (n+1)σ(x+1/n) − nσ(x) (two neurons) converge in L¹_loc to u, with u ∈ W^{1,∞}(Ω), but
u ∉ NN_M for every M. -/
theorem example6_4 (M : ℕ) :
    let Ω : Set ℝ := {x | x < 0 ∨ 0 < x}
    -- m = n+1 ≥ 1 plays the role of the paper's index n: u_m = (m+1)σ(x+1/m) − mσ(x)
    let un : ℕ → ℝ → ℝ := fun n x =>
      ((n : ℝ) + 2) * relu (x + 1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1) * relu x
    let u : ℝ → ℝ := fun x => if 0 < x then x + 1 else 0
    (∀ n, un n ∈ NN1 2) ∧ (∀ x ∈ Ω, Tendsto (fun n => un n x) atTop (𝓝 (u x))) ∧
    (∀ g ∈ NN1 M, ¬ g =ᵐ[volume.restrict Ω] u) := by
  sorry

/-- Example 6.3: the hypothesis u ∈ W^{1,1}_loc cannot be dropped. Here the limit 1{x>0} of
nσ(x+1/n) − nσ(x) on (−1,1) is not a.e. equal to any continuous function. -/
theorem example6_3 :
    let Ω : Set ℝ := Ioo (-1) 1
    -- m = n+1 ≥ 1 plays the role of the paper's index n: u_m = mσ(x+1/m) − mσ(x)
    let un : ℕ → ℝ → ℝ := fun n x =>
      ((n : ℝ) + 1) * relu (x + 1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1) * relu x
    let u : ℝ → ℝ := fun x => if 0 < x then 1 else 0
    (∀ n, un n ∈ NN1 2) ∧ (∀ x, x ≠ 0 → Tendsto (fun n => un n x) atTop (𝓝 (u x))) ∧
    ¬ ∃ g : ℝ → ℝ, Continuous g ∧ g =ᵐ[volume.restrict Ω] u := by
  sorry

/-- (5.2) of the paper is false. Counterexample to uniform convergence of a single cluster: the
three-neuron networks f_h(x) = (1/h)(σ(x+h) − 2σ(x) + σ(x−h)) satisfy f_h(0) = 1 for all h > 0,
yet f_h → 0 in L¹((−1,1)) as h → 0 (their L¹ norm is h). -/
theorem tent_counterexample :
    ∀ h : ℝ, 0 < h → ∃ f ∈ NN1 3,
      f 0 = 1 ∧ ∀ x, |x| ≥ h → f x = 0 := by
  sorry

end ReluClosed
