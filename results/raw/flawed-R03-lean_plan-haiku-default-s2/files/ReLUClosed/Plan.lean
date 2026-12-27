import Mathlib

/-!
# Formalisation plan: weak closedness of shallow ReLU networks of fixed width

Statements of the definitions and of the main intermediate results of
"Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

* Proofs are `sorry` (this file is a plan, not a finished formalisation).
* `axiom` is used only for standard results that are not in Mathlib:
  Rellich–Kondrachov on balls, weak (sequential) compactness of bounded sets in
  W^{1,p}, and the Gauss–Green formula on half-spaces.
* Everything else in the paper (Lemmas 2.1, 2.2, Propositions 3.1, 4.1, 5.1,
  Theorem 1.1, Corollaries 6.1, 6.2, Examples 6.3, 6.4) is stated as a theorem.

Note on the paper: the uniform estimate (5.2) in the proof of Proposition 5.1 is
false as stated (see `strip_counterexample` below). The statement of Proposition
5.1 is still correct; `global_representation` below is stated for the repaired
proof (local argument on balls avoiding all limiting hyperplanes, then a.e.
gluing), see the comments there.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace ReLUClosed

variable {d : ℕ}

/-! ## 1. Basic objects -/

/-- The ambient space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation `σ(t) = max(t, 0)`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A neuron parameter `θ = (w, b)` with `|w| = 1` (the normalisation of the paper). -/
structure Neuron (d : ℕ) where
  w : Rd d
  b : ℝ
  norm_w : ‖w‖ = 1

/-- The affine function `z_θ(x) = w · x + b`. -/
def Neuron.z (θ : Neuron d) (x : Rd d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane `H_θ = {z_θ = 0}`. -/
def Neuron.H (θ : Neuron d) : Set (Rd d) := {x | θ.z x = 0}

/-- The parameter `-θ = (-w, -b)`. -/
def Neuron.neg (θ : Neuron d) : Neuron d := ⟨-θ.w, -θ.b, by simp [θ.norm_w]⟩

/-- Affine functions `x ↦ v · x + q`, stored by their coefficients. The set `A` of the
paper is the range of `AffFun.eval`. -/
structure AffFun (d : ℕ) where
  v : Rd d
  q : ℝ

/-- Evaluation of an affine function. -/
def AffFun.eval (ℓ : AffFun d) (x : Rd d) : ℝ := inner ℝ ℓ.v x + ℓ.q

/-- Functions of the form `∑_{i<N} a_i σ(w_i·x + b_i) + c` with `|w_i| = 1`
(`a_i = 0` allowed, so this is "at most N neurons"). -/
def NetFun (d N : ℕ) : Set (Rd d → ℝ) :=
  {f | ∃ (θ : Fin N → Neuron d) (a : Fin N → ℝ) (c : ℝ),
        ∀ x, f x = (∑ i, a i * relu ((θ i).z x)) + c}

/-- `u ∈ 𝒩_N` as an element of `L¹_loc(Ω)`: `u` agrees a.e. on `Ω` with a network. -/
def InNN (Ω : Set (Rd d)) (N : ℕ) (u : Rd d → ℝ) : Prop :=
  ∃ f ∈ NetFun d N, f =ᵐ[volume.restrict Ω] u

/-! ## 2. Sobolev-type notions (not in Mathlib) -/

/-- Test functions `C_c^∞(Ω)`. -/
def TestFun (Ω : Set (Rd d)) : Set (Rd d → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- `G` is the weak gradient of `u` on `Ω`:
`∫ u ∂_v φ = - ∫ (G · v) φ` for all test functions `φ` and all directions `v`. -/
def HasWeakGrad (Ω : Set (Rd d)) (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn G Ω ∧
    ∀ φ ∈ TestFun Ω, ∀ v : Rd d,
      ∫ x, u x * fderiv ℝ φ x v = -∫ x, inner ℝ (G x) v * φ x

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
def W1pGrad (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  HasWeakGrad Ω u G ∧ MemLp u p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω)

/-- `u ∈ W^{1,p}(Ω)`. -/
def W1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) : Prop :=
  ∃ G, W1pGrad Ω p u G

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def W11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  ∃ G, HasWeakGrad Ω u G

/-- Weak convergence `u_n ⇀ u` in `W^{1,p}(Ω)`, `1 ≤ p ≤ ∞`. Since `W^{1,p}(Ω)` is
isometric to a closed subspace of `L^p × L^p(Ω; ℝ^d)`, weak convergence there is
equivalent to convergence of `(u_n, ∇u_n)` against `L^{p*} × L^{p*}`, where
`p* = conjExponent p` (for `p = ∞` this is weak-∗ convergence). -/
def WeakW1pConv (Ω : Set (Rd d)) (p : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∃ (gn : ℕ → Rd d → Rd d) (g : Rd d → Rd d),
    (∀ n, W1pGrad Ω p (un n) (gn n)) ∧ W1pGrad Ω p u g ∧
    (∀ φ : Rd d → ℝ, MemLp φ (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * φ x) atTop (𝓝 (∫ x in Ω, u x * φ x))) ∧
    (∀ ψ : Rd d → Rd d, MemLp ψ (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (gn n x) (ψ x)) atTop
          (𝓝 (∫ x in Ω, inner ℝ (g x) (ψ x))))

/-- `u_n → u` in `L¹(K)`. -/
def TendstoL1On (K : Set (Rd d)) (fn : ℕ → Rd d → ℝ) (g : Rd d → ℝ) : Prop :=
  Tendsto (fun n => ∫ x in K, ‖fn n x - g x‖) atTop (𝓝 0)

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω → TendstoL1On K un u

/-! ## 3. Standard results not in Mathlib (axiomatised) -/

/-- Rellich–Kondrachov on a ball: weak convergence in `W^{1,1}(B)` implies strong
convergence in `L¹(B)`. -/
axiom rellich_kondrachov_ball (c : Rd d) (r : ℝ) (hr : 0 < r) (un : ℕ → Rd d → ℝ)
    (u : Rd d → ℝ) (hw : WeakW1pConv (Metric.ball c r) 1 un u) :
    TendstoL1On (Metric.ball c r) un u

/-- Weak sequential compactness of bounded sets in `W^{1,p}(Ω)`, `1 < p ≤ ∞`
(reflexivity for `1 < p < ∞`, Banach–Alaoglu for `p = ∞`). -/
axiom w1p_weak_compact (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (p : ℝ≥0∞) (hp : 1 < p)
    (un : ℕ → Rd d → ℝ) (gn : ℕ → Rd d → Rd d) (hn : ∀ n, W1pGrad Ω p (un n) (gn n))
    (C : ℝ) (hC : ∀ n, eLpNorm (un n) p (volume.restrict Ω) +
                        eLpNorm (gn n) p (volume.restrict Ω) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u, W1p Ω p u ∧ WeakW1pConv Ω p (fun n => un (φ n)) u

/-- Gauss–Green on a half-space for a `C¹` function with compact support: with
`w` the unit normal of `H_θ` pointing into `{z_θ > 0}`,
`∫_{z_θ > 0} ∂_w φ = -∫_{H_θ} φ dH^{d-1}`. -/
axiom halfspace_gauss_green (hd : 1 ≤ d) (θ : Neuron d) (φ : Rd d → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    ∫ x in {x | 0 < θ.z x}, fderiv ℝ φ x θ.w =
      -∫ x in θ.H, φ x ∂(Measure.hausdorffMeasure ((d : ℝ) - 1))

/-! ## 4. Elementary facts used throughout (stated, proofs are routine) -/

/-- Hyperplanes are Lebesgue null (Mathlib: `Measure.addHaar_affineSubspace`). -/
theorem hyperplane_null (θ : Neuron d) (hd : 0 < d) : volume θ.H = 0 := by
  sorry

/-- Distinct unit hyperplanes: `H_θ = H_θ'` iff `θ' = ±θ`. -/
theorem hyperplane_eq_iff (hd : 0 < d) (θ θ' : Neuron d) :
    θ.H = θ'.H ↔ (θ' = θ ∨ θ'.w = -θ.w ∧ θ'.b = -θ.b) := by
  sorry

/-- Identity (2.1): `σ(t) = σ(-t) + t`, hence `a σ(z_θ) = a σ(z_{-θ}) + a z_θ`. -/
theorem relu_flip (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [max_eq_left, max_eq_right, *] <;> linarith

/-! ## 5. Lemmas of Section 2 -/

/-- Lemma 2.1: `L¹(K)`-convergence of affine functions on a compact set with
non-empty interior implies convergence of coefficients, and identifies the limit. -/
theorem affine_limit_of_L1 {K : Set (Rd d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → AffFun d) (g : Rd d → ℝ)
    (h : TendstoL1On K (fun n => (ℓ n).eval) g) :
    ∃ ℓ0 : AffFun d,
      Tendsto (fun n => (ℓ n).v) atTop (𝓝 ℓ0.v) ∧
      Tendsto (fun n => (ℓ n).q) atTop (𝓝 ℓ0.q) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = ℓ0.eval x := by
  sorry

/-- Lemma 2.2: if `q 1_{z_θ > 0} ∈ W^{1,1}(B)` on a ball meeting `H_θ`, then `q = A z_θ`. -/
theorem affine_of_halfspace_W11 (hd : 1 ≤ d) (B : Set (Rd d))
    (θ : Neuron d) (hθ : (θ.H ∩ B).Nonempty) (hBo : IsOpen B) (q : AffFun d)
    (hW : W1p B 1 (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, q.v = A • θ.w ∧ q.q = A * θ.b := by
  sorry

/-- Formula (2.2): on a bounded set `Ω ⊆ B(0, ρ)`, an affine function with `v ≠ 0`
is one neuron plus a constant. Hence affine functions cost at most one neuron. -/
theorem affine_one_neuron (Ω : Set (Rd d)) (ρ : ℝ) (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (ℓ : AffFun d) (hv : ℓ.v ≠ 0) :
    ∃ θ : Neuron d, ∃ a c : ℝ, ∀ x ∈ Ω, ℓ.eval x = a * relu (θ.z x) + c := by
  sorry

/-! ## 6. Decomposition of the sequence (Section 3) -/

/-- The data of the decomposition (3.1)–(3.2) for a sequence `u_n` on `Ω`.
Neurons with `cl i = none` are affine on `Ω` and have been absorbed into `ℓ n`.
Neurons with `cl i = some k` form cluster `C_k`; their parameters converge to
`lim k` (after the sign flips of Proposition 3.1 have been performed). -/
structure Decomp (Ω : Set (Rd d)) (N : ℕ) (un : ℕ → Rd d → ℝ) where
  L : ℕ
  hL : L ≤ N
  /-- the cluster of each neuron (`none` = affine on Ω) -/
  cl : Fin N → Option (Fin L)
  /-- neuron parameters after sign flips, for each `n` -/
  θ : ℕ → Fin N → Neuron d
  /-- output weights -/
  a : ℕ → Fin N → ℝ
  /-- affine remainder `ℓ_n` of (3.2) -/
  ℓ : ℕ → AffFun d
  /-- limit parameters `θ^{(k)}` -/
  lim : Fin L → Neuron d
  /-- representation (3.2) on Ω, with `v_{k,n} = ∑_{i ∈ C_k} a_{i,n} σ(z_{i,n})` -/
  repr : ∀ n, ∀ x ∈ Ω,
    un n x = (∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cl i = some k),
                a n i * relu ((θ n i).z x)) + (ℓ n).eval x
  /-- `θ_{i,n} → θ^{(k)}` for `i ∈ C_k` -/
  conv : ∀ i k, cl i = some k →
    Tendsto (fun n => (θ n i).w) atTop (𝓝 (lim k).w) ∧
    Tendsto (fun n => (θ n i).b) atTop (𝓝 (lim k).b)
  /-- each cluster is non-empty -/
  nonempty : ∀ k, ∃ i, cl i = some k
  /-- pairwise different hyperplanes -/
  distinct : ∀ k k', k ≠ k' → lim k ≠ lim k' ∧ lim k ≠ (lim k').neg
  /-- sign normalisation of clusters whose limiting hyperplane misses Ω -/
  sign_off : ∀ k, (lim k).H ∩ Ω = ∅ → ∀ x ∈ Ω, (lim k).z x < 0

/-- The index set `K = {k : H_{θ^{(k)}} ∩ Ω ≠ ∅}`. -/
def Decomp.K {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ} (S : Decomp Ω N un) :
    Set (Fin S.L) :=
  {k | ((S.lim k).H ∩ Ω).Nonempty}

/-- The partial sum `v_{k,n}` of cluster `k` at step `n`. -/
def Decomp.v {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ} (S : Decomp Ω N un)
    (n : ℕ) (k : Fin S.L) (x : Rd d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), S.a n i * relu ((S.θ n i).z x)

/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n}` as an affine function. -/
def Decomp.P {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ} (S : Decomp Ω N un)
    (n : ℕ) (k : Fin S.L) : AffFun d :=
  ⟨∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), S.a n i • (S.θ n i).w,
   ∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), S.a n i * (S.θ n i).b⟩

/-- Proposition 3.1 (sorting the neurons). After passing to a subsequence, the
sequence admits a decomposition with: (i) clusters with limiting hyperplane missing
`Ω` vanish on compacts for large `n`; (ii) if `|K| = N` then all `ℓ_n` are constant. -/
theorem sorting_neurons (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hbdd : Bornology.IsBounded Ω) (N : ℕ) (un : ℕ → Rd d → ℝ)
    (hrep : ∀ n, ∃ (θ : Fin N → Neuron d) (a : Fin N → ℝ) (c : ℝ),
        ∀ x ∈ Ω, un n x = (∑ i, a i * relu ((θ i).z x)) + c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : Decomp Ω N (fun n => un (φ n)),
      (∀ k, k ∉ S.K → ∀ D, IsCompact D → D ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ D, S.v n k x = 0) ∧
      (Nat.card S.K = N → ∀ n, (S.ℓ n).v = 0) := by
  sorry

/-! ## 7. Section 4: the affine function produced by one cluster -/

/-- An isolating ball: for `k ∈ K` there is a point `x₀ ∈ H_k ∩ Ω` and a radius
`r > 0` with `B(x₀, r) ⊆ Ω` meeting no other limiting hyperplane. -/
theorem exists_isolating_ball {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {N : ℕ}
    {un : ℕ → Rd d → ℝ} (S : Decomp Ω N un) (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ x₀ ∈ (S.lim k).H ∩ Ω, ∃ r > 0, Metric.ball x₀ r ⊆ Ω ∧
      ∀ j, j ≠ k → Disjoint (Metric.ball x₀ r) (S.lim j).H := by
  sorry

/-- Proposition 4.1 (Key step). If the sequence `u_n` converges to `u` in `L¹_loc(Ω)`
and `u ∈ W^{1,1}_loc(Ω)`, then for each `k ∈ K` there is `A_k ∈ ℝ` with
`P_{k,n} → A_k z_{θ^{(k)}}` in `A`. -/
theorem cluster_limit {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {N : ℕ} {un : ℕ → Rd d → ℝ}
    (S : Decomp Ω N un) (u : Rd d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => un n) u) (hu : W11loc Ω u)
    (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ,
      Tendsto (fun n => (S.P n k).v) atTop (𝓝 (A • (S.lim k).w)) ∧
      Tendsto (fun n => (S.P n k).q) atTop (𝓝 (A * (S.lim k).b)) := by
  sorry

/-! ## 8. Section 5: the global representation

**Repair of Proposition 5.1.** The published proof of (5.2) (uniform convergence of
`v_{k,n}` on compacts) is wrong: the monotonicity step fails because the `a_{i,n}`
may have mixed signs. Counterexample: `strip_counterexample` below.

The repaired argument uses only Proposition 4.1 and the L¹ convergence of `u_n`:
1. Let `U = Ω \ ⋃_k H_k`, which is open, and `Ω \ U` is Lebesgue-null.
2. Fix a ball `B` with `closure B ⊆ U`. Since `|z_k| ≥ c > 0` on `B`, for large `n`
   every neuron of `C_k` has the sign of `z_k` on `B`. So `v_{k,n} = P_{k,n}` on `B`
   if `k ∈ K` and `z_k > 0` on `B`, and `v_{k,n} = 0` on `B` otherwise.
3. Hence `ℓ_n = u_n - ∑_{k ∈ K⁺_B} P_{k,n}` on `B`. The right side converges in
   `L¹(B)` by Proposition 4.1, so `ℓ_n` converges in `A` (Lemma 2.1), to a limit
   `ℓ` independent of `B`, and `u = ∑_{k∈K} A_k σ(z_k) + ℓ` a.e. on `B`.
4. Cover `U` by countably many such balls and use `Ω \ U` null. -/

/-- The repaired Proposition 5.1 (conclusion (5.1)). -/
theorem global_representation {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {N : ℕ}
    {un : ℕ → Rd d → ℝ} (S : Decomp Ω N un) (u : Rd d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => un n) u) (hu : W11loc Ω u) :
    ∃ (A : Fin S.L → ℝ) (ℓ : AffFun d),
      Tendsto (fun n => (S.ℓ n).v) atTop (𝓝 ℓ.v) ∧
      Tendsto (fun n => (S.ℓ n).q) atTop (𝓝 ℓ.q) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k : Fin S.L, A k * relu ((S.lim k).z x)) + ℓ.eval x) := by
  sorry

/-- Counterexample to the uniform estimate (5.2). In `d = 1`, for every `δ > 0` the
single cluster `(1/δ)[σ(x+δ) − σ(x+δ/2) − σ(x−δ/2) + σ(x−δ)]` (four neurons,
kinks `→ 0`, output weights `±1/δ`) has affine part `P ≡ 0`, so its limit kink
function has `A = 0`, but its value at `0` is `1/2` for every `δ`. -/
theorem strip_counterexample (δ : ℝ) (hδ : 0 < δ) :
    (1 / δ) * (relu (0 + δ) - relu (0 + δ / 2) - relu (0 - δ / 2) + relu (0 - δ)) = 1 / 2 ∧
    (∀ x : ℝ, (1 / δ) * ((x + δ) - (x + δ / 2) - (x - δ / 2) + (x - δ)) = 0) := by
  have h1 : relu (0 + δ) = δ := by
    unfold relu; rw [max_eq_left (by linarith : (0 : ℝ) ≤ 0 + δ)]; ring
  have h2 : relu (0 + δ / 2) = δ / 2 := by
    unfold relu; rw [max_eq_left (by linarith : (0 : ℝ) ≤ 0 + δ / 2)]; ring
  have h3 : relu (0 - δ / 2) = 0 := by
    unfold relu; rw [max_eq_right (by linarith : (0 : ℝ) - δ / 2 ≤ 0)]
  have h4 : relu (0 - δ) = 0 := by
    unfold relu; rw [max_eq_right (by linarith : (0 : ℝ) - δ ≤ 0)]
  constructor
  · rw [h1, h2, h3, h4]
    have hne : δ ≠ 0 := hδ.ne'
    field_simp <;> ring
  · intro x; ring

/-! ## 9. Theorem 1.1 and its proof outline -/

/-- Lemma 5.3 (counting): from the representation with `|K| ≤ N - 1`, or `|K| = N`
and constant `ℓ`, the limit is a network with at most `N` neurons. -/
theorem network_of_representation {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {N : ℕ} (L : ℕ) (hL : L ≤ N) (θk : Fin L → Neuron d) (A : Fin L → ℝ) (ℓ : AffFun d)
    (hcount : ℓ.v = 0 ∨ L + 1 ≤ N)
    (u : Rd d → ℝ)
    (hu : ∀ᵐ x ∂(volume.restrict Ω), u x = (∑ k : Fin L, A k * relu ((θk k).z x)) + ℓ.eval x) :
    InNN Ω N u := by
  sorry

/-- **Theorem 1.1, first part.** Limits of networks with at most `N` neurons, in
`L¹_loc(Ω)`, are networks with at most `N` neurons, provided the limit is in `W^{1,1}_loc`. -/
theorem closedness_L1loc (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hbdd : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, InNN Ω N (un n))
    (hconv : TendstoL1loc Ω un u) (hu : W11loc Ω u) :
    InNN Ω N u := by
  sorry

/-- **Theorem 1.1, second part.** Weak convergence in `W^{1,p}(Ω)` for `1 ≤ p ≤ ∞`
implies the `L¹_loc` convergence (Rellich on balls), so the first part applies. -/
theorem closedness_weak (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hbdd : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, InNN Ω N (un n))
    (hweak : WeakW1pConv Ω p un u) :
    InNN Ω N u := by
  sorry

/-! ## 10. Section 6: consequences and examples -/

/-- Corollary 6.1: minimisers over `𝒩_N` of coercive, weakly sequentially lower
semicontinuous energies exist. `E` is assumed to respect a.e. equality. -/
theorem attains_infimum (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hbdd : Bornology.IsBounded Ω) (p : ℝ≥0∞) (hp1 : 1 < p)
    (E : (Rd d → ℝ) → EReal)
    (hE_ae : ∀ u v : Rd d → ℝ, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (hcoer : ∀ M : ℝ, ∃ C : ℝ, ∀ u, W1p Ω p u → E u ≤ M →
        ∃ g, W1pGrad Ω p u g ∧
          eLpNorm u p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω) ≤ ENNReal.ofReal C)
    (hlsc : ∀ (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ), (∀ n, W1p Ω p (un n)) →
        WeakW1pConv Ω p un u → E u ≤ Filter.liminf (fun n => E (un n)) atTop)
    (N : ℕ) (hN : 1 ≤ N) (hfin : ∃ f, InNN Ω N f ∧ E f ≠ ⊤) :
    ∃ u, InNN Ω N u ∧ ∀ g, InNN Ω N g → E u ≤ E g := by
  sorry

/-- Corollary 6.2: multiplying the networks by a fixed locally Lipschitz positive
function `φ` does not affect closedness. -/
theorem closedness_multiplier (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hbdd : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (φ : Rd d → ℝ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφloc : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ L : NNReal, LipschitzOnWith L φ U)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, ∃ v, InNN Ω N v ∧ un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : TendstoL1loc Ω un u) (hu : W11loc Ω u) :
    ∃ w, InNN Ω N w ∧ u =ᵐ[volume.restrict Ω] fun x => φ x * w x := by
  sorry

/-- Example 6.3 (the hypothesis `u ∈ W^{1,1}_loc` cannot be dropped). In `d = 1`,
`Ω = (-1,1)`, `u_n = n σ(x + 1/n) - n σ(x) ∈ 𝒩_2` converges in `L¹_loc` to the
Heaviside function, which is not a.e. equal to a continuous function. -/
theorem example_heaviside :
    let Ω : Set (Rd 1) := {x | -1 < x 0 ∧ x 0 < 1}
    -- index shifted by one so that the paper's `n ≥ 1` becomes `n + 1`
    let un : ℕ → Rd 1 → ℝ := fun n x =>
      ((n : ℝ) + 1) * relu (x 0 + 1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1) * relu (x 0)
    let u : Rd 1 → ℝ := fun x => if 0 < x 0 then 1 else 0
    (∀ n, InNN Ω 2 (un n)) ∧ TendstoL1loc Ω un u ∧ ¬ W11loc Ω u ∧
      ¬ ∃ g : Rd 1 → ℝ, Continuous g ∧ g =ᵐ[volume.restrict Ω] u := by
  sorry

/-- Example 6.4 (connectedness cannot be dropped). `Ω = (-1,0) ∪ (0,1)`,
`u_n = (n+1) σ(x + 1/n) - n σ(x)` converges in `L¹_loc(Ω)` to
`u = 1_{x>0}(x+1)`, which lies in `W^{1,∞}(Ω)` but in no `𝒩_M`. -/
theorem example_disconnected :
    let Ω : Set (Rd 1) := {x | 0 < |x 0| ∧ |x 0| < 1}
    -- paper's `(m+1) σ(x+1/m) - m σ(x)` with `m = n + 1`
    let un : ℕ → Rd 1 → ℝ := fun n x =>
      ((n : ℝ) + 2) * relu (x 0 + 1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1) * relu (x 0)
    let u : Rd 1 → ℝ := fun x => if 0 < x 0 then x 0 + 1 else 0
    TendstoL1loc Ω un u ∧ W11loc Ω u ∧ ∀ M, ¬ InNN Ω M u := by
  sorry

/-- Remark 5.2: `|x| = σ(x) + σ(-x)` lies in `𝒩_2` but not in `𝒩_1` on `(-1,1)`. -/
theorem abs_not_in_N1 :
    ¬ InNN {x : Rd 1 | -1 < x 0 ∧ x 0 < 1} 1 (fun x => |x 0|) := by
  sorry

end ReLUClosed
