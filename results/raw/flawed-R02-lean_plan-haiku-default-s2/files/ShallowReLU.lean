import Mathlib

/-!
# Formalisation skeleton: closedness of shallow ReLU networks (Theorem 1.1)

Statements only. Proofs are `sorry` unless marked `-- PROVED`.
Standard results not in Mathlib are stated as `axiom`s (section "Standard results").
Every other statement is a lemma that must be proved from the paper's argument.

Numbering follows the paper (Martinet–Bungert style proof, arXiv:2611.09887 as cited).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

namespace ShallowReLU

variable {d : ℕ}

/-! ## 1. Basic definitions -/

/-- The ambient space `ℝ^d`. -/
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation `σ(t) = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A pair `(w, b)`. It is a neuron `z_θ(x) = w·x + b` when `‖w‖ = 1`, and an
affine function `x ↦ v·x + q` when used as affine coefficients `ℓ = (v, q)`. -/
abbrev Par (d : ℕ) := Ed d × ℝ

/-- `z_θ(x) = w·x + b`, for `θ = (w, b)`. (Also evaluates affine coefficients.) -/
def zPar (θ : Par d) (x : Ed d) : ℝ := inner ℝ θ.1 x + θ.2

/-- Affine evaluation; same formula as `zPar`, named separately for readability. -/
def affEval (ℓ : Par d) (x : Ed d) : ℝ := zPar ℓ x

/-- Normalisation `|w| = 1` for neuron parameters. -/
def IsUnitPar (θ : Par d) : Prop := ‖θ.1‖ = 1

/-- `-θ = (-w, -b)`. -/
def negPar (θ : Par d) : Par d := (-θ.1, -θ.2)

/-- The hyperplane `H_θ = {z_θ = 0}`. -/
def hyp (θ : Par d) : Set (Ed d) := {x | zPar θ x = 0}

/-- `H_θ` meets `Ω`. -/
def Meets (Ω : Set (Ed d)) (θ : Par d) : Prop := ∃ x ∈ Ω, zPar θ x = 0

/-- A one-hidden-layer network with exactly `N` neurons (zero output weights allowed):
`x ↦ c + Σ_i a_i σ(w_i·x + b_i)` with `|w_i| = 1`. This is formula (1.1). -/
structure NetRep (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Par d
  c : ℝ
  unit : ∀ i, IsUnitPar (θ i)

/-- The function `x ↦ c + Σ_i a_i σ(z_{θ_i}(x))`. -/
def NetRep.fn {N : ℕ} (R : NetRep d N) (x : Ed d) : ℝ :=
  R.c + ∑ i, R.a i * relu (zPar (R.θ i) x)

/-- `NN_N(Ω)`: `u` agrees a.e. on `Ω` with a network of at most `N` neurons. -/
def InNN (Ω : Set (Ed d)) (N : ℕ) (u : Ed d → ℝ) : Prop :=
  ∃ R : NetRep d N, ∀ᵐ x ∂(volume.restrict Ω), u x = R.fn x

/-- `φ NN_N(Ω) = {φ v : v ∈ NN_N(Ω)}` (Corollary 6.2). -/
def InPhiNN (Ω : Set (Ed d)) (N : ℕ) (φ : Ed d → ℝ) (u : Ed d → ℝ) : Prop :=
  ∃ v : Ed d → ℝ, InNN Ω N v ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x

/-- Convergence in `L¹(S)` for a set `S`. -/
def TendstoL1 (S : Set (Ed d)) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ) : Prop :=
  Tendsto (fun n => ∫⁻ x in S, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Convergence in `L¹_loc(Ω)`: convergence in `L¹(K)` for every compact `K ⊆ Ω`. -/
def TendstoL1loc (Ω : Set (Ed d)) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ) : Prop :=
  ∀ K : Set (Ed d), IsCompact K → K ⊆ Ω → TendstoL1 K un u

/-- Smooth compactly supported test functions on `Ω`. -/
def TestFns (Ω : Set (Ed d)) : Set (Ed d → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- `G` is the weak gradient of `u` on `Ω`:
`∫ u ∂_v φ = - ∫ ⟨G, v⟩ φ` for all test functions `φ` and all directions `v`. -/
def IsWeakGrad (Ω : Set (Ed d)) (u : Ed d → ℝ) (G : Ed d → Ed d) : Prop :=
  ∀ φ ∈ TestFns Ω, ∀ v : Ed d,
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (G x) v * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW1ploc (Ω : Set (Ed d)) (u : Ed d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∃ G : Ed d → Ed d, LocallyIntegrableOn G Ω ∧ IsWeakGrad Ω u G

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
def IsW1p (Ω : Set (Ed d)) (p : ℝ≥0∞) (u : Ed d → ℝ) (G : Ed d → Ed d) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω) ∧ IsWeakGrad Ω u G

/-- Weak convergence `u_n ⇀ u` in `W^{1,p}(Ω)` for `1 ≤ p < ∞`, and weak-* convergence
for `p = ∞`. Concretely: `(u_n, ∇u_n) → (u, ∇u)` against all `(f, g) ∈ L^q × L^q(ℝ^d)`
with `q` the conjugate exponent (`q = 1` if `p = ∞`). This is the standard description of
the dual of `L^p × L^p(ℝ^d)`. -/
def WeakConvW1p (Ω : Set (Ed d)) (p : ℝ≥0∞) (un : ℕ → Ed d → ℝ) (Gn : ℕ → Ed d → Ed d)
    (u : Ed d → ℝ) (G : Ed d → Ed d) : Prop :=
  ∀ f : Ed d → ℝ, MemLp f p.conjExponent (volume.restrict Ω) →
  ∀ g : Ed d → Ed d, MemLp g p.conjExponent (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, (un n x * f x + inner ℝ (Gn n x) (g x)))
      atTop (𝓝 (∫ x in Ω, (u x * f x + inner ℝ (G x) (g x))))

/-- Locally Lipschitz on `Ω`. -/
def LocLipOn (Ω : Set (Ed d)) (φ : Ed d → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C : NNReal, LipschitzOnWith C φ U

/-- Cluster sum `v_{k,n}(x) = Σ_{i ∈ C_k} a_i σ(z_{θ'_i}(x))`. -/
def clusterSum {N L : ℕ} (a : Fin N → ℝ) (θ' : Fin N → Par d) (cls : Fin N → Option (Fin L))
    (k : Fin L) (x : Ed d) : ℝ :=
  ∑ i, if cls i = some k then a i * relu (zPar (θ' i) x) else 0

/-- Cluster coefficient `P_{k,n} = Σ_{i ∈ C_k} a_i z_{θ'_i} ∈ A`, as affine coefficients. -/
def clusterCoef {N L : ℕ} (a : Fin N → ℝ) (θ' : Fin N → Par d) (cls : Fin N → Option (Fin L))
    (k : Fin L) : Par d :=
  ∑ i, if cls i = some k then a i • θ' i else 0

/-- Sorted data after passing to a subsequence (the output of Proposition 3.1).
`S n` is the (already subsequenced) network sequence. -/
structure SortedDecomp (Ω : Set (Ed d)) (N : ℕ) (S : ℕ → NetRep d N) where
  /-- number of clusters `L` -/
  L : ℕ
  /-- `cls i = some k` iff neuron `i` belongs to cluster `C_k`; `none` for affine neurons -/
  cls : Fin N → Option (Fin L)
  /-- parameters after the sign changes `θ_{i,n} ↦ ±θ_{i,n}` -/
  θ' : ℕ → Fin N → Par d
  /-- affine part `ℓ_n` (coefficients) -/
  ℓ : ℕ → Par d
  /-- limiting cluster parameters `θ^{(k)}` -/
  θl : Fin L → Par d
  /-- each `θ'_{i,n}` is `±θ_{i,n}` -/
  sign : ∀ n i, θ' n i = (S n).θ i ∨ θ' n i = negPar ((S n).θ i)
  /-- every cluster is non-empty -/
  nonempty : ∀ k, ∃ i, cls i = some k
  /-- neurons in cluster `k` converge to `θ^{(k)}` -/
  conv : ∀ i k, cls i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θl k))
  /-- cluster limits are unit vectors -/
  unit : ∀ k, IsUnitPar (θl k)
  /-- distinct clusters have distinct hyperplanes: `θ^{(k)} ≠ ±θ^{(j)}` -/
  distinct : ∀ k j, k ≠ j → θl k ≠ θl j ∧ θl k ≠ negPar (θl j)
  /-- affine neurons have no zero in `Ω` -/
  affine_neurons : ∀ i, cls i = none → ∀ n, ∀ x ∈ Ω, zPar ((S n).θ i) x ≠ 0
  /-- the decomposition `u_n = Σ_k v_{k,n} + ℓ_n` on `Ω` (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω,
    (S n).fn x = ∑ k : Fin L, clusterSum (S n).a (θ' n) cls k x + affEval (ℓ n) x
  /-- for `k ∉ K`, the limiting hyperplane misses `Ω`, and `z_{θ^{(k)}} < 0` on `Ω` -/
  sign_outside : ∀ k, ¬ Meets Ω (θl k) → ∀ x ∈ Ω, zPar (θl k) x < 0
  /-- Prop 3.1(i): `v_{k,n} = 0` on each compact `D ⊆ Ω` for large `n`, if `k ∉ K` -/
  vanish_outside : ∀ k, ¬ Meets Ω (θl k) → ∀ D : Set (Ed d), IsCompact D → D ⊆ Ω →
    ∀ᶠ n in atTop, ∀ x ∈ D, clusterSum (S n).a (θ' n) cls k x = 0
  /-- Prop 3.1(ii): if `|K| = N` then the affine parts are constant -/
  const_of_full : Nat.card {k : Fin L // Meets Ω (θl k)} = N → ∀ n, (ℓ n).1 = 0

/-! ## 2. Standard results not in Mathlib (stated as axioms) -/

/-- Rellich–Kondrachov (L¹ version) on a ball: a sequence bounded in `W^{1,1}(B)` that
converges weakly converges strongly in `L¹(B)`. Equivalently, `W^{1,1}(B) ↪ L¹(B)` is compact. -/
axiom rellich_L1_ball (x0 : Ed d) (r : ℝ) (hr : 0 < r) (un : ℕ → Ed d → ℝ)
    (Gn : ℕ → Ed d → Ed d) (u : Ed d → ℝ) (G : Ed d → Ed d)
    (hn : ∀ n, IsW1p (Metric.ball x0 r) 1 (un n) (Gn n)) (hu : IsW1p (Metric.ball x0 r) 1 u G)
    (hw : WeakConvW1p (Metric.ball x0 r) 1 un Gn u G) :
    TendstoL1 (Metric.ball x0 r) un u

/-- Gauss–Green (divergence theorem) for a half-space and a `C¹_c` function `G`:
`∫_{z>0} ∂_w G = - ∫_{H} G dH^{d-1}`, where `w` is the unit normal of `θ = (w, b)`. -/
axiom gauss_green_halfspace (θ : Par d) (hθ : IsUnitPar θ) (G : Ed d → ℝ)
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    ∫ x in {x | 0 < zPar θ x}, fderiv ℝ G x θ.1 = -∫ x in hyp θ, G x ∂μH[(d : ℝ) - 1]

/-- Bounded sequences in `W^{1,p}(Ω)`, `1 < p ≤ ∞`, have weakly (weak-*) convergent
subsequences with limit in `W^{1,p}(Ω)`. This follows from reflexivity of `L^p` for
`1 < p < ∞`, and from Banach–Alaoglu (separable predual) for `p = ∞`. -/
axiom weak_compactness_W1p (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp1 : 1 < p) (un : ℕ → Ed d → ℝ) (Gn : ℕ → Ed d → Ed d) (M : ℝ≥0∞)
    (hn : ∀ n, IsW1p Ω p (un n) (Gn n))
    (hM : ∀ n, eLpNorm (un n) p (volume.restrict Ω) + eLpNorm (Gn n) p (volume.restrict Ω) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (u : Ed d → ℝ) (G : Ed d → Ed d),
      IsW1p Ω p u G ∧ WeakConvW1p Ω p (un ∘ φ) (Gn ∘ φ) u G

/-! ## 3. Section 2: preliminaries (proved or to be proved) -/

/-- (2.1) `σ(t) = σ(-t) + t`. -/
theorem relu_neg_identity (t : ℝ) : relu t = relu (-t) + t := by
  -- PROVED in plan (elementary case split on the sign of t)
  unfold relu
  rcases le_total t 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

/-- (2.2) On a bounded `Ω`, every non-constant affine function is one neuron plus a constant. -/
theorem affine_is_one_neuron (Ω : Set (Ed d)) (hΩ : Bornology.IsBounded Ω)
    (v : Ed d) (q : ℝ) (hv : v ≠ 0) :
    ∃ (a : ℝ) (θ : Par d) (c : ℝ), IsUnitPar θ ∧
      ∀ x ∈ Ω, affEval (v, q) x = a * relu (zPar θ x) + c := by
  sorry

/-- Lemma 2.1: `L¹(K)`-convergence of affine functions on a compact set with non-empty
interior forces coefficientwise convergence, and the limit equals `g` a.e. on `K`. -/
theorem affine_conv_of_L1 (K : Set (Ed d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Par d) (g : Ed d → ℝ)
    (hconv : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |affEval (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ ℓ0 : Par d, Tendsto ℓ atTop (𝓝 ℓ0) ∧ ∀ᵐ x ∂(volume.restrict K), g x = affEval ℓ0 x := by
  sorry

/-- Lemma 2.2: if `q·1_{z_θ > 0}` is in `W^{1,1}(B)` on a ball `B` meeting `H_θ`, then
`q = A z_θ`. Uses `gauss_green_halfspace`. -/
theorem halfspace_affine_is_multiple (x0 : Ed d) (r : ℝ) (hr : 0 < r) (θ : Par d)
    (hθ : IsUnitPar θ) (hmeet : (hyp θ ∩ Metric.ball x0 r).Nonempty) (q : Par d)
    (hW : ∃ G : Ed d → Ed d,
      IsW1p (Metric.ball x0 r) 1 (fun x => if 0 < zPar θ x then affEval q x else 0) G) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## 4. Section 3: sorting the neurons -/

/-- Proposition 3.1. Along a subsequence, the neurons split into clusters whose hyperplanes
converge, plus affine neurons, and `u_n` decomposes as `Σ_k v_{k,n} + ℓ_n` on `Ω`.
Uses connectedness of `Ω` (constant sign of `z` on `Ω` when `H ∩ Ω = ∅`). -/
theorem sort_neurons (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (R : ℕ → NetRep d N) (u : Ed d → ℝ)
    (hu : TendstoL1loc Ω (fun n => (R n).fn) u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoL1loc Ω (fun n => (R (φ n)).fn) u ∧
      Nonempty (SortedDecomp Ω N (fun n => R (φ n))) := by
  sorry

/-! ## 5. Section 4: the affine function produced by a cluster -/

/-- Proposition 4.1. For a meeting cluster `k`, the cluster coefficients converge to
`A_k θ^{(k)}` for some `A_k ∈ ℝ`. Uses `u ∈ W^{1,1}_loc` through Lemma 2.2. -/
theorem cluster_limit (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (S : ℕ → NetRep d N) (u : Ed d → ℝ)
    (hu : TendstoL1loc Ω (fun n => (S n).fn) u) (hW : IsW1ploc Ω u)
    (D : SortedDecomp Ω N S) (k : Fin D.L) (hk : Meets Ω (D.θl k)) :
    ∃ A : ℝ, Tendsto (fun n => clusterCoef (S n).a (D.θ' n) D.cls k) atTop
      (𝓝 (A • D.θl k)) := by
  sorry

/-! ## 6. Section 5: the proof of Theorem 1.1 -/

/-- Proposition 5.1. The affine parts converge to some `ℓ0`, and `u = Σ_k A_k σ(z_k) + ℓ0`
a.e. on `Ω`. -/
theorem affine_part_limit (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (S : ℕ → NetRep d N) (u : Ed d → ℝ)
    (hu : TendstoL1loc Ω (fun n => (S n).fn) u) (hW : IsW1ploc Ω u)
    (D : SortedDecomp Ω N S) (A : Fin D.L → ℝ)
    (hA : ∀ k, Meets Ω (D.θl k) →
      Tendsto (fun n => clusterCoef (S n).a (D.θ' n) D.cls k) atTop (𝓝 (A k • D.θl k))) :
    ∃ ℓ0 : Par d, Tendsto D.ℓ atTop (𝓝 ℓ0) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k, A k * relu (zPar (D.θl k) x) + affEval ℓ0 x := by
  sorry

/-- Theorem 1.1, first statement (`L¹_loc` version). -/
theorem thm_1_1_L1loc (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (hn : ∀ n, InNN Ω N (un n)) (hu : TendstoL1loc Ω un u) (hW : IsW1ploc Ω u) :
    InNN Ω N u := by
  sorry

/-- Theorem 1.1, second statement: weak convergence in `W^{1,p}(Ω)`, `1 ≤ p ≤ ∞`, implies
`L¹_loc` convergence; then the first statement applies. -/
theorem weak_W1p_to_L1loc (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Ed d → ℝ) (Gn : ℕ → Ed d → Ed d) (u : Ed d → ℝ) (G : Ed d → Ed d)
    (hn : ∀ n, IsW1p Ω p (un n) (Gn n)) (hu : IsW1p Ω p u G)
    (hw : WeakConvW1p Ω p un Gn u G) :
    TendstoL1loc Ω un u := by
  -- Plan: weak-W^{1,p}(Ω) ⇒ weak-W^{1,1}(B) on each ball B with closure in Ω
  -- (restriction is bounded; for p = ∞ weak-* ⇒ weak in L¹ on bounded sets);
  -- apply `rellich_L1_ball`; cover each compact K ⊆ Ω by finitely many balls.
  sorry

theorem thm_1_1 (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (Gn : ℕ → Ed d → Ed d) (G : Ed d → Ed d)
    (hn : ∀ n, InNN Ω N (un n)) (hGn : ∀ n, IsW1p Ω p (un n) (Gn n))
    (hu : IsW1p Ω p u G) (hw : WeakConvW1p Ω p un Gn u G) :
    InNN Ω N u :=
  thm_1_1_L1loc Ω hΩo hΩc hΩb N un u hn (weak_W1p_to_L1loc Ω hΩo p hp un Gn u G hGn hu hw)
    (by sorry) -- W^{1,p} ⊂ W^{1,1}_loc: MemLp.locallyIntegrable + restriction of weak gradient

/-! ## 7. Section 6: consequences -/

/-- A network is in `W^{1,p}(Ω)` for bounded `Ω` (Lipschitz with a.e. gradient). -/
theorem network_is_W1p (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (N : ℕ) (R : NetRep d N) :
    ∃ G : Ed d → Ed d, IsW1p Ω p R.fn G := by
  sorry

/-- Corollary 6.1: existence of minimisers of coercive, weakly sequentially lsc energies
over `NN_N(Ω)`, `1 < p ≤ ∞`. -/
theorem minimiser_exists (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (p : ℝ≥0∞) (hp1 : 1 < p) (N : ℕ)
    (E : (Ed d → ℝ) → EReal)
    (hE_out : ∀ u, (¬ ∃ G, IsW1p Ω p u G) → E u = ⊤)
    (hcoer : ∀ M : EReal, ∃ C : ℝ≥0∞, ∀ u G, IsW1p Ω p u G → E u ≤ M →
      eLpNorm u p (volume.restrict Ω) + eLpNorm G p (volume.restrict Ω) ≤ C)
    (hlsc : ∀ (un : ℕ → Ed d → ℝ) (Gn : ℕ → Ed d → Ed d) (u : Ed d → ℝ) (G : Ed d → Ed d),
      (∀ n, IsW1p Ω p (un n) (Gn n)) → IsW1p Ω p u G → WeakConvW1p Ω p un Gn u G →
      E u ≤ liminf (fun n => E (un n)) atTop) :
    ∃ u0 : Ed d → ℝ, InNN Ω N u0 ∧ ∀ v : Ed d → ℝ, InNN Ω N v → E u0 ≤ E v := by
  sorry

/-- Corollary 6.2: multiplying by a locally Lipschitz positive weight. -/
theorem weighted_closed (Ω : Set (Ed d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (φ : Ed d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφlip : LocLipOn Ω φ) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (hn : ∀ n, InPhiNN Ω N φ (un n)) (hu : TendstoL1loc Ω un u) (hW : IsW1ploc Ω u) :
    InPhiNN Ω N φ u := by
  sorry

end ShallowReLU
