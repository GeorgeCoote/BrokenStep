/-
Formalisation plan for Theorem 1.1 of
  "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

This file contains STATEMENTS ONLY.  Every `theorem` / `lemma` has a `sorry` proof
(the proof outline is in the comment above it, and in PLAN.md).  The only `axiom`s are
standard results from the literature that are not in Mathlib and are not proved in the paper:
  * `rellich_ball`            Rellich–Kondrachov for W^{1,1} of a ball
  * `weak_compactness_W1p`    bounded sequences in W^{1,p}(Ω) have weakly (weak-*) convergent subsequences
  * `lipschitz_hasWeakGrad`   Lipschitz functions have weak gradient = a.e. gradient (Rademacher + IBP)
  * `weakgrad_mul_locLip`     product rule: locally Lipschitz multiplier preserves W^{1,1}_loc
-/
import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

noncomputable section

namespace ShallowReLU

/-! ## 0. Ambient space and basic objects (paper §1–2) -/

/-- The ambient space ℝ^d. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- ReLU activation `σ(t) = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- `z_p(x) = w·x + b` for `p = (w, b) ∈ ℝ^d × ℝ`.  The same formula is used for affine
functions `x ↦ v·x + q`, which are parametrised by `(v, q)`; this keeps `A ≅ ℝ^d × ℝ`
(paper §2, "coefficientwise" convergence is convergence in `ℝ^d × ℝ`). -/
def zf (p : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ p.1 x + p.2

/-- Unit-normal parametrisation `|w| = 1` (paper (1.1)). -/
def IsUnitParam (p : Rd d × ℝ) : Prop := ‖p.1‖ = 1

/-- The hyperplane `H_θ = {z_θ = 0}` (paper §2). -/
def hyp (p : Rd d × ℝ) : Set (Rd d) := {x | zf p x = 0}

/-- `A`: the space of affine functions `x ↦ v·x + q` (paper §2). -/
def IsAffine (f : Rd d → ℝ) : Prop := ∃ p : Rd d × ℝ, ∀ x, f x = zf p x

/-- The network formula (1.1) with `N` neurons, parameters `a`, `θ = (w,b)` and bias `c`. -/
def netFun (N : ℕ) (a : Fin N → ℝ) (θ : Fin N → Rd d × ℝ) (c : ℝ) (x : Rd d) : ℝ :=
  ∑ i, a i * relu (zf (θ i) x) + c

/-- `u ∈ 𝒩_N` on `Ω`: `u` agrees a.e. on `Ω` with a network of width ≤ N (paper (1.1)). -/
def InNet (Ω : Set (Rd d)) (N : ℕ) (u : Rd d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Rd d × ℝ) (c : ℝ),
    (∀ i, IsUnitParam (θ i)) ∧ u =ᵐ[volume.restrict Ω] netFun N a θ c

/-- `φ 𝒩_N = {φ v : v ∈ 𝒩_N}` (Corollary 6.2). -/
def InMulNet (Ω : Set (Rd d)) (N : ℕ) (φ : Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∃ w : Rd d → ℝ, InNet Ω N w ∧ u =ᵐ[volume.restrict Ω] fun x => φ x * w x

/-- `un → u` in `L¹_loc(Ω)`: for every compact `K ⊆ Ω`, `∫_K |un − u| → 0`. -/
def TendstoL1loc (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- Test functions `C_c^∞(Ω)`. -/
def IsTestFun (Ω : Set (Rd d)) (φ : Rd d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `G` is the weak gradient of `u` on the open set `Ω`:
`u, |G| ∈ L¹_loc(Ω)` and `∫ u ∂_m φ = −∫ (G·m) φ` for all test functions `φ` and `m ∈ ℝ^d`. -/
def HasWeakGrad (Ω : Set (Rd d)) (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn (fun x => ‖G x‖) Ω ∧
  ∀ φ : Rd d → ℝ, IsTestFun Ω φ → ∀ m : Rd d,
    ∫ x, u x * fderiv ℝ φ x m = - ∫ x, inner ℝ (G x) m * φ x

/-- `u ∈ W^{1,1}(Ω)`: weak gradient with `u, |G| ∈ L¹(Ω)` (used for balls, paper Lemma 2.2). -/
def W11 (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  ∃ G, HasWeakGrad Ω u G ∧ Integrable u (volume.restrict Ω) ∧
    Integrable (fun x => ‖G x‖) (volume.restrict Ω)

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
def IsW1pWith (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  HasWeakGrad Ω u G ∧ MemLp u p (volume.restrict Ω) ∧
    MemLp (fun x => ‖G x‖) p (volume.restrict Ω)

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def W11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop := ∃ G, HasWeakGrad Ω u G

/-- `u ∈ W^{1,p}(Ω)`. -/
def W1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) : Prop := ∃ G, IsW1pWith Ω p u G

/-- Weak convergence `un ⇀ u` in `W^{1,p}(Ω)` (weak-∗ if `p = ∞`), with weak gradients
`Gn ⇀ G`, encoded by duality with `L^q × L^q`, `p⁻¹ + q⁻¹ = 1`.  Boundedness is included
(it follows from the uniform boundedness principle, but is harmless to assume). -/
def WeakW1pConv (Ω : Set (Rd d)) (p q : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d)
    (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  (∀ n, IsW1pWith Ω p (un n) (Gn n)) ∧ IsW1pWith Ω p u G ∧
  (∃ C : ℝ, ∀ n, eLpNorm (un n) p (volume.restrict Ω) +
      eLpNorm (fun x => ‖Gn n x‖) p (volume.restrict Ω) ≤ ENNReal.ofReal C) ∧
  ∀ (φ : Rd d → ℝ) (ψ : Rd d → Rd d),
    MemLp φ q (volume.restrict Ω) → MemLp (fun x => ‖ψ x‖) q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, (un n x * φ x + inner ℝ (Gn n x) (ψ x))) atTop
      (𝓝 (∫ x in Ω, (u x * φ x + inner ℝ (G x) (ψ x))))

/-- Bounded subsets of `W^{1,p}(Ω)`. -/
def BoundedInW1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (S : Set (Rd d → ℝ)) : Prop :=
  ∃ C : ℝ, ∀ v ∈ S, ∃ G, IsW1pWith Ω p v G ∧
    eLpNorm v p (volume.restrict Ω) + eLpNorm (fun x => ‖G x‖) p (volume.restrict Ω) ≤
      ENNReal.ofReal C

/-- `φ : Ω → ℝ` is locally Lipschitz on `Ω`. -/
def LocLipOn (Ω : Set (Rd d)) (g : Rd d → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ r > 0, ∃ C : NNReal, Metric.ball x r ⊆ Ω ∧ LipschitzOnWith C g (Metric.ball x r)

/-! ## 0'. Standard results from the literature (axioms, NOT proved in the paper) -/

/-- Rellich–Kondrachov: a sequence bounded in `W^{1,1}(B)` of a ball `B` has a subsequence
converging in `L¹(B)`.  Standard (e.g. Evans, §5.6.2; Ambrosio–Fusco–Pallara). -/
axiom rellich_ball (c : Rd d) (r : ℝ) (hr : 0 < r) (fn : ℕ → Rd d → ℝ)
    (Gn : ℕ → Rd d → Rd d) (hfn : ∀ n, HasWeakGrad (Metric.ball c r) (fn n) (Gn n))
    (hbdd : ∃ C : ℝ, ∀ n, ∫⁻ x in Metric.ball c r, ‖fn n x‖ₑ +
      ∫⁻ x in Metric.ball c r, ‖Gn n x‖ₑ ≤ ENNReal.ofReal C) :
    ∃ (ψ : ℕ → ℕ) (v : Rd d → ℝ), StrictMono ψ ∧
      Tendsto (fun n => ∫⁻ x in Metric.ball c r, ‖fn (ψ n) x - v x‖ₑ) atTop (𝓝 0)

/-- Weak (weak-∗ for `p = ∞`) sequential compactness of bounded sets in `W^{1,p}(Ω)`,
`1 < p ≤ ∞`, `Ω` bounded open.  Standard: reflexivity for `p < ∞`; for `p = ∞`, `L^∞` is the dual of
the separable `L¹`.  Used only in Corollary 6.1. -/
axiom weak_compactness_W1p (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d)
    (hun : ∀ n, IsW1pWith Ω p (un n) (Gn n))
    (hC : ∃ C : ℝ, ∀ n, eLpNorm (un n) p (volume.restrict Ω) +
      eLpNorm (fun x => ‖Gn n x‖) p (volume.restrict Ω) ≤ ENNReal.ofReal C) :
    ∃ (ψ : ℕ → ℕ) (u : Rd d → ℝ) (G : Rd d → Rd d), StrictMono ψ ∧
      WeakW1pConv Ω p q (fun n => un (ψ n)) (fun n => Gn (ψ n)) u G

/-- A Lipschitz function on an open set has a weak gradient, equal a.e. to its classical gradient,
and bounded by its Lipschitz constant.  Standard (Rademacher's theorem, which Mathlib has as
`LipschitzWith.ae_differentiableAt`, plus integration by parts for Lipschitz functions). -/
axiom lipschitz_hasWeakGrad (f : Rd d → ℝ) (C : NNReal) (hf : LipschitzWith C f)
    (Ω : Set (Rd d)) (hΩ : IsOpen Ω) :
    ∃ G : Rd d → Rd d, HasWeakGrad Ω f G ∧ ∀ᵐ x ∂(volume : Measure (Rd d)), ‖G x‖ ≤ C

/-- Product rule: multiplying `u ∈ W^{1,1}_loc(Ω)` by a locally Lipschitz `g` gives an element of
`W^{1,1}_loc(Ω)`.  Standard. Used only in Corollary 6.2. -/
axiom weakgrad_mul_locLip (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (u g : Rd d → ℝ)
    (hu : W11loc Ω u) (hg : LocLipOn Ω g) : W11loc Ω (fun x => g x * u x)

/-! ## 1. Elementary facts (paper §2) -/

/-- (2.1): `a σ(t) = a σ(−t) + a t`. -/
lemma relu_sigma_identity (a t : ℝ) : a * relu t = a * relu (-t) + a * t := by
  sorry

/-- Two unit-normal parameters give the same hyperplane iff they agree up to sign (§2). -/
lemma hyp_eq_iff {p q : Rd d × ℝ} (hp : IsUnitParam p) (hq : IsUnitParam q) :
    hyp p = hyp q ↔ q = p ∨ q = -p := by
  sorry

/-- (2.2): on a bounded `Ω`, every affine function is a single neuron plus a constant. -/
lemma affine_as_neuron (Ω : Set (Rd d)) (hΩb : Bornology.IsBounded Ω) (p : Rd d × ℝ) :
    ∃ (a : ℝ) (θ : Rd d × ℝ) (c : ℝ), IsUnitParam θ ∧ ∀ x ∈ Ω, zf p x = a * relu (zf θ x) + c := by
  sorry

/-- Lemma 2.1 (finite-dimensional convergence of affine functions).
Proof outline: `∫_K |·|` is a norm on the finite-dimensional space `A` (an affine function vanishing a.e.
on a set with interior vanishes identically), so Cauchy sequences converge. -/
lemma lemma_2_1 {K : Set (Rd d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Rd d × ℝ) (g : Rd d → ℝ)
    (hg : Tendsto (fun n => ∫⁻ x in K, ‖zf (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ p : Rd d × ℝ, Tendsto ℓ atTop (𝓝 p) ∧ ∀ᵐ x ∂(volume.restrict K), g x = zf p x := by
  sorry

/-- Lemma 2.2: if `q·1{z_θ > 0}` is in `W^{1,1}(B)` for an open ball `B` meeting `H_θ`, then
`q = A·z_θ` for some `A ∈ ℝ`.
Proof outline: test the weak derivative identity with `ψ(x)·χ(m z_θ(x))`; the boundary term
`∫_{H_θ} q ψ` is the limit of a quantity tending to 0 by dominated convergence, so `q = 0` on
`H_θ ∩ B`, a non-empty relatively open subset of `H_θ`; so the affine function `q` vanishes on all
of `H_θ`, hence is a multiple of `z_θ`. -/
lemma lemma_2_2 (B : Set (Rd d)) (hB : IsOpen B) (θ : Rd d × ℝ) (hθ : IsUnitParam θ)
    (hBH : (hyp θ ∩ B).Nonempty) (q : Rd d × ℝ)
    (hW : W11 B (fun x => if 0 < zf θ x then zf q x else 0)) :
    ∃ A : ℝ, ∀ x, zf q x = A * zf θ x := by
  sorry

/-! ## 2. Restriction and transfer lemmas used repeatedly -/

/-- Weak gradients restrict to open subsets. -/
lemma HasWeakGrad.mono {Ω B : Set (Rd d)} (hB : B ⊆ Ω) {u : Rd d → ℝ} {G : Rd d → Rd d}
    (h : HasWeakGrad Ω u G) : HasWeakGrad B u G := by
  sorry

/-- `W^{1,1}_loc(Ω)` restricted to a ball with closure in `Ω` is `W^{1,1}(B)`. -/
lemma W11_of_ball {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {c : Rd d} {r : ℝ}
    (hc : closure (Metric.ball c r) ⊆ Ω) {u : Rd d → ℝ} (hu : W11loc Ω u) :
    W11 (Metric.ball c r) u := by
  sorry

/-- Networks are Lipschitz, hence in `W^{1,∞}(Ω)` for open `Ω` (Ω bounded not needed). -/
lemma InNet.W1inf {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {N : ℕ} {u : Rd d → ℝ} (hu : InNet Ω N u)
    (hΩb : Bornology.IsBounded Ω) : ∃ G, IsW1pWith Ω ∞ u G := by
  sorry

/-- Representatives: convergence in `L¹_loc` is unchanged by changing the `un` on a null set. -/
lemma tendstoL1loc_congr {Ω : Set (Rd d)} {un vn : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (h : ∀ n, un n =ᵐ[volume.restrict Ω] vn n) (hc : TendstoL1loc Ω un u) :
    TendstoL1loc Ω vn u := by
  sorry

/-- Weak convergence in `W^{1,p}` (p ≥ 1) of balls implies strong `L¹(B)` convergence for balls
`B` with closure in `Ω`.  Proof: by `rellich_ball`, every subsequence has a further subsequence
converging in `L¹(B)` to some `v`; testing with `φ = 1_B` and the weak convergence identifies
`v = u` a.e. on `B`; apply `tendsto_of_subseq_tendsto`. -/
lemma weak_to_strong_ball {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (p q : ℝ≥0∞) (hp : 1 ≤ p)
    (hpq : p⁻¹ + q⁻¹ = 1) {un : ℕ → Rd d → ℝ} {Gn : ℕ → Rd d → Rd d} {u : Rd d → ℝ}
    {G : Rd d → Rd d} (hw : WeakW1pConv Ω p q un Gn u G) {c : Rd d} {r : ℝ} (hr : 0 < r)
    (hc : closure (Metric.ball c r) ⊆ Ω) :
    Tendsto (fun n => ∫⁻ x in Metric.ball c r, ‖un n x - u x‖ₑ) atTop (𝓝 0) := by
  sorry

/-- From weak convergence on all balls with closure in `Ω` to `L¹_loc(Ω)` convergence
(cover a compact set by finitely many such balls). -/
lemma tendstoL1loc_of_balls {Ω : Set (Rd d)} (hΩ : IsOpen Ω) {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (h : ∀ c r, 0 < r → closure (Metric.ball c r) ⊆ Ω →
      Tendsto (fun n => ∫⁻ x in Metric.ball c r, ‖un n x - u x‖ₑ) atTop (𝓝 0)) :
    TendstoL1loc Ω un u := by
  sorry

/-! ## 3. Sorting the neurons (paper §3) -/

/-- `v_{k,n} = ∑_{i ∈ C_k} a_i σ(z_i)`. -/
def clusterVal {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Rd d × ℝ) (C : Finset (Fin N))
    (x : Rd d) : ℝ :=
  ∑ i ∈ C, a i * relu (zf (θ i) x)

/-- `P_{k,n} = ∑_{i ∈ C_k} a_i z_i ∈ A` (4.1), as a parameter `(∑ a_i w_i, ∑ a_i b_i)`. -/
def clusterAff {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Rd d × ℝ) (C : Finset (Fin N)) :
    Rd d × ℝ :=
  ∑ i ∈ C, a i • θ i

open Classical in
/-- The index set `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` of active clusters (Prop 3.1). -/
def activeSet (Ω : Set (Rd d)) {L : ℕ} (θs : Fin L → Rd d × ℝ) : Finset (Fin L) :=
  Finset.univ.filter (fun k => ∃ x ∈ Ω, x ∈ hyp (θs k))

/-- The data produced by Proposition 3.1 (after passing to a subsequence `φ`), for a sequence
`un(n) = ∑_{i<N} a_{n,i} σ(z_{θ_{n,i}}) + c_n` on `Ω`. -/
structure SortedDecomp (Ω : Set (Rd d)) (N : ℕ) (un : ℕ → Rd d → ℝ)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Rd d × ℝ) (c : ℕ → ℝ) where
  /-- the subsequence -/
  φ : ℕ → ℕ
  φ_strictMono : StrictMono φ
  /-- number of clusters `L ≤ N` -/
  L : ℕ
  L_le : L ≤ N
  /-- disjoint non-empty clusters of neuron indices -/
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k j, k ≠ j → Disjoint (C k) (C j)
  /-- limiting parameters θ(k) and their pairwise distinct hyperplanes -/
  θs : Fin L → Rd d × ℝ
  θs_unit : ∀ k, IsUnitParam (θs k)
  hyp_ne : ∀ k j, k ≠ j → hyp (θs k) ≠ hyp (θs j)
  /-- the rewritten parameters: `θ' = ±θ`, and `a' = a` (the sign change `σ(z) = σ(−z) + z`
  moves the linear term into the affine remainder) -/
  a' : ℕ → Fin N → ℝ
  θ' : ℕ → Fin N → Rd d × ℝ
  θ'_unit : ∀ n i, IsUnitParam (θ' n i)
  θ'_sign : ∀ n i, θ' n i = θ (φ n) i ∨ θ' n i = -θ (φ n) i
  a'_eq : ∀ n i, a' n i = a (φ n) i
  /-- affine remainder `ℓ_n` (parametrised by `ℝ^d × ℝ`); it absorbs the constant `c_n`, the
  sign-change linear terms and all neurons whose hyperplane misses Ω -/
  ℓ : ℕ → Rd d × ℝ
  /-- equation (3.2) on Ω -/
  rep : ∀ n, ∀ x ∈ Ω,
    un (φ n) x = ∑ k, clusterVal (a' n) (θ' n) (C k) x + zf (ℓ n) x
  /-- `θ_{i,n} → θ(k)` for `i ∈ C_k` -/
  cluster_conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θs k))
  /-- Prop 3.1 (i): inactive clusters vanish on compacts of Ω for large n -/
  inactive_vanish : ∀ k, k ∉ activeSet Ω θs → ∀ D, D ⊆ Ω → IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, clusterVal (a' n) (θ' n) (C k) x = 0
  /-- Prop 3.1 (ii): if all N clusters are active, the affine remainders are constant -/
  remainder_const : (activeSet Ω θs).card = N → ∀ n, (ℓ n).1 = 0

/-- Proposition 3.1 (sorting the neurons).  Proof outline: (1) pass to a subsequence so that
each neuron's hyperplane either meets Ω for all n or misses Ω for all n; affine-on-Ω neurons go into
`ℓ_n` (connectedness of Ω gives constant sign); (2) boundedness of `(w,b)` (since `|b| ≤ ρ` when the
hyperplane meets Ω, `ρ = sup_Ω |x|`) and compactness of the unit sphere give limits; (3) group by
`θ_i = ±θ_j` (`hyp_eq_iff`) and flip signs using (2.1); (4) inactive clusters are uniformly
small on compacts of Ω since `z_{i,n} → z_{θ(k)}` uniformly on Ω; (5) if all N clusters are active,
each cluster has one element, so `ℓ_n` is constant. -/
theorem sorting_neurons (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (un : ℕ → Rd d → ℝ) (a : ℕ → Fin N → ℝ)
    (θ : ℕ → Fin N → Rd d × ℝ) (c : ℕ → ℝ) (hθ : ∀ n i, IsUnitParam (θ n i))
    (hrep : ∀ n, ∀ x ∈ Ω, un n x = netFun N (a n) (θ n) (c n) x) :
    Nonempty (SortedDecomp Ω N un a θ c) := by
  sorry

/-! ## 4. The affine function produced by a cluster (paper §4) -/

/-- Hyperplane point: for active `k` there is `x₀ ∈ H_k ∩ Ω` not on any other `H_j`, and a ball
`B ∋ x₀` with `closure B ⊆ Ω` meeting no other hyperplane.  Proof: hyperplanes of distinct
parameters are distinct affine subspaces, so their pairwise intersections are null in `H_k`. -/
lemma local_ball_near_hyperplane {Ω : Set (Rd d)} (hΩo : IsOpen Ω) {L : ℕ}
    (θs : Fin L → Rd d × ℝ) (hθs : ∀ k, IsUnitParam (θs k))
    (hne : ∀ k j, k ≠ j → hyp (θs k) ≠ hyp (θs j)) (k : Fin L)
    (hk : (hyp (θs k) ∩ Ω).Nonempty) :
    ∃ (x₀ : Rd d) (r : ℝ), 0 < r ∧ closure (Metric.ball x₀ r) ⊆ Ω ∧
      (∀ j, j ≠ k → Disjoint (Metric.ball x₀ r) (hyp (θs j))) ∧
      (hyp (θs k) ∩ Metric.ball x₀ r).Nonempty := by
  sorry

/-- Equation (4.2): on the ball `B` of `local_ball_near_hyperplane`, for large `n` we have
`u_n = m_n` on the negative side of `H_k` (all `z_{i,n}, i ∈ C_k` negative there) and
`u = m + q 1{z_k > 0}` a.e. on `B`.
Proof: on the negative side, `u_n = m_n` and Lemma 2.1 gives `m_n → m`; on the positive side,
`P_{k,n} = u_n − m_n → u − m` in `L¹` and Lemma 2.1 gives `P_{k,n} → q`. -/
lemma local_form_on_ball {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {N : ℕ} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ}
    (S : SortedDecomp Ω N un a θ c) {u : Rd d → ℝ} (hu : W11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => un (S.φ n)) u) {k : Fin S.L}
    {x₀ : Rd d} {r : ℝ} (hr : 0 < r) (hcl : closure (Metric.ball x₀ r) ⊆ Ω)
    (hdisj : ∀ j, j ≠ k → Disjoint (Metric.ball x₀ r) (hyp (S.θs j)))
    (hne : (hyp (S.θs k) ∩ Metric.ball x₀ r).Nonempty) :
    ∃ m q : Rd d × ℝ,
      u =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun x => zf m x + (if 0 < zf (S.θs k) x then zf q x else 0) := by
  sorry

/-- Proposition 4.1: the cluster `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` converges in `A` to
`A_k · z_{θ(k)}` for some `A_k ∈ ℝ`, for every active cluster `k`.
Proof: `local_form_on_ball` and `lemma_2_2` (applied to `q·1{z_k>0} ∈ W^{1,1}(B)`, which holds since
`closure B ⊆ Ω` and `W11_of_ball`). -/
theorem cluster_affine_limit {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {N : ℕ} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ}
    (S : SortedDecomp Ω N un a θ c) {u : Rd d → ℝ} (hu : W11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => un (S.φ n)) u) (k : Fin S.L)
    (hk : k ∈ activeSet Ω S.θs) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff (S.a' n) (S.θ' n) (S.C k)) atTop (𝓝 (A • S.θs k)) := by
  sorry

/-! ## 5. Passing to the limit (paper §5) -/

/-- (5.2): on `D_ε = {x ∈ D : |z_k(x)| ≥ ε for all active k}`, the cluster `v_{k,n}` converges
uniformly to `A_k σ(z_k)`.  Proof: for large n all `z_{i,n}, i∈C_k`, have the sign of `z_k` on `D_ε`,
so `v_{k,n} ∈ {P_{k,n}, 0}` there, and `P_{k,n} → A_k z_k` uniformly on `D`. -/
lemma cluster_uniform_conv {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ}
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ}
    (S : SortedDecomp Ω N un a θ c) (k : Fin S.L) (A : ℝ)
    (hA : Tendsto (fun n => clusterAff (S.a' n) (S.θ' n) (S.C k)) atTop (𝓝 (A • S.θs k)))
    (D : Set (Rd d)) (hDΩ : D ⊆ Ω) (hD : IsCompact D) (ε : ℝ) (hε : 0 < ε) :
    TendstoUniformlyOn (fun n x => clusterVal (S.a' n) (S.θ' n) (S.C k) x)
      (fun x => A * relu (zf (S.θs k) x)) atTop
      {x | x ∈ D ∧ ∀ j ∈ activeSet Ω S.θs, ε ≤ |zf (S.θs j) x|} := by
  sorry

/-- Hyperplanes are Lebesgue-null (Mathlib: `MeasureTheory.Measure.addHaar_affineSubspace`). -/
lemma hyp_volume_zero (p : Rd d × ℝ) (hp : IsUnitParam p) : volume (hyp p) = 0 := by
  sorry

/-- The `D_ε` of (5.2) exhausts `D` up to a null set (as `ε → 0`), and has non-empty interior
for small `ε` whenever `D` has non-empty interior: the interior of `D` is open of positive measure,
hence not covered by the finitely many null hyperplanes. -/
lemma exists_eps_interior {Ω : Set (Rd d)} {L : ℕ} (θs : Fin L → Rd d × ℝ)
    (hθs : ∀ k, IsUnitParam (θs k)) (D : Set (Rd d)) (hD : IsCompact D)
    (hint : (interior D).Nonempty) :
    ∃ ε > 0, (interior {x | x ∈ D ∧ ∀ j, ε ≤ |zf (θs j) x|}).Nonempty := by
  sorry

/-- Proposition 5.1: `u = ∑_{k∈K} A_k σ(z_k) + ℓ` a.e. on `Ω`, with `ℓ_n → ℓ` in `A`.
Proof: write `ℓ_n = u_n − ∑_k v_{k,n}` on `D_ε`, use (5.2) and Lemma 2.1; then let `ε → 0` and
exhaust `Ω` by countably many compact sets with non-empty interior. -/
theorem limit_representation {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {N : ℕ} {un : ℕ → Rd d → ℝ} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ}
    (S : SortedDecomp Ω N un a θ c) {u : Rd d → ℝ} (hu : W11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => un (S.φ n)) u) :
    ∃ (A : Fin S.L → ℝ) (ℓ : Rd d × ℝ),
      (∀ k ∈ activeSet Ω S.θs,
        Tendsto (fun n => clusterAff (S.a' n) (S.θ' n) (S.C k)) atTop (𝓝 (A k • S.θs k))) ∧
      Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ activeSet Ω S.θs, A k * relu (zf (S.θs k) x) + zf ℓ x := by
  sorry

/-! ## 6. Proof of Theorem 1.1 -/

/-- **Theorem 1.1, first part.**  Let `Ω ⊂ ℝ^d` be bounded, open, connected; `un ∈ 𝒩_N`,
`un → u` in `L¹_loc(Ω)`, and `u ∈ W^{1,1}_loc(Ω)`.  Then `u ∈ 𝒩_N`.

Proof outline:
 0. Choose representatives `vn n := netFun (a n) (θ n) (c n)` (`tendstoL1loc_congr`).
 1. `sorting_neurons` gives a `SortedDecomp S`.
 2. `limit_representation` gives `u = ∑_{k∈K} A_k σ(z_k) + ℓ` a.e., with `|K| ≤ L ≤ N`.
 3. If `|K| ≤ N−1`: rewrite `ℓ` as one neuron plus constant (`affine_as_neuron`, uses boundedness of Ω);
    total ≤ |K| + 1 ≤ N neurons.
    If `|K| = N`: all clusters are singletons with distinct hyperplanes; `remainder_const` gives
    `ℓ_n` constant, so `ℓ = const`; the representation has N neurons.
 4. Each `A_k σ(z_k)` has unit parameter `θs k`, so `u ∈ 𝒩_N`. -/
theorem theorem_1_1_a (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, InNet Ω N (un n)) (hconv : TendstoL1loc Ω un u) (hu : W11loc Ω u) :
    InNet Ω N u := by
  sorry

/-- **Theorem 1.1, second part.**  If `un ∈ 𝒩_N` converges weakly in `W^{1,p}(Ω)` (weak-∗ for
`p = ∞`) to `u`, then `u ∈ 𝒩_N`.  Proof: `weak_to_strong_ball` + `tendstoL1loc_of_balls`
give `L¹_loc` convergence; `W1p ⊆ W11loc`; apply part one. -/
theorem theorem_1_1_b (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (p q : ℝ≥0∞) (hp : 1 ≤ p)
    (hpq : p⁻¹ + q⁻¹ = 1) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d) (u : Rd d → ℝ)
    (G : Rd d → Rd d) (hun : ∀ n, InNet Ω N (un n))
    (hw : WeakW1pConv Ω p q un Gn u G) : InNet Ω N u := by
  sorry

/-! ## 7. Consequences and examples (paper §6) -/

/-- **Corollary 6.1.** Minimisers over `𝒩_N` exist for coercive, weakly sequentially l.s.c. energies
on `W^{1,p}(Ω)`, `1 < p ≤ ∞`. The energy takes values in `EReal` (paper: `(−∞, ∞]`) and is
assumed a.e.-invariant (it is a functional of an element of `W^{1,p}`). -/
theorem corollary_6_1 (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (p q : ℝ≥0∞) (hp : 1 < p)
    (hpq : p⁻¹ + q⁻¹ = 1) (E : (Rd d → ℝ) → EReal)
    (E_ae : ∀ u v : Rd d → ℝ, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (E_ne_bot : ∀ v, E v ≠ ⊥)
    (hcoer : ∀ M : EReal, BoundedInW1p Ω p {v | E v ≤ M})
    (hlsc : ∀ (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d) (u : Rd d → ℝ) (G : Rd d → Rd d),
      WeakW1pConv Ω p q un Gn u G → E u ≤ liminf (fun n => E (un n)) atTop)
    (hfin : ∃ v, InNet Ω N v ∧ E v < ⊤) :
    ∃ u, InNet Ω N u ∧ ∀ v, InNet Ω N v → E u ≤ E v := by
  sorry

/-- **Corollary 6.2.** Networks multiplied by a positive locally Lipschitz `φ` are closed under
`L¹_loc` convergence to a `W^{1,1}_loc` limit.
Proof: `vn = un/φ → u/φ` in `L¹_loc` (1/φ is bounded on compacts), `u/φ ∈ W^{1,1}_loc`
(`weakgrad_mul_locLip`), then `theorem_1_1_a`. -/
theorem corollary_6_2 (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (φ : Rd d → ℝ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocLipOn Ω φ) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, InMulNet Ω N φ (un n)) (hconv : TendstoL1loc Ω un u) (hu : W11loc Ω u) :
    InMulNet Ω N φ u := by
  sorry

/-- Remark 5.2 (sharpness of the count): for `Ω = (−1,1) ⊂ ℝ`, `|x| ∈ 𝒩_2` but `|x| ∉ 𝒩_1`. -/
theorem remark_5_2 :
    let Ω : Set (Rd 1) := {x | -1 < x 0 ∧ x 0 < 1}
    InNet Ω 2 (fun x => |x 0|) ∧ ¬ InNet Ω 1 (fun x => |x 0|) := by
  sorry

/-- Example 6.3 (the `W^{1,1}_loc` hypothesis cannot be dropped).  With `Ω=(−1,1)`, the sequence
`n σ(x+1/n) − n σ(x)` (indexed from `n+1`) lies in `𝒩_2`, converges in `L¹_loc` to the Heaviside function,
and the Heaviside function is not in `W^{1,1}_loc(Ω)`. -/
theorem example_6_3 :
    let Ω : Set (Rd 1) := {x | -1 < x 0 ∧ x 0 < 1}
    let ex (n : ℕ) (x : Rd 1) : ℝ :=
      ((n : ℝ) + 1) * relu (x 0 + 1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1) * relu (x 0)
    let heav (x : Rd 1) : ℝ := if 0 < x 0 then 1 else 0
    (∀ n, InNet Ω 2 (ex n)) ∧ TendstoL1loc Ω ex heav ∧ ¬ W11loc Ω heav := by
  sorry

/-- Example 6.4 (connectedness cannot be dropped).  `Ω = (−1,0) ∪ (0,1)`; the sequence
`(n+2) σ(x+1/(n+1)) − (n+1) σ(x)` converges in `L¹_loc(Ω)` to a `W^{1,∞}(Ω)` function `u` which is not
in `𝒩_M` for any `M`. -/
theorem example_6_4 :
    let Ω : Set (Rd 1) := {x | -1 < x 0 ∧ x 0 < 1 ∧ x 0 ≠ 0}
    let ex (n : ℕ) (x : Rd 1) : ℝ :=
      ((n : ℝ) + 2) * relu (x 0 + 1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1) * relu (x 0)
    let u (x : Rd 1) : ℝ := if x 0 < 0 then 0 else x 0 + 1
    ¬ IsConnected Ω ∧ TendstoL1loc Ω ex u ∧ W1p Ω ∞ u ∧ ∀ M, ¬ InNet Ω M u := by
  sorry

end ShallowReLU

end
