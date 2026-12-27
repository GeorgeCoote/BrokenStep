import Mathlib

/-!
# Lean statements for "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces"

This file contains the *statements* of the key definitions and intermediate results of the
paper (Theorem 1.1 and the results it depends on). Proofs are `sorry` placeholders; see
`PLAN.md` for the status of each item.

Conventions
* `axiom` = standard result from the literature not in Mathlib (marked `[AX]`).
* `sorry` in a theorem = open obligation to be proved.
* `prop_5_1_gap` is a step the paper's proof does not justify. It is left as an open
  `sorry`, NOT as an axiom, because it is a claim of the paper itself.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace Classical

noncomputable section

namespace ReLUClosed

/-- Euclidean space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ## 0. Basic objects -/

/-- The ReLU activation `σ(t) = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A neuron parameter `θ = (w, b)` with `|w| = 1` (Section 2). -/
structure Param (d : ℕ) where
  w : Rd d
  b : ℝ
  norm_w : ‖w‖ = 1

/-- `z_θ(x) = w · x + b`. -/
def Param.z (θ : Param d) (x : Rd d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane `H_θ = {x : z_θ(x) = 0}`. -/
def Param.H (θ : Param d) : Set (Rd d) := {x | θ.z x = 0}

/-- `-θ = (-w, -b)`. -/
def Param.neg (θ : Param d) : Param d :=
  ⟨-θ.w, -θ.b, by rw [norm_neg, θ.norm_w]⟩

/-- Affine functions `x ↦ v · x + q` (the space 𝔄 of Section 2). -/
def IsAffine (f : Rd d → ℝ) : Prop :=
  ∃ (v : Rd d) (q : ℝ), ∀ x, f x = inner ℝ v x + q

/-- `u` agrees a.e. on `Ω` with a ReLU network with at most `N` neurons, eq. (1.1).
Neurons with `a i = 0` are allowed, so this is "at most N". -/
def IsNetOn (Ω : Set (Rd d)) (N : ℕ) (u : Rd d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
    ∀ᵐ x ∂(volume.restrict Ω), u x = (∑ i, a i * relu ((θ i).z x)) + c

/-! ## 0'. Sobolev-type notions (defined by hand: Mathlib v4.37.1 has no weak-derivative `W^{1,p}`) -/

/-- Test functions `φ ∈ C¹_c(Ω)`. (Smoothness `C^∞` in the paper is equivalent here.) -/
def TestFn (Ω : Set (Rd d)) (φ : Rd d → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak derivative of `u` on the open set `U` in the direction `v`. -/
def HasWeakDirDeriv (U : Set (Rd d)) (u g : Rd d → ℝ) (v : Rd d) : Prop :=
  ∀ φ : Rd d → ℝ, TestFn U φ →
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, g x * φ x

/-- `G = (G i)` is a weak gradient of `u` on `U`, with respect to the standard basis. -/
def IsWeakGrad (U : Set (Rd d)) (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : Prop :=
  ∀ i, HasWeakDirDeriv U u (G i) (EuclideanSpace.single i 1)

/-- `u ∈ W^{1,1}(U)`. -/
def InW11 (U : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  IntegrableOn u U ∧ ∃ G : Fin d → Rd d → ℝ, (∀ i, IntegrableOn (G i) U) ∧ IsWeakGrad U u G

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def InW11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  (∀ K ⊆ Ω, IsCompact K → IntegrableOn u K) ∧
    ∃ G : Fin d → Rd d → ℝ, (∀ i, ∀ K ⊆ Ω, IsCompact K → IntegrableOn (G i) K) ∧
      IsWeakGrad Ω u G

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Weak convergence `(u_n, G_n) ⇀ (u, G)` in `W^{1,p}(Ω)`, `1 ≤ p ≤ ∞`, where `G_n` and `G`
are the weak gradients. Since `W^{1,p}` embeds isometrically into `L^p(Ω)^{d+1}`, this is
equivalent to weak convergence of `u_n` and of each `∂_i u_n` in `L^p(Ω)`; we test against
`L^{p'}(Ω)`, with `p' = ENNReal.conjExponent p` (so `p' = 1` gives weak-* for `p = ∞`). -/
def WeakW1pConv (Ω : Set (Rd d)) (p : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ)
    (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : Prop :=
  (∀ n, MemLp (un n) p (volume.restrict Ω) ∧ ∀ i, MemLp (Gn n i) p (volume.restrict Ω)) ∧
  (MemLp u p (volume.restrict Ω) ∧ ∀ i, MemLp (G i) p (volume.restrict Ω)) ∧
  ∀ g : Rd d → ℝ, MemLp g (ENNReal.conjExponent p) (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x)) ∧
    ∀ i, Tendsto (fun n => ∫ x in Ω, Gn n i x * g x) atTop (𝓝 (∫ x in Ω, G i x * g x))

/-- `(u_n, G_n)` is bounded in `W^{1,p}(Ω)`. -/
def BoundedW1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) :
    Prop :=
  ∃ M : ℝ, ∀ n, eLpNorm (un n) p (volume.restrict Ω) ≤ ENNReal.ofReal M ∧
    ∀ i, eLpNorm (Gn n i) p (volume.restrict Ω) ≤ ENNReal.ofReal M

/-! ## 0''. Standard results not in Mathlib — `[AX]` -/

/-- [AX] Rellich–Kondrachov on a ball: weak convergence in `W^{1,1}(B)` implies strong
convergence in `L¹(B)`. (Compact embedding `W^{1,1}(B) ↪ L¹(B)`, Section 5 of the paper.) -/
axiom ax_rellich_ball (B : Set (Rd d)) (hB : ∃ (c : Rd d) (r : ℝ), 0 < r ∧ B = Metric.ball c r)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ)
    (h : WeakW1pConv B 1 un Gn u G) :
    Tendsto (fun n => ∫⁻ x in B, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- [AX] Weak sequential compactness of bounded sets in `W^{1,p}(Ω)`, `1 < p < ∞`
(reflexivity), and weak-* sequential compactness in `W^{1,∞}(Ω)` (separable predual). -/
axiom ax_bounded_weak_compact (Ω : Set (Rd d)) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p < ⊤)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (h : BoundedW1p Ω p un Gn) :
    ∃ (φ : ℕ → ℕ) (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ),
      StrictMono φ ∧ WeakW1pConv Ω p (fun n => un (φ n)) (fun n => Gn (φ n)) u G

/-- [AX] Weak-* sequential compactness in `W^{1,∞}(Ω)`. -/
axiom ax_bounded_weak_star_compact (Ω : Set (Rd d)) (hΩo : IsOpen Ω)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (h : BoundedW1p Ω ⊤ un Gn) :
    ∃ (φ : ℕ → ℕ) (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ),
      StrictMono φ ∧ WeakW1pConv Ω ⊤ (fun n => un (φ n)) (fun n => Gn (φ n)) u G

/-! ## 2. Preliminaries -/

/-- **Lemma 2.1.** Affine functions converging in `L¹(K)` converge in `𝔄` (pointwise on
all of `ℝ^d`, which is equivalent), and the limit is the `L¹(K)`-limit a.e. on `K`.
Proof: `L¹(K)` is a norm on the finite-dimensional space `𝔄` because a nonzero affine
function cannot vanish on an open set. -/
theorem lemma_2_1 {K : Set (Rd d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ln : ℕ → Rd d → ℝ) (hln : ∀ n, IsAffine (ln n)) (g : Rd d → ℝ)
    (hconv : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |ln n x - g x|) atTop (𝓝 0)) :
    ∃ ℓ : Rd d → ℝ, IsAffine ℓ ∧
      (∀ x, Tendsto (fun n => ln n x) atTop (𝓝 (ℓ x))) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = ℓ x := by
  sorry

/-- **Lemma 2.2.** If `q` is affine and `q · 1_{z_θ > 0}` lies in `W^{1,1}(B)` for a ball `B`
meeting `H_θ`, then `q = A z_θ` for some `A ∈ ℝ`.
Proof plan (paper): test with `φ = ψ · χ(m z_θ)`, let `m → ∞`, dominated convergence.
Lean plan: avoid `ℋ^{d-1}` on hyperplanes. Use the coordinates `x = t·w + y`, `y ∈ w^⊥`,
and Fubini, so the boundary term becomes a 1-D integral over `t`. -/
theorem lemma_2_2 (θ : Param d) {B : Set (Rd d)} (hB : ∃ (c : Rd d) (r : ℝ), 0 < r ∧ B = Metric.ball c r)
    (hBH : (θ.H ∩ B).Nonempty) (q : Rd d → ℝ) (hq : IsAffine q)
    (hW : InW11 B (fun x => if 0 < θ.z x then q x else 0)) :
    ∃ A : ℝ, ∀ x, q x = A * θ.z x := by
  sorry

/-! ## 3. Sorting the neurons -/

/-- **Proposition 3.1 (sorting into clusters).** After passing to a subsequence `φ`, the
neurons split into `L ≤ N` clusters `C_k` with pairwise distinct limiting hyperplanes
`H_{θ(k)}`; after some sign flips `θ_i ↦ -θ_i`, one has `u_n = Σ_k v_{k,n} + ℓ_n` with
`ℓ_n` affine; `θ_{i,n} → θ(k)` for `i ∈ C_k`. Moreover:
 (i)  if `H_{θ(k)} ∩ Ω = ∅` then `v_{k,n} = 0` on each compact `D ⊆ Ω` for large `n`;
 (ii) if `K` has `N` elements then every `ℓ_n` is constant.
Here `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}`.
Proof uses: `|b| ≤ ρ` for neurons meeting `Ω`; connectedness of `Ω` for sign constancy. -/
theorem prop_3_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (un : ℕ → Rd d → ℝ) (hun : ∀ n, IsNetOn Ω N (un n)) :
    ∃ (φ : ℕ → ℕ) (L : ℕ) (C : Fin L → Finset (Fin N))
      (a' : ℕ → Fin N → ℝ) (θ' : ℕ → Fin N → Param d) (ℓ : ℕ → Rd d → ℝ)
      (θs : Fin L → Param d),
      StrictMono φ ∧ L ≤ N ∧
      (∀ k, (C k).Nonempty) ∧
      (∀ k k', k ≠ k' → Disjoint (C k) (C k')) ∧
      (∀ k k', k ≠ k' → (θs k).H ≠ (θs k').H) ∧
      (∀ n, IsAffine (ℓ n)) ∧
      (∀ n, ∀ᵐ x ∂(volume.restrict Ω),
          un (φ n) x = (∑ k : Fin L, ∑ i ∈ C k, a' n i * relu ((θ' n i).z x)) + ℓ n x) ∧
      (∀ k, ∀ i ∈ C k,
          Tendsto (fun n => (θ' n i).w) atTop (𝓝 (θs k).w) ∧
          Tendsto (fun n => (θ' n i).b) atTop (𝓝 (θs k).b)) ∧
      (∀ k, (∀ x ∈ Ω, (θs k).z x ≠ 0) → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ C k, a' n i * relu ((θ' n i).z x) = 0) ∧
      ((Finset.univ.filter (fun k => ∃ x ∈ Ω, (θs k).z x = 0)).card = N →
          ∀ n, ∃ c : ℝ, ∀ x, ℓ n x = c) := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- **Proposition 4.1.** For a cluster `C` whose parameters converge to `θs` with `H_{θs}`
meeting `Ω`, the coefficient functions `P_n = Σ_{i∈C} a_{i,n} z_{i,n}` converge pointwise
(equivalently in `𝔄`) to `A · z_{θs}` for some `A ∈ ℝ`.
Input `hloc` is the localisation step of the proof: on a ball `B` centred at a point of
`H_{θs}` that meets no other limiting hyperplane, the other clusters are affine for large `n`.
Proof: Lemma 2.1 on `B^-` and `B^+`, then Lemma 2.2. -/
theorem prop_4_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) {N : ℕ} (C : Finset (Fin N))
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (θs : Param d)
    (hθ : ∀ i ∈ C, Tendsto (fun n => (θ n i).w) atTop (𝓝 θs.w) ∧
      Tendsto (fun n => (θ n i).b) atTop (𝓝 θs.b))
    (hHΩ : (θs.H ∩ Ω).Nonempty)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u)
    (B : Set (Rd d)) (hBball : ∃ (c : Rd d) (r : ℝ), 0 < r ∧ B = Metric.ball c r)
    (hBΩ : closure B ⊆ Ω) (hBH : (θs.H ∩ B).Nonempty)
    (hloc : ∀ᶠ n in atTop, ∃ m : Rd d → ℝ, IsAffine m ∧
      ∀ᵐ x ∂(volume.restrict B), un n x = (∑ i ∈ C, a n i * relu ((θ n i).z x)) + m x) :
    ∃ A : ℝ, ∀ x, Tendsto (fun n => ∑ i ∈ C, a n i * (θ n i).z x) atTop
      (𝓝 (A * θs.z x)) := by
  sorry

/-! ## 5. Proof of the main theorem -/

/-- **GAP (Proposition 5.1 / claim (5.2)). Open obligation; not proved in the paper.**

The paper claims `v_{k,n} → A_k σ(z_k)` *uniformly* on compacts. This is false in general:
for `d = 1`, `z_{i,n} ∈ {x + δ_n, x, x - δ_n}` with weights `δ_n^{-2}(1, -2, 1)` give
`P_n ≡ 0` but `sup |v_n| = 1/δ_n → ∞`. The paper's monotonicity argument (which needs all
weights of one sign) is therefore invalid.

What the conclusion of Prop. 5.1 needs is that the affine parts `ℓ_n` converge in `𝔄`, i.e.
that `Σ_k v_{k,n}` converges in `L¹_loc` modulo the affine limit. This is stated below as the
missing step. It must be proved with an argument that uses the `L¹_loc` convergence of `u_n`
(not only `P_{k,n} → A_k z_k`). Its truth has not been verified here. -/
theorem prop_5_1_gap {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ}
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u)
    (L : ℕ) (C : Fin L → Finset (Fin N)) (a' : ℕ → Fin N → ℝ) (θ' : ℕ → Fin N → Param d)
    (ℓ : ℕ → Rd d → ℝ) (θs : Fin L → Param d) (A : Fin L → ℝ)
    (hℓ : ∀ n, IsAffine (ℓ n))
    (hrep : ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
      un n x = (∑ k : Fin L, ∑ i ∈ C k, a' n i * relu ((θ' n i).z x)) + ℓ n x)
    (hθ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (θ' n i).w) atTop (𝓝 (θs k).w) ∧
      Tendsto (fun n => (θ' n i).b) atTop (𝓝 (θs k).b))
    (hPA : ∀ k, (∃ x ∈ Ω, (θs k).z x = 0) → ∀ x, Tendsto
      (fun n => ∑ i ∈ C k, a' n i * (θ' n i).z x) atTop (𝓝 (A k * (θs k).z x))) :
    ∃ ℓlim : Rd d → ℝ, IsAffine ℓlim ∧ (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (ℓlim x))) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k : Fin L, A k * relu ((θs k).z x)) + ℓlim x := by
  sorry

/-- **Theorem 1.1 (first statement).** If `u_n ∈ NN_N` and `u_n → u` in `L¹_loc(Ω)` with
`u ∈ W^{1,1}_loc(Ω)`, then `u ∈ NN_N`. Assembly: Prop 3.1 → Prop 4.1 (per cluster) →
Prop 5.1 (gap above) → counting neurons (`|K| + 1 ≤ N` when `ℓ` is non-constant, and
`ℓ` constant when `|K| = N`, by Prop 3.1(ii)). -/
theorem theorem_1_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) (hun : ∀ n, IsNetOn Ω N (un n))
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    IsNetOn Ω N u := by
  sorry

/-- **Theorem 1.1 (second statement).** Weak convergence in `W^{1,p}(Ω)` (`1 ≤ p < ∞`) or
weak-* convergence in `W^{1,∞}(Ω)` of networks to `u` implies `u ∈ NN_N`.
Proof: restrict to balls `B ⋐ Ω` (weak `W^{1,1}(B)` convergence), apply `ax_rellich_ball`
on each ball, cover compacts by finitely many balls, then apply `theorem_1_1`. -/
theorem theorem_1_1_weak {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ)
    (hun : ∀ n, IsNetOn Ω N (un n)) (hgrad : ∀ n, IsWeakGrad Ω (un n) (Gn n))
    (hW : WeakW1pConv Ω p un Gn u G) :
    IsNetOn Ω N u := by
  sorry

/-! ## 6. Consequences and examples -/

/-- The set `NN_N` of networks, as a subset of pairs `(u, G)` (function plus weak gradient). -/
def NetW1p (Ω : Set (Rd d)) (N : ℕ) : Set ((Rd d → ℝ) × (Fin d → Rd d → ℝ)) :=
  {w | IsNetOn Ω N w.1 ∧ IsWeakGrad Ω w.1 w.2}

/-- **Corollary 6.1 (existence of minimisers).** Let `1 < p ≤ ∞`. Suppose `E` is coercive
(sublevel sets bounded in `W^{1,p}`) and sequentially weakly (weak-* if `p = ∞`) lower
semicontinuous. Then `E` attains its infimum over `NN_N`.
Caveat: `E` is formulated on pairs `(u, G)`. For a genuine functional on `W^{1,p}`, `E` must
depend only on the class of `(u, G)`; the Lean statement does not enforce this. -/
theorem corollary_6_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (p : ℝ≥0∞) (hp : 1 < p)
    (E : (Rd d → ℝ) × (Fin d → Rd d → ℝ) → EReal)
    (hcoer : ∀ c : EReal, ∃ M : ℝ, ∀ w, E w ≤ c →
      eLpNorm w.1 p (volume.restrict Ω) ≤ ENNReal.ofReal M ∧
      ∀ i, eLpNorm (w.2 i) p (volume.restrict Ω) ≤ ENNReal.ofReal M)
    (hlsc : ∀ (wn : ℕ → (Rd d → ℝ) × (Fin d → Rd d → ℝ)) (w : (Rd d → ℝ) × (Fin d → Rd d → ℝ)),
      WeakW1pConv Ω p (fun n => (wn n).1) (fun n => (wn n).2) w.1 w.2 →
      E w ≤ Filter.liminf (fun n => E (wn n)) atTop)
    (hfin : ∃ w ∈ NetW1p Ω N, E w < ⊤) :
    ∃ w ∈ NetW1p Ω N, ∀ v ∈ NetW1p Ω N, E w ≤ E v := by
  sorry

/-- **Corollary 6.2.** Let `φ > 0` be locally Lipschitz on `Ω`. If `u_n = φ v_n` with
`v_n ∈ NN_N` and `u_n → u` in `L¹_loc`, `u ∈ W^{1,1}_loc`, then `u = φ v` for some `v ∈ NN_N`.
Proof: `1/φ` is locally Lipschitz, so `v_n → u/φ` in `L¹_loc`; then Theorem 1.1. -/
theorem corollary_6_2 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hd : 1 ≤ d)
    {N : ℕ} (hN : 1 ≤ N) (φ : Rd d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφlip : ∀ x ∈ Ω, ∃ r > 0, ∃ L : ℝ, ∀ y ∈ Ω ∩ Metric.ball x r,
      ∀ z ∈ Ω ∩ Metric.ball x r, |φ y - φ z| ≤ L * dist y z)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, ∃ vn : Rd d → ℝ, IsNetOn Ω N vn ∧ ∀ x ∈ Ω, un n x = φ x * vn x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v : Rd d → ℝ, IsNetOn Ω N v ∧ ∀ x ∈ Ω, u x = φ x * v x := by
  sorry

/-- **Example 6.4 (connectedness is needed).** On `Ω = (-1,0) ∪ (0,1) ⊂ ℝ`, realised inside
`ℝ^1` via the first coordinate, the functions `u_m(x) = (m+1) σ(x + 1/m) - m σ(x)`, `m ≥ 1`,
converge in `L¹_loc(Ω)` to `u` with `u = 0` on `(-1,0)` and `u = x + 1` on `(0,1)`.
Indexing: `n ↦ m = n+1`, so `u_m` is written with `n` below. -/
theorem example_6_4_convergence :
    let Ω : Set (Rd 1) := {x | (x 0 ∈ Ioo (-1 : ℝ) 0) ∨ (x 0 ∈ Ioo (0 : ℝ) 1)}
    let un : ℕ → Rd 1 → ℝ := fun n x =>
      ((n : ℝ) + 2) * relu (x 0 + 1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1) * relu (x 0)
    let u : Rd 1 → ℝ := fun x => if x 0 < 0 then 0 else x 0 + 1
    TendstoL1loc Ω un u := by
  sorry

theorem example_6_4_not_network (M : ℕ) (hM : 1 ≤ M) :
    let Ω : Set (Rd 1) := {x | (x 0 ∈ Ioo (-1 : ℝ) 0) ∨ (x 0 ∈ Ioo (0 : ℝ) 1)}
    let u : Rd 1 → ℝ := fun x => if x 0 < 0 then 0 else x 0 + 1
    ¬ IsNetOn Ω M u := by
  sorry

end ReLUClosed
