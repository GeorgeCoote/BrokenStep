import Mathlib

/-!
# Formalisation plan for Theorem 1.1 (weak closedness of shallow ReLU networks)

Source: `paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).

This file contains only *statements*. Every `theorem` is `sorry` (to be proved), and the
only `axiom`s are standard results that are not in Mathlib (see section 8).
Section numbers refer to the paper.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace ReLUClosed

/-! ## 0. Ambient space, ReLU, affine functions -/

/-- `ℝ^d` with the Euclidean norm and Lebesgue measure `volume`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The ReLU activation `σ(t) = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- An affine function `x ↦ ⟪v,x⟫ + q`, encoded by its coefficient pair `(v,q) ∈ ℝ^d × ℝ`.
Convergence "in 𝒜" (§2) is convergence of these pairs (product topology). -/
def affFun (p : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ p.1 x + p.2

/-- `z_θ(x) = w·x + b` for `θ = (w,b)`. -/
def zf (θ : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ θ.1 x + θ.2

/-- The hyperplane `H_θ = {z_θ = 0}`. -/
def hyp (θ : Rd d × ℝ) : Set (Rd d) := {x | zf θ x = 0}

/-- Unit-normalised parameter, `|w| = 1` (§1). -/
def IsUnitParam (θ : Rd d × ℝ) : Prop := ‖θ.1‖ = 1

/-! ## 1. Networks -/

/-- `𝒩_N`: one-hidden-layer ReLU networks with at most `N` neurons on `Ω`, eq. (1.1).
Zero output weights are allowed, so "at most N" is "exactly N with a_i possibly 0". -/
def NN (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Rd d × ℝ) (c : ℝ),
      (∀ i, IsUnitParam (θ i)) ∧ ∀ x ∈ Ω, u x = ∑ i, a i * relu (zf (θ i) x) + c}

/-- Membership in `𝒩_N` up to a.e. equality on `Ω` (the sense used for `L¹_loc` limits). -/
def NN_ae (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] v}

/-! ## 2. Sobolev-type notions (defined directly; Mathlib has only Bessel-potential spaces) -/

/-- `g` is the weak derivative of `u` on `Ω` in direction `v`:
`∫ u ∂_v φ = - ∫ g φ` for all `φ ∈ C_c^∞(Ω)`. -/
def HasWeakDeriv (Ω : Set (Rd d)) (u g : Rd d → ℝ) (v : Rd d) : Prop :=
  ∀ φ : Rd d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, g x * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`: `u` and all its partial derivatives `∂_i u` are locally integrable. -/
def InW11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∃ g : Fin d → Rd d → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω) ∧
      ∀ i, HasWeakDeriv Ω u (g i) (EuclideanSpace.single i 1)

/-- `u ∈ W^{1,p}(Ω)`. -/
def InW1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∃ g : Fin d → Rd d → ℝ, (∀ i, MemLp (g i) p (volume.restrict Ω)) ∧
      ∀ i, HasWeakDeriv Ω u (g i) (EuclideanSpace.single i 1)

/-- Convergence in `L¹(S)` (for `S` measurable), in the `lintegral` form. -/
def TendstoL1 (S : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  Tendsto (fun n => ∫⁻ x in S, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- `un → u` in `L¹_loc(Ω)`: convergence in `L¹(K)` for every compact `K ⊆ Ω`. -/
def TendstoL1loc (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K, K ⊆ Ω → IsCompact K → TendstoL1 K un u

/-- Weak convergence `un ⇀ u` in `W^{1,p}(Ω)` (weak-* if `p = ∞`), 1 ≤ p ≤ ∞.
Formalised through the standard embedding `v ↦ (v, ∇v)` into `L^p`: values and each
partial derivative converge when tested against `L^{p'}` (`p'` the conjugate exponent,
so `L¹` for `p = ∞`, which gives weak-* convergence). -/
def WeakConvW1p (Ω : Set (Rd d)) (p : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  InW1p Ω p u ∧
  (∀ n, InW1p Ω p (un n)) ∧
  ∃ (gn : ℕ → Fin d → Rd d → ℝ) (g : Fin d → Rd d → ℝ),
    (∀ n, ∀ i, HasWeakDeriv Ω (un n) (gn n i) (EuclideanSpace.single i 1)) ∧
    (∀ i, HasWeakDeriv Ω u (g i) (EuclideanSpace.single i 1)) ∧
    (∀ F : Rd d → ℝ, MemLp F (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * F x) atTop (𝓝 (∫ x in Ω, u x * F x))) ∧
    (∀ i, ∀ F : Rd d → ℝ, MemLp F (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, gn n i x * F x) atTop (𝓝 (∫ x in Ω, g i x * F x)))

/-- Convenience: `ReprOf a θ c n` is the network with coefficient data at index `n`. -/
def ReprOf {N : ℕ} (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Rd d × ℝ) (c : ℕ → ℝ) :
    ℕ → Rd d → ℝ :=
  fun n x => ∑ i, a n i * relu (zf (θ n i) x) + c n

/-! ## 3. Standard results not in Mathlib (axioms; see plan §8) -/

/-- [Rellich–Kondrachov on a ball] A sequence converging weakly in `W^{1,1}(B)` converges
strongly in `L¹(B)` for a ball `B`. (Compactness of `W^{1,1}(B) ↪ L¹(B)`.) -/
axiom rellich_weak_to_strong (c : Rd d) (r : ℝ) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (h : WeakConvW1p (Metric.ball c r) 1 un u) :
    TendstoL1 (Metric.ball c r) un u

/-- [Gauss–Green for a half-space] For `φ ∈ C_c^∞(ℝ^d)` and `θ` unit:
`∫_{z_θ>0} ∂_w φ = -∫_{H_θ} φ dH^{d-1}`, where `w = θ.1` and `∂_w` is the directional derivative.
Used only in the proof of Lemma 2.2 (paper eq. (2.3)). -/
axiom gauss_green_halfspace (θ : Rd d × ℝ) (hθ : IsUnitParam θ)
    (φ : Rd d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x in {x | 0 < zf θ x}, fderiv ℝ φ x θ.1 =
      -∫ x in hyp θ, φ x ∂(μH[(d : ℝ) - 1].restrict (hyp θ))

/-- [Weak sequential compactness] For `1 < p ≤ ∞`, a sequence `vn` bounded in `W^{1,p}(Ω)`
(with weak gradients `gn`, all `L^p` norms bounded by `M`) has a weakly (weak-* if `p = ∞`)
convergent subsequence. Standard: reflexivity of `L^p` (`p < ∞`), Banach–Alaoglu, and
Eberlein–Šmulian, applied to the isometric embedding `v ↦ (v, ∇v)` into `L^p(Ω)^{1+d}`. -/
axiom w1p_weak_subseq_compact (Ω : Set (Rd d)) (p : ℝ≥0∞) (hp : 1 < p)
    (vn : ℕ → Rd d → ℝ) (gn : ℕ → Fin d → Rd d → ℝ)
    (hgn : ∀ n i, HasWeakDeriv Ω (vn n) (gn n i) (EuclideanSpace.single i 1))
    (M : ℝ≥0∞)
    (hb : ∀ n, eLpNorm (vn n) p (volume.restrict Ω) ≤ M ∧
      ∀ i, eLpNorm (gn n i) p (volume.restrict Ω) ≤ M) :
    ∃ (φ : ℕ → ℕ) (u : Rd d → ℝ), StrictMono φ ∧ WeakConvW1p Ω p (fun n => vn (φ n)) u

/-! ## 4. Section 2 — preliminaries -/

/-- Lemma 2.1: finite-dimensionality of 𝒜. If `ℓn ∈ 𝒜` converge in `L¹(K)` to `g`, then
`ℓn` converges in 𝒜 to some `ℓ` and `g = ℓ` a.e. on `K`. -/
theorem lemma_2_1 {K : Set (Rd d)} (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓ : ℕ → Rd d × ℝ) (g : Rd d → ℝ)
    (hℓ : TendstoL1 K (fun n => affFun (ℓ n)) g) :
    ∃ p : Rd d × ℝ, Tendsto ℓ atTop (𝓝 p) ∧ affFun p =ᵐ[volume.restrict K] g := by
  sorry

/-- Lemma 2.2: if `q 1_{z_θ>0} ∈ W^{1,1}(B)` for an open ball `B` meeting `H_θ`, then
`q = A z_θ` for some `A ∈ ℝ`. (Proof in the paper uses `gauss_green_halfspace`.) -/
theorem lemma_2_2 (θ : Rd d × ℝ) (hθ : IsUnitParam θ) (c : Rd d) (r : ℝ) (hr : 0 < r)
    (hmeet : (hyp θ ∩ Metric.ball c r).Nonempty) (q : Rd d × ℝ)
    (hW : InW1p (Metric.ball c r) 1 (fun x => if 0 < zf θ x then affFun q x else 0)) :
    ∃ A : ℝ, ∀ x, affFun q x = A * zf θ x := by
  sorry

/-- Identity (2.1): `a σ(z_θ) = a σ(z_{-θ}) + a z_θ`, i.e. `σ(t) = σ(-t) + t`. -/
lemma relu_reflect (t : ℝ) : relu t = relu (-t) + t := by
  sorry

/-- Identity (2.2): on `Ω ⊆ B(0,ρ)`, a non-constant affine function is one neuron plus a
constant. -/
lemma affine_one_neuron (Ω : Set (Rd d)) (ρ : ℝ) (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (p : Rd d × ℝ) (hp : p.1 ≠ 0) :
    ∀ x ∈ Ω, affFun p x =
      ‖p.1‖ * relu (zf (‖p.1‖⁻¹ • p.1, ρ) x) + (p.2 - ‖p.1‖ * ρ) := by
  sorry

/-! ## 5. Section 3 — sorting the neurons -/

/-- The cluster sum `v_{k,n}(x) = ∑_{i ∈ C_k} a_i σ(z_i(x))` (§3). -/
def clusterSum {N L : ℕ} (cls : Fin N → Option (Fin L)) (a : Fin N → ℝ)
    (θ : Fin N → Rd d × ℝ) (k : Fin L) (x : Rd d) : ℝ :=
  ∑ i, if cls i = some k then a i * relu (zf (θ i) x) else 0

/-- The data produced by Proposition 3.1 for a fixed (sub)sequence `(a, θ0, c)`.
* `cls i = none` marks neurons that are affine on `Ω` (absorbed into `ℓ`);
* `cls i = some k` puts neuron `i` in cluster `C_k`;
* `θ n i = ±θ0 n i` records the sign changes made in the proof;
* `identity` is `un = ∑_k v_{k,n} + ℓ_n` on `Ω`. -/
structure Sorting (Ω : Set (Rd d)) (N : ℕ)
    (a : ℕ → Fin N → ℝ) (θ0 : ℕ → Fin N → Rd d × ℝ) (c : ℕ → ℝ) where
  L : ℕ
  cls : Fin N → Option (Fin L)
  θ : ℕ → Fin N → Rd d × ℝ
  θs : Fin L → Rd d × ℝ
  ℓ : ℕ → Rd d × ℝ
  unit : ∀ n i, IsUnitParam (θ n i)
  flip : ∀ n i, θ n i = θ0 n i ∨ θ n i = -θ0 n i
  nonempty : ∀ k, ∃ i, cls i = some k
  distinct : ∀ j k, j ≠ k → θs j ≠ θs k ∧ θs j ≠ -θs k
  limit : ∀ i k, cls i = some k → Tendsto (fun n => θ n i) atTop (𝓝 (θs k))
  identity : ∀ n, ∀ x ∈ Ω,
    ∑ i, a n i * relu (zf (θ0 n i) x) + c n =
      ∑ k, clusterSum cls (a n) (θ n) k x + affFun (ℓ n) x

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` (§3). -/
def Kset {Ω : Set (Rd d)} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ0 : ℕ → Fin N → Rd d × ℝ}
    {c : ℕ → ℝ} (S : Sorting Ω N a θ0 c) : Set (Fin S.L) :=
  {k | (hyp (S.θs k) ∩ Ω).Nonempty}

/-- Proposition 3.1 (sorting). Assumes `un → u` in `L¹_loc(Ω)`, `Ω` open, connected, bounded.
Conclusion: after passing to a subsequence there is a `Sorting` structure. -/
theorem prop_3_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {N : ℕ}
    (a : ℕ → Fin N → ℝ) (θ0 : ℕ → Fin N → Rd d × ℝ) (c : ℕ → ℝ)
    (hθ0 : ∀ n i, IsUnitParam (θ0 n i)) (u : Rd d → ℝ)
    (hconv : TendstoL1loc Ω (ReprOf a θ0 c) u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Nonempty (Sorting Ω N (fun n => a (φ n)) (fun n => θ0 (φ n)) (fun n => c (φ n))) := by
  sorry

/-- Proposition 3.1(i): clusters whose hyperplane misses `Ω` vanish on compact subsets of `Ω`
for large `n`. -/
theorem prop_3_1_i {Ω : Set (Rd d)} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ0 : ℕ → Fin N → Rd d × ℝ}
    {c : ℕ → ℝ} (S : Sorting Ω N a θ0 c) (k : Fin S.L) (hk : k ∉ Kset S)
    (D : Set (Rd d)) (hDΩ : D ⊆ Ω) (hD : IsCompact D) :
    ∀ᶠ n in atTop, ∀ x ∈ D, clusterSum S.cls (a n) (S.θ n) k x = 0 := by
  sorry

/-- Proposition 3.1(ii): if `|K| = N` then all `ℓ_n` are constant. -/
theorem prop_3_1_ii {Ω : Set (Rd d)} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ0 : ℕ → Fin N → Rd d × ℝ}
    {c : ℕ → ℝ} (S : Sorting Ω N a θ0 c) (hcard : (Kset S).ncard = N) :
    ∀ n, (S.ℓ n).1 = 0 := by
  sorry

/-! ## 6. Section 4 — the affine function produced by a cluster -/

/-- `P_{k,n} = ∑_{i ∈ C_k} a_i z_i ∈ 𝒜`, stored as the coefficient pair `∑_{i∈C_k} a_i θ_i`. -/
def Pk {Ω : Set (Rd d)} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ0 : ℕ → Fin N → Rd d × ℝ}
    {c : ℕ → ℝ} (S : Sorting Ω N a θ0 c) (k : Fin S.L) (n : ℕ) : Rd d × ℝ :=
  ∑ i, if S.cls i = some k then a n i • S.θ n i else 0

/-- Proposition 4.1: for `k ∈ K`, `P_{k,n} → A_k z_k` in 𝒜 for some `A_k ∈ ℝ`. -/
theorem prop_4_1 {Ω : Set (Rd d)} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ0 : ℕ → Fin N → Rd d × ℝ}
    {c : ℕ → ℝ} (S : Sorting Ω N a θ0 c) (u : Rd d → ℝ)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hu : InW11loc Ω u)
    (hconv : TendstoL1loc Ω (ReprOf a θ0 c) u)
    (k : Fin S.L) (hk : k ∈ Kset S) :
    ∃ A : ℝ, Tendsto (Pk S k) atTop (𝓝 (A • S.θs k)) := by
  sorry

/-- Repaired replacement for the uniform estimate (5.2) of the paper (see plan §3, gap G1).
Local `L¹` form on a ball `B` (with `closure B ⊆ Ω`) that meets no other hyperplane:
`v_{k,n} → A_k σ(z_k)` in `L¹(B)`. -/
theorem prop_4_1_local {Ω : Set (Rd d)} {N : ℕ} {a : ℕ → Fin N → ℝ}
    {θ0 : ℕ → Fin N → Rd d × ℝ} {c : ℕ → ℝ} (S : Sorting Ω N a θ0 c)
    (k : Fin S.L) (A : ℝ) (hA : Tendsto (Pk S k) atTop (𝓝 (A • S.θs k)))
    (B : Set (Rd d)) (hB : IsOpen B) (hBΩ : closure B ⊆ Ω)
    (hsep : ∀ j, j ≠ k → Disjoint B (hyp (S.θs j))) :
    TendstoL1 B (fun n x => clusterSum S.cls (a n) (S.θ n) k x)
      (fun x => A * relu (zf (S.θs k) x)) := by
  sorry

/-! ## 7. Section 5 — passage to the limit and the main theorem -/

/-- Proposition 5.1: `u = ∑_{k∈K} A_k σ(z_k) + ℓ` a.e. on `Ω`, with `ℓ_n → ℓ` in 𝒜.
(The paper's version of this proof uses the uniform estimate (5.2), which is false; the
statement is correct and is proved via `prop_4_1_local` on a ball in
`Ω \ ⋃_j H_j`; see plan §3.) -/
theorem prop_5_1 {Ω : Set (Rd d)} {N : ℕ} {a : ℕ → Fin N → ℝ} {θ0 : ℕ → Fin N → Rd d × ℝ}
    {c : ℕ → ℝ} (S : Sorting Ω N a θ0 c) (u : Rd d → ℝ)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hu : InW11loc Ω u)
    (hconv : TendstoL1loc Ω (ReprOf a θ0 c) u) :
    ∃ (A : Fin S.L → ℝ) (ℓ : Rd d × ℝ),
      (∀ k, k ∉ Kset S → A k = 0) ∧
      (∀ k ∈ Kset S, Tendsto (Pk S k) atTop (𝓝 (A k • S.θs k))) ∧
      Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k, A k * relu (zf (S.θs k) x) + affFun ℓ x := by
  sorry

/-- **Theorem 1.1, first statement.** `un ∈ 𝒩_N`, `un → u` in `L¹_loc(Ω)`, `u ∈ W^{1,1}_loc(Ω)`
imply `u ∈ 𝒩_N` (up to a.e. equality). -/
theorem theorem_1_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {N : ℕ} (hN : 1 ≤ N)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : Rd d → ℝ)
    (hu : InW11loc Ω u) (hconv : TendstoL1loc Ω un u) :
    u ∈ NN_ae Ω N := by
  sorry

/-- **Theorem 1.1, second statement.** Weak convergence in `W^{1,p}(Ω)` for `1 ≤ p ≤ ∞`
(weak-* for `p = ∞`) of networks gives a network limit. -/
theorem theorem_1_1_weak {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {N : ℕ} (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : Rd d → ℝ)
    (hconv : WeakConvW1p Ω p un u) :
    u ∈ NN_ae Ω N := by
  sorry

/-! ## 8. Section 6 — consequences -/

/-- Corollary 6.1: existence of minimisers of coercive, weakly sequentially l.s.c. energies
over `𝒩_N`. Coercivity is phrased with the W^{1,p} norm: sublevel sets are bounded in
`W^{1,p}(Ω)`, i.e. the function and some weak gradient have uniformly bounded `L^p` norms.
`E` is assumed to be invariant under a.e. equality. -/
theorem corollary_6_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {N : ℕ} (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 < p)
    (E : (Rd d → ℝ) → EReal)
    (hE_ae : ∀ u v : Rd d → ℝ, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (hcoer : ∀ M : EReal, ∃ R : ℝ≥0∞, ∀ v : Rd d → ℝ, E v ≤ M →
      ∃ g : Fin d → Rd d → ℝ, (∀ i, HasWeakDeriv Ω v (g i) (EuclideanSpace.single i 1)) ∧
        eLpNorm v p (volume.restrict Ω) ≤ R ∧ ∀ i, eLpNorm (g i) p (volume.restrict Ω) ≤ R)
    (hlsc : ∀ (vn : ℕ → Rd d → ℝ) (u : Rd d → ℝ), WeakConvW1p Ω p vn u →
      E u ≤ Filter.liminf (fun n => E (vn n)) atTop) :
    ∃ u ∈ NN_ae Ω N, ∀ v ∈ NN_ae Ω N, E u ≤ E v := by
  sorry

/-- Corollary 6.2: multiplying by a locally Lipschitz positive `φ`. -/
theorem corollary_6_2 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) {N : ℕ}
    (φ : Rd d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφlip : LocallyLipschitzOn Ω φ)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, ∃ v ∈ NN Ω N, ∀ x ∈ Ω, un n x = φ x * v x)
    (u : Rd d → ℝ) (hu : InW11loc Ω u) (hconv : TendstoL1loc Ω un u) :
    ∃ v ∈ NN_ae Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

end ReLUClosed
