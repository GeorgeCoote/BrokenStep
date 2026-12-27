import Mathlib

/-!
# Formalisation skeleton: weak closedness of shallow ReLU networks of fixed width

Paper: "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces"
(Theorem 1.1 and its intermediate results).

Conventions
* `sorry` marks a proof obligation (planned proof given in the accompanying Plan.md).
* `axiom` is used only for standard results from the literature that are not in Mathlib
  (Rellich–Kondrachov in weak form, weak sequential compactness in W^{1,p}).
* Nothing proved in the paper is assumed as an axiom.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace ShallowReLU

variable {d N : ℕ}

/-! ## 0. Basic objects -/

/-- Euclidean space `ℝ^d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation `σ(t) = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A normalised parameter `θ = (w, b)` with `|w| = 1` (paper §2). -/
structure Param (d : ℕ) where
  w : Vec d
  b : ℝ
  norm_w : ‖w‖ = 1

/-- `z_θ(x) = w·x + b`. -/
def Param.z (θ : Param d) (x : Vec d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane `H_θ = {z_θ = 0}`. -/
def Param.H (θ : Param d) : Set (Vec d) := {x | θ.z x = 0}

/-- `-θ = (-w, -b)`. -/
def Param.neg (θ : Param d) : Param d :=
  ⟨-θ.w, -θ.b, by rw [norm_neg, θ.norm_w]⟩

/-- The space `A` of affine functions `x ↦ v·x + q`. -/
structure Aff (d : ℕ) where
  v : Vec d
  q : ℝ

def Aff.eval (ℓ : Aff d) (x : Vec d) : ℝ := inner ℝ ℓ.v x + ℓ.q

/-- Convergence in `A` (coefficientwise; equivalently uniform on bounded sets). -/
def AffTendsto (ℓ : ℕ → Aff d) (ℓ0 : Aff d) : Prop :=
  Tendsto (fun n => (ℓ n).v) atTop (𝓝 ℓ0.v) ∧ Tendsto (fun n => (ℓ n).q) atTop (𝓝 ℓ0.q)

/-- A network with `N` neurons (zero output weights allowed, so this is "at most N"). -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval (f : Net d N) (x : Vec d) : ℝ :=
  ∑ i, f.a i * relu ((f.θ i).z x) + f.c

/-- `NN_N(Ω)`: functions on `Ω` agreeing a.e. with a network with at most `N` neurons (eq. (1.1)). -/
def NN (Ω : Set (Vec d)) (N : ℕ) : Set (Vec d → ℝ) :=
  {u | ∃ f : Net d N, ∀ᵐ x ∂(volume.restrict Ω), u x = f.eval x}

/-! ## 0'. Sobolev-type notions (not in Mathlib at the required generality) -/

/-- `C^1_c(Ω)` test functions. -/
def TestFun (Ω : Set (Vec d)) : Set (Vec d → ℝ) :=
  {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- `G : Ω → ℝ^d` is the weak gradient of `u` on `Ω`, and `u, G` are integrable on `Ω`. -/
def HasWeakGrad (Ω : Set (Vec d)) (u : Vec d → ℝ) (G : Vec d → Vec d) : Prop :=
  IntegrableOn u Ω ∧ IntegrableOn (fun x => ‖G x‖) Ω ∧
    ∀ φ ∈ TestFun Ω, ∀ v : Vec d,
      ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, inner ℝ (G x) v * φ x

/-- `u ∈ W^{1,1}(U)`. -/
def IsW11 (U : Set (Vec d)) (u : Vec d → ℝ) : Prop := ∃ G, HasWeakGrad U u G

/-- `u ∈ W^{1,1}_loc(Ω)`: `u ∈ W^{1,1}(U)` for every open `U` with compact closure in `Ω`. -/
def IsW11loc (Ω : Set (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∀ U : Set (Vec d), IsOpen U → IsCompact (closure U) → closure U ⊆ Ω → IsW11 U u

/-- Weak convergence `u_n ⇀ u` in `W^{1,p}(Ω)` (weak-∗ if `p = ∞`), tested against the dual
exponent. Values and weak gradients are both required to converge weakly in `L^p`. -/
def WeakConvW1p (Ω : Set (Vec d)) (p : ℝ≥0∞) (un : ℕ → Vec d → ℝ) (u : Vec d → ℝ) : Prop :=
  ∃ (Gn : ℕ → Vec d → Vec d) (G : Vec d → Vec d),
    (∀ n, HasWeakGrad Ω (un n) (Gn n)) ∧ HasWeakGrad Ω u G ∧
    (∀ g : Vec d → ℝ, MemLp g (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x))) ∧
    (∀ i : Fin d, ∀ g : Vec d → ℝ, MemLp g (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (Gn n x) (EuclideanSpace.single i 1) * g x)
          atTop (𝓝 (∫ x in Ω, inner ℝ (G x) (EuclideanSpace.single i 1) * g x)))

/-- `{u_n}` is bounded in `W^{1,p}(Ω)`. -/
def BoundedW1p (Ω : Set (Vec d)) (p : ℝ≥0∞) (un : ℕ → Vec d → ℝ) : Prop :=
  ∃ Gn : ℕ → Vec d → Vec d, (∀ n, HasWeakGrad Ω (un n) (Gn n)) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      eLpNorm (un n) p (volume.restrict Ω) ≤ C ∧
      eLpNorm (fun x => ‖Gn n x‖) p (volume.restrict Ω) ≤ C

/-- Balls, the only shape of `B` used in the paper's Sobolev arguments. -/
def IsBall (B : Set (Vec d)) : Prop := ∃ (c : Vec d) (r : ℝ), 0 < r ∧ B = Metric.ball c r

/-- Local `L^1` convergence on compact subsets of `Ω`. -/
def L1locConv (Ω : Set (Vec d)) (un : ℕ → Vec d → ℝ) (u : Vec d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)

/-! ## 0''. Standard results from the literature (not in Mathlib) -/

/-- **Rellich–Kondrachov (weak form).** On a ball `B`, `W^{1,1}(B) ↪ L^1(B)` is compact, so a
weakly convergent sequence in `W^{1,1}(B)` converges strongly in `L^1(B)`.
Standard; used once, in Theorem 1.1, second statement. -/
axiom rellich_weak_to_strong (B : Set (Vec d)) (hB : IsBall B) (un : ℕ → Vec d → ℝ)
    (u : Vec d → ℝ) (hw : WeakConvW1p B 1 un u) :
    Tendsto (fun n => ∫ x in B, |un n x - u x|) atTop (𝓝 0)

/-- **Weak (weak-∗) sequential compactness in `W^{1,p}`**, `1 < p ≤ ∞`, on bounded `Ω`.
Standard (reflexivity for `1 < p < ∞`; separable predual for `p = ∞`). Used in Corollary 6.1. -/
axiom weak_subseq_W1p (Ω : Set (Vec d)) (p : ℝ≥0∞) (hp : 1 < p) (hΩ : Bornology.IsBounded Ω)
    (un : ℕ → Vec d → ℝ) (hb : BoundedW1p Ω p un) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ u : Vec d → ℝ, WeakConvW1p Ω p (fun n => un (φ n)) u

/-! ## 1. Elementary facts (Section 2) -/

/-- `σ(t) = σ(-t) + t`, the identity (2.1) at `a = 1`. Provable. -/
theorem relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -t ≤ 0)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -t)]; ring

/-- (2.2): on a bounded set `Ω ⊆ B(0, ρ)`, a non-constant affine function costs one neuron. -/
theorem affine_costs_one_neuron {Ω : Set (Vec d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (ℓ : Aff d) (hv : ℓ.v ≠ 0) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, ℓ.eval x = a * relu (θ.z x) + c := by
  sorry -- take a = ‖v‖, w = v/‖v‖, b = ρ, c = q - ‖v‖ρ; the ReLU argument is ≥ 0 on Ω by Cauchy–Schwarz.

/-- **Lemma 2.1.** An `L^1(K)`-convergent sequence of affine functions (K compact with nonempty
interior) converges in `A`, and the limit equals `g` a.e. on `K`. Proof: `‖·‖_{L^1(K)}` is a norm on
the finite-dimensional space `A` (an affine function vanishing a.e. on `K` vanishes on an open set),
so the sequence is Cauchy in `A`. -/
theorem affine_limit_of_L1 {K : Set (Vec d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : Vec d → ℝ) (hg : IntegrableOn g K)
    (hconv : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ0 : Aff d, AffTendsto ℓ ℓ0 ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ0.eval x := by
  sorry

/-- **Lemma 2.2.** If `q 1_{z_θ > 0}` is in `W^{1,1}(B)` for a ball `B` meeting `H_θ`, then
`q = A z_θ` for some `A ∈ ℝ`. Proof in the paper: integrate `∂_w(qφ)` over the half-space and test
with `φ = ψ χ(m z_θ)`, `m → ∞`. Formal plan: reduce to a 1-D Fubini/FTC computation in coordinates
with `e_1 = w`, or accept the half-space Gauss–Green formula as a further standard axiom. -/
theorem jump_forces_multiple (θ : Param d) (B : Set (Vec d)) (hB : IsBall B)
    (hmeet : (θ.H ∩ B).Nonempty) (q : Aff d)
    (hW : IsW11 B (Set.indicator {x | 0 < θ.z x} q.eval)) :
    ∃ A : ℝ, q.v = A • θ.w ∧ q.q = A * θ.b := by
  sorry

/-! ## 2'. Bad set and balls -/

/-- Points lying on two distinct hyperplanes of a finite family (the set `Z` in the repaired
argument). -/
def Hyperplanes {M : ℕ} (θ : Fin M → Param d) (j : Fin M) : Set (Vec d) := (θ j).H

def BadSet {M : ℕ} (θ : Fin M → Param d) : Set (Vec d) :=
  {x | ∃ j l : Fin M, j ≠ l ∧ x ∈ Hyperplanes θ j ∧ x ∈ Hyperplanes θ l}

/-- `Z` is Lebesgue-null: finite union of affine subspaces of codimension ≥ 2 (or empty), and
`Mathlib.MeasureTheory.Measure.addHaar_affineSubspace` gives measure zero. -/
theorem badSet_null {M : ℕ} (θ : Fin M → Param d) (hdistinct : ∀ j l, j ≠ l → θ j ≠ θ l ∧ θ j ≠ (θ l).neg) :
    volume (BadSet θ) = 0 := by
  sorry

/-! ## 3. Sorting the neurons (Section 3) -/

/-- A parametrised representation `u_n = Σ_i a_{i,n} σ(z_{θ_{i,n}}) + c_n` along a sequence. -/
structure Rep (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Param d
  c : ℕ → ℝ

def Rep.netFun (R : Rep d N) (n : ℕ) (x : Vec d) : ℝ :=
  ∑ i, R.a n i * relu ((R.θ n i).z x) + R.c n

/-- The cluster sum `v_{k,n} = Σ_{i ∈ C_k} a_{i,n} σ(z_{i,n})`. -/
def Rep.clusterSum (R : Rep d N) (C : Finset (Fin N)) (n : ℕ) (x : Vec d) : ℝ :=
  ∑ i ∈ C, R.a n i * relu ((R.θ n i).z x)

/-- The affine function `P_{k,n} = Σ_{i ∈ C_k} a_{i,n} z_{i,n}` of (4.1). -/
def Rep.clusterAff (R : Rep d N) (C : Finset (Fin N)) (n : ℕ) : Aff d :=
  ⟨∑ i ∈ C, R.a n i • (R.θ n i).w, ∑ i ∈ C, R.a n i * (R.θ n i).b⟩

/-- Output of Proposition 3.1 (after passing to a subsequence and flipping signs).
`R0` is the subsequence of the original representation; `R` is the sign-flipped one,
with the same output weights; `ℓ n` absorbs the affine neurons, the linear terms from (2.1),
and the constants. -/
structure ClusterDecomp (d N : ℕ) (Ω : Set (Vec d)) (u : Vec d → ℝ) where
  L : ℕ
  hL : L ≤ N
  R0 : Rep d N
  R : Rep d N
  ha : ∀ n i, R.a n i = R0.a n i
  ℓ : ℕ → Aff d
  C : Fin L → Finset (Fin N)
  θ0 : Fin L → Param d
  nonempty : ∀ k, (C k).Nonempty
  disjoint : ∀ k l, k ≠ l → Disjoint (C k) (C l)
  distinct : ∀ k l, k ≠ l → θ0 k ≠ θ0 l ∧ θ0 k ≠ (θ0 l).neg
  conv : ∀ k, ∀ i ∈ C k,
    Tendsto (fun n => (R.θ n i).w) atTop (𝓝 (θ0 k).w) ∧
    Tendsto (fun n => (R.θ n i).b) atTop (𝓝 (θ0 k).b)
  rep : ∀ n, ∀ x ∈ Ω, R0.netFun n x = ∑ k, R.clusterSum (C k) n x + (ℓ n).eval x
  L1 : L1locConv Ω (fun n => R0.netFun n) u

/-- The active index set `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}`. -/
def ClusterDecomp.active {Ω : Set (Vec d)} {u : Vec d → ℝ} (D : ClusterDecomp d N Ω u) :
    Set (Fin D.L) :=
  {k | ((D.θ0 k).H ∩ Ω).Nonempty}

/-- **Proposition 3.1 (sorting).** For `Ω` open, bounded, connected, a representation converging
in `L^1_loc(Ω)` to `u` admits a cluster decomposition. -/
theorem sorting_neurons {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (R0 : Rep d N) (u : Vec d → ℝ)
    (hconv : L1locConv Ω (fun n => R0.netFun n) u) :
    Nonempty (ClusterDecomp d N Ω u) := by
  sorry

/-- **Proposition 3.1 (i).** Clusters with inactive hyperplanes vanish on compacts for large `n`. -/
theorem cluster_inactive_vanishes {Ω : Set (Vec d)} {u : Vec d → ℝ} (D : ClusterDecomp d N Ω u)
    (k : Fin D.L) (hk : k ∉ D.active) (K : Set (Vec d)) (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x ∈ K, D.R.clusterSum (D.C k) n x = 0 := by
  sorry

/-- **Proposition 3.1 (ii).** If all `N` hyperplanes are active, the affine part is constant. -/
theorem all_active_const {Ω : Set (Vec d)} {u : Vec d → ℝ} (D : ClusterDecomp d N Ω u)
    (hact : D.active = Set.univ) (hcard : D.L = N) :
    ∀ n, ∀ x y : Vec d, (D.ℓ n).eval x = (D.ℓ n).eval y := by
  sorry

/-! ## 4. The affine function produced by a cluster (Section 4) -/

/-- **Lemma 4.2 (local identification, repaired form).** Let `B` be a ball with closure in `Ω`,
and suppose `H_j ∩ B = ∅` for all `j ≠ k`. Then `P_{k,n} → A_k z_k` in `A` for some `A_k`, and
`v_{k,n} → A_k σ(z_k)` in `L^1(B)`. Proof is the paper's §4 argument restricted to `B`.
(This local form is what the paper's Proposition 5.1 really needs; see Plan.md, gap G1.) -/
theorem local_cluster_identification {Ω : Set (Vec d)} {u : Vec d → ℝ}
    (D : ClusterDecomp d N Ω u) (hu : IsW11loc Ω u)
    (k : Fin D.L) (hk : k ∈ D.active) (B : Set (Vec d)) (hB : IsBall B)
    (hBΩ : closure B ⊆ Ω) (hsep : ∀ j, j ≠ k → ((D.θ0 j).H ∩ B) = ∅) :
    ∃ A : ℝ, AffTendsto (fun n => D.R.clusterAff (D.C k) n)
        ⟨A • (D.θ0 k).w, A * (D.θ0 k).b⟩ ∧
      Tendsto (fun n => ∫ x in B, |D.R.clusterSum (D.C k) n x - A * relu ((D.θ0 k).z x)|)
        atTop (𝓝 0) := by
  sorry

/-- **Proposition 4.1.** For every active `k` there is `A_k ∈ ℝ` with `P_{k,n} → A_k z_k` in `A`.
Proof: apply Lemma 4.2 on a ball centred at a point of `H_k ∩ Ω` avoiding the other hyperplanes. -/
theorem cluster_affine_limit {Ω : Set (Vec d)} {u : Vec d → ℝ} (D : ClusterDecomp d N Ω u)
    (hu : IsW11loc Ω u) (k : Fin D.L) (hk : k ∈ D.active) :
    ∃ A : ℝ, AffTendsto (fun n => D.R.clusterAff (D.C k) n)
      ⟨A • (D.θ0 k).w, A * (D.θ0 k).b⟩ := by
  sorry

/-! ## 5. Passing to the limit (Section 5) -/

/-- **(5.1)** The affine functions `ℓ_n` converge in `A`, and `u` has the cluster form (5.1):
`u = Σ_{k ∈ K} A_k σ(z_k) + ℓ` a.e. on `Ω`, where `A_k` are the constants of Proposition 4.1
(and `A_k := 0` for inactive `k`). -/
theorem limit_cluster_form {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {u : Vec d → ℝ} (D : ClusterDecomp d N Ω u) (hu : IsW11loc Ω u) :
    ∃ (A : Fin D.L → ℝ) (ℓ : Aff d),
      (∀ k, k ∉ D.active → A k = 0) ∧
      AffTendsto D.ℓ ℓ ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k, A k * relu ((D.θ0 k).z x)) + ℓ.eval x := by
  sorry
  -- Proof: Lemma 4.2 + Prop 4.1 give A_k; apply Lemma 4.2 on balls B_x, x ∈ Ω \ BadSet,
  -- to identify `u - Σ A_k σ(z_k)` with the limit of ℓ_n on each ball; `badSet_null` finishes.

/-! ## 6. Main theorem -/

/-- **Theorem 1.1 (first statement).** `un ∈ NN_N(Ω)`, `un → u` in `L^1_loc(Ω)`,
`u ∈ W^{1,1}_loc(Ω)` ⇒ `u ∈ NN_N(Ω)`. No bound on parameters is assumed. -/
theorem main_theorem {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) (un : ℕ → Vec d → ℝ) (hun : ∀ n, un n ∈ NN Ω N)
    (u : Vec d → ℝ) (hconv : L1locConv Ω un u) (hu : IsW11loc Ω u) :
    u ∈ NN Ω N := by
  sorry

/-- **Theorem 1.1 (second statement).** Weak convergence in `W^{1,p}(Ω)`, `1 < p ≤ ∞`, of
networks with at most `N` neurons yields a limit in `NN_N(Ω)`. Uses `rellich_weak_to_strong`
on balls covering compact subsets, then `main_theorem`. -/
theorem main_theorem_weak {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 < p)
    (un : ℕ → Vec d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : Vec d → ℝ)
    (hw : WeakConvW1p Ω p un u) :
    u ∈ NN Ω N := by
  sorry

/-! ## 6'. Consequences -/

/-- **Corollary 6.1.** Coercive, weakly sequentially lower semicontinuous energies attain their
infimum over `NN_N(Ω)` for `1 < p ≤ ∞`. -/
theorem minimiser_exists {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 < p)
    (E : (Vec d → ℝ) → EReal)
    (hcoer : ∀ C : EReal, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ u, E u ≤ C →
        ∃ G, HasWeakGrad Ω u G ∧ eLpNorm u p (volume.restrict Ω) ≤ M ∧
          eLpNorm (fun x => ‖G x‖) p (volume.restrict Ω) ≤ M)
    (hlsc : ∀ (un : ℕ → Vec d → ℝ) (u : Vec d → ℝ), WeakConvW1p Ω p un u →
        E u ≤ liminf (fun n => E (un n)) atTop) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, E u ≤ E v := by
  sorry

/-- **Corollary 6.2.** Networks multiplied by a locally Lipschitz positive weight. -/
theorem weighted_closed {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hN : 1 ≤ N)
    (φ : Vec d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφL : LocallyLipschitzOn Ω φ)
    (vn : ℕ → Vec d → ℝ) (hvn : ∀ n, vn n ∈ NN Ω N) (u : Vec d → ℝ)
    (hconv : L1locConv Ω (fun n => fun x => φ x * vn n x) u) (hu : IsW11loc Ω u) :
    ∃ v ∈ NN Ω N, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := by
  sorry

/-! ## 6''. Examples

Examples are stated in dimension one, with `x : Vec 1` and coordinate `x 0`. -/

/-- The interval `(-1, 1)` in `ℝ^1`. -/
def Ω1 : Set (Vec 1) := {x | -1 < x 0 ∧ x 0 < 1}

/-- The Heaviside function `1_{x > 0}`. -/
def Heaviside : Vec 1 → ℝ := fun x => if 0 < x 0 then 1 else 0

/-- Example 6.3. The sequence `n σ(x + 1/n) - n σ(x)` (two neurons) converges in `L^1_loc((-1,1))`
to the Heaviside function, which lies in no `NN_N`; so `u ∈ W^{1,1}_loc` cannot be dropped. -/
theorem example_heaviside (un : ℕ → Vec 1 → ℝ)
    (hun : ∀ n, un n = fun x => (n : ℝ) * relu (x 0 + 1 / (n : ℝ)) - (n : ℝ) * relu (x 0)) :
    L1locConv Ω1 un Heaviside ∧ (∀ n, un n ∈ NN Ω1 2) ∧
      (∀ M : ℕ, Heaviside ∉ NN Ω1 M) ∧ ¬ IsW11loc Ω1 Heaviside := by
  sorry -- continuity of networks at 0 (one-sided limits differ); integration by parts for the last part

/-- Example 6.4. For the disconnected `Ω = (-1,0) ∪ (0,1)`, the sequence
`(n+1) σ(x + 1/n) - n σ(x)` converges in `L^1_loc(Ω)` to a `W^{1,∞}(Ω)` function `u` that lies
in no `NN_M(Ω)`. -/
theorem example_disconnected (un : ℕ → Vec 1 → ℝ)
    (hun : ∀ n, un n = fun x => ((n : ℝ) + 1) * relu (x 0 + 1 / (n : ℝ)) - (n : ℝ) * relu (x 0))
    (Ωd : Set (Vec 1)) (hΩd : Ωd = {x | x 0 ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1})
    (u : Vec 1 → ℝ) (hu : u = fun x => if x 0 < 0 then 0 else if 0 < x 0 then x 0 + 1 else 0) :
    L1locConv Ωd un u ∧ (∀ M : ℕ, u ∉ NN Ωd M) := by
  sorry -- networks are continuous on ℝ and the one-sided limits of u at 0 are 0 and 1

/-- Remark 5.2: `|x| ∈ NN_2((-1,1))` but `|x| ∉ NN_1((-1,1))`. -/
theorem abs_sharp :
    (fun x : Vec 1 => |x 0|) ∈ NN Ω1 2 ∧ (fun x : Vec 1 => |x 0|) ∉ NN Ω1 1 := by
  sorry

end ShallowReLU
