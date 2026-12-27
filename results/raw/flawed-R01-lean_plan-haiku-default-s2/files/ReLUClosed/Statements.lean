import Mathlib

/-!
# Formalisation plan for Theorem 1.1 (Weak closedness of shallow ReLU networks)

This file contains **statements only**. Every `sorry` is a proof obligation.
Results from the literature that are not in Mathlib are stated as `axiom`s
(section "Literature inputs"). Every result proved in the paper is stated as a
theorem with `sorry` and must be proved in Lean.

Conventions:
* `Vec d := EuclideanSpace ℝ (Fin d)`, Lebesgue measure `volume`.
* Parameters θ = (w,b) are `Neuron d`, with `‖w‖ = 1` as a field.
* Affine functions A are `Aff d := Vec d × ℝ`, with `(v,q) ↦ x ↦ ⟪v,x⟫ + q`.
  Convergence in A is product convergence, i.e. coefficientwise convergence.
* `ENNReal` integrals are used wherever integrability is not known, to avoid the
  Bochner-integral junk value.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

open Classical

namespace ReLUClosed

variable {d : ℕ}

/-! ## 1. Basic definitions -/

/-- Euclidean space `ℝ^d`. -/
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation σ(t) = max(t,0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- A neuron parameter θ = (w,b) with |w| = 1 (Section 2 of the paper). -/
structure Neuron (d : ℕ) where
  w : Vec d
  b : ℝ
  norm_w : ‖w‖ = 1

/-- −θ = (−w,−b). -/
def Neuron.flip (θ : Neuron d) : Neuron d where
  w := -θ.w
  b := -θ.b
  norm_w := by rw [norm_neg, θ.norm_w]

/-- z_θ(x) = w·x + b. -/
def zeta (θ : Neuron d) (x : Vec d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane H_θ = {z_θ = 0}. -/
def hyp (θ : Neuron d) : Set (Vec d) := {x | zeta θ x = 0}

/-- Affine functions on ℝ^d, as pairs (v,q); the product topology is the topology of A. -/
abbrev Aff (d : ℕ) : Type := Vec d × ℝ

/-- Evaluation of an affine function x ↦ v·x + q. -/
def Aff.eval (ℓ : Aff d) (x : Vec d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- The affine function z_θ, as an element of A. -/
def Neuron.toAff (θ : Neuron d) : Aff d := (θ.w, θ.b)

/-- NN: functions of the form (1.1) with at most N neurons (a_i = 0 allowed). -/
def Net (d N : ℕ) : Set (Vec d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Neuron d) (c : ℝ),
        ∀ x, u x = ∑ i, a i * relu (zeta (θ i) x) + c}

/-- NN as a subset of L¹_loc(Ω) classes: agreement a.e. on Ω with a network. -/
def NNae (Ω : Set (Vec d)) (N : ℕ) : Set (Vec d → ℝ) :=
  {u | ∃ v ∈ Net d N, u =ᵐ[volume.restrict Ω] v}

/-! ## 2. Sobolev spaces (weak derivatives tested against C_c^∞) -/

/-- ∂_i φ(x). -/
def partialD (i : Fin d) (φ : Vec d → ℝ) (x : Vec d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- f ∈ L¹_loc(Ω). -/
def IsLocInt (Ω : Set (Vec d)) (f : Vec d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω → IntegrableOn f K

/-- `g` is the weak i-th partial derivative of `f` on Ω. -/
def IsWeakDeriv (Ω : Set (Vec d)) (f g : Vec d → ℝ) (i : Fin d) : Prop :=
  ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * partialD i φ x = -∫ x, g x * φ x

/-- f ∈ W^{1,p}(Ω) for a given exponent p ∈ [1,∞]. -/
def InW1p (Ω : Set (Vec d)) (p : ℝ≥0∞) (f : Vec d → ℝ) : Prop :=
  MemLp f p (volume.restrict Ω) ∧
    ∃ g : Fin d → Vec d → ℝ, (∀ i, MemLp (g i) p (volume.restrict Ω)) ∧
      ∀ i, IsWeakDeriv Ω f (g i) i

/-- f ∈ W^{1,1}_loc(Ω): f and its weak gradient are locally integrable. -/
def InW11loc (Ω : Set (Vec d)) (f : Vec d → ℝ) : Prop :=
  IsLocInt Ω f ∧ ∃ g : Fin d → Vec d → ℝ, (∀ i, IsLocInt Ω (g i)) ∧
    ∀ i, IsWeakDeriv Ω f (g i) i

/-- f ∈ W^{1,1}(Ω) (global, used for balls B). -/
def InW11 (Ω : Set (Vec d)) (f : Vec d → ℝ) : Prop :=
  InW1p Ω 1 f

/-- Convergence in L¹_loc(Ω): u_n → f on every compact K ⊆ Ω. -/
def ConvL1loc (Ω : Set (Vec d)) (u : ℕ → Vec d → ℝ) (f : Vec d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |u n x - f x|) atTop (𝓝 0)

/-- Weak convergence in W^{1,p}(Ω), with `q` the dual exponent of `p`
(q = 1 when p = ∞, giving weak-* convergence).
Formalised as: u_n ⇀ f and ∇u_n ⇀ ∇f weakly in L^p(Ω), tested against L^q(Ω).
This is equivalent to weak convergence in W^{1,p}(Ω) because W^{1,p}(Ω) embeds
isometrically as a closed subspace of L^p(Ω)^{1+d}. For p = ∞ it is weak-*. -/
def WeakW1p (Ω : Set (Vec d)) (q : ℝ≥0∞) (u : ℕ → Vec d → ℝ) (f : Vec d → ℝ) : Prop :=
  ∃ (gu : ℕ → Fin d → Vec d → ℝ) (gf : Fin d → Vec d → ℝ),
    (∀ n i, IsWeakDeriv Ω (u n) (gu n i) i) ∧ (∀ i, IsWeakDeriv Ω f (gf i) i) ∧
    ∀ h : Vec d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, f x * h x)) ∧
      ∀ i, Tendsto (fun n => ∫ x in Ω, gu n i x * h x) atTop
        (𝓝 (∫ x in Ω, gf i x * h x))

/-! ## 3. Literature inputs (not in Mathlib; stated as axioms) -/

/-- [Rellich–Kondrachov, compact embedding W^{1,1}(B) ↪ L¹(B) for a ball B]:
weak convergence in W^{1,1}(B) implies strong convergence in L¹(B). -/
axiom rellich_kondrachov_ball (c : Vec d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → Vec d → ℝ) (f : Vec d → ℝ) :
    WeakW1p (Metric.ball c r) 1 u f →
      Tendsto (fun n => ∫⁻ x in Metric.ball c r, ENNReal.ofReal |u n x - f x|) atTop (𝓝 0)

/-- [Weak (weak-*) sequential compactness of bounded sets in W^{1,p}(Ω), 1 < p ≤ ∞,
Ω bounded open; Banach–Alaoglu + Eberlein–Šmulian + reflexivity of L^p, 1<p<∞.]
Stated with the dual exponent `q`. -/
axiom weak_compactness_W1p (Ω : Set (Vec d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) (hp : 1 < p) (hq : p.HolderConjugate q) (u : ℕ → Vec d → ℝ) (M : ℝ) :
    (∀ n, InW1p Ω p (u n)) →
    (∀ n, ∃ g : Fin d → Vec d → ℝ, (∀ i, IsWeakDeriv Ω (u n) (g i) i) ∧
        eLpNorm (u n) p (volume.restrict Ω) +
          ∑ i, eLpNorm (g i) p (volume.restrict Ω) ≤ ENNReal.ofReal M) →
    ∃ (φ : ℕ → ℕ) (f : Vec d → ℝ), StrictMono φ ∧ InW1p Ω p f ∧
      WeakW1p Ω q (fun n => u (φ n)) f

/-- [Rademacher + weak derivative of Lipschitz functions]: a Lipschitz function on a
bounded open set is in W^{1,∞}(Ω), with weak gradient equal to its a.e. gradient. -/
axiom lipschitz_mem_W1infty (Ω : Set (Vec d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (f : Vec d → ℝ) : (∃ K : NNReal, LipschitzOnWith K f Ω) → InW1p Ω ⊤ f

/-! ## 4. Elementary identities -/

/-- σ(t) = σ(−t) + t, i.e. identity (2.1) with a = 1. -/
theorem relu_eq_relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-! ## 5. Section 2: preliminaries -/

/-- Lemma 2.1. Affine functions converging in L¹(K) for compact K with non-empty interior
converge in A, and the limit agrees a.e. with g on K.
Proof plan: ‖·‖_{L¹(K)} is a norm on the finite-dimensional space A (an affine function
vanishing a.e. on K vanishes on an open set, hence is zero). Cauchy ⇒ convergent in A
(finite-dimensional completeness); then L¹ convergence identifies the limit with g. -/
theorem lemma_2_1 (K : Set (Vec d)) (hK : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : Vec d → ℝ)
    (hL1 : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓlim : Aff d, Tendsto ℓ atTop (𝓝 ℓlim) ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓlim.eval x := by
  sorry

/-- Lemma 2.2. If q is affine, B = ball(c,r) meets H_θ, and q·1{z_θ>0} ∈ W^{1,1}(B),
then q = A·z_θ for some A ∈ ℝ.
Proof plan (paper): test the weak derivative against φ = ψ·χ(m z_θ) with ψ ∈ C_c^∞(B),
χ(0)=1. Use coordinates adapted to w (x = t·w + y, y ⊥ w) and Fubini, so that the
boundary term becomes a 1-D integration by parts on each slice. Then q = 0 on H_θ ∩ B,
which is a non-empty relatively open subset of H_θ, so q vanishes on all of H_θ. -/
theorem lemma_2_2 (θ : Neuron d) (c : Vec d) (r : ℝ) (hr : 0 < r)
    (hmeet : (hyp θ ∩ Metric.ball c r).Nonempty)
    (q : Aff d)
    (hW : InW11 (Metric.ball c r) (fun x => if 0 < zeta θ x then q.eval x else 0)) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-- (2.2) Affine functions on a bounded Ω are one neuron plus a constant (d ≥ 1). -/
theorem affine_as_one_neuron (hd : 1 ≤ d) (Ω : Set (Vec d)) (hΩb : Bornology.IsBounded Ω)
    (ℓ : Aff d) :
    ∃ (a : ℝ) (θ : Neuron d) (c : ℝ), ∀ x ∈ Ω, ℓ.eval x = a * relu (zeta θ x) + c := by
  sorry

/-! ## 6. Section 3: sorting the neurons -/

/-- Cluster data after Proposition 3.1: a partition of the neurons into L clusters,
with limiting parameters θ(k), hyperplanes pairwise distinct, and a sign convention
making z_{θ(k)} < 0 on Ω whenever H_{θ(k)} misses Ω. -/
structure Clustering (d N L : ℕ) (Ω : Set (Vec d)) where
  C : Fin L → Finset (Fin N)
  disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  ne : ∀ k, (C k).Nonempty
  lim : Fin L → Neuron d
  lim_distinct : ∀ k k', k ≠ k' → hyp (lim k) ≠ hyp (lim k')
  neg_of_not_meet : ∀ k, hyp (lim k) ∩ Ω = ∅ → ∀ x ∈ Ω, zeta (lim k) x < 0

/-- The sorted decomposition u_n = Σ_k v_{k,n} + ℓ_n on Ω, of a network sequence `u`
along a subsequence. Here `a`, `θ` are the coefficients and (sign-normalised) neuron
parameters along the subsequence, and `ℓ n` absorbs the constant, the affine neurons
and the sign-flip corrections (2.1). -/
structure SortedData (d N : ℕ) (Ω : Set (Vec d)) (u : ℕ → Vec d → ℝ) where
  L : ℕ
  cl : Clustering d N L Ω
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Neuron d
  ℓ : ℕ → Aff d
  /-- decomposition (3.2), on Ω -/
  rep : ∀ n x, x ∈ Ω →
    u n x = ∑ k : Fin L, ∑ i ∈ cl.C k, a n i * relu (zeta (θ n i) x) + (ℓ n).eval x
  /-- neuron convergence θ_{i,n} → θ(k) for i ∈ C_k (3.2) -/
  conv : ∀ k, ∀ i ∈ cl.C k, Tendsto (fun n => (θ n i).toAff) atTop (𝓝 (cl.lim k).toAff)
  /-- Prop 3.1 (i): clusters whose hyperplane misses Ω vanish on compacts, eventually -/
  vanish : ∀ k, hyp (cl.lim k) ∩ Ω = ∅ → ∀ D, IsCompact D → D ⊆ Ω →
    ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ cl.C k, a n i * relu (zeta (θ n i) x) = 0
  /-- Prop 3.1 (ii): if all L clusters meet Ω and there are N of them, ℓ_n is constant -/
  const_of_full : (Finset.univ.filter (fun k : Fin L => (hyp (cl.lim k) ∩ Ω).Nonempty)).card = N →
    ∀ n, (ℓ n).1 = 0

/-- Proposition 3.1. After passing to a subsequence φ, the neurons can be sorted into
clusters. The sign-normalised family `θ` is ±θ_{·,φ n}, where the sign flip is absorbed
into ℓ. -/
theorem prop_3_1 {d N : ℕ} (Ω : Set (Vec d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω)
    (u : ℕ → Vec d → ℝ) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Neuron d) (c : ℕ → ℝ)
    (hrep : ∀ n x, u n x = ∑ i, a n i * relu (zeta (θ n i) x) + c n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ sd : SortedData d N Ω (fun n => u (φ n)),
        (∀ n i, sd.a n i = a (φ n) i) ∧
        (∀ n i, sd.θ n i = θ (φ n) i ∨ sd.θ n i = (θ (φ n) i).flip) := by
  sorry

/-! ## 7. Section 4: the affine function produced by a cluster -/

/-- P_{k,n} = Σ_{i ∈ C_k} a_{i,n} z_{i,n} ∈ A (4.1). -/
def clusterP {d N : ℕ} {Ω : Set (Vec d)} {u : ℕ → Vec d → ℝ}
    (sd : SortedData d N Ω u) (k : Fin sd.L) (n : ℕ) : Aff d :=
  ∑ i ∈ sd.cl.C k, sd.a n i • (sd.θ n i).toAff

/-- Proposition 4.1. For every k with H_{θ(k)} ∩ Ω ≠ ∅ there is A_k ∈ ℝ with
P_{k,n} → A_k z_{θ(k)} in A. Here `u` is the (already passed to) subsequence, and
`hconv` is L¹_loc convergence of `u` to `f`; subsequences do not change the limit.
Proof plan (paper): choose x0 ∈ H_k ∩ Ω on no other H_j (a finite union of
proper affine subspaces of H_k has empty interior in H_k); take a ball B around x0
whose closure avoids all H_j, j ≠ k. Then u_n = v_{k,n} + m_n on B (m_n affine).
On B^- the cluster vanishes, so m_n converges by Lemma 2.1. On B^+, v_{k,n} = P_{k,n},
so P_{k,n} → u − m in L¹, and Lemma 2.1 applies. Hence u = m + q·1{z_k>0} on B,
and Lemma 2.2 gives q = A_k z_k. -/
theorem prop_4_1 {d N : ℕ} {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {u : ℕ → Vec d → ℝ} (sd : SortedData d N Ω u)
    (f : Vec d → ℝ) (hconv : ConvL1loc Ω u f) (hf : InW11loc Ω f)
    (k : Fin sd.L) (hk : (hyp (sd.cl.lim k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (clusterP sd k) atTop (𝓝 (A • (sd.cl.lim k).toAff)) := by
  sorry

/-! ## 8. Section 5: passage to the limit -/

/-- Proposition 5.1 (REPAIRED; see the plan). The affine parts ℓ_n converge in A to ℓlim,
and f = ℓlim + Σ_{k∈K} A_k σ(z_k) almost everywhere on Ω.

Proof plan (replaces the paper's (5.2), whose uniform bound needs Σ_i |a_{i,n}| bounded,
which is not established):
  (a) Choose a ball B_0 whose closure lies in Ω and misses every H_k, k ∈ K.
      There each sign pattern is eventually fixed, so v_{k,n} = ε_k P_{k,n} with
      ε_k ∈ {0,1} (k∈K) and v_{k,n} = 0 (k∉K). Hence ℓ_n = u_n − Σ ε_k P_{k,n} on B_0,
      which is Cauchy in L¹(B_0). Lemma 2.1 gives ℓ_n → ℓlim in A.
  (b) For every ball B with closure in Ω ∖ ⋃_{k∈K} H_k, the same argument gives
      f = ℓlim + Σ_{k∈K} A_k σ(z_k) a.e. on B (use σ(z_k) = ε_k z_k on B).
  (c) Ω ∖ ⋃ H_k is open, hence a countable union of such balls; each H_k is
      Lebesgue-null (Mathlib: `Measure.addHaar_affineSubspace`). Conclude a.e. on Ω. -/
theorem prop_5_1 {d N : ℕ} {Ω : Set (Vec d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω)
    {u : ℕ → Vec d → ℝ} (f : Vec d → ℝ) (hconv : ConvL1loc Ω u f) (hf : InW11loc Ω f)
    (sd : SortedData d N Ω u) :
    ∃ (A : Fin sd.L → ℝ) (ℓlim : Aff d),
      Tendsto sd.ℓ atTop (𝓝 ℓlim) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        f x = ℓlim.eval x +
          ∑ k ∈ Finset.univ.filter (fun k : Fin sd.L => (hyp (sd.cl.lim k) ∩ Ω).Nonempty),
            A k * relu (zeta (sd.cl.lim k) x) := by
  sorry

/-! ## 9. Main theorem -/

/-- **Theorem 1.1**, first statement: L¹_loc convergence with W^{1,1}_loc limit.
Proof plan: apply `prop_3_1` (subsequence), `prop_5_1` (a.e. representation),
then count neurons. Let K = {k : H_k ∩ Ω ≠ ∅}, |K| ≤ N.
  * |K| = N: ℓlim.1 = 0 (limit of `const_of_full`), so f = const + Σ_{k∈K} A_k σ(z_k):
    N neurons, after re-indexing K by Fin N.
  * |K| ≤ N−1: write ℓlim = a·σ(z) + c via `affine_as_one_neuron`; total ≤ N neurons.
Subsequence harmlessness: the limit f is the same along φ. -/
theorem main_theorem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Ω : Set (Vec d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (u : ℕ → Vec d → ℝ) (hu : ∀ n, u n ∈ Net d N)
    (f : Vec d → ℝ) (hconv : ConvL1loc Ω u f) (hf : InW11loc Ω f) :
    f ∈ NNae Ω N := by
  sorry

/-- **Theorem 1.1**, second statement: weak convergence in W^{1,p}(Ω) (1 ≤ p < ∞),
or weak-* in W^{1,∞}(Ω), implies the same conclusion.
Proof plan: restriction to a ball B with closure in Ω gives weak convergence in W^{1,1}(B)
(B bounded, Hölder). Rellich–Kondrachov (axiom) gives L¹(B) convergence. Cover compacts
by finitely many balls to get L¹_loc convergence. W^{1,p} ⊂ W^{1,1}_loc, then apply
`main_theorem`. -/
theorem main_theorem_weak {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Ω : Set (Vec d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) (hpq : p.HolderConjugate q) (hp : 1 ≤ p)
    (u : ℕ → Vec d → ℝ) (hu : ∀ n, u n ∈ Net d N)
    (f : Vec d → ℝ) (hw : WeakW1p Ω q u f) (hf : InW1p Ω p f) :
    f ∈ NNae Ω N := by
  sorry

/-! ## 10. Section 6: consequences -/

/-- Corollary 6.1: minimisers of coercive, weakly sequentially l.s.c. energies over NN. -/
theorem corollary_6_1 {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Ω : Set (Vec d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) (hpq : p.HolderConjugate q) (hp1 : 1 < p)
    (E : (Vec d → ℝ) → EReal)
    -- E only sees the a.e.-class on Ω (needed: the proof yields a network a.e. equal to f)
    (hinv : ∀ v w : Vec d → ℝ, v =ᵐ[volume.restrict Ω] w → E v = E w)
    (hcoer : ∀ M : EReal, ∃ R : ℝ, ∀ v : Vec d → ℝ, E v ≤ M →
        ∃ g : Fin d → Vec d → ℝ, (∀ i, IsWeakDeriv Ω v (g i) i) ∧
          eLpNorm v p (volume.restrict Ω) + ∑ i, eLpNorm (g i) p (volume.restrict Ω)
            ≤ ENNReal.ofReal R)
    (hlsc : ∀ (u : ℕ → Vec d → ℝ) (f : Vec d → ℝ), WeakW1p Ω q u f →
        E f ≤ Filter.liminf (fun n => E (u n)) atTop)
    (hfin : ∃ v ∈ Net d N, E v < ⊤) :
    ∃ f ∈ Net d N, ∀ g ∈ Net d N, E f ≤ E g := by
  sorry

/-- Corollary 6.2: networks multiplied by a fixed locally Lipschitz positive weight φ. -/
theorem corollary_6_2 {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Ω : Set (Vec d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (φ : Vec d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφloc : LocallyLipschitzOn Ω φ)
    (u : ℕ → Vec d → ℝ) (hu : ∀ n, ∃ v ∈ Net d N, ∀ x ∈ Ω, u n x = φ x * v x)
    (f : Vec d → ℝ) (hconv : ConvL1loc Ω u f) (hf : InW11loc Ω f) :
    ∃ v ∈ Net d N, f =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

end ReLUClosed
