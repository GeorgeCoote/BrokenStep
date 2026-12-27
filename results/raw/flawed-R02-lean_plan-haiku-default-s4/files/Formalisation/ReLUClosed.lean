import Mathlib

/-!
# Formal skeleton: weak closedness of shallow ReLU networks of fixed width

Statements for Martinet–Bungert style closedness (paper.pdf, Theorem 1.1).
All proofs are `sorry` at this stage; the statements are the deliverable.

Conventions
* `Rd d` is Euclidean ℝ^d; `volume` is Lebesgue measure.
* `Param d` is θ = (w,b) with ‖w‖ = 1; `neuron θ x = σ(w·x+b)`.
* `AffPar d = ℝ^d × ℝ` parametrises affine functions `aff p x = v·x + q`.
  Its product topology is coefficientwise convergence, i.e. convergence in 𝒜.
* Equalities "a.e. on Ω" are `∀ᵐ x ∂(volume.restrict Ω), …`.
* The only axiom is `rellich_kondrachov_ball` (standard, absent from Mathlib).
  Every other result, including Lemmas 2.1, 2.2, Propositions 3.1, 4.1, 5.1 and
  Theorem 1.1, is a `theorem` to be proved.
-/

open MeasureTheory Filter Topology Set Metric Finset
open scoped ENNReal Classical

noncomputable section

namespace ReLUClosed

/-! ## §0. Basic objects -/

/-- Euclidean space ℝ^d. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The ReLU activation σ(t) = max(t,0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- θ = (w,b) with |w| = 1. The hyperplane is `{w·x+b = 0}`. -/
structure Param (d : ℕ) where
  w : Rd d
  b : ℝ
  hw : ‖w‖ = 1

namespace Param

/-- z_θ(x) = w·x + b. -/
def z (θ : Param d) (x : Rd d) : ℝ := inner ℝ θ.w x + θ.b

/-- −θ = (−w,−b). -/
def neg (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by rw [norm_neg, θ.hw]⟩

/-- H_θ = {z_θ = 0}. -/
def hyp (θ : Param d) : Set (Rd d) := {x | θ.z x = 0}

end Param

/-- The neuron x ↦ σ(z_θ(x)). -/
def neuron (θ : Param d) (x : Rd d) : ℝ := relu (θ.z x)

/-- Parameters (v,q) of the affine function x ↦ v·x+q. This is the space 𝒜 ≅ ℝ^d × ℝ. -/
abbrev AffPar (d : ℕ) := Rd d × ℝ

/-- Evaluation of affine parameters. -/
def aff (p : AffPar d) (x : Rd d) : ℝ := inner ℝ p.1 x + p.2

/-- The affine function (w,b) corresponding to a hyperplane parameter. -/
def AffPar.ofParam (θ : Param d) : AffPar d := (θ.w, θ.b)

/-- Networks with at most N neurons plus a constant, as in (1.1). Zero weights allowed. -/
def NetFun (d N : ℕ) : Set (Rd d → ℝ) :=
  {f | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
        ∀ x, f x = ∑ i, a i * neuron (θ i) x + c}

/-- u ∈ 𝒩_N as an element of L¹_loc(Ω): it agrees a.e. on Ω with a network. -/
def InNet (Ω : Set (Rd d)) (N : ℕ) (u : Rd d → ℝ) : Prop :=
  ∃ f ∈ NetFun d N, ∀ᵐ x ∂(volume.restrict Ω), u x = f x

/-- φ·𝒩_N, the set used in Corollary 6.2. -/
def InPhiNet (φ : Rd d → ℝ) (Ω : Set (Rd d)) (N : ℕ) (u : Rd d → ℝ) : Prop :=
  ∃ v, InNet Ω N v ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x

/-! ## §0b. Sobolev notions (hand-written; Mathlib's `Distribution/Sobolev.lean` is Bessel-potential) -/

/-- φ ∈ C_c^∞(Ω). -/
def IsTestFun (Ω : Set (Rd d)) (φ : Rd d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak derivative of `u` on Ω in direction `v`:
`∫ u ∂_v φ = −∫ g φ` for all test functions φ, with `u,g` locally integrable on Ω. -/
def HasWeakDirDeriv (Ω : Set (Rd d)) (u g : Rd d → ℝ) (v : Rd d) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
  ∀ φ, IsTestFun Ω φ →
    ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, g x * φ x

/-- `G i` is the weak partial derivative ∂_{e_i} u on Ω. -/
def HasWeakGrad (Ω : Set (Rd d)) (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : Prop :=
  ∀ i, HasWeakDirDeriv Ω u (G i) (EuclideanSpace.single i 1)

/-- u ∈ W^{1,1}_loc(Ω): u and its weak gradient are locally integrable.
(Local integrability of `u` is included in `HasWeakDirDeriv`; `d ≥ 1` is implicit.) -/
def IsW11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  ∃ G, HasWeakGrad Ω u G

/-- ∫_S |f_n − f| → 0 (for a set S). -/
def TendstoL1 (S : Set (Rd d)) (fn : ℕ → Rd d → ℝ) (f : Rd d → ℝ) : Prop :=
  Tendsto (fun n => ∫⁻ x in S, ENNReal.ofReal |fn n x - f x|) atTop (𝓝 0)

/-- u_n → u in L¹_loc(Ω). -/
def TendstoL1loc (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K, K ⊆ Ω → IsCompact K → TendstoL1 K un u

/-- f_n ⇀ f in L^p(Ω) in the sense of pairing with L^q, where (p,q) are Hölder conjugate.
For p = ∞, q = 1 this is weak-∗ convergence; for p = 1, q = ∞ it is weak convergence. -/
def WeakLp (Ω : Set (Rd d)) (q : ℝ≥0∞) (fn : ℕ → Rd d → ℝ) (f : Rd d → ℝ) : Prop :=
  ∀ g : Rd d → ℝ, MemLp g q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, fn n x * g x) atTop (𝓝 (∫ x in Ω, f x * g x))

/-- Weak convergence in W^{1,p}(Ω): weak convergence of values and of each partial gradient. -/
def WeakW1p (Ω : Set (Rd d)) (q : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ)
    (u : Rd d → ℝ) (G : Fin d → Rd d → ℝ) : Prop :=
  WeakLp Ω q un u ∧ ∀ i, WeakLp Ω q (fun n => Gn n i) (G i)

/-! ## §1. The one external (standard) input -/

/-- **Rellich–Kondrachov for W^{1,1} on a ball** (standard, not in Mathlib).
W^{1,1}(B) embeds compactly in L¹(B) for a bounded Lipschitz domain B, so a weakly
convergent sequence in W^{1,1}(B) converges strongly in L¹(B). -/
axiom rellich_kondrachov_ball (c : Rd d) (r : ℝ) (hr : 0 < r)
    (fn : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (f : Rd d → ℝ) (G : Fin d → Rd d → ℝ)
    (hfn : ∀ n, HasWeakGrad (ball c r) (fn n) (Gn n))
    (hf : HasWeakGrad (ball c r) f G)
    (hmem : ∀ n, MemLp (fn n) 1 (volume.restrict (ball c r)) ∧
                 ∀ i, MemLp (Gn n i) 1 (volume.restrict (ball c r)))
    (hweak : WeakW1p (ball c r) ⊤ fn Gn f G) :
    TendstoL1 (ball c r) fn f

/-! ## §2. Preliminaries (Section 2 of the paper) -/

/-- Identity (2.1): a σ(z_θ) = a σ(z_{−θ}) + a z_θ (with a = 1 here). -/
theorem neuron_neg_identity (θ : Param d) (x : Rd d) :
    neuron θ x = neuron θ.neg x + θ.z x := by
  sorry

/-- Lemma 2.1: L¹(K)-convergent affine functions converge in 𝒜, and the limit is g a.e. on K. -/
theorem lemma_2_1 {K : Set (Rd d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → AffPar d) (g : Rd d → ℝ)
    (hg : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |aff (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ ℓlim : AffPar d, Tendsto ℓ atTop (𝓝 ℓlim) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = aff ℓlim x := by
  sorry

/-- Lemma 2.2: if q·1{z_θ>0} ∈ W^{1,1}(B) for a ball B meeting H_θ, then q = A·z_θ. -/
theorem lemma_2_2 (θ : Param d) (c : Rd d) (r : ℝ) (hr : 0 < r)
    (hmeet : (ball c r ∩ θ.hyp).Nonempty) (q : AffPar d)
    (hW : IsW11loc (ball c r) (fun x => if 0 < θ.z x then aff q x else 0)) :
    ∃ A : ℝ, q = A • AffPar.ofParam θ := by
  sorry

/-- Equation (2.2): on a bounded Ω, an affine function with nonzero linear part is one
neuron plus a constant. -/
theorem affine_costs_one_neuron {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω)
    (p : AffPar d) (hp : p.1 ≠ 0) :
    ∃ (θ : Param d) (a c : ℝ), ∀ x ∈ Ω, aff p x = a * neuron θ x + c := by
  sorry

/-- A finite union of hyperplanes has empty interior, so a nonempty open set contains a
point off all of them. (Uses `Measure.addHaar_affineSubspace`.) -/
theorem exists_point_off_hyperplanes {U : Set (Rd d)} (hU : IsOpen U) (hne : U.Nonempty)
    {L : ℕ} (θ : Fin L → Param d) :
    ∃ x ∈ U, ∀ k, (θ k).z x ≠ 0 := by
  sorry

/-- On a connected open set, a hyperplane function with no zero has constant sign. -/
theorem sign_const_of_connected {Ω : Set (Rd d)} (hΩc : IsConnected Ω) (θ : Param d)
    (h0 : ∀ x ∈ Ω, θ.z x ≠ 0) :
    (∀ x ∈ Ω, 0 < θ.z x) ∨ (∀ x ∈ Ω, θ.z x < 0) := by
  sorry

/-- Weak partial derivatives give the weak derivative in every direction (linearity). -/
theorem hasWeakDirDeriv_of_grad {Ω : Set (Rd d)} {u : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (hG : HasWeakGrad Ω u G) (v : Rd d) :
    HasWeakDirDeriv Ω u (fun x => ∑ i, v i * G i x) v := by
  sorry

/-! ## §3. Sorting the neurons (Proposition 3.1) -/

/-- A network representation of the sequence un: on Ω, un n is a.e. a network with N neurons.
The parameters are the original ones, before any sign change. -/
structure NetRep (Ω : Set (Rd d)) (N : ℕ) (un : ℕ → Rd d → ℝ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Param d
  c : ℕ → ℝ
  rep : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), un n x = ∑ i, a n i * neuron (θ n i) x + c n

/-- The data produced by Proposition 3.1 after passing to a subsequence φ. -/
structure Sorting (Ω : Set (Rd d)) (N : ℕ) (un : ℕ → Rd d → ℝ) (R : NetRep Ω N un) where
  /-- The subsequence. -/
  φ : ℕ → ℕ
  φ_strictMono : StrictMono φ
  /-- Number of clusters, L ≤ N. -/
  L : ℕ
  L_le : L ≤ N
  /-- Cluster label of each neuron; `none` means the neuron is absorbed into ℓ. -/
  cl : Fin N → Option (Fin L)
  /-- Every cluster is nonempty. -/
  cl_nonempty : ∀ k : Fin L, ∃ i, cl i = some k
  /-- Limiting parameters θ^{(k)} of the clusters. -/
  Θ : Fin L → Param d
  /-- Pairwise different hyperplanes. -/
  Θ_distinct : ∀ k k' : Fin L, k ≠ k' → (Θ k).hyp ≠ (Θ k').hyp
  /-- Parameters after sign changes, along the subsequence. -/
  θ' : ℕ → Fin N → Param d
  /-- Coefficients (unchanged by the sign change). -/
  a' : ℕ → Fin N → ℝ
  /-- Each parameter is ± the original, and its coefficient is unchanged. -/
  flip : ∀ n i, a' n i = R.a (φ n) i ∧
      (θ' n i = R.θ (φ n) i ∨ θ' n i = (R.θ (φ n) i).neg)
  /-- A singleton cluster whose limiting hyperplane meets Ω is never sign-flipped (as in the
  paper's construction). Without this, Prop 3.1(ii) fails: for Ω = (−1,1), un = σ(x), N = 1,
  flipping θ gives σ(−x) = σ(x) − x, so ℓ_n is not constant. -/
  flip_free : ∀ n i k, cl i = some k → (∀ j, cl j = some k → j = i) →
      (∃ x ∈ Ω, (Θ k).z x = 0) → θ' n i = R.θ (φ n) i
  /-- The affine part ℓ_n. -/
  ℓ : ℕ → AffPar d
  /-- The decomposition (3.2): un = Σ_k v_{k,n} + ℓ_n a.e. on Ω. -/
  decomp : ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
      un (φ n) x = ∑ k : Fin L, (∑ i ∈ univ.filter (fun i => cl i = some k),
                      a' n i * neuron (θ' n i) x) + aff (ℓ n) x
  /-- θ_{i,n} → θ^{(k)} for i ∈ C_k. -/
  conv : ∀ (i : Fin N) (k : Fin L), cl i = some k →
      Tendsto (fun n => AffPar.ofParam (θ' n i)) atTop (𝓝 (AffPar.ofParam (Θ k)))

namespace Sorting

variable {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ} {R : NetRep Ω N un}

/-- The cluster sum v_{k,n} along the subsequence. -/
def vsum (S : Sorting Ω N un R) (k : Fin S.L) (n : ℕ) (x : Rd d) : ℝ :=
  ∑ i ∈ univ.filter (fun i => S.cl i = some k), S.a' n i * neuron (S.θ' n i) x

/-- P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n} ∈ 𝒜 (4.1). -/
def Pk (S : Sorting Ω N un R) (k : Fin S.L) (n : ℕ) : AffPar d :=
  ∑ i ∈ univ.filter (fun i => S.cl i = some k), S.a' n i • AffPar.ofParam (S.θ' n i)

/-- K = {k : H_{θ^{(k)}} ∩ Ω ≠ ∅}, as a Finset. -/
def Kf (S : Sorting Ω N un R) : Finset (Fin S.L) :=
  univ.filter (fun k => ∃ x ∈ Ω, (S.Θ k).z x = 0)

end Sorting

/-- Existence part of Proposition 3.1 (the subsequence and cluster decomposition exist). -/
theorem prop_3_1_exists {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hconv : TendstoL1loc Ω un u) (R : NetRep Ω N un) :
    Nonempty (Sorting Ω N un R) := by
  sorry

/-- Proposition 3.1(i): a cluster whose limiting hyperplane misses Ω vanishes on each compact
D ⊂ Ω for large n. (Note: the paper's proof says "on Ω"; the argument only gives compact D.) -/
theorem prop_3_1_i {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ} {R : NetRep Ω N un}
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (S : Sorting Ω N un R) (k : Fin S.L) (hk : k ∉ S.Kf)
    (D : Set (Rd d)) (hD : D ⊆ Ω) (hDc : IsCompact D) :
    ∀ᶠ n in atTop, ∀ x ∈ D, S.vsum k n x = 0 := by
  sorry

/-- Proposition 3.1(ii): if |K| = N then all ℓ_n are constant. -/
theorem prop_3_1_ii {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ} {R : NetRep Ω N un}
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (S : Sorting Ω N un R) (hK : S.Kf.card = N) :
    ∀ n, (S.ℓ n).1 = 0 := by
  sorry

/-! ## §4. The affine function produced by a cluster (Proposition 4.1) -/

/-- Proposition 4.1: for k ∈ K, P_{k,n} → A_k z_k in 𝒜 for some A_k ∈ ℝ. -/
theorem prop_4_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u)
    {R : NetRep Ω N un} (S : Sorting Ω N un R) (k : Fin S.L) (hk : k ∈ S.Kf) :
    ∃ A : ℝ, Tendsto (fun n => S.Pk k n) atTop (𝓝 (A • AffPar.ofParam (S.Θ k))) := by
  sorry

/-! ## §5. Passing to the limit (Proposition 5.1 and Theorem 1.1) -/

/-- Proposition 5.1: ℓ_n → ℓ in 𝒜 and u = Σ_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω. -/
theorem prop_5_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u)
    {R : NetRep Ω N un} (S : Sorting Ω N un R) :
    ∃ (A : Fin S.L → ℝ) (ℓlim : AffPar d),
      (∀ k ∈ S.Kf, Tendsto (fun n => S.Pk k n) atTop (𝓝 (A k • AffPar.ofParam (S.Θ k)))) ∧
      Tendsto S.ℓ atTop (𝓝 ℓlim) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k ∈ S.Kf, A k * relu ((S.Θ k).z x)) + aff ℓlim x := by
  sorry

/-- Auxiliary: a finite-width network with m ≤ N neurons (padded with zero weights) plus a
constant lies in NetFun d N. -/
theorem netFun_of_le {m N : ℕ} (hm : m ≤ N) (a : Fin m → ℝ) (θ : Fin m → Param d) (c : ℝ) :
    (fun x => ∑ i, a i * neuron (θ i) x + c) ∈ NetFun d N := by
  sorry

/-- Representation of an element of 𝒩_N by a pointwise-a.e. representative sequence. -/
theorem netRep_of_inNet {Ω : Set (Rd d)} {N : ℕ} {un : ℕ → Rd d → ℝ}
    (hun : ∀ n, InNet Ω N (un n)) : Nonempty (NetRep Ω N un) := by
  sorry

/-- **Theorem 1.1, first statement.** If un ∈ 𝒩_N, un → u in L¹_loc(Ω) and u ∈ W^{1,1}_loc(Ω),
then u ∈ 𝒩_N. No bound on the parameters is assumed. -/
theorem theorem_1_1 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hun : ∀ n, InNet Ω N (un n)) (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    InNet Ω N u := by
  sorry

/-- Lemma (restriction): weak-∗ / weak convergence in Ω gives weak convergence in L¹(B) for a
ball B ⊂ Ω (extend test functions by zero). -/
theorem weakLp_restrict_ball {Ω : Set (Rd d)} {p q : ℝ≥0∞} {fn : ℕ → Rd d → ℝ} {f : Rd d → ℝ}
    (hpq : p.HolderConjugate q) (hw : WeakLp Ω q fn f) (c : Rd d) (r : ℝ)
    (hB : closure (ball c r) ⊆ Ω) :
    WeakLp (ball c r) ⊤ fn f := by
  sorry

/-- **Theorem 1.1, second statement.** Weak convergence in W^{1,p}(Ω) (1 ≤ p ≤ ∞), or
weak-∗ for p = ∞, of un ∈ 𝒩_N with u ∈ W^{1,p}(Ω) has limit u ∈ 𝒩_N. -/
theorem theorem_1_1_weak {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hp : 1 ≤ p)
    {un : ℕ → Rd d → ℝ} {Gn : ℕ → Fin d → Rd d → ℝ} {u : Rd d → ℝ} {G : Fin d → Rd d → ℝ}
    (hun : ∀ n, InNet Ω N (un n)) (hGn : ∀ n, HasWeakGrad Ω (un n) (Gn n))
    (hmemn : ∀ n, MemLp (un n) p (volume.restrict Ω) ∧ ∀ i, MemLp (Gn n i) p (volume.restrict Ω))
    (hGu : HasWeakGrad Ω u G)
    (hmem : MemLp u p (volume.restrict Ω) ∧ ∀ i, MemLp (G i) p (volume.restrict Ω))
    (hw : WeakW1p Ω q un Gn u G) :
    InNet Ω N u := by
  sorry

/-- **Corollary 6.2.** If un = φ·vn with φ locally Lipschitz and positive, un → u in L¹_loc and
u ∈ W^{1,1}_loc, then u ∈ φ·𝒩_N. -/
theorem corollary_6_2 {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {φ : Rd d → ℝ}
    (hφL : LocallyLipschitzOn Ω φ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hun : ∀ n, InPhiNet φ Ω N (un n)) (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    InPhiNet φ Ω N u := by
  sorry

end ReLUClosed
