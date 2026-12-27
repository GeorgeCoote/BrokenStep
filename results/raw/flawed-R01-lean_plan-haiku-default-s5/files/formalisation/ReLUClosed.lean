import Mathlib

/-!
# Formalisation skeleton: weak closedness of shallow ReLU networks (Martinet–Bungert style)

Source: `paper.pdf`, Theorem 1.1 and its proof (Sections 2–6).

Conventions
* `Rd d := EuclideanSpace ℝ (Fin d)`; Ω ⊂ Rd d is open, bounded, connected.
* Affine functions are represented by parameters `AffP d := Rd d × ℝ`, with
  `affEval (v, q) x = ⟪v, x⟫ + q`.
* Weak derivatives are tested against `C^∞_c` functions supported in Ω.
* Status tags:  `[PROVED]`  no sorry;  `[SKETCH]` statement only, proof is `sorry`;
  `[AXIOM]` standard result from the literature that Mathlib lacks;
  `[GAP]`   step of the paper that is false as written; see PLAN.md §4.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical  -- decidability for `Finset.filter` in statements

noncomputable section

namespace ReLUClosed

/-! ## 0. Ambient space and basic objects -/

abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- σ(t) = max(t, 0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- A neuron parameter θ = (w, b) with |w| = 1; z_θ(x) = w·x + b. -/
structure Param (d : ℕ) where
  w : Rd d
  b : ℝ
  unit : ‖w‖ = 1

namespace Param
variable {d : ℕ}

/-- z_θ(x) = w·x + b. -/
def z (θ : Param d) (x : Rd d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane H_θ = {z_θ = 0}. -/
def H (θ : Param d) : Set (Rd d) := {x | θ.z x = 0}

/-- −θ = (−w, −b). -/
def neg (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by rw [norm_neg, θ.unit]⟩

end Param

/-- Affine parameters (v, q) ∈ A ≅ Rd d × ℝ. -/
abbrev AffP (d : ℕ) : Type := Rd d × ℝ

/-- Evaluation of an affine function. -/
def affEval {d : ℕ} (p : AffP d) (x : Rd d) : ℝ := inner ℝ p.1 x + p.2

/-- The class A of affine functions. -/
def IsAffine {d : ℕ} (f : Rd d → ℝ) : Prop := ∃ p : AffP d, ∀ x, f x = affEval p x

/-- Networks of width ≤ N as functions on all of Rd (formula (1.1) with |w_i| = 1). -/
def NNfun (d N : ℕ) : Set (Rd d → ℝ) :=
  {f | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
        ∀ x, f x = ∑ i, a i * relu ((θ i).z x) + c}

/-- NN: L¹_loc-classes agreeing a.e. on Ω with a width-N network. -/
def NN {d : ℕ} (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ f ∈ NNfun d N, u =ᵐ[volume.restrict Ω] f}

/-! ## 1. Sobolev notions (not in Mathlib; defined by hand) -/

/-- `G` is the weak gradient of `u` on Ω: ∫ u ∂_v φ = −∫ ⟪G, v⟫ φ for all test φ ∈ C_c^∞(Ω). -/
def HasWeakGrad {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) (G : Rd d → Rd d) : Prop :=
  ∀ φ : Rd d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : Rd d, ∫ x, u x * fderiv ℝ φ x v = -∫ x, inner ℝ (G x) v * φ x

/-- u ∈ W^{1,1}_loc(Ω). -/
def InW11loc {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ G : Rd d → Rd d, HasWeakGrad Ω u G ∧ LocallyIntegrableOn G Ω

/-- u ∈ W^{1,1}(B) (integrable with integrable weak gradient). -/
def InW11 {d : ℕ} (B : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  IntegrableOn u B ∧ ∃ G : Rd d → Rd d, HasWeakGrad B u G ∧ IntegrableOn G B

/-- Hölder conjugate exponent (p⁻¹ + q⁻¹ = 1 with q = ∞ when p = 1). -/
def conjExp (p : ℝ≥0∞) : ℝ≥0∞ := (1 - p⁻¹)⁻¹

/-- Weak convergence un ⇀ u in W^{1,p}(Ω): the functions and their weak gradients converge
weakly in L^p, i.e. against test functions in L^{p'}. -/
def WeakConvW1p {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∃ (Gn : ℕ → Rd d → Rd d) (G : Rd d → Rd d),
    (∀ n, HasWeakGrad Ω (un n) (Gn n)) ∧ HasWeakGrad Ω u G ∧
    (∀ n, MemLp (un n) p (volume.restrict Ω) ∧ MemLp (Gn n) p (volume.restrict Ω)) ∧
    MemLp u p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω) ∧
    (∀ g : Rd d → ℝ, MemLp g (conjExp p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x))) ∧
    (∀ H : Rd d → Rd d, MemLp H (conjExp p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (Gn n x) (H x)) atTop
          (𝓝 (∫ x in Ω, inner ℝ (G x) (H x))))

/-- Convergence in L¹_loc(Ω) (tested on compact subsets of Ω). -/
def L1locConv {d : ℕ} (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K : Set (Rd d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-! ## 2. Standard results used as axioms (not in Mathlib, not proved in the paper) -/

/-- [AXIOM] Gauss–Green on a half-space, for compactly supported smooth F:
  ∫_{z>0} ∂_w F dx = − ∫_H F dH^{d−1}.   (Fubini + FTC in coordinates with w = e_1.) -/
axiom halfspace_gauss_green {d : ℕ} (θ : Param d) (F : Rd d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) :
    ∫ x in {x | 0 < θ.z x}, fderiv ℝ F x θ.w =
      -∫ x in θ.H, F x ∂(Measure.hausdorffMeasure ((d : ℝ) - 1))

/-- [AXIOM] Rellich–Kondrachov on a ball: weak convergence in W^{1,1}(B) implies strong
  convergence in L¹(B) (compact embedding W^{1,1}(B) ↪ L¹(B)). -/
axiom rellich_ball {d : ℕ} (c : Rd d) (r : ℝ) (hr : 0 < r) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) :
    WeakConvW1p (Metric.ball c r) 1 un u →
      Tendsto (fun n => ∫⁻ x in Metric.ball c r, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- [AXIOM] Sequential weak (weak-∗ for p = ∞) compactness of bounded sets in W^{1,p}(Ω),
  1 < p ≤ ∞ (reflexivity / Banach–Alaoglu + separability of the predual). -/
axiom weak_seq_compact_W1p {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (hp : 1 < p)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Rd d → Rd d) (hgrad : ∀ n, HasWeakGrad Ω (un n) (Gn n))
    (C : ℝ≥0∞) (hbd : ∀ n, eLpNorm (un n) p (volume.restrict Ω) ≤ C ∧
                          eLpNorm (Gn n) p (volume.restrict Ω) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Rd d → ℝ, WeakConvW1p Ω p (fun n => un (φ n)) u

/-! ## 3. Section 2: preliminaries -/

/-- (2.1) σ(t) = σ(−t) + t, i.e. a σ(z_θ) = a σ(z_{−θ}) + a z_θ with a = 1. [SKETCH] -/
theorem relu_flip {d : ℕ} (θ : Param d) (x : Rd d) :
    relu (θ.z x) = relu (θ.neg.z x) + θ.z x := by
  sorry

/-- (2.2) On a bounded Ω, a non-constant affine function is one neuron plus a constant. [SKETCH] -/
theorem affine_is_one_neuron {d : ℕ} (Ω : Set (Rd d)) (hΩ : Bornology.IsBounded Ω)
    (p : AffP d) (hp : p.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, affEval p x = a * relu (θ.z x) + c := by
  sorry

/-- Lemma 2.1: L¹(K)-convergent affine functions (K compact, nonempty interior) converge in A,
  and the limit equals g a.e. on K. [SKETCH: finite-dimensional norm equivalence] -/
theorem affine_L1_limit {d : ℕ} {K : Set (Rd d)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (P : ℕ → AffP d) (g : Rd d → ℝ)
    (hconv : Tendsto (fun n => ∫⁻ x in K, ‖affEval (P n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ p₀ : AffP d, Tendsto P atTop (𝓝 p₀) ∧ g =ᵐ[volume.restrict K] affEval p₀ := by
  sorry

/-- Lemma 2.2 ("no jump"): if q·1_{z_θ>0} ∈ W^{1,1}(B) for a ball B meeting H_θ, then
  q = A·z_θ. Proof: Gauss–Green (axiom) + test with ψ·χ(m z_θ), m → ∞. [SKETCH] -/
theorem no_jump {d : ℕ} (θ : Param d) (c : Rd d) (r : ℝ) (hr : 0 < r)
    (hHB : (θ.H ∩ Metric.ball c r).Nonempty) (q : AffP d)
    (hW : InW11 (Metric.ball c r) ((({x : Rd d | 0 < θ.z x}).indicator (affEval q)))) :
    ∃ A : ℝ, ∀ x, affEval q x = A * θ.z x := by
  sorry

/-! ## 4. Section 3: sorting the neurons -/

/-- The output of Proposition 3.1, packaged as data.
  A sequence `un (φ n)` has the representation (3.2): after sign changes of some
  parameters, `un = Σ_{k} v_{k,n} + ℓ_n` with clusters indexed by `Fin L`. -/
structure Decomp (Ω : Set (Rd d)) (N : ℕ) (un : ℕ → Rd d → ℝ) where
  /-- the subsequence (paper: "passing to a subsequence") -/
  φ : ℕ → ℕ
  φ_strictMono : StrictMono φ
  /-- number of clusters L ≤ N -/
  L : ℕ
  L_le : L ≤ N
  /-- indices of neurons whose hyperplane meets Ω for all n (the others are affine on Ω) -/
  I : Finset (Fin N)
  /-- cluster label of a neuron in I -/
  cl : Fin N → Fin L
  /-- limiting parameters θ^{(k)} (after the global sign normalisation) -/
  θs : Fin L → Param d
  /-- original parameters and coefficients along the subsequence, from (3.1) -/
  orig : ℕ → Fin N → Param d
  coef : ℕ → Fin N → ℝ
  const : ℕ → ℝ
  orig_eq : ∀ n x, un (φ n) x = ∑ i, coef n i * relu ((orig n i).z x) + const n
  /-- parameters after sign changes θ_{i,n} ↦ −θ_{i,n} (paper, proof of Prop 3.1) -/
  par : ℕ → Fin N → Param d
  par_sign : ∀ n i, par n i = orig n i ∨ par n i = (orig n i).neg
  /-- affine part ℓ_n ∈ A, stored as (v_n, q_n) -/
  aff : ℕ → AffP d
  /-- the decomposition (3.2) on Ω -/
  decomp : ∀ n x, un (φ n) x =
      ∑ i ∈ I, coef n i * relu ((par n i).z x) + affEval (aff n) x
  /-- θ_{i,n} → θ^{(k)} for i in cluster k -/
  par_conv_w : ∀ i ∈ I, Tendsto (fun n => (par n i).w) atTop (𝓝 (θs (cl i)).w)
  par_conv_b : ∀ i ∈ I, Tendsto (fun n => (par n i).b) atTop (𝓝 (θs (cl i)).b)
  /-- every cluster is nonempty -/
  cl_nonempty : ∀ k, ∃ i ∈ I, cl i = k
  /-- different clusters have different hyperplanes -/
  cl_distinct : ∀ k k', k ≠ k' → (θs k).H ≠ (θs k').H
  /-- sign normalisation when H^{(k)} misses Ω -/
  sign_norm : ∀ k, (θs k).H ∩ Ω = ∅ → ∀ x ∈ Ω, (θs k).z x < 0
  /-- Prop 3.1 (i): clusters whose hyperplane misses Ω vanish on compacts for large n -/
  vanish : ∀ k, (θs k).H ∩ Ω = ∅ → ∀ D : Set (Rd d), IsCompact D → D ⊆ Ω →
      ∀ᶠ n in atTop, ∀ x ∈ D,
        ∑ i ∈ I.filter (fun i => cl i = k), coef n i * relu ((par n i).z x) = 0
  /-- Prop 3.1 (ii): if all N clusters meet Ω then ℓ_n is constant -/
  full_const : (Finset.univ.filter (fun k => ((θs k).H ∩ Ω).Nonempty)).card = N →
      ∀ n, (aff n).1 = 0

/-- Proposition 3.1 (sorting). [SKETCH] Every sequence of width-N networks admits a `Decomp`.
  The proof is the case analysis in the paper; the only analytic input is
  boundedness of the offset θ_{i,n} for neurons whose hyperplane meets Ω. -/
theorem sorting {d N : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (un : ℕ → Rd d → ℝ) (hun : ∀ n, un n ∈ NNfun d N) :
    Nonempty (Decomp Ω N un) := by
  sorry

/-- The cluster affine parameter P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n} ∈ A  (4.1). -/
def clusterP {d N : ℕ} {Ω : Set (Rd d)} {un : ℕ → Rd d → ℝ} (D : Decomp Ω N un)
    (n : ℕ) (k : Fin D.L) : AffP d :=
  (∑ i ∈ D.I.filter (fun i => D.cl i = k), D.coef n i • (D.par n i).w,
   ∑ i ∈ D.I.filter (fun i => D.cl i = k), D.coef n i * (D.par n i).b)

/-! ## 5. Section 4: the affine function produced by a cluster -/

/-- Proposition 4.1: for every cluster whose hyperplane meets Ω, P_{k,n} → A_k z_k in A.
  Proof: localise on a ball around a point of H_k avoiding other hyperplanes; use
  Lemma 2.1 on B^± and Lemma 2.2 (needs u ∈ W^{1,1}_loc). [SKETCH] -/
theorem cluster_affine {d N : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {un : ℕ → Rd d → ℝ} (D : Decomp Ω N un) {u : Rd d → ℝ}
    (hconv : L1locConv Ω (fun n => un (D.φ n)) u) (hu : InW11loc Ω u)
    (k : Fin D.L) (hk : ((D.θs k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => clusterP D n k) atTop
      (𝓝 (A • ((D.θs k).w, (D.θs k).b))) := by
  sorry

/-! ## 6. Section 5: passing to the limit -/

/-- Proposition 5.1 (corrected form, see PLAN.md §4). Given the cluster limits A_k from
  Proposition 4.1, the affine parts ℓ_n converge and
    u = ℓ + Σ_{k∈K} A_k σ(z_k)  a.e. on Ω.
  Repaired proof (NOT the paper's): (a) on a ball B₀ ⊂ Ω avoiding all cluster hyperplanes,
  each v_{k,n} equals P_{k,n} or 0 for large n, so ℓ_n = u_n − T_n there with T_n convergent in A;
  Lemma 2.1 gives ℓ_n → ℓ. (b) Pointwise off the hyperplanes, S_n := Σ_{k∈K} v_{k,n} → Σ A_kσ(z_k),
  and S_n = u_n − ℓ_n → u − ℓ in L¹_loc; identify the two a.e. limits. [SKETCH] -/
theorem remainder_affine {d N : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {un : ℕ → Rd d → ℝ} (D : Decomp Ω N un) {u : Rd d → ℝ}
    (hconv : L1locConv Ω (fun n => un (D.φ n)) u)
    (A : Fin D.L → ℝ)
    (hA : ∀ k, ((D.θs k).H ∩ Ω).Nonempty →
      Tendsto (fun n => clusterP D n k) atTop (𝓝 (A k • ((D.θs k).w, (D.θs k).b)))) :
    ∃ ℓ : AffP d, Tendsto D.aff atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = affEval ℓ x +
        ∑ k ∈ Finset.univ.filter (fun k => ((D.θs k).H ∩ Ω).Nonempty),
          A k * relu ((D.θs k).z x) := by
  sorry

/-! ## 7. Theorem 1.1 -/

/-- **Theorem 1.1, first statement.** [SKETCH: assembles the lemmas above]
  Proof outline:
  1. `sorting` gives a Decomp for (un ∘ φ) — passing to subsequences keeps L¹_loc convergence.
  2. `cluster_affine` gives A_k for each k with a nonempty hyperplane meeting Ω.
  3. `remainder_affine` gives u = ℓ + Σ_{k∈K} A_k σ(z_k) a.e. on Ω.
  4. Counting: |K| ≤ L ≤ N. If |K| = N then ℓ is constant by `full_const`, so u has N neurons.
     If |K| < N then either ℓ is constant (≤ N neurons) or `affine_is_one_neuron` adds one
     neuron (≤ |K| + 1 ≤ N). -/
theorem main_thm {d N : ℕ} (hd : 1 ≤ d) {Ω : Set (Rd d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (hN : 1 ≤ N)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, un n ∈ NN Ω N) (hconv : L1locConv Ω un u) (hu : InW11loc Ω u) :
    u ∈ NN Ω N := by
  sorry

/-- **Theorem 1.1, second statement.** [SKETCH] Weak W^{1,p} convergence (1 ≤ p ≤ ∞) implies
  L¹_loc convergence: restrict to balls B with closure in Ω (Hölder), apply `rellich_ball`,
  cover compacts by finitely many balls. Then apply `main_thm`. -/
theorem weak_implies_L1loc {d : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) (hw : WeakConvW1p Ω p un u) :
    L1locConv Ω un u := by
  sorry

/-! ## 8. Section 6: consequences -/

/-- Corollary 6.1: existence of minimisers over NN for coercive, weakly sequentially
  lower semicontinuous energies (1 < p ≤ ∞). [SKETCH] -/
theorem minimiser_exists {d N : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 < p)
    (E : (Rd d → ℝ) → EReal)
    (hcoer : ∀ M : EReal, ∃ C : ℝ≥0∞, ∀ v, E v ≤ M → ∃ G : Rd d → Rd d,
        HasWeakGrad Ω v G ∧ eLpNorm v p (volume.restrict Ω) ≤ C ∧
          eLpNorm G p (volume.restrict Ω) ≤ C)
    (hlsc : ∀ (vn : ℕ → Rd d → ℝ) (u : Rd d → ℝ), WeakConvW1p Ω p vn u →
        E u ≤ Filter.liminf (fun n => E (vn n)) atTop)
    (hfin : ∃ f ∈ NN Ω N, E f < ⊤) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, E u ≤ E v := by
  sorry

/-- Corollary 6.2: NN is closed under multiplication by a fixed locally Lipschitz positive φ
  (for L¹_loc limits in W^{1,1}_loc). Proof: divide by φ, apply Theorem 1.1. [SKETCH] -/
theorem mul_closed {d N : ℕ} (hd : 1 ≤ d) {Ω : Set (Rd d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (hN : 1 ≤ N)
    (φ : Rd d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφL : LocallyLipschitzOn Ω φ)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, ∃ f ∈ NN Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * f x)
    (hconv : L1locConv Ω un u) (hu : InW11loc Ω u) :
    ∃ g ∈ NN Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * g x := by
  sorry

/-- Example 6.3 (d = 1, Ω = (−1,1), N = 2): the limit 1_{x>0} is not in NN, so the
  W^{1,1}_loc hypothesis cannot be dropped. Sequence: n σ(x + 1/n) − n σ(x). [SKETCH] -/
theorem example_6_3_jump :
    let Ω : Set (Rd 1) := Metric.ball 0 1
    let un : ℕ → Rd 1 → ℝ := fun n x => (n : ℝ) * relu (x 0 + 1 / n) - (n : ℝ) * relu (x 0)
    (∀ n, un n ∈ NN Ω 2) ∧ L1locConv Ω un ({x : Rd 1 | 0 < x 0}.indicator fun _ => (1 : ℝ)) ∧
      ({x : Rd 1 | 0 < x 0}.indicator (fun _ => (1 : ℝ))) ∉ NN Ω 2 := by
  sorry

/-- Example 6.4 (connectedness): Ω = (−1,0)∪(0,1) is disconnected; the limit has a jump at 0
  outside Ω. [SKETCH; d = 1 encoded through `x 0`] -/
theorem example_6_4_disconnected :
    let Ω : Set (Rd 1) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1}
    let un : ℕ → Rd 1 → ℝ := fun n x => ((n : ℝ) + 1) * relu (x 0 + 1 / (n : ℝ)) - (n : ℝ) * relu (x 0)
    ∀ M : ℕ, ¬ (∃ u : Rd 1 → ℝ, L1locConv Ω un u ∧ u ∈ NN Ω M ∧ InW11loc Ω u) := by
  sorry

end ReLUClosed
