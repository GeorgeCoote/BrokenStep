import Mathlib

/-!
# Lean skeleton for Theorem 1.1 (weak closedness of shallow ReLU networks)

Source: paper.pdf, "Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

This file contains the definitions and the statements of the key intermediate results.
Every proof is `sorry`, except where noted. The only declarations that are *not* proved in
the paper but are assumed here are the `axiom`s in the section "Standard results (axioms)".
Nothing that the paper proves is assumed.

See PLAN.md for the proof architecture and for the gap found in Proposition 5.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace ReLUClosed

open Classical

variable {d : ℕ}

/-- Euclidean space ℝ^d. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## 1. Definitions -/

/-- The ReLU activation σ(t) = max(t, 0). -/
def relu (t : ℝ) : ℝ := max t 0

/-- A parameter θ = (w, b) with ‖w‖ = 1 (the normalisation in (1.1)). -/
structure Param (d : ℕ) where
  w : Rd d
  b : ℝ
  norm_w : ‖w‖ = 1

/-- z_θ(x) = w · x + b. -/
def Param.z (θ : Param d) (x : Rd d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane H_θ = {z_θ = 0}. -/
def Param.H (θ : Param d) : Set (Rd d) := {x | θ.z x = 0}

/-- The parameter −θ = (−w, −b). -/
def Param.neg (θ : Param d) : Param d :=
  ⟨-θ.w, -θ.b, by simp [θ.norm_w]⟩

/-- Affine functions x ↦ v · x + q on ℝ^d (the space 𝔸 of the paper). -/
structure AffFn (d : ℕ) where
  v : Rd d
  q : ℝ

/-- Evaluation of an affine function. -/
def AffFn.eval (ℓ : AffFn d) (x : Rd d) : ℝ := inner ℝ ℓ.v x + ℓ.q

/-- Convergence in 𝔸 (coefficientwise, i.e. in the finite-dimensional topology). -/
def AffTendsto (ℓ : ℕ → AffFn d) (ℓ₀ : AffFn d) : Prop :=
  Tendsto (fun n => (ℓ n).v) atTop (𝓝 ℓ₀.v) ∧ Tendsto (fun n => (ℓ n).q) atTop (𝓝 ℓ₀.q)

/-- Convergence of parameters θ_n → θ (coefficientwise). -/
def ParamTendsto (θ : ℕ → Param d) (θ₀ : Param d) : Prop :=
  Tendsto (fun n => (θ n).w) atTop (𝓝 θ₀.w) ∧ Tendsto (fun n => (θ n).b) atTop (𝓝 θ₀.b)

/-- Networks with (exactly, zero weights allowed, hence at most) N neurons, as functions on ℝ^d. -/
def NNglobal (d N : ℕ) : Set (Rd d → ℝ) :=
  {f | ∃ (θ : Fin N → Param d) (a : Fin N → ℝ) (c : ℝ),
        ∀ x, f x = ∑ i, a i * relu ((θ i).z x) + c}

/-- The set 𝒩_N of the paper: functions on Ω that agree a.e. on Ω with a network of width N. -/
def NN (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ f ∈ NNglobal d N, ∀ᵐ x ∂(volume.restrict Ω), u x = f x}

/-- Test functions C_c^∞(Ω). -/
def TestFns (Ω : Set (Rd d)) : Set (Rd d → ℝ) :=
  {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- The partial derivative in the j-th coordinate direction e_j. -/
def partialD (j : Fin d) (φ : Rd d → ℝ) (x : Rd d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- g is the weak j-th partial derivative of u on Ω. -/
def HasWeakPartial (Ω : Set (Rd d)) (u g : Rd d → ℝ) (j : Fin d) : Prop :=
  ∀ φ ∈ TestFns Ω, ∫ x in Ω, u x * partialD j φ x = -∫ x in Ω, g x * φ x

/-- u ∈ W^{1,1}(Ω): u and its weak gradient are integrable on Ω. -/
def W11 (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  IntegrableOn u Ω ∧
    ∃ G : Fin d → Rd d → ℝ, (∀ j, IntegrableOn (G j) Ω) ∧ ∀ j, HasWeakPartial Ω u (G j) j

/-- u ∈ W^{1,1}_loc(Ω): u and its weak gradient are locally integrable on Ω. -/
def W11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∃ G : Fin d → Rd d → ℝ, (∀ j, LocallyIntegrableOn (G j) Ω) ∧ ∀ j, HasWeakPartial Ω u (G j) j

/-- Convergence in L^1_loc(Ω): ∫_K |u_n − u| → 0 for each compact K ⊂ Ω. -/
def ConvL1loc (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K : Set (Rd d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Weak convergence in W^{1,p}(Ω) (weak-* if p = ∞), with explicit weak gradients:
for every g ∈ L^{p'}(Ω), the integrals against g of u_n and of its gradient converge. -/
def WeakConvW1p (p : ℝ≥0∞) (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ)
    (u : Rd d → ℝ) (Gu : Fin d → Rd d → ℝ) : Prop :=
  ∀ g : Rd d → ℝ, MemLp g (ENNReal.conjExponent p) (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * g x) atTop (𝓝 (∫ x in Ω, u x * g x)) ∧
    ∀ j, Tendsto (fun n => ∫ x in Ω, Gn n j x * g x) atTop (𝓝 (∫ x in Ω, Gu j x * g x))

/-- Parameters of a cluster: the sum Σ_{i ∈ C_k} a_i z_{θ_i}, an affine function (P_{k,n} in (4.1)). -/
def clusterP (N L : ℕ) (κ : Fin N → Fin L) (θ : ℕ → Fin N → Param d) (a : ℕ → Fin N → ℝ)
    (k : Fin L) (n : ℕ) : AffFn d :=
  ⟨∑ i ∈ Finset.univ.filter (fun i => κ i = k), a n i • (θ n i).w,
   ∑ i ∈ Finset.univ.filter (fun i => κ i = k), a n i * (θ n i).b⟩

/-! ## 2. Standard results (axioms)

These are standard facts from the literature that are not in Mathlib. They are *assumed*; they
are not results of the paper. -/

/-- Divergence theorem on a half-space: for φ ∈ C^1_c(ℝ^d) and θ with w = θ.w,
  ∫_{z_θ > 0} ∂_w φ dx = − ∫_{H_θ} φ dH^{d−1}. -/
axiom gauss_green_halfspace (θ : Param d) (φ : Rd d → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x in {x | 0 < θ.z x}, fderiv ℝ φ x θ.w =
      -∫ x in θ.H, φ x ∂(Measure.hausdorffMeasure ((d : ℝ) - 1))

/-- Rellich–Kondrachov on a bounded open B: if u_n → u weakly in W^{1,1}(B) (i.e. the
hypothesis `WeakConvW1p 1 B ...`), then u_n → u strongly in L^1(B). -/
axiom rellich_W11_ball (B : Set (Rd d)) (hBo : IsOpen B) (hBb : Bornology.IsBounded B)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (u : Rd d → ℝ) (Gu : Fin d → Rd d → ℝ)
    (hweak : WeakConvW1p 1 B un Gn u Gu) :
    Tendsto (fun n => ∫⁻ x in B, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Weak sequential compactness of bounded sets in W^{1,p}(Ω), 1 < p ≤ ∞, Ω bounded open:
a bounded sequence has a weakly (weak-* if p = ∞) convergent subsequence, with limit in W^{1,p}. -/
axiom weak_compact_W1p (p : ℝ≥0∞) (hp : 1 < p) (Ω : Set (Rd d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ)
    (C : ℝ) (hbd : ∀ n, eLpNorm (un n) p (volume.restrict Ω) ≤ ENNReal.ofReal C ∧
        ∀ j, eLpNorm (Gn n j) p (volume.restrict Ω) ≤ ENNReal.ofReal C)
    (hder : ∀ n j, HasWeakPartial Ω (un n) (Gn n j) j) :
    ∃ (σ : ℕ → ℕ) (u : Rd d → ℝ) (Gu : Fin d → Rd d → ℝ), StrictMono σ ∧
      WeakConvW1p p Ω (un ∘ σ) (Gn ∘ σ) u Gu ∧ (∀ j, HasWeakPartial Ω u (Gu j) j)

/-! ### Weak W^{1,p} convergence implies L^1_loc convergence (used in Theorem 1.1, part 2) -/

/-- Weak convergence in W^{1,p}(Ω) (p ≥ 1) implies L^1_loc(Ω) convergence: a combination of
the Rellich axiom on balls and a covering argument. Proof is in the paper, Section 5. -/
lemma weak_W1p_implies_L1loc (p : ℝ≥0∞) (hp : 1 ≤ p) (Ω : Set (Rd d)) (hΩo : IsOpen Ω)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (u : Rd d → ℝ) (Gu : Fin d → Rd d → ℝ)
    (hweak : WeakConvW1p p Ω un Gn u Gu) :
    ConvL1loc Ω un u := by
  sorry

/-! ## 3. Elementary lemmas (Section 2 of the paper) -/

/-- (2.1): σ(t) = σ(−t) + t. Provable directly. -/
lemma relu_neg_identity (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -t ≤ 0)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -t)]; ring

/-- (2.1) for parameters: a σ(z_θ) = a σ(z_{−θ}) + a z_θ. -/
lemma relu_param_neg (θ : Param d) (a : ℝ) (x : Rd d) :
    a * relu (θ.z x) = a * relu ((θ.neg).z x) + a * θ.z x := by
  have h1 : (θ.neg).z x = -θ.z x := by
    unfold Param.z Param.neg; simp [inner_neg_left]; ring
  rw [h1, relu_neg_identity (θ.z x)]
  ring

/-- (2.2): on a bounded Ω, every affine function is a single neuron plus a constant (needs d ≥ 1). -/
lemma affine_one_neuron (Ω : Set (Rd d)) (hΩb : Bornology.IsBounded Ω) (hd : 1 ≤ d)
    (ℓ : AffFn d) :
    ∃ (θ : Param d) (a c : ℝ), ∀ x ∈ Ω, ℓ.eval x = a * relu (θ.z x) + c := by
  sorry

/-- Lemma 2.1: if ℓ_n ∈ 𝔸 converge in L^1(K) for K compact with non-empty interior, then the
coefficients converge, and the limit equals g a.e. on K. -/
lemma lemma2_1_affine_L1 (K : Set (Rd d)) (hK : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓ : ℕ → AffFn d) (g : Rd d → ℝ)
    (hconv : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀ : AffFn d, AffTendsto ℓ ℓ₀ ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ₀.eval x := by
  sorry

/-- Lemma 2.2: if B is an open ball meeting H_θ, and q ∈ 𝔸 is such that q·1{z_θ>0} ∈ W^{1,1}(B),
then q = A z_θ for some A ∈ ℝ. -/
lemma lemma2_2_halfspace (B : Set (Rd d)) (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    (θ : Param d) (hBH : (B ∩ θ.H).Nonempty) (q : AffFn d)
    (hW : W11 B (fun x => q.eval x * (if 0 < θ.z x then 1 else 0))) :
    ∃ A : ℝ, ∀ x, q.eval x = A * θ.z x := by
  sorry

/-! ## 4. Sorting the neurons (Section 3) -/

/-- Proposition 3.1. Along a subsequence, the neurons split into L clusters κ : Fin N → Fin L with
limiting hyperplanes θl k (pairwise distinct hyperplanes), sign flips θ' with the affine
remainders absorbed into ℓ_n. Items (i) and (ii) are included. -/
theorem prop3_1_sorting (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (N : ℕ)
    (θ : ℕ → Fin N → Param d) (a : ℕ → Fin N → ℝ) (c : ℕ → ℝ) (un : ℕ → Rd d → ℝ)
    (hdec : ∀ n, ∀ x ∈ Ω, un n x = ∑ i, a n i * relu ((θ n i).z x) + c n) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
    ∃ (L : ℕ) (hL : L ≤ N) (κ : Fin N → Fin L) (θl : Fin L → Param d)
      (θ' : ℕ → Fin N → Param d) (ℓ : ℕ → AffFn d),
      -- κ is surjective: every cluster is non-empty
      Function.Surjective κ ∧
      -- sign flips: θ'_{n,i} = ±θ_{σ n, i}
      (∀ n i, θ' n i = θ (σ n) i ∨ θ' n i = (θ (σ n) i).neg) ∧
      -- decomposition on Ω with affine remainder ℓ_n
      (∀ n, ∀ x ∈ Ω, un (σ n) x =
          ∑ i, a (σ n) i * relu ((θ' n i).z x) + (ℓ n).eval x) ∧
      -- convergence of parameters in each cluster
      (∀ i, ParamTendsto (fun n => θ' n i) (θl (κ i))) ∧
      -- distinct limiting hyperplanes
      (∀ k k', k ≠ k' → θl k ≠ θl k' ∧ θl k ≠ (θl k').neg) ∧
      -- (i) clusters whose hyperplane misses Ω are eventually zero on compacts of Ω
      (∀ k, (θl k).H ∩ Ω = ∅ → ∀ D : Set (Rd d), IsCompact D → D ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ D,
            ∑ i ∈ Finset.univ.filter (fun i => κ i = k), a (σ n) i * relu ((θ' n i).z x) = 0) ∧
      -- (ii) if all N clusters meet Ω, the affine remainder has zero linear part
      ((∀ k, ((θl k).H ∩ Ω).Nonempty) → L = N → ∀ n, (ℓ n).v = 0) := by
  sorry

/-! ## 5. The cluster limit (Section 4) -/

/-- Proposition 4.1. For a cluster whose limiting hyperplane meets Ω, the affine part P_{k,n}
converges in 𝔸 to A_k z_{θ(k)} for some A_k ∈ ℝ.  (Hypotheses: a sorted configuration,
as produced by Proposition 3.1, with un → u in L^1_loc and u ∈ W^{1,1}_loc.) -/
theorem prop4_1_cluster_limit (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N L : ℕ) (κ : Fin N → Fin L) (θl : Fin L → Param d)
    -- the sorted configuration from Proposition 3.1 (already along the subsequence σ)
    (θ' : ℕ → Fin N → Param d) (a : ℕ → Fin N → ℝ) (ℓ : ℕ → AffFn d)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hconv : ConvL1loc Ω un u) (hu : W11loc Ω u)
    (hdec : ∀ n, ∀ x ∈ Ω, un n x = ∑ i, a n i * relu ((θ' n i).z x) + (ℓ n).eval x)
    (hcl : ∀ i, ParamTendsto (fun n => θ' n i) (θl (κ i)))
    (hdistinct : ∀ k k', k ≠ k' → θl k ≠ θl k' ∧ θl k ≠ (θl k').neg)
    (k : Fin L) (hk : ((θl k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, AffTendsto (fun n => clusterP N L κ θ' a k n) ⟨A • (θl k).w, A * (θl k).b⟩ := by
  sorry

/-! ## 6. Proof of Theorem 1.1 (Section 5) -/

/-- Proposition 5.1. The remainders ℓ_n converge in 𝔸, and u = Σ_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω.

WARNING: the paper's proof of the key claim (5.2) is incomplete (see PLAN.md, section "Gap").
The statement is kept here as the intended intermediate result. -/
theorem prop5_1_limit (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N L : ℕ) (θl : Fin L → Param d) (A : Fin L → ℝ) (u : Rd d → ℝ)
    (ℓ : ℕ → AffFn d) (ℓ₀ : AffFn d)
    (hℓ : AffTendsto ℓ ℓ₀)
    (hsum : ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ Finset.univ.filter (fun k => ((θl k).H ∩ Ω).Nonempty),
        A k * relu ((θl k).z x) + ℓ₀.eval x) :
    ∃ ℓ' : AffFn d, ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ Finset.univ.filter (fun k => ((θl k).H ∩ Ω).Nonempty),
        A k * relu ((θl k).z x) + ℓ'.eval x := by
  sorry

/-- **Theorem 1.1.** Let Ω ⊂ ℝ^d be bounded, open and connected, N ≥ 1. If u_n ∈ 𝒩_N,
u_n → u in L^1_loc(Ω) and u ∈ W^{1,1}_loc(Ω), then u ∈ 𝒩_N. -/
theorem main_theorem (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, un n ∈ NN Ω N) (hconv : ConvL1loc Ω un u) (hu : W11loc Ω u) :
    u ∈ NN Ω N := by
  sorry

/-- Theorem 1.1, second part: weak convergence in W^{1,p}(Ω), 1 ≤ p ≤ ∞, gives u ∈ 𝒩_N.
Here `WeakConvW1p` with p = ∞ is weak-* convergence. -/
theorem main_theorem_weak (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (u : Rd d → ℝ) (Gu : Fin d → Rd d → ℝ)
    (hun : ∀ n, un n ∈ NN Ω N) (hGn : ∀ n j, HasWeakPartial Ω (un n) (Gn n j) j)
    (hu : ∀ j, HasWeakPartial Ω u (Gu j) j)
    (hweak : WeakConvW1p p Ω un Gn u Gu) :
    u ∈ NN Ω N := by
  sorry

/-! ## 7. Consequences (Section 6) -/

/-- A set S of functions is bounded in W^{1,p}(Ω): there is C with ‖f‖_p, ‖∂_j f‖_p ≤ C. -/
def W1pBounded (Ω : Set (Rd d)) (p : ℝ≥0∞) (S : Set (Rd d → ℝ)) : Prop :=
  ∃ C : ℝ, ∀ f ∈ S, ∃ G : Fin d → Rd d → ℝ,
    eLpNorm f p (volume.restrict Ω) ≤ ENNReal.ofReal C ∧
    (∀ j, eLpNorm (G j) p (volume.restrict Ω) ≤ ENNReal.ofReal C ∧ HasWeakPartial Ω f (G j) j)

/-- Corollary 6.1: an energy E : W^{1,p}(Ω) → (−∞, ∞] that is coercive (sublevel sets bounded in
W^{1,p}) and weakly sequentially lower semicontinuous attains its infimum over 𝒩_N, 1 < p ≤ ∞.
Coercivity and lsc are stated for the sequences that occur; E = ∞ off W^{1,p}. -/
theorem corollary6_1_minimiser (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 < p)
    (E : (Rd d → ℝ) → EReal)
    (hfin : ∃ f ∈ NN Ω N, E f ≠ ⊤)
    (hcoer : ∀ M : EReal, W1pBounded Ω p {f | E f ≤ M})
    (hlsc : ∀ (fn : ℕ → Rd d → ℝ) (f : Rd d → ℝ) (Gn : ℕ → Fin d → Rd d → ℝ) (Gu : Fin d → Rd d → ℝ),
        (∀ n j, HasWeakPartial Ω (fn n) (Gn n j) j) → (∀ j, HasWeakPartial Ω f (Gu j) j) →
        WeakConvW1p p Ω fn Gn f Gu → E f ≤ Filter.liminf (fun n => E (fn n)) atTop) :
    ∃ f ∈ NN Ω N, ∀ g ∈ NN Ω N, E f ≤ E g := by
  sorry

/-- Corollary 6.2: multiplication by a locally Lipschitz positive weight φ. -/
theorem corollary6_2 (Ω : Set (Rd d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hd : 1 ≤ d)
    (N : ℕ) (hN : 1 ≤ N) (φ : Rd d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφlip : LocallyLipschitzOn Ω φ)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, ∃ v ∈ NN Ω N, ∀ x ∈ Ω, un n x = φ x * v x)
    (hconv : ConvL1loc Ω un u) (hu : W11loc Ω u) :
    ∃ v ∈ NN Ω N, ∀ x ∈ Ω, u x = φ x * v x := by
  sorry

end ReLUClosed
