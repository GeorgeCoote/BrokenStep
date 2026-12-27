import Mathlib

/-!
# Formalisation plan: closedness of shallow ReLU networks of fixed width

Lean skeleton for Theorem 1.1 of `paper.pdf` (Martinet–Bungert style argument, §§2–6).

Status conventions in this file:
* `def`, `structure`: definitions. These are meant to be final.
* `axiom`: standard results from the literature that are NOT in Mathlib
  (Rellich–Kondrachov on balls, Gauss–Green on half-spaces, weak compactness in W^{1,p}).
* `theorem … := by sorry`: results of the paper, to be proved. A comment above each gives
  the paper's proof step. None of them is an axiom.
* Two paper-implicit facts that the paper uses without proof are stated as lemmas
  (`lem_product_lip`, `hyperplane_null`), so that they cannot be silently assumed.

Compile with: `cd ~/mathlib_env && lake env lean <this file>`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace ReLUClosed

/-- Ambient space `ℝ^d`. -/
abbrev Rn (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ}

/-! ## 1. Definitions -/

/-- The ReLU activation `σ(t) = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A parameter `θ = (w, b)` with `‖w‖ = 1` (paper §2). -/
structure Hyp (d : ℕ) where
  w : Rn d
  b : ℝ
  norm_w : ‖w‖ = 1

namespace Hyp

variable (θ : Hyp d)

/-- `z_θ(x) = w · x + b`. -/
def z (x : Rn d) : ℝ := inner ℝ θ.w x + θ.b

/-- The hyperplane `H_θ = {z_θ = 0}`. -/
def H : Set (Rn d) := {x | θ.z x = 0}

/-- `−θ = (−w, −b)`. -/
def neg : Hyp d := ⟨-θ.w, -θ.b, by rw [norm_neg, θ.norm_w]⟩

/-- `θ` viewed as a point of `ℝ^d × ℝ`; used to express `θ_{i,n} → θ`. -/
def toProd : Rn d × ℝ := (θ.w, θ.b)

end Hyp

/-- Affine functions `x ↦ v · x + q`, the space `𝔸` of paper §2. -/
structure Aff (d : ℕ) where
  v : Rn d
  q : ℝ

/-- Evaluation of an affine function. -/
def Aff.eval (ℓ : Aff d) (x : Rn d) : ℝ := inner ℝ ℓ.v x + ℓ.q

/-- Convergence in `𝔸`, which the paper means coefficientwise. -/
def AffConv (ℓn : ℕ → Aff d) (ℓ : Aff d) : Prop :=
  Tendsto (fun n => ((ℓn n).v, (ℓn n).q)) atTop (𝓝 (ℓ.v, ℓ.q))

/-- The affine function `A · z_θ` as an element of `𝔸`. -/
def scalarAff (A : ℝ) (θ : Hyp d) : Aff d := ⟨A • θ.w, A * θ.b⟩

/-- A network with `N` neuron slots, cf. (1.1). A slot with `a i = 0` is an absent neuron,
so the set of such functions is the set of networks with at most `N` neurons. -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Hyp d
  c : ℝ

/-- Evaluation of a network: `∑ a_i σ(w_i · x + b_i) + c`. -/
def Net.eval (f : Net d N) (x : Rn d) : ℝ :=
  (∑ i, f.a i * relu ((f.θ i).z x)) + f.c

/-- `u ∈ 𝒩_N` (paper §1): `u` agrees a.e. on `Ω` with a network with at most `N` neurons. -/
def InNN (Ω : Set (Rn d)) (N : ℕ) (u : Rn d → ℝ) : Prop :=
  ∃ f : Net d N, u =ᵐ[volume.restrict Ω] f.eval

/-- The standing hypotheses on `Ω` in Theorem 1.1: open, connected, bounded. -/
def GoodDomain (Ω : Set (Rn d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω

/-- `un → u` in `L¹_loc(Ω)`: convergence of `∫_K |un − u|` on every compact `K ⊆ Ω`. -/
def L1locConv (Ω : Set (Rn d)) (un : ℕ → Rn d → ℝ) (u : Rn d → ℝ) : Prop :=
  ∀ K, K ⊆ Ω → IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Test functions `C_c^∞(Ω)`. -/
def TestFns (Ω : Set (Rn d)) : Set (Rn d → ℝ) :=
  {φ | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- `G` is the weak gradient of `u` on `Ω`: `u, G ∈ L¹_loc(Ω)` and
`∫ u ∂_v φ = − ∫ (G · v) φ` for all test functions `φ` and all directions `v`. -/
def HasWeakGrad (Ω : Set (Rn d)) (u : Rn d → ℝ) (G : Rn d → Rn d) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn G Ω volume ∧
  ∀ φ ∈ TestFns Ω, ∀ v : Rn d,
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (G x) v * φ x

/-- `u ∈ W^{1,1}(Ω)`. -/
def IsW11 (Ω : Set (Rn d)) (u : Rn d → ℝ) : Prop :=
  ∃ G : Rn d → Rn d, eLpNorm u 1 (volume.restrict Ω) < ⊤ ∧
    eLpNorm G 1 (volume.restrict Ω) < ⊤ ∧ HasWeakGrad Ω u G

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW11loc (Ω : Set (Rn d)) (u : Rn d → ℝ) : Prop :=
  ∃ G : Rn d → Rn d, HasWeakGrad Ω u G

/-- Weak convergence `un ⇀ u` in `W^{1,p}(Ω)`, `1 ≤ p ≤ ∞`, with gradients `Gn ⇀ G`.

Implemented as: bounded in `W^{1,p}(Ω)` plus convergence of `∫ un φ` and `∫ ∂_v un φ` for all
`φ ∈ C_c^∞(Ω)`. Genuine weak convergence in `W^{1,p}` implies this, so Theorem 1.1(ii)
proved for this notion is at least as strong as the paper's statement. Full weak convergence
in `W^{1,p}` needs a Banach-space structure on `W^{1,p}` that is not set up here. -/
structure WeakConvW1p (Ω : Set (Rn d)) (p : ℝ≥0∞) (un : ℕ → Rn d → ℝ)
    (Gn : ℕ → Rn d → Rn d) (u : Rn d → ℝ) (G : Rn d → Rn d) : Prop where
  bdd : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
    eLpNorm (un n) p (volume.restrict Ω) + eLpNorm (Gn n) p (volume.restrict Ω) ≤ C
  lim_fun : ∀ φ ∈ TestFns Ω,
    Tendsto (fun n => ∫ x, un n x * φ x) atTop (𝓝 (∫ x, u x * φ x))
  lim_grad : ∀ φ ∈ TestFns Ω, ∀ v : Rn d,
    Tendsto (fun n => ∫ x, inner ℝ (Gn n x) v * φ x) atTop
      (𝓝 (∫ x, inner ℝ (G x) v * φ x))

/-- `u ∈ φ·𝒩_N` (paper Corollary 6.2). -/
def InPhiNN (Ω : Set (Rn d)) (N : ℕ) (φ : Rn d → ℝ) (u : Rn d → ℝ) : Prop :=
  ∃ v : Rn d → ℝ, InNN Ω N v ∧ u =ᵐ[volume.restrict Ω] fun x => φ x * v x

/-- Sequential weak lower semicontinuity of `E` along `WeakConvW1p` (paper Cor. 6.1). -/
def WSeqLSC (Ω : Set (Rn d)) (p : ℝ≥0∞) (E : (Rn d → ℝ) → EReal) : Prop :=
  ∀ (un : ℕ → Rn d → ℝ) (Gn : ℕ → Rn d → Rn d) (u : Rn d → ℝ) (G : Rn d → Rn d),
    (∀ n, HasWeakGrad Ω (un n) (Gn n)) → HasWeakGrad Ω u G →
    WeakConvW1p Ω p un Gn u G → E u ≤ liminf (fun n => E (un n)) atTop

/-- Coercivity (paper Cor. 6.1): sublevel sets of `E` are bounded in `W^{1,p}(Ω)`. -/
def Coercive (Ω : Set (Rn d)) (p : ℝ≥0∞) (E : (Rn d → ℝ) → EReal) : Prop :=
  ∀ M : EReal, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ v G, HasWeakGrad Ω v G → E v ≤ M →
    eLpNorm v p (volume.restrict Ω) + eLpNorm G p (volume.restrict Ω) ≤ C

/-! ## 2. Preliminaries (paper §2) -/

/-- Identity (2.1) at the level of ℝ: `σ(t) = σ(−t) + t`. -/
theorem relu_neg_identity (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total 0 t with h | h <;> simp [max_def] <;> split_ifs <;> linarith

/-- Identity (2.1) at the level of hyperplanes: `z_{−θ} = −z_θ`. -/
theorem z_neg (θ : Hyp d) (x : Rn d) : θ.neg.z x = -θ.z x := by
  simp [Hyp.z, Hyp.neg, inner_neg_left]
  ring

/-- Paper-implicit fact (used in Lemma 2.2 and Prop. 4.1): a hyperplane has Lebesgue measure zero.
Proof: `Measure.addHaar_affineSubspace` (Mathlib), applied to `H_θ` as an `AffineSubspace`. -/
theorem hyperplane_null (θ : Hyp d) : volume θ.H = 0 := by
  sorry

/-- Paper-implicit fact (used in Cor. 6.2): a locally Lipschitz function times a `W^{1,1}_loc`
function is in `W^{1,1}_loc`. Proof: product rule against test functions `φ ψ` with `ψ` Lipschitz,
together with `∇ψ ∈ L^∞_loc` (Rademacher). Not in the paper; it is needed for Cor. 6.2. -/
theorem lem_product_lip (Ω : Set (Rn d)) (hΩ : IsOpen Ω) (ψ : Rn d → ℝ) (hψ : LocallyLipschitz ψ)
    (u : Rn d → ℝ) (hu : IsW11loc Ω u) : IsW11loc Ω (fun x => ψ x * u x) := by
  sorry

/-- (2.2): on a bounded `Ω`, an affine function costs at most one neuron. -/
theorem affine_one_neuron (Ω : Set (Rn d)) (hΩb : Bornology.IsBounded Ω) (ℓ : Aff d) :
    ∃ (a : ℝ) (θ : Hyp d) (c : ℝ), ∀ x ∈ Ω, ℓ.eval x = a * relu (θ.z x) + c := by
  sorry

/-- Lemma 2.1: finite-dimensional compactness of `𝔸` under `L¹(K)` convergence.
Proof: `‖·‖_{L¹(K)}` is a norm on `𝔸` because `K` has nonempty interior; a sequence which
converges in `L¹(K)` is Cauchy for it, and `𝔸` is finite-dimensional. -/
theorem lem_2_1 {K : Set (Rn d)} (hK : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓn : ℕ → Aff d) (g : Rn d → ℝ)
    (hg : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |(ℓn n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ : Aff d, AffConv ℓn ℓ ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ.eval x := by
  sorry

/-- Lemma 2.2: if `q 1{z_θ > 0}` is in `W^{1,1}(B)` for a ball `B` meeting `H_θ`, then
`q = A z_θ` for some `A ∈ ℝ`.
Proof sketch (paper): test (2.3) with `φ = ψ · χ(m z_θ)`, let `m → ∞`, use dominated
convergence, so `q = 0` on `H_θ ∩ B`. Then `q` vanishes on the hyperplane `H_θ`. Uses
`gauss_green_halfspace` below. Test functions in the paper are `C^1_c`; `C^∞_c` suffices by
density, which the formalisation takes for granted. -/
theorem lem_2_2 (θ : Hyp d) (B : Set (Rn d))
    (hB : ∃ (x : Rn d) (r : ℝ), 0 < r ∧ B = Metric.ball x r)
    (hBH : (B ∩ θ.H).Nonempty) (q : Aff d)
    (hW : IsW11 B (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, ∀ x, q.eval x = A * θ.z x := by
  sorry

/-! ## 3. Sorting the neurons (paper §3) -/

section Sorting

open Classical

/-- `∑_{i∈C} a_i σ(z_i)`, the paper's `v_{k,n}` (eq. (3.2)). -/
def clusterSum (g : Net d N) (C : Finset (Fin N)) (x : Rn d) : ℝ :=
  ∑ i ∈ C, g.a i * relu ((g.θ i).z x)

/-- `∑_{i∈C} a_i z_i ∈ 𝔸`, the paper's `P_{k,n}` (eq. (4.1)). -/
def clusterAff (g : Net d N) (C : Finset (Fin N)) : Aff d :=
  ⟨∑ i ∈ C, g.a i • (g.θ i).w, ∑ i ∈ C, g.a i * (g.θ i).b⟩

/-- The active clusters `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}`. -/
def activeSet {L : ℕ} (Ω : Set (Rn d)) (θ : Fin L → Hyp d) : Finset (Fin L) :=
  Finset.univ.filter (fun k => ((θ k).H ∩ Ω).Nonempty)

/-- The output of Proposition 3.1 for a sequence of networks `f n`.
The data are: a subsequence `sub`, clusters `C k` with limiting hyperplanes `θ k`, and the
sign-adjusted networks `g n = f (sub n)` with the affine remainder `ℓ n`. -/
structure SortedDecomp (Ω : Set (Rn d)) (N : ℕ) (f : ℕ → Net d N) where
  L : ℕ
  L_le : L ≤ N
  sub : ℕ → ℕ
  sub_strictMono : StrictMono sub
  C : Fin L → Finset (Fin N)
  θ : Fin L → Hyp d
  g : ℕ → Net d N
  ℓ : ℕ → Aff d
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  hyp_distinct : ∀ k k', k ≠ k' → (θ k).H ≠ (θ k').H
  /-- Each neuron of `g n` agrees with a neuron of `f (sub n)` up to `θ ↦ −θ` (2.1). -/
  flip : ∀ n i, (g n).a i = (f (sub n)).a i ∧
    ((g n).θ i = (f (sub n)).θ i ∨ (g n).θ i = ((f (sub n)).θ i).neg)
  /-- Equation (3.2): the clusters plus an affine part reproduce `f (sub n)` on `Ω`. -/
  identity : ∀ n, ∀ x ∈ Ω,
    (f (sub n)).eval x = (∑ k, clusterSum (g n) (C k) x) + (ℓ n).eval x
  /-- `θ_{i,n} → θ(k)` for all `i ∈ C_k`. -/
  conv : ∀ k, ∀ i ∈ C k,
    Tendsto (fun n => ((g n).θ i).toProd) atTop (𝓝 (θ k).toProd)
  /-- Prop. 3.1(i): an inactive cluster vanishes on compact subsets of `Ω` for large `n`. -/
  vanish : ∀ k, (θ k).H ∩ Ω = ∅ → ∀ D, D ⊆ Ω → IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, clusterSum (g n) (C k) x = 0
  /-- Prop. 3.1(ii): if all `N` clusters are active, the affine remainder is constant. -/
  constant_of_full : (activeSet Ω θ).card = N → ∀ n, (ℓ n).v = 0

/-- Proposition 3.1 (sorting). Only boundedness and connectedness of `Ω` are used.
Proof sketch (paper): pass to a subsequence so that each neuron's hyperplane either meets `Ω`
for all `n` or never does. Neurons of the second kind are affine on `Ω` and go into `ℓ n`.
For the others, `|b_{i,n}| ≤ ρ` gives bounded parameters, so take convergent subsequences
and cluster by `θ_i = ±θ_j`. Flip the sign of a neuron (2.1) when needed. Part (i) uses
`z_{i,n} → z_k` uniformly on `Ω`; the paper's claim "negative on Ω" should be read as
"negative on each compact `D ⊆ Ω`". Part (ii) is a counting argument. -/
theorem prop_3_1 {Ω : Set (Rn d)} (hΩ : GoodDomain Ω) (f : ℕ → Net d N) :
    Nonempty (SortedDecomp Ω N f) := by
  sorry

/-- Equation (4.1) and the identity `v_{k,n} = P_{k,n}` where all `z_{i,n}` are positive. -/
theorem clusterSum_eq_clusterAff_eval (g : Net d N) (C : Finset (Fin N)) (x : Rn d)
    (hpos : ∀ i ∈ C, 0 < ((g.θ i).z x)) :
    clusterSum g C x = (clusterAff g C).eval x := by
  unfold clusterSum Aff.eval clusterAff
  rw [sum_inner, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have key : relu ((g.θ i).z x) = (g.θ i).z x := max_eq_left (le_of_lt (hpos i hi))
  simp only [inner_smul_left, RCLike.conj_to_real]
  rw [key]
  simp only [Hyp.z]
  ring

end Sorting

/-! ## 4. The affine function produced by a cluster (paper §4) -/

section Clusters

open Classical

/-- Proposition 4.1. For each active cluster `k`, `P_{k,n} → A_k z_k` in `𝔸`.
Proof sketch (paper): choose `x₀ ∈ H_k ∩ Ω` off all other hyperplanes and a ball `B` around it.
On `B`, `u = m + q 1{z_k>0}` with `m, q ∈ 𝔸` obtained by Lemma 2.1 on the two half-balls.
Then `u ∈ W^{1,1}(B)` gives `q 1{z_k>0} ∈ W^{1,1}(B)`, and Lemma 2.2 gives `q = A_k z_k`. -/
theorem prop_4_1 {Ω : Set (Rn d)} (hΩ : GoodDomain Ω) {f : ℕ → Net d N} {u : Rn d → ℝ}
    (S : SortedDecomp Ω N f)
    (hconv : L1locConv Ω (fun n => (f (S.sub n)).eval) u) (hu : IsW11loc Ω u)
    (k : Fin S.L) (hk : ((S.θ k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, AffConv (fun n => clusterAff (S.g n) (S.C k)) (scalarAff A (S.θ k)) := by
  sorry

end Clusters

/-! ## 5. Passage to the limit (paper §5) -/

section Limit

open Classical

/-- Proposition 5.1. `u = ∑_{k∈K} A_k σ(z_k) + ℓ` a.e. on `Ω`, with `ℓ_n → ℓ` in `𝔸`.
Proof sketch (paper): on each compact `D_ε = {x ∈ D : |z_k| ≥ ε ∀k∈K}`, the cluster sums
converge uniformly to `A_k σ(z_k)`. Hence `ℓ_n → u − ∑ A_k σ(z_k)` in `L¹(D_ε)`, and Lemma 2.1
applies. `D_ε` has nonempty interior for small `ε`. Let `ε → 0` and exhaust `Ω` by countably
many such `D`. -/
theorem prop_5_1 {Ω : Set (Rn d)} (hΩ : GoodDomain Ω) {f : ℕ → Net d N} {u : Rn d → ℝ}
    (S : SortedDecomp Ω N f)
    (hconv : L1locConv Ω (fun n => (f (S.sub n)).eval) u) (hu : IsW11loc Ω u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k, ((S.θ k).H ∩ Ω).Nonempty →
      AffConv (fun n => clusterAff (S.g n) (S.C k)) (scalarAff (A k) (S.θ k))) :
    ∃ ℓ : Aff d, AffConv S.ℓ ℓ ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k ∈ activeSet Ω S.θ, A k * relu ((S.θ k).z x)) + ℓ.eval x := by
  sorry

end Limit

/-! ## 6. Standard results not in Mathlib (axioms, allowed by the task) -/

/-- Gauss–Green on a half-space, for `F ∈ C_c^∞`:
`∫_{z_θ > 0} ∂_w F = − ∫_{H_θ} F dH^{d−1}`, with `w` the unit normal of `θ`.
Used only in Lemma 2.2. Standard divergence theorem. -/
axiom gauss_green_halfspace (θ : Hyp d) (F : Rn d → ℝ) (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hsupp : HasCompactSupport F) :
    ∫ x in {x | 0 < θ.z x}, fderiv ℝ F x θ.w =
      - ∫ x in θ.H, F x ∂(Measure.hausdorffMeasure ((d : ℝ) - 1))

/-- Rellich–Kondrachov on a ball: a sequence bounded in `W^{1,1}(B)` has an `L¹(B)`-convergent
subsequence. Used in the proof of Theorem 1.1(ii). -/
axiom rellich_kondrachov_ball (x₀ : Rn d) (r : ℝ) (hr : 0 < r) (fn : ℕ → Rn d → ℝ)
    (Gn : ℕ → Rn d → Rn d) (hG : ∀ n, HasWeakGrad (Metric.ball x₀ r) (fn n) (Gn n))
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hbdd : ∀ n, eLpNorm (fn n) 1 (volume.restrict (Metric.ball x₀ r)) +
      eLpNorm (Gn n) 1 (volume.restrict (Metric.ball x₀ r)) ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ h : Rn d → ℝ,
      Tendsto (fun k => ∫⁻ x in Metric.ball x₀ r, ENNReal.ofReal |fn (ψ k) x - h x|) atTop (𝓝 0)

/-- Weak sequential compactness in `W^{1,p}(Ω)`, `1 < p ≤ ∞`: a bounded sequence has a
subsequence converging in the sense of `WeakConvW1p`. Standard (reflexivity for `1 < p < ⊤`;
for `p = ∞`, weak-∗ sequential compactness since `L¹` is separable). Used in Cor. 6.1. -/
axiom weak_compact_W1p (Ω : Set (Rn d)) (hΩ : IsOpen Ω) (p : ℝ≥0∞) (hp : 1 < p)
    (un : ℕ → Rn d → ℝ) (Gn : ℕ → Rn d → Rn d) (hG : ∀ n, HasWeakGrad Ω (un n) (Gn n))
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hbdd : ∀ n, eLpNorm (un n) p (volume.restrict Ω) + eLpNorm (Gn n) p (volume.restrict Ω) ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (u : Rn d → ℝ) (G : Rn d → Rn d),
      HasWeakGrad Ω u G ∧ WeakConvW1p Ω p (fun k => un (ψ k)) (fun k => Gn (ψ k)) u G

/-! ## 7. Main results -/

/-- Theorem 1.1, first statement (strong `L¹_loc` convergence, `u ∈ W^{1,1}_loc`).
Proof (paper §5): Prop. 3.1 sorts the neurons. Prop. 4.1 gives `A_k`, and Prop. 5.1 gives
`u = ∑_{k∈K} A_k σ(z_k) + ℓ`. Count neurons:
* `|K| = N`: `ℓ` is constant by Prop 3.1(ii), so `u` is a network with `N` neurons;
* `|K| ≤ N−1`: write `ℓ` with `affine_one_neuron`, giving at most `N` neurons. -/
theorem thm_1_1_strong {Ω : Set (Rn d)} (hΩ : GoodDomain Ω) (hN : 1 ≤ N)
    (f : ℕ → Net d N) (u : Rn d → ℝ)
    (hconv : L1locConv Ω (fun n => (f n).eval) u) (hu : IsW11loc Ω u) :
    InNN Ω N u := by
  sorry

/-- Theorem 1.1, second statement. If `un ∈ 𝒩_N` converges weakly in `W^{1,p}(Ω)`,
`1 ≤ p ≤ ∞`, to `u`, then `u ∈ 𝒩_N`.
Proof (paper §5): on each ball `B` with `closure B ⊆ Ω`, bounded in `W^{1,p}(Ω)` gives bounded
in `W^{1,1}(B)` (Hölder, `B` bounded). `rellich_kondrachov_ball` gives an `L¹(B)`-convergent
subsequence. Its limit is `u` because of the distributional convergence. So the whole
sequence converges in `L¹(B)`. Cover compacts of `Ω` by finitely many balls, then apply part 1. -/
theorem thm_1_1_weak {Ω : Set (Rn d)} (hΩ : GoodDomain Ω) (hN : 1 ≤ N)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (f : ℕ → Net d N) (Gn : ℕ → Rn d → Rn d) (hG : ∀ n, HasWeakGrad Ω (f n).eval (Gn n))
    (u : Rn d → ℝ) (G : Rn d → Rn d) (hu : HasWeakGrad Ω u G)
    (hweak : WeakConvW1p Ω p (fun n => (f n).eval) Gn u G) :
    InNN Ω N u := by
  sorry

/-- Corollary 6.1. A coercive, weakly sequentially l.s.c. energy attains its infimum over
networks of width `N`, for `1 < p ≤ ∞`. Proof (paper): minimising sequence is bounded
(coercivity). Weak compactness (`weak_compact_W1p`) gives a limit `u`. `u ∈ 𝒩_N` by Theorem 1.1
and lower semicontinuity gives minimality. -/
theorem cor_6_1 {Ω : Set (Rn d)} (hΩ : GoodDomain Ω) (hN : 1 ≤ N)
    (p : ℝ≥0∞) (hp : 1 < p) (E : (Rn d → ℝ) → EReal)
    (hcoer : Coercive Ω p E) (hlsc : WSeqLSC Ω p E) :
    ∃ f : Net d N, ∀ g : Net d N, E f.eval ≤ E g.eval := by
  sorry

/-- Corollary 6.2. Multiplying networks by a positive locally Lipschitz `φ` preserves the
closedness, under `L¹_loc` convergence to a `W^{1,1}_loc` limit.
Proof (paper): `vn = un/φ → u/φ` in `L¹_loc`, `u/φ ∈ W^{1,1}_loc` by `lem_product_lip`
applied to `1/φ`, then Theorem 1.1. -/
theorem cor_6_2 {Ω : Set (Rn d)} (hΩo : IsOpen Ω) (hN : 1 ≤ N)
    (φ : Rn d → ℝ) (hφ : LocallyLipschitz φ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (un : ℕ → Rn d → ℝ) (hun : ∀ n, InPhiNN Ω N φ (un n))
    (u : Rn d → ℝ) (hconv : L1locConv Ω un u) (hu : IsW11loc Ω u) :
    InPhiNN Ω N φ u := by
  sorry

end ReLUClosed
