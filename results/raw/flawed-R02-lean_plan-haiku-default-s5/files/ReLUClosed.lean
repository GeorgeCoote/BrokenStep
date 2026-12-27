import Mathlib

/-!
# Formalisation plan: weak closedness of shallow ReLU networks (Theorem 1.1)

Source: `paper.pdf` (self-contained proof of Martinet–Bungert's theorem).

Conventions in this file
* `axiom`  : standard result from the literature that is not in Mathlib (permitted by the brief).
* `sorry`  : planned proof obligation. The *statement* is the deliverable; the proof is to do.
* no marker: proved here. Only the assembly steps (Theorem 1.1, Cor 6.2 and the weak
  version of Thm 1.1) are fully proved.

Dependency chain (see PLAN.md):
  Lemma 2.1, 2.2, affine_one_neuron
    -> Prop 3.1 (sorting, prop31, prop31_i, prop31_ii)
    -> Prop 4.1 (cluster limit, prop41)
    -> Prop 5.1 (limit decomposition, prop51)
    -> assemble (count neurons)
    -> main = Theorem 1.1 (strong L^1_loc form)
    -> main_weak = Theorem 1.1 (Sobolev weak form), cor62, cor61.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Classical

noncomputable section

namespace ReLUClosed

/-! ## 1. Basic definitions -/

/-- ℝ^d with its Euclidean structure. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU activation σ(t) = max t 0. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Affine evaluation attached to a pair p = (w, b): x ↦ ⟨w, x⟩ + b.
    For θ = (w,b) this is z_θ of the paper. Elements of 𝔸 are pairs (v, q). -/
def ev {d : ℕ} (p : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ p.1 x + p.2

/-- Zero set H_θ = {z_θ = 0}. -/
def hyp {d : ℕ} (p : Rd d × ℝ) : Set (Rd d) := {x | ev p x = 0}

/-- A network with N neurons: x ↦ Σ_i a_i σ(w_i·x + b_i) + c with |w_i| = 1.
    Zero output weights a_i = 0 are allowed, so this is "at most N neurons". -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Rd d × ℝ
  c : ℝ
  unit : ∀ i, ‖(θ i).1‖ = 1

/-- Pointwise evaluation of a network. -/
def Net.eval {d N : ℕ} (n : Net d N) (x : Rd d) : ℝ :=
  ∑ i, n.a i * relu (ev (n.θ i) x) + n.c

/-- NN_N(Ω): functions agreeing a.e. on Ω with a network of at most N neurons. -/
def NN {d : ℕ} (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ n : Net d N, ∀ᵐ x ∂(volume.restrict Ω), u x = n.eval x}

/-- φ·NN_N(Ω) (for Cor 6.2), with equality a.e. on Ω as in the paper. -/
def mulNN {d : ℕ} (φ : Rd d → ℝ) (Ω : Set (Rd d)) (N : ℕ) : Set (Rd d → ℝ) :=
  {u | ∃ v ∈ NN Ω N, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x}

/-- Test functions on Ω: C^∞ with compact support contained in Ω. -/
def TestFun {d : ℕ} (Ω : Set (Rd d)) : Set (Rd d → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- The coordinate vector e_j. -/
def ej {d : ℕ} (j : Fin d) : Rd d := EuclideanSpace.single j 1

/-- `g = (g_1, …, g_d)` is the weak gradient of `u` on Ω:
    ∫ u ∂_j φ = − ∫ g_j φ for all test functions φ on Ω. -/
def WeakGradOf {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) (g : Fin d → Rd d → ℝ) : Prop :=
  ∀ j : Fin d, ∀ φ ∈ TestFun Ω,
    ∫ x, u x * fderiv ℝ φ x (ej j) = -∫ x, g j x * φ x

/-- u ∈ W^{1,1}_loc(Ω). -/
def W11loc {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∃ g : Fin d → Rd d → ℝ, (∀ j, LocallyIntegrableOn (g j) Ω) ∧ WeakGradOf Ω u g

/-- u ∈ W^{1,1}(Ω). -/
def W11 {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  IntegrableOn u Ω ∧
    ∃ g : Fin d → Rd d → ℝ, (∀ j, IntegrableOn (g j) Ω) ∧ WeakGradOf Ω u g

/-- ‖u‖_{W^{1,p}(Ω)} ≤ M, with the norm (‖u‖_p + Σ_j ‖∂_j u‖_p) (equivalent to the usual one). -/
def W1pBdd {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (M : ℝ) (u : Rd d → ℝ) : Prop :=
  ∃ g : Fin d → Rd d → ℝ, WeakGradOf Ω u g ∧
    eLpNorm u p (volume.restrict Ω) ≤ ENNReal.ofReal M ∧
    ∀ j, eLpNorm (g j) p (volume.restrict Ω) ≤ ENNReal.ofReal M

/-- u_n → u in L^1_loc(Ω). -/
def L1locConv {d : ℕ} (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- u_n ⇀ u weakly in W^{1,p}(Ω) (weak-* if p = ∞). Formulated by testing the values and the
    weak gradients against L^{p'}(Ω), p' the conjugate exponent. This is the weak topology of
    W^{1,p}(Ω) ≅ closed subspace of L^p(Ω)^{1+d}, so it is equivalent to the Banach-space notion. -/
def WeakConvW1p {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∃ (gn : ℕ → Fin d → Rd d → ℝ) (g : Fin d → Rd d → ℝ),
    (∀ n, WeakGradOf Ω (un n) (gn n)) ∧ WeakGradOf Ω u g ∧
    (∀ n, MemLp (un n) p (volume.restrict Ω)) ∧ MemLp u p (volume.restrict Ω) ∧
    (∀ n j, MemLp (gn n j) p (volume.restrict Ω)) ∧ (∀ j, MemLp (g j) p (volume.restrict Ω)) ∧
    (∀ h : Rd d → ℝ, MemLp h (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))) ∧
    (∀ j, ∀ h : Rd d → ℝ, MemLp h (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, gn n j x * h x) atTop (𝓝 (∫ x in Ω, g j x * h x)))

/-! ## 2. Standard results used without proof (not in Mathlib) -/

/-- Rellich–Kondrachov on a ball: W^{1,1}(B) ↪ L^1(B) is compact, so weakly convergent
    sequences in W^{1,1}(B) converge strongly in L^1(B). -/
axiom rellich_ball {d : ℕ} (x0 : Rd d) (r : ℝ) (hr : 0 < r) (un : ℕ → Rd d → ℝ)
    (u : Rd d → ℝ) (hwc : WeakConvW1p (Metric.ball x0 r) 1 un u) :
    Tendsto (fun n => ∫⁻ x in Metric.ball x0 r, ENNReal.ofReal |un n x - u x|) atTop (𝓝 0)

/-- Gauss–Green on a half-space H⁺ = {z_p > 0} with outward normal −w:
    ∫_{H⁺} ∂_w F = − ∫_{H} F dH^{d−1}. -/
axiom gauss_green_halfspace {d : ℕ} (p : Rd d × ℝ) (hp : ‖p.1‖ = 1) (F : Rd d → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∫ x in {x | 0 < ev p x}, fderiv ℝ F x p.1 =
      -∫ x in hyp p, F x ∂(Measure.hausdorffMeasure ((d : ℝ) - 1))

/-- Product rule: W^{1,1}_loc times a locally Lipschitz function is W^{1,1}_loc. -/
axiom W11loc_mul_locLip {d : ℕ} {Ω : Set (Rd d)} {u h : Rd d → ℝ} (hu : W11loc Ω u)
    (hh : LocallyLipschitzOn Ω h) : W11loc Ω (fun x => u x * h x)

/-- Sequential weak (weak-*) compactness of bounded sets in W^{1,p}(Ω), 1 < p ≤ ∞,
    for bounded open Ω (reflexivity for p < ∞, Banach–Alaoglu for p = ∞). -/
axiom W1p_weak_compact {d : ℕ} {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    (hp : 1 < p) (un : ℕ → Rd d → ℝ) (C : ℝ) (hbd : ∀ n, W1pBdd Ω p C (un n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : Rd d → ℝ, (∃ M : ℝ, W1pBdd Ω p M u) ∧
      WeakConvW1p Ω p (fun n => un (φ n)) u

/-! ## 3. Elementary lemmas (proof sketches in comments) -/

/-- Lemma 2.1: L^1(K)-convergence of affine functions on a compact set with interior
    implies convergence of coefficients, and the limit agrees with g a.e. on K.
    Proof: ‖·‖_{L^1(K)} is a norm on the finite-dim space 𝔸 (an affine function vanishing a.e.
    on K vanishes on an open set). Cauchy ⇒ convergent in 𝔸. -/
theorem lemma21 {d : ℕ} {K : Set (Rd d)} (hK : IsCompact K) (hKi : (interior K).Nonempty)
    {ℓ : ℕ → Rd d × ℝ} {g : Rd d → ℝ}
    (hg : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |ev (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ ℓ0 : Rd d × ℝ, Tendsto ℓ atTop (𝓝 ℓ0) ∧ ∀ᵐ x ∂(volume.restrict K), g x = ev ℓ0 x := by
  sorry

/-- Lemma 2.2: if B is open, H_θ meets B, and q·1_{z_θ>0} ∈ W^{1,1}(B) for an affine q,
    then q = A·z_θ for some A ∈ ℝ.
    Proof: take φ = ψ·χ(m z_θ) in the weak formulation, use `gauss_green_halfspace`
    to get ∫_{H} q ψ dH^{d−1} = ∫_B (g − 1_{z>0} ∂_w q) ψ χ(m z) dx → 0 (dominated convergence),
    so q = 0 on H ∩ B, hence on H (affine), hence q ∝ z_θ. -/
theorem lemma22 {d : ℕ} {B : Set (Rd d)} (hB : IsOpen B) {θ : Rd d × ℝ} (hθ : ‖θ.1‖ = 1)
    (hHB : (hyp θ ∩ B).Nonempty) (q : Rd d × ℝ)
    (hW : W11 B ({x | 0 < ev θ x}.indicator (ev q))) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-- Eq. (2.2): on a bounded Ω, every affine function is a single neuron plus a constant.
    Needs d ≥ 1 to pick a unit vector when v = 0. -/
theorem affine_one_neuron {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω)
    (ℓ : Rd d × ℝ) : ∃ n : Net d 1, ∀ x ∈ Ω, ev ℓ x = n.eval x := by
  sorry

/-! ## 4. Sorted decomposition (Proposition 3.1) -/

/-- The output of Proposition 3.1 for a given sequence of networks `nets`.
    After passing to the subsequence `σ`:
    * the neurons are partitioned into L clusters C_k (disjoint, nonempty);
    * sign flips s_i ∈ {±1} are applied to the parameters (the paper's replacing θ by −θ);
      the affine remainders a·z produced by (2.1) are absorbed into ℓ;
    * the sign-normalised cluster parameters converge to θ(k), pairwise distinct up to sign;
    * `rep`: a cluster whose hyperplane meets Ω has a representative that is not flipped
      (used for Prop 3.1(ii));
    * `decomp`: on Ω, the network is Σ_k Σ_{i∈C_k} a_i σ(z_{s_i θ_i}) + ℓ_n (the affine part). -/
structure SortedDecomp {d : ℕ} (Ω : Set (Rd d)) {N : ℕ} (nets : ℕ → Net d N) where
  σ : ℕ → ℕ
  σ_strictMono : StrictMono σ
  L : ℕ
  L_le : L ≤ N
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun k k' => Disjoint (C k) (C k')
  s : Fin N → ℝ
  s_sign : ∀ i, s i = 1 ∨ s i = -1
  θ : Fin L → Rd d × ℝ
  θ_unit : ∀ k, ‖(θ k).1‖ = 1
  θ_distinct : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k'
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => s i • (nets (σ n)).θ i) atTop (𝓝 (θ k))
  rep : ∀ k, (∃ x ∈ Ω, ev (θ k) x = 0) → ∃ i ∈ C k, s i = 1
  ℓ : ℕ → Rd d × ℝ
  decomp : ∀ n, ∀ x ∈ Ω, (nets (σ n)).eval x =
    ∑ k, ∑ i ∈ C k, (nets (σ n)).a i * relu (ev (s i • (nets (σ n)).θ i) x) + ev (ℓ n) x

namespace SortedDecomp

variable {d : ℕ} {Ω : Set (Rd d)} {N : ℕ} {nets : ℕ → Net d N}

/-- K = {k : H_{θ(k)} ∩ Ω ≠ ∅}. -/
def K (S : SortedDecomp Ω nets) : Set (Fin S.L) :=
  {k | ∃ x ∈ Ω, ev (S.θ k) x = 0}

/-- P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n} ∈ 𝔸, as a pair (vector, constant). -/
def P (S : SortedDecomp Ω nets) (k : Fin S.L) (n : ℕ) : Rd d × ℝ :=
  ∑ i ∈ S.C k, (nets (S.σ n)).a i • (S.s i • (nets (S.σ n)).θ i)

end SortedDecomp

/-- Proposition 3.1 (existence). Uses Ω open, bounded, connected (connectedness gives a constant
    sign for z on Ω when H ∩ Ω = ∅; boundedness gives |b| ≤ ρ for the other neurons).
    Proof: pass to subsequences for the pattern of {H_{i,n} ∩ Ω ≠ ∅}, bound and extract limits,
    group by θ_i = ±θ_j, flip signs as in the paper, absorb (2.1)-remainders into ℓ. -/
theorem prop31 {d : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (nets : ℕ → Net d N) : Nonempty (SortedDecomp Ω nets) := by
  sorry

/-- Proposition 3.1(i): clusters whose limit hyperplane misses Ω vanish on compact subsets of Ω
    for large n. Proof: uniform convergence z_{i,n} → z_{θ(k)} on D, and z_{θ(k)} < 0 on the
    compact D. (The paper's sentence "negative on all of Ω" is not justified; compact D suffices.) -/
theorem prop31_i {d : ℕ} {Ω : Set (Rd d)} {N : ℕ} {nets : ℕ → Net d N}
    (S : SortedDecomp Ω nets) {k : Fin S.L} (hk : k ∉ S.K) {D : Set (Rd d)}
    (hD : IsCompact D) (hDΩ : D ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ D,
      ∑ i ∈ S.C k, (nets (S.σ n)).a i * relu (ev (S.s i • (nets (S.σ n)).θ i) x) = 0 := by
  sorry

/-- Proposition 3.1(ii): if |K| = N then ℓ_n has no linear part, i.e. is constant.
    Proof: L ≥ |K| = N and L ≤ N force L = N, all clusters are singletons covering {1..N};
    the representative of each is unflipped (`rep`), so ℓ_n = c_n on Ω; an affine function that is
    constant on the nonempty open Ω has zero linear part. -/
theorem prop31_ii {d : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) {N : ℕ}
    {nets : ℕ → Net d N} (S : SortedDecomp Ω nets) (hK : S.K.ncard = N) :
    ∀ n, (S.ℓ n).1 = 0 := by
  sorry

/-! ## 5. Limit of a cluster (Proposition 4.1) -/

/-- Proposition 4.1: for k ∈ K, P_{k,n} → A_k · θ(k) in 𝔸 for some A_k ∈ ℝ.
    Proof: choose x₀ ∈ H_k ∩ Ω on no other H_j and a ball B around x₀ whose closure misses
    all H_j (j ≠ k) and lies in Ω. On B, u_n = v_{k,n} + m_n with m_n affine. Lemma 2.1 on
    compacts of B^− (where v_{k,n}=0) gives u = m a.e. on B^−; on compacts of B^+ (where
    v_{k,n}=P_{k,n}) it gives P_{k,n} → q with u = m + q a.e. on B^+. Hence
    q·1_{z_k>0} ∈ W^{1,1}(B) and Lemma 2.2 gives q = A_k z_k. -/
theorem prop41 {d : ℕ} {Ω : Set (Rd d)} {N : ℕ} {nets : ℕ → Net d N} {u : Rd d → ℝ}
    (hΩo : IsOpen Ω) (hconv : L1locConv Ω (fun n => (nets n).eval) u) (hu : W11loc Ω u)
    (S : SortedDecomp Ω nets) {k : Fin S.L} (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • S.θ k)) := by
  sorry

/-! ## 6. Limit decomposition (Proposition 5.1) -/

/-- Proposition 5.1: ℓ_n converges in 𝔸 to some ℓ₀ and
    u = Σ_{k∈K} A_k σ(z_k) + ℓ₀ a.e. on Ω.
    Proof: on compact D_ε = {x ∈ D : |z_k| ≥ ε ∀k∈K}, v_{k,n} → A_k σ(z_k) uniformly (by
    Prop 4.1), v_{k,n} = 0 on D for k∉K (Prop 3.1(i)), hence ℓ_n = u_n − Σ v_{k,n} → u − Σ A_k σ(z_k)
    in L¹(D_ε); apply Lemma 2.1. Exhaust Ω by such D. -/
theorem prop51 {d : ℕ} {Ω : Set (Rd d)} {N : ℕ} {nets : ℕ → Net d N} {u : Rd d → ℝ}
    (hΩo : IsOpen Ω) (hconv : L1locConv Ω (fun n => (nets n).eval) u) (hu : W11loc Ω u)
    (S : SortedDecomp Ω nets) :
    ∃ (A : Fin S.L → ℝ) (ℓ0 : Rd d × ℝ),
      (∀ k ∈ S.K, Tendsto (S.P k) atTop (𝓝 (A k • S.θ k))) ∧
      Tendsto S.ℓ atTop (𝓝 ℓ0) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = (∑ k, if k ∈ S.K then A k * relu (ev (S.θ k) x) else 0) + ev ℓ0 x := by
  sorry

/-- Counting neurons: the sum over K of A_k σ(z_k) plus an affine ℓ with |K| ≤ N is a network
    with N neurons, provided that ℓ is constant when |K| = N. Uses affine_one_neuron if there is
    a free slot, and the fact that a free slot exists when |K| < N. -/
theorem assemble {d : ℕ} {Ω : Set (Rd d)} (hd : 1 ≤ d) (hΩb : Bornology.IsBounded Ω)
    {N L : ℕ} (hL : L ≤ N) (θ : Fin L → Rd d × ℝ) (hθ : ∀ k, ‖(θ k).1‖ = 1)
    (A : Fin L → ℝ) (K : Set (Fin L)) (ℓ : Rd d × ℝ) (hKN : K.ncard = N → ℓ.1 = 0) :
    ∃ n : Net d N, ∀ x ∈ Ω,
      (∑ k, if k ∈ K then A k * relu (ev (θ k) x) else 0) + ev ℓ x = n.eval x := by
  sorry

/-! ## 7. Main theorem -/

/-- Replacing u_n by a.e.-equal functions does not change L¹_loc convergence (on K ⊂ Ω,
    a.e. on Ω implies a.e. on K). -/
theorem L1locConv_congr {d : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) {un vn : ℕ → Rd d → ℝ}
    {u : Rd d → ℝ} (h : L1locConv Ω un u) (hv : ∀ n, un n =ᵐ[volume.restrict Ω] vn n) :
    L1locConv Ω vn u := by
  sorry

/-- **Theorem 1.1 (strong L¹_loc form).** Let Ω ⊂ ℝ^d be bounded, open, connected, d ≥ 1, N ≥ 1.
    If u_n ∈ NN_N(Ω), u_n → u in L¹_loc(Ω) and u ∈ W^{1,1}_loc(Ω), then u ∈ NN_N(Ω).
    Proof: sorting (Prop 3.1) → limits (Prop 5.1) → neuron count (assemble). -/
theorem main {d : ℕ} {Ω : Set (Rd d)} (hd : 1 ≤ d) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ} (_hN : 1 ≤ N)
    {un : ℕ → Rd d → ℝ} (hun : ∀ n, un n ∈ NN Ω N) {u : Rd d → ℝ}
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u) : u ∈ NN Ω N := by
  -- Step 0: pointwise networks on Ω (a.e. replacement does not change L¹_loc convergence)
  choose nets hnets using hun
  have hconv' : L1locConv Ω (fun n => (nets n).eval) u := L1locConv_congr hΩo hconv hnets
  -- Step 1: sorting (Prop 3.1)
  obtain ⟨S⟩ := prop31 hΩo hΩb hΩc nets
  -- Step 2: limits (Prop 5.1)
  obtain ⟨A, ℓ0, _hA, hℓ, hrep⟩ := prop51 hΩo hconv' hu S
  -- Step 3: if |K| = N the limit affine function has zero slope
  have hKN : S.K.ncard = N → ℓ0.1 = 0 := by
    intro hK
    have h0 := prop31_ii hΩo hΩc.nonempty S hK
    have h1 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 ℓ0.1) :=
      (continuous_fst.tendsto ℓ0).comp hℓ
    have h2 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 0) := by
      simp only [h0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  -- Step 4: count neurons
  obtain ⟨net, hnet⟩ := assemble hd hΩb S.L_le S.θ S.θ_unit A S.K ℓ0 hKN
  refine ⟨net, ?_⟩
  filter_upwards [hrep, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
  rw [hx]
  exact hnet x hxΩ

/-- Weak W^{1,p} convergence on a bounded Ω (1 ≤ p ≤ ∞) implies L¹_loc convergence.
    Proof: for a ball B with closure in Ω, test functions h ∈ L^∞(B) extended by zero lie in
    L^{p'}(Ω) (finite measure), so the sequence converges weakly in W^{1,1}(B); apply
    `rellich_ball`; cover each compact K ⊂ Ω by finitely many such balls. -/
theorem weak_to_L1loc {d : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {un : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (hwc : WeakConvW1p Ω p un u) : L1locConv Ω un u := by
  sorry

/-- W^{1,p}(Ω) ⊂ W^{1,1}_loc(Ω) for bounded Ω, p ≥ 1 (Hölder). -/
theorem weakW1p_to_W11loc {d : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : Rd d → ℝ}
    (hu : ∃ g : Fin d → Rd d → ℝ, MemLp u p (volume.restrict Ω) ∧
      (∀ j, MemLp (g j) p (volume.restrict Ω)) ∧ WeakGradOf Ω u g) : W11loc Ω u := by
  sorry

/-- **Theorem 1.1, Sobolev form.** If u_n ∈ NN_N(Ω) converge weakly in W^{1,p}(Ω) (1 ≤ p ≤ ∞,
    weak-* for p = ∞) to u, then u ∈ NN_N(Ω). -/
theorem main_weak {d : ℕ} {Ω : Set (Rd d)} (hd : 1 ≤ d) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    {un : ℕ → Rd d → ℝ} (hun : ∀ n, un n ∈ NN Ω N) {u : Rd d → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hwc : WeakConvW1p Ω p un u) : u ∈ NN Ω N := by
  obtain ⟨_, g, _, hg, _, huL, _, hgL, _, _⟩ := id hwc
  exact main hd hΩo hΩb hΩc hN hun (weak_to_L1loc hΩo hΩb hp hwc)
    (weakW1p_to_W11loc hΩo hΩb hp ⟨g, huL, hgL, hg⟩)

/-! ## 8. Consequences (Section 6) -/

/-- Pointwise bounds for locally Lipschitz positive functions. -/
theorem locLip_inv {d : ℕ} {Ω : Set (Rd d)} {φ : Rd d → ℝ} (hφ : LocallyLipschitzOn Ω φ)
    (hpos : ∀ x ∈ Ω, 0 < φ x) : LocallyLipschitzOn Ω (fun x => (φ x)⁻¹) := by
  sorry

/-- L¹_loc convergence is preserved under multiplication by a locally bounded function. -/
theorem L1locConv_mul {d : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω) {un vn : ℕ → Rd d → ℝ}
    {u : Rd d → ℝ} (h : L1locConv Ω un u) (w : Rd d → ℝ)
    (hw : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, |w x| ≤ C)
    (hv : ∀ n, vn n =ᵐ[volume.restrict Ω] fun x => un n x * w x) :
    L1locConv Ω vn (fun x => u x * w x) := by
  sorry

/-- **Corollary 6.2.** Let φ : Ω → (0,∞) be locally Lipschitz. If u_n ∈ φ·NN_N(Ω) converge in
    L¹_loc to u ∈ W^{1,1}_loc(Ω), then u ∈ φ·NN_N(Ω). -/
theorem cor62 {d : ℕ} {Ω : Set (Rd d)} (hd : 1 ≤ d) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    {φ : Rd d → ℝ} (hφ : LocallyLipschitzOn Ω φ) (hpos : ∀ x ∈ Ω, 0 < φ x)
    {un : ℕ → Rd d → ℝ} (hun : ∀ n, un n ∈ mulNN φ Ω N) {u : Rd d → ℝ}
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u) : u ∈ mulNN φ Ω N := by
  have hun' : ∀ n, ∃ v ∈ NN Ω N, ∀ᵐ x ∂(volume.restrict Ω), un n x = φ x * v x := fun n => hun n
  choose vn hvn hvn_eq using hun'
  -- vn n = un n / φ on Ω (a.e.), so vn → u / φ in L¹_loc
  have hwLL : LocallyLipschitzOn Ω (fun x => (φ x)⁻¹) := locLip_inv hφ hpos
  have hwb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, |(φ x)⁻¹| ≤ C := by
    intro K hKΩ hK
    have hc : ContinuousOn (fun x => (φ x)⁻¹) K :=
      (hφ.continuousOn.mono hKΩ).inv₀ (fun x hx => (hpos x (hKΩ hx)).ne')
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩
  have hv : ∀ n, vn n =ᵐ[volume.restrict Ω] fun x => un n x * (φ x)⁻¹ := by
    intro n
    filter_upwards [hvn_eq n, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    have hφne : φ x ≠ 0 := (hpos x hxΩ).ne'
    rw [hx]
    field_simp
  have hconv' : L1locConv Ω vn (fun x => u x * (φ x)⁻¹) :=
    L1locConv_mul hΩo hconv (fun x => (φ x)⁻¹) hwb hv
  have hu' : W11loc Ω (fun x => u x * (φ x)⁻¹) := W11loc_mul_locLip hu hwLL
  have hmem : (fun x => u x * (φ x)⁻¹) ∈ NN Ω N :=
    main hd hΩo hΩb hΩc hN hvn hconv' hu'
  refine ⟨fun x => u x * (φ x)⁻¹, hmem, ?_⟩
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hxΩ
  have hφne : φ x ≠ 0 := (hpos x hxΩ).ne'
  field_simp

/-- NN_N functions are in W^{1,p}(Ω) for bounded Ω (they are Lipschitz there, with bounded
    weak gradient Σ a_i 1_{z_i>0} w_i). -/
theorem NN_W1pBdd {d : ℕ} {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    {N : ℕ} {u : Rd d → ℝ} (hu : u ∈ NN Ω N) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ M : ℝ, W1pBdd Ω p M u := by
  sorry

/-- **Corollary 6.1.** Let 1 < p ≤ ∞. Let E : W^{1,p}(Ω) → (−∞, ∞] be coercive (sublevel sets
    bounded above are bounded in W^{1,p}) and weakly (weak-*) sequentially lower semicontinuous.
    Then E attains its infimum over NN_N(Ω). Here E is defined on all functions and only
    its values on W^{1,p} matter. -/
theorem cor61 {d : ℕ} {Ω : Set (Rd d)} (hd : 1 ≤ d) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 < p) (E : (Rd d → ℝ) → EReal)
    (hcoer : ∀ M : EReal, ∀ S : Set (Rd d → ℝ), (∀ u ∈ S, E u ≤ M) →
      ∃ C : ℝ, ∀ u ∈ S, W1pBdd Ω p C u)
    (hlsc : ∀ (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ), WeakConvW1p Ω p un u →
      E u ≤ Filter.liminf (fun n => E (un n)) atTop) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, E u ≤ E v := by
  sorry

end ReLUClosed
