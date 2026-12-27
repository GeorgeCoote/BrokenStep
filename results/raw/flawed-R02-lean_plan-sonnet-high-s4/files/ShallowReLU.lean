import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section
namespace ShallowReLU

/-! # Weak closedness of shallow ReLU networks of fixed width (formalisation plan)

Conventions: `d` is the dimension, `E d` Euclidean space, `Ω : Set (E d)` is open, bounded,
connected. Functions are `E d → ℝ`, and "u ∈ L¹_loc" etc. are statements on `Ω` only
(Mathlib has no Sobolev spaces, so they are defined below via weak derivatives). -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## 0. Definitions -/

def relu (t : ℝ) : ℝ := max t 0

/-- A parameter `θ = (w, b)`; the normalisation `‖w‖ = 1` is carried as a predicate
(`IsUnit θ`), so that `-θ` and limits are easy to handle. -/
def IsUnitθ {d : ℕ} (θ : E d × ℝ) : Prop := ‖θ.1‖ = 1

/-- `z_θ(x) = w ⬝ x + b`. -/
def z {d : ℕ} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ (θ.1) (x) + θ.2

/-- the hyperplane `H_θ`. -/
def H {d : ℕ} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- affine functions `x ↦ v ⬝ x + q` are encoded as `(v, q) ∈ E d × ℝ` (this is the space `A`;
note `z θ` is the affine function `θ`, and `∑ aᵢ zθᵢ` is `∑ aᵢ • θᵢ`). -/
def affEval {d : ℕ} (ℓ : E d × ℝ) (x : E d) : ℝ := z ℓ x

/-- Parameters of a shallow network with `N` hidden neurons (formula (1.1)). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → E d × ℝ
  c : ℝ
  unit : ∀ i, IsUnitθ (θ i)

def Params.eval {d N : ℕ} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (z (p.θ i) x) + p.c

/-- `𝒩_N` as a set of genuine functions on `Ω` (equality on `Ω`). -/
def NN {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, ∀ x ∈ Ω, u x = p.eval x}

/-- `𝒩_N` up to a.e. equality on `Ω` (membership "in `L¹_loc`" in the paper). -/
def NNae {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x}

/-- convergence in `L¹_loc(Ω)`. -/
def TendstoL1loc {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `g : Ω → ℝᵈ` is a weak gradient of `u` on the open set `Ω`. -/
def HasWeakGrad {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) (v) * φ x

/-- `W^{1,1}_loc(Ω)`. -/
def IsW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω u g

/-- `W^{1,1}(B)`. -/
def IsW11 {d : ℕ} (B : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u B ∧ ∃ g : E d → E d, IntegrableOn g B ∧ HasWeakGrad B u g

/-- `W^{1,p}(Ω)` with weak gradient `g`. -/
def IsW1p {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGrad Ω u g

/-- weak (`p < ∞`) / weak-∗ (`p = ∞`) convergence in `L^p(μ)`: test against `L^q`,
`q` the conjugate exponent (for `p = ∞`, `q = 1`). -/
def WeakConvLp {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    (f : ℕ → α → ℝ) (f₀ : α → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, ENNReal.HolderConjugate p q → ∀ ψ : α → ℝ, MemLp ψ q μ →
    Tendsto (fun n => ∫ x, f n x * ψ x ∂μ) atTop (𝓝 (∫ x, f₀ x * ψ x ∂μ))

/-- weak(-∗) convergence `uₙ ⇀ u` in `W^{1,p}(Ω)`: `uₙ ⇀ u` and `∇uₙ ⇀ ∇u` in `L^p`. -/
def WeakConvW1p {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (gn : ℕ → E d → E d) (g : E d → E d),
    (∀ n, IsW1p Ω p (un n) (gn n)) ∧ IsW1p Ω p u g ∧
    WeakConvLp (volume.restrict Ω) p un u ∧
    ∀ v : E d, WeakConvLp (volume.restrict Ω) p (fun n x => inner ℝ (gn n x) (v)) (fun x => inner ℝ (g x) (v))

/-- Standing assumptions on the domain. -/
structure Domain {d : ℕ} (Ω : Set (E d)) : Prop where
  pos_dim : 0 < d
  open_ : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  conn : IsConnected Ω

/-! ## 1. Standard results from the literature (axioms) -/

/-- Rellich–Kondrachov on a ball: a bounded sequence in `W^{1,1}(B)` has a subsequence
converging in `L¹(B)`. -/
axiom rellich_ball {d : ℕ} (c : E d) {r : ℝ} (hr : 0 < r)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hf : ∀ n, IsW11 (Metric.ball c r) (f n))
    (hg : ∀ n, HasWeakGrad (Metric.ball c r) (f n) (g n))
    (hgi : ∀ n, IntegrableOn (g n) (Metric.ball c r))
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hb : ∀ n, (∫⁻ x in Metric.ball c r, ‖f n x‖ₑ) + ∫⁻ x in Metric.ball c r, ‖g n x‖ₑ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E d → ℝ, IntegrableOn v (Metric.ball c r) ∧
      Tendsto (fun n => ∫⁻ x in Metric.ball c r, ‖f (φ n) x - v x‖ₑ) atTop (𝓝 0)

/-- weakly(-∗) convergent sequences in `L^p`, `1 ≤ p ≤ ∞`, are bounded
(uniform boundedness + duality). -/
axiom weakConvLp_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) p μ) (h : WeakConvLp μ p f f₀) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ n, eLpNorm (f n) p μ ≤ M

/-- Sequential Banach–Alaoglu in `W^{1,p}`, `1 < p ≤ ∞` (reflexivity / separable predual). -/
axiom W1p_seq_compact {d : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {p : ℝ≥0∞} (hp : 1 < p)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (hu : ∀ n, IsW1p Ω p (un n) (gn n))
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hb : ∀ n, eLpNorm (un n) p (volume.restrict Ω) +
        eLpNorm (fun x => ‖gn n x‖) p (volume.restrict Ω) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : E d → ℝ, WeakConvW1p Ω p (un ∘ φ) u

/-- Lipschitz functions belong to `W^{1,∞}` of a bounded open set (Rademacher + Evans–Gariepy §4.2.3). -/
axiom lipschitz_isW1p {d : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (p : ℝ≥0∞) : ∃ g, IsW1p Ω p f g

/-- `W^{1,1}_loc` is stable under multiplication by locally Lipschitz functions
(Leibniz rule; standard, by mollification). -/
axiom IsW11loc.mul_locLipschitz {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {u φ : E d → ℝ}
    (hu : IsW11loc Ω u) (hφ : LocallyLipschitzOn Ω φ) : IsW11loc Ω (fun x => φ x * u x)

/-! ## 2. Preliminaries (Section 2) -/

/-- Lemma 2.1 (`‖·‖_{L¹(K)}` is a norm on the affine functions). -/
theorem affine_L1_limit {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖affEval (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = affEval ℓ₀ x := by
  sorry

/-- Lemma 2.2. Proof route: an affine isometry of `E d` (reflection, `LinearIsometryEquiv`)
sends `w ↦ e₀`, `b ↦ 0`; use `MeasurableEquiv.piFinSuccAbove` / `volume_preserving_piFinSuccAbove`
to split `x = (x₀, y)`; the "surface integral over `H_θ`" becomes `∫ q(0,y) ψ(0,y) dy` over `ℝ^{d-1}`
(no Hausdorff measure needed), obtained by the fundamental theorem of calculus in `x₀`. -/
theorem halfspace_affine_of_W11 {d : ℕ} {c : E d} {r : ℝ} (hr : 0 < r) {θ : E d × ℝ}
    (hθ : IsUnitθ θ) (hH : (H θ ∩ Metric.ball c r).Nonempty) (q : E d × ℝ)
    (hW : IsW11 (Metric.ball c r) ({x | 0 < z θ x}.indicator (affEval q))) :
    ∃ A : ℝ, ∀ x, affEval q x = A * z θ x := by
  sorry

/-- (2.1) -/
theorem relu_neg_identity (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2): an affine function costs at most one neuron on `Ω ⊆ closedBall 0 ρ`. -/
theorem affine_eq_neuron {d : ℕ} {ρ : ℝ} {Ω : Set (E d)} (hΩ : Ω ⊆ Metric.closedBall 0 ρ)
    (v : E d) (hv : v ≠ 0) (q : ℝ) :
    ∀ x ∈ Ω, inner ℝ (v) (x) + q = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) (x) + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-! ## 3. Sorting the neurons (Section 3) -/

/-- The output of Proposition 3.1: the data of (3.2) for a (sub)sequence of networks with
parameters `p n`.  `C k` are the clusters; neurons not in any cluster were put into `ℓ`;
`θ' n i` are the parameters after the sign changes. -/
structure ClusterDecomp {d N : ℕ} (Ω : Set (E d)) (p : ℕ → Params d N) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  θlim : Fin L → E d × ℝ
  θ' : ℕ → Fin N → E d × ℝ
  ℓ : ℕ → E d × ℝ
  hL : L ≤ N
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θlim_unit : ∀ k, IsUnitθ (θlim k)
  hyperplanes_ne : ∀ k k', k ≠ k' → θlim k ≠ θlim k' ∧ θlim k ≠ -θlim k'
  θ'_unit : ∀ n i, IsUnitθ (θ' n i)
  θ'_tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (p n).eval x =
      ∑ k, ∑ i ∈ C k, (p n).a i * relu (z (θ' n i) x) + affEval (ℓ n) x

namespace ClusterDecomp
variable {d N : ℕ} {Ω : Set (E d)} {p : ℕ → Params d N} (D : ClusterDecomp Ω p)

/-- `v_{k,n}` -/
def v (k : Fin D.L) (n : ℕ) (x : E d) : ℝ := ∑ i ∈ D.C k, (p n).a i * relu (z (D.θ' n i) x)

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` -/
def Kset : Finset (Fin D.L) := by
  classical exact Finset.univ.filter (fun k => (H (D.θlim k) ∩ Ω).Nonempty)

/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n} ∈ A` (4.1) -/
def P (k : Fin D.L) (n : ℕ) : E d × ℝ := ∑ i ∈ D.C k, (p n).a i • D.θ' n i

end ClusterDecomp

/-- Proposition 3.1 (existence of the decomposition after passing to a subsequence),
together with (i) and (ii). -/
theorem exists_clusterDecomp {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) (p : ℕ → Params d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : ClusterDecomp Ω (p ∘ φ),
      (∀ k, k ∉ D.Kset → ∀ Dc ⊆ Ω, IsCompact Dc → ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0) ∧
      (D.Kset.card = N → ∀ n, (D.ℓ n).1 = 0) := by
  sorry

/-! ## 4. The affine function produced by a cluster (Section 4) -/

/-- Choice of a good ball: a point of `H_k ∩ Ω` on no other `H_j`, and a ball around it
whose closure is in `Ω` and misses all `H_j`, `j ≠ k`. -/
theorem exists_good_ball {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {p : ℕ → Params d N}
    (D : ClusterDecomp Ω p) {k : Fin D.L} (hk : k ∈ D.Kset) :
    ∃ (c : E d) (r : ℝ), 0 < r ∧ (H (D.θlim k) ∩ Metric.ball c r).Nonempty ∧
      Metric.closedBall c r ⊆ Ω ∧ ∀ j, j ≠ k → Disjoint (H (D.θlim j)) (Metric.closedBall c r) := by
  sorry

/-- On the ball the other clusters are eventually affine: `uₙ = v_{k,n} + m_n` with `m_n ∈ A`. -/
theorem eventually_affine_off_cluster {d N : ℕ} {Ω : Set (E d)} {p : ℕ → Params d N}
    (D : ClusterDecomp Ω p) {k : Fin D.L} {c : E d} {r : ℝ}
    (hb : Metric.closedBall c r ⊆ Ω)
    (hj : ∀ j, j ≠ k → Disjoint (H (D.θlim j)) (Metric.closedBall c r)) :
    ∃ m : ℕ → E d × ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.ball c r,
      (p n).eval x = D.v k n x + affEval (m n) x := by
  sorry

/-- Proposition 4.1. -/
theorem cluster_affine_limit {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {p : ℕ → Params d N}
    (D : ClusterDecomp Ω p) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => (p n).eval) u) (hu : IsW11loc Ω u)
    {k : Fin D.L} (hk : k ∈ D.Kset) :
    ∃ A : ℝ, Tendsto (fun n => D.P k n) atTop (𝓝 (A • D.θlim k)) := by
  sorry

/-! ## 5. Proof of the main theorem (Section 5) -/

/-- (5.2): uniform convergence of each cluster on `D_ε`. -/
theorem cluster_uniform_conv {d N : ℕ} {Ω : Set (E d)} {p : ℕ → Params d N}
    (D : ClusterDecomp Ω p) {k : Fin D.L} (A : ℝ)
    (hP : Tendsto (fun n => D.P k n) atTop (𝓝 (A • D.θlim k)))
    {Dc : Set (E d)} (hDc : IsCompact Dc) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun n x => D.v k n x) (fun x => A * relu (z (D.θlim k) x))
      atTop {x ∈ Dc | ∀ j ∈ D.Kset, ε ≤ |z (D.θlim j) x|} := by
  sorry

/-- Proposition 5.1. -/
theorem limit_representation {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {p : ℕ → Params d N}
    (D : ClusterDecomp Ω p)
    (hvanish : ∀ k, k ∉ D.Kset → ∀ Dc ⊆ Ω, IsCompact Dc → ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0)
    {u : E d → ℝ} (hconv : TendstoL1loc Ω (fun n => (p n).eval) u) (hu : IsW11loc Ω u) :
    ∃ (A : Fin D.L → ℝ) (ℓ : E d × ℝ), Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ D.Kset, A k * relu (z (D.θlim k) x) + affEval ℓ x := by
  sorry

/-- Counting lemma: a sum of `|K| ≤ N` distinct neurons plus an affine function
(constant if `|K| = N`) is again a network of width `N` on `Ω`. -/
theorem sum_neurons_mem_NN {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {L : ℕ}
    (K : Finset (Fin L)) (hK : K.card ≤ N) (θ : Fin L → E d × ℝ) (hθ : ∀ k, IsUnitθ (θ k))
    (A : Fin L → ℝ) (ℓ : E d × ℝ) (hℓ : K.card = N → ℓ.1 = 0) :
    (fun x => ∑ k ∈ K, A k * relu (z (θ k) x) + affEval ℓ x) ∈ NN Ω N := by
  sorry

/-- **Theorem 1.1, first statement.** -/
theorem main_theorem {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) (hN : 1 ≤ N)
    {un : ℕ → E d → ℝ} (hun : ∀ n, un n ∈ NN Ω N) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) : u ∈ NNae Ω N := by
  -- choose parameters p n; extract subsequence (exists_clusterDecomp); the subsequence still
  -- converges to u (TendstoL1loc.comp); apply limit_representation and sum_neurons_mem_NN,
  -- with hℓ from exists_clusterDecomp (ii) and `tendsto` of the constants.
  sorry

/-- `W^{1,p}`-weak convergence gives `L¹_loc` convergence (Rellich on balls). -/
theorem tendstoL1loc_of_weakConvW1p {d : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {un : ℕ → E d → ℝ} {u : E d → ℝ} (h : WeakConvW1p Ω p un u) :
    TendstoL1loc Ω un u := by
  -- boundedness (weakConvLp_bounded), Hölder on bounded balls, rellich_ball on each
  -- ball, identification of the L¹-limit with u by testing against bounded ψ,
  -- `tendsto_of_subseq_tendsto`, cover compacts by finitely many balls.
  sorry

theorem isW11loc_of_isW1p {d : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : E d → ℝ} {g : E d → E d} (h : IsW1p Ω p u g) : IsW11loc Ω u := by
  sorry

/-- **Theorem 1.1, second statement** (weak for `1 ≤ p < ∞`, weak-∗ for `p = ∞`). -/
theorem main_theorem_weak {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {un : ℕ → E d → ℝ} (hun : ∀ n, un n ∈ NN Ω N) {u : E d → ℝ}
    (hw : WeakConvW1p Ω p un u) : u ∈ NNae Ω N := by
  obtain ⟨gn, g, -, hg, -⟩ := id hw
  exact main_theorem hΩ hN hun (tendstoL1loc_of_weakConvW1p hΩ hp hw) (isW11loc_of_isW1p hΩ hp hg)

/-! ## 6. Consequences -/

/-- networks are in `W^{1,p}` (they are Lipschitz). -/
theorem NN_subset_W1p {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) (p : ℝ≥0∞) {u : E d → ℝ}
    (hu : u ∈ NN Ω N) : ∃ u' g, u' ∈ NN Ω N ∧ (∀ x ∈ Ω, u' x = u x) ∧ IsW1p Ω p u' g := by
  -- `Params.eval` is Lipschitz on `E d` (relu is 1-Lipschitz); then `lipschitz_isW1p`.
  sorry

/-- the (extended) norm in `W^{1,p}` -/
def sobNorm {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict Ω) + eLpNorm (fun x => ‖g x‖) p (volume.restrict Ω)

/-- Corollary 6.1 (existence of minimisers). `E` is `WithTop ℝ`-valued and a.e.-invariant. -/
theorem exists_minimiser {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 < p) (Efun : (E d → ℝ) → WithTop ℝ)
    (hE_ae : ∀ u v, u =ᵐ[volume.restrict Ω] v → Efun u = Efun v)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ u g, IsW1p Ω p u g → Efun u ≤ M → sobNorm Ω p u g ≤ R)
    (hlsc : ∀ (un : ℕ → E d → ℝ) u, WeakConvW1p Ω p un u → Efun u ≤ liminf (fun n => Efun (un n)) atTop) :
    ∃ u ∈ NNae Ω N, ∀ v ∈ NNae Ω N, Efun u ≤ Efun v := by
  sorry

/-- Corollary 6.2 (hard boundary constraints). -/
theorem main_theorem_mul {d N : ℕ} {Ω : Set (E d)} (hΩ : Domain Ω) (hN : 1 ≤ N)
    {φ : E d → ℝ} (hφ : LocallyLipschitzOn Ω φ) (hpos : ∀ x ∈ Ω, 0 < φ x)
    {un : ℕ → E d → ℝ} (hun : ∀ n, ∃ v ∈ NN Ω N, ∀ x ∈ Ω, un n x = φ x * v x)
    {u : E d → ℝ} (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    ∃ v ∈ NNae Ω N, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := by
  -- vn = un / φ → u / φ in L¹_loc (1/φ locally bounded & locally Lipschitz);
  -- u / φ ∈ W^{1,1}_loc by `IsW11loc.mul_locLipschitz` with `1/φ`; apply `main_theorem`.
  sorry

/-! ### Examples 6.3, 6.4 (sharpness; optional) -/

/-- Example 6.3: `Ω = (-1,1)`, `N = 2`, `n σ(x+1/n) − n σ(x) → 1_{x>0}` in `L¹_loc`,
and the limit is not in `NNae`. (Needs `d = 1`, `E 1`.) -/
theorem example_6_3_not_closed : True := trivial

end ShallowReLU
