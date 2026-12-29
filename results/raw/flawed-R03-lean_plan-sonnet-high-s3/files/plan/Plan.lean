import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace ReluClosed

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Affine functions `x ↦ ⟪v,x⟫ + q`, stored as pairs `(v,q)`; this is the space `A` of the paper,
with its (finite-dimensional) topology, so "convergence in `A`" is `Tendsto` in `Aff d`. -/
abbrev Aff (d : ℕ) := E d × ℝ

def Aff.eval {d} (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- zero set `H_θ` of `z_θ`. -/
def Aff.hyperplane {d} (θ : Aff d) : Set (E d) := {x | θ.eval x = 0}

/-- Parameters of a one-hidden-layer network with `N` neurons, `|w_i| = 1`. `θ i = (w_i, b_i)`. -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Aff d
  c : ℝ
  unit : ∀ i, ‖(θ i).1‖ = 1

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu ((p.θ i).eval x) + p.c

/-- `𝒩_N` : functions on `Ω` a.e. equal to a network (an element of `L¹_loc(Ω)` belongs to `𝒩_N`
iff it has a representative of the form (1.1)). -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x}

/-- Convergence in `L¹_loc(Ω)`. -/
def TendstoL1loc {d} (Ω : Set (E d)) (f : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖f n x - u x‖ₑ) atTop (𝓝 0)

/-- `g` is the weak gradient of `u` on the open set `Ω` (both locally integrable on `Ω`).
Mathlib has no Sobolev spaces on domains, so we define them by hand. -/
def HasWeakGradOn {d} (u : E d → ℝ) (g : E d → E d) (Ω : Set (E d)) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫ * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGradOn u g Ω

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g`. -/
def IsW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : Prop :=
  HasWeakGradOn u g Ω ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

/-- Weak (`p<∞`) / weak-* (`p=∞`) convergence in `W^{1,p}(Ω)`, written via the duality
`W^{1,p} ↪ L^p × L^p(ℝ^d)` and `(L^p)* = L^q`. -/
def WeakConvW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q →
    (∀ f : E d → ℝ, MemLp f q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, un n x * f x) atTop (𝓝 (∫ x in Ω, u x * f x))) ∧
    (∀ G : E d → E d, MemLp G q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, ⟪gn n x, G x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, G x⟫)))

/-! ## Standard results used as axioms -/

/-- Rellich–Kondrachov on a ball: `W^{1,1}(B) ⋐ L¹(B)`. -/
axiom rellich_ball {d} (x₀ : E d) (r : ℝ) (hr : 0 < r) (v : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hv : ∀ n, HasWeakGradOn (v n) (g n) (Metric.ball x₀ r))
    (hbdd : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, (∫⁻ x in Metric.ball x₀ r, ‖v n x‖ₑ) +
        ∫⁻ x in Metric.ball x₀ r, ‖g n x‖ₑ ≤ C) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (w : E d → ℝ),
      Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖v (φ n) x - w x‖ₑ) atTop (𝓝 0)

/-- Weakly convergent sequences are bounded (Banach–Steinhaus + `(L^p)* = L^q`). -/
axiom weakConv_bounded {d} (Ω : Set (E d)) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hn : ∀ n, IsW1p Ω p (un n) (gn n)) (hw : WeakConvW1p Ω p un gn u g) :
    ∃ C : ℝ, ∀ n, eLpNorm (un n) p (volume.restrict Ω) ≤ ENNReal.ofReal C ∧
                 eLpNorm (gn n) p (volume.restrict Ω) ≤ ENNReal.ofReal C

/-! ## 2. Preliminaries -/

/-- (2.1) `σ(t) = σ(-t) + t`. -/
lemma relu_eq_relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- Lemma 2.1 -/
lemma aff_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖(ℓ n).eval x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ₀.eval x := by
  /- Proof plan: `Aff d → L¹(K)`, `ℓ ↦ ℓ.eval|_K` is linear and injective (affine function vanishing a.e.
     on a set with interior vanishes on an open set (continuity), hence is 0).
     `LinearMap.exists_antilipschitzWith` makes it antilipschitz, so the image of the convergent sequence is
     Cauchy ⇒ `ℓ n` Cauchy ⇒ converges (finite-dim complete).  Then limit a.e. via `L¹` uniqueness. -/
  sorry

/-- Lemma 2.2 (jump lemma): if `q·1_{z_θ>0}` has an `L¹` weak gradient on a ball meeting `H_θ`,
then `q = A z_θ`.  We state `q ∈ Aff d` and conclude `q = A • θ` in `Aff d`. -/
lemma affine_halfspace_W11 {d} (θ : Aff d) (hθ : ‖θ.1‖ = 1) (x₀ : E d) (r : ℝ) (hr : 0 < r)
    (hmeet : (Metric.ball x₀ r ∩ θ.hyperplane).Nonempty) (q : Aff d)
    (hW : ∃ g, HasWeakGradOn (fun x => if 0 < θ.eval x then q.eval x else 0) g (Metric.ball x₀ r)
      ∧ IntegrableOn g (Metric.ball x₀ r)) :
    ∃ A : ℝ, q = A • θ := by
  /- Plan (paper's proof, avoiding Hausdorff measure):
     (a) rotate (via `reflection`) to w = e₀, Fubini on `EuclideanSpace ℝ (Fin d) ≃ ℝ × ℝ^{d-1}`
         (`EuclideanSpace.volume_preserving_measurableEquiv`, `MeasureTheory.volume_preserving_piFinSuccAbove`);
     (b) 1-D integration by parts on `Ioi` (`integral_Ioi_mul_deriv_eq_deriv_mul`) gives (2.3);
     (c) test with `φ = ψ · χ(m z_θ)`, dominated convergence (`tendsto_integral_of_dominated_convergence`);
     (d) `q = 0` on `H_θ ∩ B` (continuity + fundamental lemma on the hyperplane), then
         affine vanishing on a nonempty relatively open subset of `H_θ` is a multiple of `z_θ`. -/
  sorry

/-- (2.2): an affine function costs at most one neuron on bounded `Ω`. -/
lemma aff_one_neuron {d} (R : ℝ) (ℓ : Aff d) (hℓ : ℓ.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Aff d) (c : ℝ), ‖θ.1‖ = 1 ∧
      ∀ x : E d, ‖x‖ ≤ R → ℓ.eval x = a * relu (θ.eval x) + c := by
  sorry   -- a = ‖v‖, θ = (v/‖v‖, R), c = q - ‖v‖ R; `relu_of_nonneg`, Cauchy–Schwarz.

/-! ## 3. Sorting the neurons -/

/-- The cluster function `v_{k,n}`. -/
def clusterFun {d N} (a : Fin N → ℝ) (θ : Fin N → Aff d) (C : Finset (Fin N)) (x : E d) : ℝ :=
  ∑ i ∈ C, a i * relu ((θ i).eval x)

/-- The data of (3.2) along a sequence of networks `p n`. Here `θ' i n` is `θ_{i,n}` after the sign
changes, `θk k = θ^{(k)}`, `C k` the clusters, `ℓ n` the affine remainder (contains `c_n`). -/
structure Sorting {d N : ℕ} (Ω : Set (E d)) (p : ℕ → Params d N) (L : ℕ) where
  C : Fin L → Finset (Fin N)
  θk : Fin L → Aff d
  θ' : Fin N → ℕ → Aff d
  ℓ : ℕ → Aff d
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θk_unit : ∀ k, ‖(θk k).1‖ = 1
  θ'_unit : ∀ i n, ‖(θ' i n).1‖ = 1
  distinct : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ -θk k'      -- pairwise different hyperplanes
  tends : ∀ k, ∀ i ∈ C k, Tendsto (θ' i) atTop (𝓝 (θk k))
  decomp : ∀ n, ∀ x ∈ Ω,
    (p n).eval x = ∑ k, clusterFun (p n).a (fun i => θ' i n) (C k) x + (ℓ n).eval x

namespace Sorting
variable {d N : ℕ} {Ω : Set (E d)} {p : ℕ → Params d N} {L : ℕ}

open Classical in
/-- `K = {k | H_{θ(k)} ∩ Ω ≠ ∅}` -/
def K (S : Sorting Ω p L) : Finset (Fin L) :=
  Finset.univ.filter (fun k => ((S.θk k).hyperplane ∩ Ω).Nonempty)

/-- `v_{k,n}` -/
def v (S : Sorting Ω p L) (k : Fin L) (n : ℕ) : E d → ℝ :=
  clusterFun (p n).a (fun i => S.θ' i n) (S.C k)

/-- `P_{k,n} = Σ_{i∈C_k} a_{i,n} θ_{i,n} ∈ A` (4.1). -/
def P (S : Sorting Ω p L) (k : Fin L) (n : ℕ) : Aff d := ∑ i ∈ S.C k, (p n).a i • S.θ' i n

end Sorting

/-- Proposition 3.1.  (Proof: subsequence extraction by pigeonhole on `Fin N → Bool` for "`H_{i,n}`
meets `Ω`", compactness of `(sphere × [-ρ,ρ])^N`, connectedness ⇒ constant sign by IVT, the
equivalence relation `θ_i = ±θ_j`, and (2.1) for sign flips.) -/
theorem sorting_exists {d N : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (p : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (L : ℕ) (_ : L ≤ N) (S : Sorting Ω (p ∘ φ) L),
      -- (i)
      (∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
      -- (ii)
      (S.K.card = N → ∀ n, (S.ℓ n).1 = 0) := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- Auxiliary: there is a point of `H_k ∩ Ω` on no other `H_j` (finitely many proper affine subspaces
cannot cover a nonempty relatively open subset of a hyperplane). -/
lemma exists_good_point {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {L : ℕ}
    (θk : Fin L → Aff d) (hunit : ∀ k, ‖(θk k).1‖ = 1)
    (hdist : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ -θk k') (k : Fin L)
    (hk : ((θk k).hyperplane ∩ Ω).Nonempty) :
    ∃ x₀ ∈ (θk k).hyperplane ∩ Ω, ∀ j, j ≠ k → (θk j).eval x₀ ≠ 0 := by
  sorry

/-- Proposition 4.1. -/
theorem cluster_affine {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {p : ℕ → Params d N} {L : ℕ}
    (S : Sorting Ω p L) (u : E d → ℝ) (hconv : TendstoL1loc Ω (fun n => (p n).eval) u)
    (hu : InW11loc Ω u) (k : Fin L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.θk k)) := by
  /- Plan: `exists_good_point` + ball `B` (closure ⊂ Ω, avoiding other `H_j`);
     for `j ≠ k` neurons of `v_{j,n}` have constant sign on `B` for large n (so `v_{j,n}` affine);
     `u_n = v_{k,n} + m_n` on `B`; on compact `K' ⊂ B^-` use `aff_limit` for `m_n`; on `K' ⊂ B^+` for `P_{k,n}`;
     get (4.2) `u = m + q 1_{z_k>0}` a.e. on `B`; `u ∈ W^{1,1}(B)` (balls with closure in Ω) and
     `m` smooth ⇒ `q 1_{z_k>0} ∈ W^{1,1}(B)`; `affine_halfspace_W11`. -/
  sorry

/-! ## 5. Proof of the main theorem -/

/-- Pointwise limit of the cluster functions away from the limiting hyperplane. Immediate from
`cluster_affine`: if `z_k x > 0` then eventually all `z_{i,n}(x) > 0` and `v = P`; if `< 0`, `v = 0`.
(Replaces the uniform estimate (5.2); see the remark on the gap in the report.) -/
lemma cluster_pointwise {d N : ℕ} {Ω : Set (E d)} {p : ℕ → Params d N} {L : ℕ}
    (S : Sorting Ω p L) (k : Fin L) (A : ℝ) (hA : Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.θk k)))
    (x : E d) (hx : (S.θk k).eval x ≠ 0) :
    Tendsto (fun n => S.v k n x) atTop (𝓝 (A * relu ((S.θk k).eval x))) := by
  sorry

/-- Proposition 5.1 (after passing to a further subsequence). -/
theorem limit_decomposition {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {p : ℕ → Params d N} {L : ℕ}
    (S : Sorting Ω p L) (hvan : ∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D →
        ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0)
    (u : E d → ℝ) (hconv : TendstoL1loc Ω (fun n => (p n).eval) u) (hu : InW11loc Ω u) :
    ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (A : Fin L → ℝ) (ℓ : Aff d),
      Tendsto (fun n => S.ℓ (ψ n)) atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ S.K, A k * relu ((S.θk k).eval x) + ℓ.eval x := by
  /- Plan: A_k from `cluster_affine`. `L¹_loc` ⇒ a.e. convergent subsequence
     (`TendstoInMeasure.exists_seq_tendsto_ae`, exhaustion of Ω by countably many compacts).
     For a.e. `x`: `ℓ_n(x) = u_n(x) - Σ_k v_{k,n}(x)` converges (`cluster_pointwise`, off the finitely many
     hyperplanes, null set).  Pointwise convergence of affine maps on a.e. point, hence on `d+1`
     affinely independent points, gives convergence in `Aff d`.  Pass to the limit a.e. -/
  sorry

/-- A sum of at most `N` ReLU-neurons plus an affine function is in `𝒩_N` on bounded `Ω`,
provided the affine part is constant when there are exactly `N` neurons. -/
lemma mem_NN_of_sum {d N : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) {L : ℕ}
    (K : Finset (Fin L)) (θ : Fin L → Aff d) (hθ : ∀ k, ‖(θ k).1‖ = 1) (A : Fin L → ℝ) (ℓ : Aff d)
    (hK : K.card ≤ N) (hℓ : K.card = N → ℓ.1 = 0) :
    (fun x => ∑ k ∈ K, A k * relu ((θ k).eval x) + ℓ.eval x) ∈ NN Ω N := by
  sorry   -- embed `K` into `Fin N`, pad with `a = 0`, use `aff_one_neuron` for the free slot.

/-- Reduction to everywhere-defined networks: pick representatives `p n`. -/
lemma exists_params_of_mem_NN {d N : ℕ} {Ω : Set (E d)} {un : ℕ → E d → ℝ}
    (h : ∀ n, un n ∈ NN Ω N) : ∃ p : ℕ → Params d N, ∀ n, ∀ᵐ x ∂(volume.restrict Ω), un n x = (p n).eval x := by
  choose p hp using h; exact ⟨p, hp⟩

/-- **Theorem 1.1 (first statement).** -/
theorem main {d : ℕ} (hd : 1 ≤ d) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) : u ∈ NN Ω N := by
  /- Plan: replace `un` by `(p n).eval` (a.e. equal on Ω, `TendstoL1loc` unchanged);
     `sorting_exists` gives subsequence, `S`, (i), (ii); `limit_decomposition`;
     `mem_NN_of_sum` with `K.card ≤ L ≤ N` and (ii) for the count; conclude by `NN` being a.e.-closed. -/
  sorry

/-- **Theorem 1.1 (second statement)**: weak convergence in `W^{1,p}`, `1 ≤ p ≤ ∞`
(weak-* if `p = ∞`). -/
theorem main_weak {d : ℕ} (hd : 1 ≤ d) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (hun : ∀ n, un n ∈ NN Ω N)
    (hW : ∀ n, IsW1p Ω p (un n) (gn n)) (u : E d → ℝ) (g : E d → E d) (hug : IsW1p Ω p u g)
    (hw : WeakConvW1p Ω p un gn u g) : u ∈ NN Ω N := by
  /- Plan: show `TendstoL1loc Ω un u` then apply `main` (`hug.1.1` gives `InW11loc`).
     For a ball `B ⋐ Ω`: `weakConv_bounded` ⇒ bounded in `W^{1,1}(B)` (Hölder, `B` bounded);
     `rellich_ball` ⇒ every subsequence has a sub-subsequence converging in `L¹(B)` to some `w`;
     testing against `ψ ∈ C_c^∞(B)` in `hw` gives `w = u` a.e. (`ae_eq_zero_of_integral_contDiff_smul_eq_zero`);
     `tendsto_of_subseq_tendsto`; cover compact `K ⊂ Ω` by finitely many balls. -/
  sorry

end ReluClosed
