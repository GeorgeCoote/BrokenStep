import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace ShallowReLU

/-! ## 0. Basic definitions -/

/-- Ambient space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The ReLU activation `σ(t) = max(t,0)`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters of a shallow network with `N` neurons, `|wᵢ| = 1`, as in (1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  w_unit : ∀ i, ‖w i‖ = 1

def Params.eval {d N : ℕ} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (⟪p.w i, x⟫ + p.b i) + p.c

/-- `N_N`: elements of `L¹_loc(Ω)` (represented by functions `E d → ℝ`, only the values a.e. on `Ω`
matter) that agree a.e. on `Ω` with a network of width `≤ N`. -/
def IsNet {d : ℕ} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x

/-- `u_n → u` in `L¹_loc(Ω)`. (lintegral, so no integrability bookkeeping.) -/
def TendstoLocL1 {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `g` is a weak gradient of `u` on the open set `Ω` (Mathlib has no `W^{1,p}`). -/
def HasWeakGrad {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, ⟪g x, v⟫ * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def MemW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `(uₙ, ∇uₙ) ⇀ (u, ∇u)` weakly in `W^{1,p}(Ω)` for `p < ∞`, weakly-* for `p = ∞`
(both: test against `L^q`, `q` the conjugate exponent). -/
def WeakConvW1p {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (v : E d → ℝ) (gv : E d → E d) : Prop :=
  (∀ n, MemLp (u n) p (volume.restrict Ω) ∧ MemLp (g n) p (volume.restrict Ω)) ∧
  MemLp v p (volume.restrict Ω) ∧ MemLp gv p (volume.restrict Ω) ∧
  ∀ q : ℝ≥0∞, p.HolderConjugate q →
    (∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, v x * h x))) ∧
    (∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, ⟪g n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪gv x, h x⟫)))

/-! ## 2. Preliminaries: hyperplanes, affine functions -/

/-- `H_θ`, with `θ = (w,b)`. -/
def Hyp {d : ℕ} (w : E d) (b : ℝ) : Set (E d) := {x | ⟪w, x⟫ + b = 0}

/-- Affine functions `x ↦ v·x + q`, as the finite-dim space `E d × ℝ`. -/
abbrev Aff (d : ℕ) := E d × ℝ
def affEval {d : ℕ} (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- two unit hyperplanes coincide iff `θ' = ± θ`. -/
lemma Hyp_eq_iff {d : ℕ} {w w' : E d} {b b' : ℝ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) :
    Hyp w b = Hyp w' b' ↔ (w' = w ∧ b' = b) ∨ (w' = -w ∧ b' = -b) := sorry

/-- (2.1) `a σ(z) = a σ(-z) + a z`. -/
lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := sorry

/-- (2.2) an affine function costs one neuron on a set contained in `closedBall 0 ρ`. -/
lemma affine_eq_neuron {d : ℕ} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (hv : v ≠ 0) (q : ℝ) :
    ∀ x ∈ Ω, ⟪v, x⟫ + q = ‖v‖ * relu (⟪‖v‖⁻¹ • v, x⟫ + ρ) + (q - ‖v‖ * ρ) := sorry

/-- Lemma 2.1. Proof idea: `ℓ ↦ [ℓ|_K] ∈ L¹(K)` is a linear injective map from a finite-dim space
(`LinearMap.exists_antilipschitzWith`), hence a Cauchy sequence in `L¹(K)` is Cauchy in `Aff d`;
`Aff d` is complete; identify limits in `L¹`. -/
lemma aff_limit_of_L1 {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖affEval (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = affEval ℓ₀ x := sorry

/-! Weak gradient calculus used in Lemma 2.2 / Prop. 4.1.
(Integration by parts: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`.) -/
lemma HasWeakGrad.congr_ae {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {u u' : E d → ℝ} {g}
    (h : HasWeakGrad Ω u g) (hu : ∀ᵐ x ∂(volume.restrict Ω), u x = u' x) : HasWeakGrad Ω u' g := sorry
lemma HasWeakGrad.mono {d : ℕ} {Ω Ω' : Set (E d)} (hΩ' : Ω' ⊆ Ω) {u g}
    (h : HasWeakGrad Ω u g) : HasWeakGrad Ω' u g := sorry
lemma HasWeakGrad.sub_affine {d : ℕ} {Ω : Set (E d)} {u g} (h : HasWeakGrad Ω u g) (ℓ : Aff d) :
    HasWeakGrad Ω (fun x => u x - affEval ℓ x) (fun x => g x - ℓ.1) := sorry

/-- Lemma 2.2: if `q·1_{z_θ>0} ∈ W^{1,1}_loc(B)` and `H_θ` meets the ball `B`, then `q = A z_θ`.
Proof (a variant of the paper's, with no surface measure): rotate by a linear isometry
`R : ℝ × ℝ^{d-1} ≃ₗᵢ E d` with `R(t,y) = (t-b)w + R'y`, so `z_θ ∘ R = t`; test with
`φ = ψ(x) χ(m z_θ(x))`, apply Fubini (measure-preserving `R`, `MeasurableEquiv.piFinSuccAbove`);
`Q(t) = ∫ (qψ)(R(t,y)) dy` is continuous, `m∫₀^∞ χ'(mt) Q(t) dt → -Q(0)`, the other terms → 0
by dominated convergence, so `Q(0)=0` for every `ψ`, so `q = 0` on `H_θ ∩ B`. -/
lemma half_space_lemma {d : ℕ} {x₀ : E d} {r : ℝ} {w : E d} {b : ℝ} (hw : ‖w‖ = 1)
    (hHB : (Hyp w b ∩ Metric.ball x₀ r).Nonempty) (q : Aff d)
    (h : MemW11loc (Metric.ball x₀ r) (fun x => if 0 < ⟪w, x⟫ + b then affEval q x else 0)) :
    ∃ A : ℝ, q = (A • w, A * b) := sorry

/-- A finite family of pairwise distinct hyperplanes: a nonempty relatively open piece of one of them
(`H_k ∩ Ω`) is not covered by the others (they meet `H_k` in proper affine subspaces; measure zero
via `Measure.addHaar_affineSubspace`, or a direct line argument). -/
lemma exists_point_on_only_one {d : ℕ} {ι : Type*} [Fintype ι] {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (w : ι → E d) (b : ι → ℝ) (hw : ∀ i, ‖w i‖ = 1)
    (hne : ∀ i j, i ≠ j → Hyp (w i) (b i) ≠ Hyp (w j) (b j)) (k : ι)
    (hk : (Hyp (w k) (b k) ∩ Ω).Nonempty) :
    ∃ x₀ ∈ Hyp (w k) (b k) ∩ Ω, ∃ r > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (Metric.closedBall x₀ r) (Hyp (w j) (b j)) := sorry

/-! ## 3. Sorting the neurons -/

open Classical in
/-- The data of Prop. 3.1 for a sequence `u n` of networks of width `N`. After sign changes, the
neuron parameters are `(w n i, b n i) → θ(k)` for `i ∈ C k`. -/
structure ClusterData {d : ℕ} (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise (Function.onFun Disjoint C)
  a : ℕ → Fin N → ℝ
  w : ℕ → Fin N → E d
  b : ℕ → Fin N → ℝ
  w_unit : ∀ n i, ‖w n i‖ = 1
  θw : Fin L → E d
  θb : Fin L → ℝ
  θw_unit : ∀ k, ‖θw k‖ = 1
  hyp_ne : ∀ k j, k ≠ j → Hyp (θw k) (θb k) ≠ Hyp (θw j) (θb j)
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ k, ∑ i ∈ C k, a n i * relu (⟪w n i, x⟫ + b n i) + affEval (ℓ n) x
  tendsto_w : ∀ k, ∀ i ∈ C k, Tendsto (fun n => w n i) atTop (𝓝 (θw k))
  tendsto_b : ∀ k, ∀ i ∈ C k, Tendsto (fun n => b n i) atTop (𝓝 (θb k))
  /-- if `H_k ∩ Ω = ∅` the sign of `θ(k)` was chosen with `z_k < 0` on `Ω` -/
  neg_of_empty : ∀ k, Hyp (θw k) (θb k) ∩ Ω = ∅ → ∀ x ∈ Ω, ⟪θw k, x⟫ + θb k < 0
  /-- Prop 3.1 (ii) -/
  const_of_full : (Finset.univ.filter (fun k => (Hyp (θw k) (θb k) ∩ Ω).Nonempty)).card = N →
    ∀ n, (ℓ n).1 = 0

namespace ClusterData
variable {d N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ} (D : ClusterData Ω N u)
open Classical

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` -/
def K : Finset (Fin D.L) := Finset.univ.filter (fun k => (Hyp (D.θw k) (D.θb k) ∩ Ω).Nonempty)
/-- `v_{k,n}` -/
def v (k : Fin D.L) (n : ℕ) (x : E d) : ℝ := ∑ i ∈ D.C k, D.a n i * relu (⟪D.w n i, x⟫ + D.b n i)
/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` (4.1) -/
def P (k : Fin D.L) (n : ℕ) : Aff d := (∑ i ∈ D.C k, D.a n i • D.w n i, ∑ i ∈ D.C k, D.a n i * D.b n i)

/-- Prop 3.1 (i) -/
lemma v_eventually_zero (k : Fin D.L) (hk : k ∉ D.K) {S : Set (E d)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ S, D.v k n x = 0 := sorry

/-- `v_{k,n} = P_{k,n}` where all `z_{i,n}>0` and `= 0` where all `z_{i,n}<0` -/
lemma v_eq_P {k : Fin D.L} {n : ℕ} {x : E d} (h : ∀ i ∈ D.C k, 0 < ⟪D.w n i, x⟫ + D.b n i) :
    D.v k n x = affEval (D.P k n) x := sorry
lemma v_eq_zero {k : Fin D.L} {n : ℕ} {x : E d} (h : ∀ i ∈ D.C k, ⟪D.w n i, x⟫ + D.b n i < 0) :
    D.v k n x = 0 := sorry
end ClusterData

/-- Proposition 3.1. Needs: `Ω` bounded, open, connected, and `u n` networks of width `N`
(compactness of the bounded parameters, finite equivalence classes of `θ_i = ±θ_j`). -/
theorem exists_cluster_data {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (u : ℕ → E d → ℝ) (hu : ∀ n, IsNet Ω N (u n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (ClusterData Ω N (fun n => u (φ n))) := sorry

/-! ## 4. The affine function produced by a cluster -/

/-- Prop 4.1 -/
theorem cluster_affine_limit {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : ℕ → E d → ℝ}
    (D : ClusterData Ω N u) {v : E d → ℝ} (hconv : TendstoLocL1 Ω u v) (hv : MemW11loc Ω v)
    (k : Fin D.L) (hk : k ∈ D.K) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • D.θw k, A * D.θb k)) := sorry

/-! ## 5. Proof of the main theorem -/

/-- Proposition 5.1 -/
theorem limit_representation {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : ℕ → E d → ℝ}
    (D : ClusterData Ω N u) {v : E d → ℝ} (hconv : TendstoLocL1 Ω u v) (hv : MemW11loc Ω v) :
    ∃ (A : Fin D.L → ℝ) (ℓ : Aff d), Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        v x = ∑ k ∈ D.K, A k * relu (⟪D.θw k, x⟫ + D.θb k) + affEval ℓ x := sorry

/-- Neuron count: `|K| ≤ N`, and `ℓ` constant when `|K| = N`, give `IsNet Ω N`. -/
lemma isNet_of_representation {d N L : ℕ} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (K : Finset (Fin L)) (θw : Fin L → E d) (θb : Fin L → ℝ) (hθ : ∀ k, ‖θw k‖ = 1)
    (A : Fin L → ℝ) (ℓ : Aff d) (hK : K.card ≤ N) (hconst : K.card = N → ℓ.1 = 0) {v : E d → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), v x = ∑ k ∈ K, A k * relu (⟪θw k, x⟫ + θb k) + affEval ℓ x) :
    IsNet Ω N v := sorry

/-- **Theorem 1.1, first statement.** -/
theorem closed_of_L1loc {d : ℕ} (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ → E d → ℝ} {v : E d → ℝ} (hu : ∀ n, IsNet Ω N (u n))
    (hconv : TendstoLocL1 Ω u v) (hv : MemW11loc Ω v) : IsNet Ω N v := by
  -- 1. subsequence + ClusterData (exists_cluster_data), TendstoLocL1 passes to subsequences
  -- 2. limit_representation, 3. isNet_of_representation with hconst := D.const_of_full
  sorry

/-! ### Second statement: weak convergence ⇒ `L¹_loc` convergence -/

/-- STANDARD RESULT (Rellich–Kondrachov on a ball, plus: a compact operator maps weakly convergent
sequences to norm convergent ones). Not in Mathlib; not proved in the paper. -/
axiom rellich_ball {d : ℕ} (x₀ : E d) (r : ℝ) {u : ℕ → E d → ℝ} {g : ℕ → E d → E d}
    {v : E d → ℝ} {gv : E d → E d}
    (hg : ∀ n, HasWeakGrad (Metric.ball x₀ r) (u n) (g n)) (hgv : HasWeakGrad (Metric.ball x₀ r) v gv)
    (hw : WeakConvW1p (Metric.ball x₀ r) 1 u g v gv) :
    Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- Weak (resp. weak-*) convergence in `W^{1,p}(Ω)` restricts to weak convergence in `W^{1,1}(B)`
for a ball `B ⊆ Ω` (test functions `h ∈ L^∞(B)` extended by 0 lie in `L^q(Ω)`; `B` bounded). -/
lemma WeakConvW1p.restrict_ball {d : ℕ} {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {x₀ : E d} {r : ℝ}
    (hB : Metric.ball x₀ r ⊆ Ω) {u g v gv} (h : WeakConvW1p Ω p u g v gv) :
    WeakConvW1p (Metric.ball x₀ r) 1 u g v gv := sorry

/-- `L^p` weak gradient on bounded `Ω` ⇒ `W^{1,1}_loc` -/
lemma memW11loc_of_W1p {d : ℕ} {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v gv} (h : HasWeakGrad Ω v gv) (hv : MemLp v p (volume.restrict Ω))
    (hg : MemLp gv p (volume.restrict Ω)) : MemW11loc Ω v := sorry

/-- compact `S ⊆ Ω` is covered by finitely many balls with closure in `Ω` -/
lemma L1loc_of_ball {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : ℕ → E d → ℝ} {v}
    (h : ∀ x₀ r, 0 < r → Metric.closedBall x₀ r ⊆ Ω →
      Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖u n x - v x‖ₑ) atTop (𝓝 0)) :
    TendstoLocL1 Ω u v := sorry

/-- **Theorem 1.1, second statement.** `1 ≤ p ≤ ∞`; `p = ∞` is the weak-* case. -/
theorem closed_of_weak_W1p {d : ℕ} (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → E d → ℝ} {g : ℕ → E d → E d} {v : E d → ℝ} {gv : E d → E d}
    (hu : ∀ n, IsNet Ω N (u n)) (hg : ∀ n, HasWeakGrad Ω (u n) (g n)) (hgv : HasWeakGrad Ω v gv)
    (hw : WeakConvW1p Ω p u g v gv) : IsNet Ω N v := sorry

/-! ## 6. Corollaries (not part of Theorem 1.1; optional) -/

/-- Networks are Lipschitz, hence in `W^{1,∞}(Ω)` (needs weak gradient of `relu ∘ affine`: it is
`1_{z>0} w`; follows from FTC / integration by parts). -/
lemma IsNet.exists_weakGrad {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → ℝ}
    (h : IsNet Ω N u) : ∃ g, HasWeakGrad Ω u g ∧ ∃ M, ∀ x, ‖g x‖ ≤ M := sorry

/-- Corollary 6.2 (reduces to `closed_of_L1loc`; needs the Leibniz/quotient rule for weak gradients
with a locally Lipschitz `φ`). -/
theorem closed_mul {d : ℕ} (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : LocallyLipschitzOn Ω φ)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, ∃ s, IsNet Ω N s ∧ ∀ x ∈ Ω, u n x = φ x * s x)
    (hconv : TendstoLocL1 Ω u v) (hv : MemW11loc Ω v) :
    ∃ s, IsNet Ω N s ∧ ∀ᵐ x ∂(volume.restrict Ω), v x = φ x * s x := sorry

end ShallowReLU
