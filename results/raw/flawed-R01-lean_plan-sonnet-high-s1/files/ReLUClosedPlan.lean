import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open Classical

noncomputable section
namespace ReLUClosed

/-- Ambient space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-! ### Neurons and networks -/

/-- Parameters of a shallow net with `N` neurons: `x ↦ ∑ aᵢ σ(wᵢ·x + bᵢ) + c`, `|wᵢ| = 1`. -/
structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

namespace NetParams
variable {d N : ℕ}
def eval (p : NetParams d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (⟪p.w i, x⟫ + p.b i) + p.c
end NetParams

/-- `𝒩_N(Ω)`: functions that agree a.e. on `Ω` with a net with ≤ N neurons (a i = 0 allowed). -/
def NN {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : NetParams d N, u =ᵐ[volume.restrict Ω] p.eval}

/-! ### Hyperplanes, affine functions -/

/-- `θ = (w,b)` with `|w| = 1`; `z_θ(x) = w·x + b`. -/
abbrev Param (d : ℕ) := E d × ℝ
def z {d : ℕ} (θ : Param d) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2
def hyperplane {d : ℕ} (θ : Param d) : Set (E d) := {x | z θ x = 0}

/-- The space `A` of affine functions, as coefficient pairs `(v,q) ↦ (x ↦ v·x + q)`.
Finite dimensional; "convergence in `A`" is convergence in `E d × ℝ`. -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d : ℕ} (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- (2.1) -/
lemma relu_neg_add {d : ℕ} (θ : Param d) (a : ℝ) (x : E d) :
    a * relu (z θ x) = a * relu (z (-θ) x) + a * z θ x := by sorry

/-- (2.2): an affine function on `Ω` costs ≤ one neuron. -/
lemma aff_eq_relu {d : ℕ} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (ℓ : Aff d) (hv : ℓ.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ‖θ.1‖ = 1 ∧
      ∀ x ∈ Ω, ℓ.eval x = a * relu (z θ x) + c := by sorry

/-! ### Weak derivatives (Mathlib has no Sobolev spaces) -/

/-- `g = ∇u` weakly on the open set `U` (componentwise, against `C_c^∞(U)`). -/
def HasWeakGrad {d : ℕ} (U : Set (E d)) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  LocallyIntegrableOn u U ∧ (∀ i, LocallyIntegrableOn (g i) U) ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i, ∫ x in U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
          = - ∫ x in U, g i x * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `u ∈ W^{1,1}(U)`. -/
def IsW11 {d : ℕ} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad U u g ∧ IntegrableOn u U ∧ ∀ i, IntegrableOn (g i) U

/-- `L¹_loc(Ω)` convergence. -/
def TendstoL1loc {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, |u n x - v x|) atTop (𝓝 0)

/-! ### Section 2 -/

/-- Lemma 2.1 -/
lemma lemma_2_1 {d : ℕ} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := by sorry

/-- Lemma 2.2 -/
lemma lemma_2_2 {d : ℕ} (B : Set (E d)) (x₀ : E d) (r : ℝ) (hB : B = Metric.ball x₀ r)
    (θ : Param d) (hθ : ‖θ.1‖ = 1) (hHB : (hyperplane θ ∩ B).Nonempty) (q : Aff d)
    (hW : IsW11 B (fun x => if 0 < z θ x then q.eval x else 0)) :
    ∃ A : ℝ, q = (A • θ.1, A * θ.2) := by sorry

/-! ### Section 3: sorting the neurons -/

/-- Output of Proposition 3.1 (for an already-extracted subsequence). -/
structure Clustering {d N : ℕ} (Ω : Set (E d)) (p : ℕ → NetParams d N) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ j k, j ≠ k → Disjoint (C j) (C k)
  θ : Fin L → Param d
  θ_unit : ∀ k, ‖(θ k).1‖ = 1
  θ_distinct : ∀ j k, j ≠ k → θ j ≠ θ k ∧ θ j ≠ -θ k      -- pairwise different hyperplanes
  /-- sign-adjusted neuron parameters -/
  θ' : ℕ → Fin N → Param d
  ℓ : ℕ → Aff d
  θ'_lim : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θ k))
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (p n).eval x =
      ∑ k, ∑ i ∈ C k, (p n).a i * relu (z (θ' n i) x) + (ℓ n).eval x
  /-- (i) -/
  vanish : ∀ k, hyperplane (θ k) ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D →
      ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, (p n).a i * relu (z (θ' n i) x) = 0
  /-- (ii) -/
  const_of_full : (Finset.univ.filter (fun k => (hyperplane (θ k) ∩ Ω).Nonempty)).card = N →
      ∀ n, (ℓ n).1 = 0

namespace Clustering
variable {d N : ℕ} {Ω : Set (E d)} {p : ℕ → NetParams d N}
/-- `K = {k | H_k ∩ Ω ≠ ∅}` -/
def K (c : Clustering Ω p) : Finset (Fin c.L) :=
  Finset.univ.filter (fun k => (hyperplane (c.θ k) ∩ Ω).Nonempty)
/-- `v_{k,n}` -/
def v (c : Clustering Ω p) (k : Fin c.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ c.C k, (p n).a i * relu (z (c.θ' n i) x)
/-- `P_{k,n}` (4.1) as an element of `A` -/
def P (c : Clustering Ω p) (k : Fin c.L) (n : ℕ) : Aff d :=
  (∑ i ∈ c.C k, (p n).a i • (c.θ' n i).1, ∑ i ∈ c.C k, (p n).a i * (c.θ' n i).2)
end Clustering

/-- Proposition 3.1 -/
theorem prop_3_1 {d N : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (p : ℕ → NetParams d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Clustering Ω (p ∘ φ)) := by sorry

/-! ### Section 4 -/

/-- Proposition 4.1 -/
theorem prop_4_1 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) {p : ℕ → NetParams d N}
    (c : Clustering Ω p) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => (p n).eval) u) (hu : IsW11loc Ω u)
    (k : Fin c.L) (hk : k ∈ c.K) :
    ∃ A : ℝ, Tendsto (fun n => c.P k n) atTop (𝓝 (A • c.θ k)) := by sorry

/-! ### Section 5 -/

/-- (5.2) : uniform convergence of each cluster -/
lemma cluster_uniform {d N : ℕ} {Ω : Set (E d)} {p : ℕ → NetParams d N} (c : Clustering Ω p)
    (k : Fin c.L) (A : ℝ) (hP : Tendsto (fun n => c.P k n) atTop (𝓝 (A • c.θ k)))
    (D : Set (E d)) (hD : IsCompact D) :
    TendstoUniformlyOn (fun n x => c.v k n x) (fun x => A * relu (z (c.θ k) x)) atTop D := by sorry

/-- Proposition 5.1 -/
theorem prop_5_1 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) {p : ℕ → NetParams d N}
    (c : Clustering Ω p) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => (p n).eval) u) (hu : IsW11loc Ω u) :
    ∃ (A : Fin c.L → ℝ) (ℓ : Aff d), Tendsto c.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ c.K, A k * relu (z (c.θ k) x) + ℓ.eval x := by sorry

/-- Counting lemma used in the last step of the proof: a limit of the form (5.1) with `|K| ≤ N`
(and `ℓ` constant when `|K| = N`) lies in `𝒩_N`. -/
lemma mem_NN_of_limit_form {d N L : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω)
    (K : Finset (Fin L)) (θ : Fin L → Param d) (hθ : ∀ k, ‖(θ k).1‖ = 1)
    (A : Fin L → ℝ) (ℓ : Aff d) (hK : K.card ≤ N) (hfull : K.card = N → ℓ.1 = 0)
    (u : E d → ℝ) (hu : u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ K, A k * relu (z (θ k) x) + ℓ.eval x) :
    u ∈ NN Ω N := by sorry

/-- **Theorem 1.1 (first part).** -/
theorem theorem_1_1 {d N : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) : u ∈ NN Ω N := by sorry

/-! ### Sobolev spaces `W^{1,p}(Ω)` and the "in particular" part -/

section Sobolev
variable {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- `W^{1,p}(Ω) ⊂ L^p × (L^p)^d` : pairs `(u, ∇u)` with `∇u` the weak gradient. -/
def W1p : Submodule ℝ (Lp ℝ p (volume.restrict Ω) × (Fin d → Lp ℝ p (volume.restrict Ω))) where
  carrier := {x | HasWeakGrad Ω x.1 (fun i => x.2 i)}
  add_mem' := by sorry
  zero_mem' := by sorry
  smul_mem' := by sorry

/-- weak convergence in `W^{1,p}` (`p < ∞`): against every continuous linear functional. -/
def WeaklyConvW1p (v : ℕ → W1p Ω p) (v₀ : W1p Ω p) : Prop :=
  ∀ ℓ : StrongDual ℝ (W1p Ω p), Tendsto (fun n => ℓ (v n)) atTop (𝓝 (ℓ v₀))

/-- weak-* convergence in `W^{1,∞}`: test `u` and `∂ᵢu` against `L¹(Ω)`. -/
def WeakStarConvW1infty (v : ℕ → W1p Ω ⊤) (v₀ : W1p Ω ⊤) : Prop :=
  ∀ h : Lp ℝ 1 (volume.restrict Ω),
    Tendsto (fun n => ∫ x in Ω, (v n).1.1 x * h x) atTop (𝓝 (∫ x in Ω, v₀.1.1 x * h x)) ∧
    ∀ i, Tendsto (fun n => ∫ x in Ω, (v n).1.2 i x * h x) atTop (𝓝 (∫ x in Ω, v₀.1.2 i x * h x))

/-- underlying function of an element of `W^{1,p}` -/
def sfn {Ω : Set (E d)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : W1p Ω p) : E d → ℝ := fun x => v.1.1 x

end Sobolev

/-- ReLU: `σ(z_θ)` has weak gradient `1_{z_θ>0} w`; hence nets are in `W^{1,∞}(Ω)`. -/
lemma NetParams.hasWeakGrad {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (q : NetParams d N) :
    HasWeakGrad Ω q.eval (fun j x => ∑ i, q.a i * (if 0 < z (q.w i, q.b i) x then 1 else 0) * q.w i j) := by
  sorry

/-! ### Axioms: standard results not proved in the paper -/

/-- Rellich–Kondrachov for `W^{1,1}` on a ball: bounded sequences in `W^{1,1}(B)`
have a subsequence converging in `L¹(B)`. -/
axiom rellich_kondrachov_ball {d : ℕ} (x₀ : E d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → E d → ℝ) (g : ℕ → Fin d → E d → ℝ)
    (hg : ∀ n, HasWeakGrad (Metric.ball x₀ r) (u n) (g n))
    (hint : ∀ n, IntegrableOn (u n) (Metric.ball x₀ r) ∧ ∀ i, IntegrableOn (g n i) (Metric.ball x₀ r))
    (hbdd : ∃ M : ℝ, ∀ n, ∫ x in Metric.ball x₀ r, (|u n x| + ∑ i, |g n i x|) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧ IntegrableOn v (Metric.ball x₀ r) ∧
      Tendsto (fun n => ∫ x in Metric.ball x₀ r, |u (φ n) x - v x|) atTop (𝓝 0)

/-- Banach–Alaoglu + reflexivity: bounded sequences in `W^{1,p}(Ω)`, `1<p<∞`, have weakly
convergent subsequences. -/
axiom W1p_weakly_compact {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < ⊤)
    (v : ℕ → W1p Ω p) (hb : ∃ M, ∀ n, ‖v n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v₀ : W1p Ω p), StrictMono φ ∧ WeaklyConvW1p Ω p (v ∘ φ) v₀

/-- Banach–Alaoglu for `W^{1,∞}` (weak-* sequential compactness; `L¹` separable). -/
axiom W1infty_weakstar_compact {d : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (v : ℕ → W1p Ω ⊤) (hb : ∃ M, ∀ n, ‖v n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v₀ : W1p Ω ⊤), StrictMono φ ∧ WeakStarConvW1infty Ω (v ∘ φ) v₀

/-- Weak (weak-*) convergence in `W^{1,p}` implies `L¹_loc` convergence. Proof: restrict to balls,
Rellich axiom + uniform boundedness + identification of the limit via testing. -/
lemma L1loc_of_weak {d : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ⊤) (v : ℕ → W1p Ω p) (v₀ : W1p Ω p)
    (h : WeaklyConvW1p Ω p v v₀) : TendstoL1loc Ω (fun n => sfn (v n)) (sfn v₀) := by sorry

lemma L1loc_of_weakstar {d : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (v : ℕ → W1p Ω ⊤) (v₀ : W1p Ω ⊤) (h : WeakStarConvW1infty Ω v v₀) :
    TendstoL1loc Ω (fun n => sfn (v n)) (sfn v₀) := by sorry

/-- **Theorem 1.1 (second part).** -/
theorem theorem_1_1_weak {d N : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ⊤)
    (v : ℕ → W1p Ω p) (v₀ : W1p Ω p) (hv : ∀ n, sfn (v n) ∈ NN Ω N)
    (h : WeaklyConvW1p Ω p v v₀) : sfn v₀ ∈ NN Ω N := by sorry

theorem theorem_1_1_weakstar {d N : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (v : ℕ → W1p Ω ⊤) (v₀ : W1p Ω ⊤) (hv : ∀ n, sfn (v n) ∈ NN Ω N)
    (h : WeakStarConvW1infty Ω v v₀) : sfn v₀ ∈ NN Ω N := by sorry

/-! ### Section 6 -/

/-- Corollary 6.1 (p<∞ case; the p = ∞ case is analogous with weak-* topology). -/
theorem corollary_6_1 {d N : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < ⊤)
    (F : W1p Ω p → EReal) (hcoer : ∀ M : EReal, M < ⊤ → ∃ R, ∀ v, F v ≤ M → ‖v‖ ≤ R)
    (hlsc : ∀ (v : ℕ → W1p Ω p) (v₀ : W1p Ω p), WeaklyConvW1p Ω p v v₀ → F v₀ ≤ liminf (fun n => F (v n)) atTop) :
    ∃ v₀ : W1p Ω p, sfn v₀ ∈ NN Ω N ∧ ∀ v : W1p Ω p, sfn v ∈ NN Ω N → F v₀ ≤ F v := by sorry

/-- Corollary 6.2 -/
theorem corollary_6_2 {d N : ℕ} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K φ U)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v ∈ NN Ω N, un n =ᵐ[volume.restrict Ω] φ * v)
    (u : E d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] φ * v := by sorry

/-- Example 6.3: `W^{1,1}_loc` cannot be dropped (`Ω = (-1,1)`, `N = 2`, limit `1_{x>0}`). -/
theorem example_6_3 : ∃ (un : ℕ → E 1 → ℝ) (u : E 1 → ℝ),
    (∀ n, un n ∈ NN {x : E 1 | x 0 ∈ Set.Ioo (-1 : ℝ) 1} 2) ∧
    TendstoL1loc {x : E 1 | x 0 ∈ Set.Ioo (-1 : ℝ) 1} un u ∧
    ¬ IsW11loc {x : E 1 | x 0 ∈ Set.Ioo (-1 : ℝ) 1} u ∧
    u ∉ NN {x : E 1 | x 0 ∈ Set.Ioo (-1 : ℝ) 1} 2 := by sorry

/-- Example 6.4: connectedness cannot be dropped. -/
theorem example_6_4 : ∃ (un : ℕ → E 1 → ℝ) (u : E 1 → ℝ),
    let Ω : Set (E 1) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 0 ≠ 0}
    (∀ n, un n ∈ NN Ω 2) ∧ TendstoL1loc Ω un u ∧ IsW11loc Ω u ∧ ∀ M, u ∉ NN Ω M := by sorry

end ReLUClosed
