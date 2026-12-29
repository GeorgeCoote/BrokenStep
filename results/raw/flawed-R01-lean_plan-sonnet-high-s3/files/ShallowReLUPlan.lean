import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ShallowReLU

noncomputable section

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ}

/-! ## 0. Definitions -/

def relu (t : ℝ) : ℝ := max t 0

/-- Affine functions `x ↦ v ⬝ x + q`, encoded as `(v, q)`. Convergence in `A` is
convergence in `(Eu d) × ℝ`. A hyperplane parameter `θ = (w, b)` is also an element of `(Eu d) × ℝ`. -/
def aff (ℓ : (Eu d) × ℝ) (x : (Eu d)) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- `z_θ`. -/
abbrev z (θ : (Eu d) × ℝ) : (Eu d) → ℝ := aff θ

/-- `H_θ`. -/
def hyp (θ : (Eu d) × ℝ) : Set (Eu d) := {x | z θ x = 0}

/-- Parameters of a one-hidden-layer network with `N` neurons, formula (1.1). -/
structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → EuclideanSpace ℝ (Fin d) × ℝ
  unit : ∀ i, ‖(θ i).1‖ = 1
  c : ℝ

def NetParams.eval (P : NetParams d N) (x : (Eu d)) : ℝ :=
  ∑ i, P.a i * relu (z (P.θ i) x) + P.c

/-- `u ∈ 𝒩_N(Ω)` : `u` agrees a.e. on `Ω` with a network of width `N`. -/
def IsNN (N : ℕ) (Ω : Set (Eu d)) (u : (Eu d) → ℝ) : Prop :=
  ∃ P : NetParams d N, ∀ᵐ x ∂(volume.restrict Ω), u x = P.eval x

/-- `L¹_loc(Ω)`-convergence. -/
def TendstoL1loc (Ω : Set (Eu d)) (u : ℕ → (Eu d) → ℝ) (v : (Eu d) → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is a weak gradient of `u` in `Ω` (test functions `C_c^∞(Ω)`). -/
def HasWeakGrad (Ω : Set (Eu d)) (u : (Eu d) → ℝ) (g : (Eu d) → (Eu d)) : Prop :=
  ∀ φ : (Eu d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : (Eu d),
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫ * φ x

/-- `W^{1,1}(Ω)`. -/
def IsW11 (Ω : Set (Eu d)) (u : (Eu d) → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : (Eu d) → (Eu d), IntegrableOn g Ω ∧ HasWeakGrad Ω u g

/-- `W^{1,1}_loc(Ω)`. -/
def IsW11loc (Ω : Set (Eu d)) (u : (Eu d) → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : (Eu d) → (Eu d), LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω u g

/-! ## 2. Preliminaries -/

/-- Lemma 2.1 -/
theorem lemma_2_1 {K : Set (Eu d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → (Eu d) × ℝ) (g : (Eu d) → ℝ)
    (h : Tendsto (fun n => eLpNorm (aff (ℓ n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ ℓ₀ : (Eu d) × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff ℓ₀ x := by
  sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {x₀ : (Eu d)} {r : ℝ} (θ q : (Eu d) × ℝ) (hθ : ‖θ.1‖ = 1)
    (hH : (hyp θ ∩ Metric.ball x₀ r).Nonempty)
    (hq : IsW11 (Metric.ball x₀ r) (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-- formula (2.2): an affine function costs at most one neuron on bounded `Ω`. -/
theorem aff_eq_neuron {Ω : Set (Eu d)} (hΩ : Bornology.IsBounded Ω) (ℓ : (Eu d) × ℝ) :
    ∃ (a c : ℝ) (θ : (Eu d) × ℝ), ‖θ.1‖ = 1 ∧ ∀ x ∈ Ω, aff ℓ x = a * relu (z θ x) + c := by
  sorry

/-- identity (2.1) -/
theorem relu_flip (a : ℝ) (θ : (Eu d) × ℝ) (x : (Eu d)) :
    a * relu (z θ x) = a * relu (z (-θ) x) + a * z θ x := by
  sorry

/-! ## 3. Sorting the neurons -/

/-- Output of Proposition 3.1 (for an already-extracted subsequence). -/
structure ClusterDecomp (Ω : Set (Eu d)) (N : ℕ) (u : ℕ → (Eu d) → ℝ) where
  L : ℕ
  /-- `cls i = some k` iff `i ∈ C_k`; `none` : neuron absorbed into `ℓ_n`. -/
  cls : Fin N → Option (Fin L)
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → (Eu d) × ℝ          -- the sign-corrected `θ_{i,n}`
  Θ : Fin L → (Eu d) × ℝ              -- `θ^{(k)}`
  ℓ : ℕ → (Eu d) × ℝ
  θ_unit : ∀ n i, ‖(θ n i).1‖ = 1
  Θ_unit : ∀ k, ‖(Θ k).1‖ = 1
  Θ_ne : ∀ k k', k ≠ k' → Θ k ≠ Θ k' ∧ Θ k ≠ -Θ k'     -- pairwise different hyperplanes
  cls_surj : ∀ k, ∃ i, cls i = some k                    -- non-empty classes
  tendsto_θ : ∀ i k, cls i = some k → Tendsto (fun n => θ n i) atTop (𝓝 (Θ k))
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
        a n i * relu (z (θ n i) x) + aff (ℓ n) x            -- (3.2)
  /-- `(i)` -/
  vanish : ∀ k, hyp (Θ k) ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
    ∑ i ∈ Finset.univ.filter (fun i => cls i = some k), a n i * relu (z (θ n i) x) = 0
  /-- `(ii)` -/
  const_of_full : {k : Fin L | (hyp (Θ k) ∩ Ω).Nonempty}.ncard = N → ∀ n, (ℓ n).1 = 0

namespace ClusterDecomp
variable {Ω : Set (Eu d)} {u : ℕ → (Eu d) → ℝ} (S : ClusterDecomp Ω N u)

def C (k : Fin S.L) : Finset (Fin N) := Finset.univ.filter (fun i => S.cls i = some k)
/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : (Eu d)) : ℝ := ∑ i ∈ S.C k, S.a n i * relu (z (S.θ n i) x)
/-- `P_{k,n}` as an element of `A = (Eu d) × ℝ`. -/
def P (k : Fin S.L) (n : ℕ) : (Eu d) × ℝ := ∑ i ∈ S.C k, S.a n i • S.θ n i
open Classical in
/-- `K` -/
def K : Finset (Fin S.L) := Finset.univ.filter (fun k => (hyp (S.Θ k) ∩ Ω).Nonempty)
end ClusterDecomp

/-- Proposition 3.1 -/
theorem prop_3_1 {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {u : ℕ → (Eu d) → ℝ} (hu : ∀ n, ∃ P : NetParams d N, ∀ x ∈ Ω, u n x = P.eval x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (ClusterDecomp Ω N (u ∘ φ)) := by
  sorry

theorem ClusterDecomp.L_le {Ω : Set (Eu d)} {u : ℕ → (Eu d) → ℝ} (S : ClusterDecomp Ω N u) : S.L ≤ N := by
  sorry -- injectivity of a choice function `k ↦ i`, from `cls_surj`

/-! ## 4. The affine function produced by a cluster -/

/-- geometry: a point of `H_k ∩ Ω` off all the other hyperplanes, with a ball around it. -/
theorem exists_good_ball {Ω : Set (Eu d)} (hΩo : IsOpen Ω) {u : ℕ → (Eu d) → ℝ}
    (S : ClusterDecomp Ω N u) {k : Fin S.L} (hk : k ∈ S.K) :
    ∃ x₀ ∈ hyp (S.Θ k) ∩ Ω, ∃ r > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ j, j ≠ k → Disjoint (Metric.closedBall x₀ r) (hyp (S.Θ j)) := by
  sorry

/-- other clusters are affine on the ball for large `n` -/
theorem other_cluster_affine {Ω : Set (Eu d)} {u : ℕ → (Eu d) → ℝ} (S : ClusterDecomp Ω N u)
    {x₀ : (Eu d)} {r : ℝ} (j : Fin S.L) (hdis : Disjoint (Metric.closedBall x₀ r) (hyp (S.Θ j))) :
    ∀ᶠ n in atTop, ∃ m : (Eu d) × ℝ, ∀ x ∈ Metric.ball x₀ r, S.v j n x = aff m x := by
  sorry

/-- A function in `W^{1,1}_loc(Ω)` is in `W^{1,1}(B)` for balls `B` with `closure B ⊆ Ω`. -/
theorem IsW11loc.restrict_ball {Ω : Set (Eu d)} {u : (Eu d) → ℝ} (hu : IsW11loc Ω u) {x₀ : (Eu d)} {r : ℝ}
    (h : Metric.closedBall x₀ r ⊆ Ω) : IsW11 (Metric.ball x₀ r) u := by
  sorry

/-- Proposition 4.1 -/
theorem prop_4_1 {Ω : Set (Eu d)} (hΩo : IsOpen Ω) {u : ℕ → (Eu d) → ℝ} {uL : (Eu d) → ℝ}
    (S : ClusterDecomp Ω N u) (hconv : TendstoL1loc Ω u uL) (hW : IsW11loc Ω uL)
    {k : Fin S.L} (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.Θ k)) := by
  sorry

/-! ## 5. Proof of the main theorem -/

/-- (5.2) -/
theorem cluster_uniform {Ω : Set (Eu d)} {u : ℕ → (Eu d) → ℝ} (S : ClusterDecomp Ω N u)
    {k : Fin S.L} {A : ℝ} (hP : Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.Θ k)))
    {D : Set (Eu d)} (hD : Bornology.IsBounded D) :
    TendstoUniformlyOn (fun n x => S.v k n x) (fun x => A * relu (z (S.Θ k) x)) atTop D := by
  sorry

/-- Proposition 5.1 -/
theorem prop_5_1 {Ω : Set (Eu d)} (hΩo : IsOpen Ω) {u : ℕ → (Eu d) → ℝ} {uL : (Eu d) → ℝ}
    (S : ClusterDecomp Ω N u) (hconv : TendstoL1loc Ω u uL) (hW : IsW11loc Ω uL) :
    ∃ (A : Fin S.L → ℝ) (ℓ : (Eu d) × ℝ), Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), uL x = ∑ k ∈ S.K, A k * relu (z (S.Θ k) x) + aff ℓ x := by
  sorry
-- (S.K needs `Fintype`/classical decidability; fine in the real file)

/-- Final counting step. -/
theorem isNN_of_cluster_form {Ω : Set (Eu d)} (hΩb : Bornology.IsBounded Ω) (hΩn : Ω.Nonempty)
    {L : ℕ} (K : Finset (Fin L)) (Θ : Fin L → (Eu d) × ℝ) (hΘ : ∀ k, ‖(Θ k).1‖ = 1)
    (A : Fin L → ℝ) (ℓ : (Eu d) × ℝ) (hK : K.card ≤ N) (hKN : K.card = N → ℓ.1 = 0)
    (u : (Eu d) → ℝ) (hu : ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ K, A k * relu (z (Θ k) x) + aff ℓ x) :
    IsNN N Ω u := by
  sorry

/-- **Theorem 1.1, first statement.** -/
theorem theorem_1_1 {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (hN : 1 ≤ N) {u : ℕ → (Eu d) → ℝ} {uL : (Eu d) → ℝ}
    (hu : ∀ n, IsNN N Ω (u n)) (hconv : TendstoL1loc Ω u uL) (hW : IsW11loc Ω uL) :
    IsNN N Ω uL := by
  sorry

/-! ## 6. The "in particular" part and corollaries -/

/-- `W^{1,p}(Ω) ⊂ L^p × L^p((Eu d))` as a (closed) subspace; weak topology = `WeakSpace`. -/
def W1p (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (Eu d)) :
    Submodule ℝ (Lp ℝ p (volume.restrict Ω) × Lp (Eu d) p (volume.restrict Ω)) where
  carrier := {x | HasWeakGrad Ω x.1 x.2}
  add_mem' := sorry
  zero_mem' := sorry
  smul_mem' := sorry

/-- The set `𝒩_N` inside `W^{1,p}(Ω)`. -/
def NNsub (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (Eu d)) : Set (W1p p Ω) :=
  {x | IsNN N Ω x.1.1}

/-- networks are Lipschitz, hence in `W^{1,p}`. -/
theorem NN_subset_W1p (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Set (Eu d)} (hΩb : Bornology.IsBounded Ω)
    (P : NetParams d N) : ∃ x : W1p p Ω, ∀ᵐ y ∂(volume.restrict Ω), x.1.1 y = P.eval y := by
  sorry

/-- Axiom (Rellich–Kondrachov on a ball for `W^{1,1}`) -/
axiom rellich_ball {x₀ : (Eu d)} {r : ℝ} (u : ℕ → (Eu d) → ℝ) (g : ℕ → (Eu d) → (Eu d)) (M : ℝ)
    (hu : ∀ n, HasWeakGrad (Metric.ball x₀ r) (u n) (g n))
    (hb : ∀ n, ∫ x in Metric.ball x₀ r, ‖u n x‖ + ‖g n x‖ ≤ M)
    (hi : ∀ n, IntegrableOn (u n) (Metric.ball x₀ r) ∧ IntegrableOn (g n) (Metric.ball x₀ r)) :
    ∃ (φ : ℕ → ℕ) (v : (Eu d) → ℝ), StrictMono φ ∧
      Tendsto (fun n => eLpNorm (u (φ n) - v) 1 (volume.restrict (Metric.ball x₀ r))) atTop (𝓝 0)

/-- Theorem 1.1, second statement, `1 ≤ p < ∞`. -/
theorem theorem_1_1_weak {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞)) {Ω : Set (Eu d)} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hN : 1 ≤ N)
    (x : ℕ → W1p p Ω) (xL : W1p p Ω) (hx : ∀ n, x n ∈ NNsub N p Ω)
    (hconv : Tendsto (fun n => (toWeakSpace ℝ _ (x n))) atTop (𝓝 (toWeakSpace ℝ _ xL))) :
    xL ∈ NNsub N p Ω := by
  sorry

/-- Corollary 6.1 (`1 < p < ∞`; the case `p = ∞` uses weak-* convergence, see below). -/
theorem corollary_6_1 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ (⊤ : ℝ≥0∞)) {Ω : Set (Eu d)}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hN : 1 ≤ N)
    (E : W1p p Ω → EReal)
    (hcoer : ∀ M : ℝ, Bornology.IsBounded {x | E x ≤ M})
    (hlsc : ∀ (x : ℕ → W1p p Ω) (xL : W1p p Ω),
      Tendsto (fun n => toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ xL)) →
      E xL ≤ liminf (fun n => E (x n)) atTop) :
    ∃ x ∈ NNsub N p Ω, ∀ y ∈ NNsub N p Ω, E x ≤ E y := by
  sorry

/-- Corollary 6.2 -/
theorem corollary_6_2 {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (hN : 1 ≤ N) (φ : (Eu d) → ℝ) (hφ : LocallyLipschitzOn Ω φ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x) {u : ℕ → (Eu d) → ℝ} {uL : (Eu d) → ℝ}
    (hu : ∀ n, ∃ v, IsNN N Ω v ∧ ∀ x ∈ Ω, u n x = φ x * v x) (hconv : TendstoL1loc Ω u uL)
    (hW : IsW11loc Ω uL) : ∃ v, IsNN N Ω v ∧ ∀ᵐ x ∂(volume.restrict Ω), uL x = φ x * v x := by
  sorry

/-- Axiom: product/quotient rule for `W^{1,1}_loc` times a locally Lipschitz function. -/
axiom W11loc_mul_locLipschitz {Ω : Set (Eu d)} (hΩo : IsOpen Ω) {u ψ : (Eu d) → ℝ}
    (hu : IsW11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : IsW11loc Ω (fun x => ψ x * u x)

end
end ShallowReLU
