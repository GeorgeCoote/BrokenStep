import Mathlib
open MeasureTheory Filter Topology
noncomputable section
open Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- parameter θ = (w,b) with |w| = 1 -/
abbrev Param (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}
def Param.z {d} (θ : Param d) (x : E d) : ℝ := inner ℝ θ.1.1 x + θ.1.2
def Param.neg {d} (θ : Param d) : Param d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩
def Param.H {d} (θ : Param d) : Set (E d) := {x | θ.z x = 0}

/-- Functions of the form (1.1), as honest functions on Ω. -/
def NNfun (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
      ∀ x ∈ Ω, u x = ∑ i, a i * relu ((θ i).z x) + c}

/-- N_N : a.e. equality on Ω with a function of the form (1.1). -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ v ∈ NNfun d N Ω, u =ᵐ[volume.restrict Ω] v}

/-- convergence in L¹_loc(Ω) -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - f x‖ₑ) atTop (𝓝 0)

/-- f ∈ W^{1,1}_loc(Ω): locally integrable with a locally integrable weak gradient g. -/
def IsW11loc {d} (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  IsOpen Ω ∧ ∃ g : E d → E d,
    LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x, f x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

/-- Affine functions A -/
def affineSet (d : ℕ) : Set (E d → ℝ) := {ℓ | ∃ (v : E d) (q : ℝ), ∀ x, ℓ x = inner ℝ v x + q}

/-! ### Preliminaries -/

/-- (2.1) -/
lemma relu_eq (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2): an affine function costs at most one neuron on bounded Ω. -/
lemma affine_mem_NNfun {d} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (hd : 0 < d)
    (ℓ : E d → ℝ) (hℓ : ℓ ∈ affineSet d) : ℓ ∈ NNfun d 1 Ω := sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d → ℝ) (hℓ : ∀ n, ℓ n ∈ affineSet d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖ℓ n x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ (v : E d) (q : ℝ), (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (inner ℝ v x + q))) ∧
      (∀ R, TendstoUniformlyOn (fun n => ℓ n) (fun x => inner ℝ v x + q) atTop (Metric.closedBall 0 R)) ∧
      g =ᵐ[volume.restrict K] fun x => inner ℝ v x + q := sorry

/-- Lemma 2.2 -/
lemma halfspace_affine {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (θ : Param d)
    (hH : (θ.H ∩ B).Nonempty) (q : E d → ℝ) (hq : q ∈ affineSet d)
    (hW : IsW11loc B (fun x => if 0 < θ.z x then q x else 0))   -- (W^{1,1}(B) version: also needs global integrability, automatic on bounded B)
    : ∃ A : ℝ, ∀ x, q x = A * θ.z x := sorry

/-! ### Section 3: clusters -/

structure Clustering (d N : ℕ) (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) where
  L : ℕ
  hL : L ≤ N
  cls : Fin N → Option (Fin L)           -- none: neuron absorbed in ℓₙ
  θlim : Fin L → Param d
  distinct : ∀ k k', k ≠ k' → (θlim k).H ≠ (θlim k').H
  nonempty : ∀ k, ∃ i, cls i = some k
  ℓ : ℕ → E d → ℝ
  ℓ_aff : ∀ n, ℓ n ∈ affineSet d
  θ' : ℕ → Fin N → Param d              -- parameters after sign changes
  θ'_pm : ∀ n i, θ' n i = θ n i ∨ θ' n i = (θ n i).neg
  conv : ∀ i k, cls i = some k → Tendsto (fun n => (θ' n i).1) atTop (𝓝 (θlim k).1)
  decomp : ∀ n, ∀ x ∈ Ω, ∑ i, a n i * relu ((θ n i).z x) + c n =
      ∑ k : Fin L, ∑ i with cls i = some k, a n i * relu ((θ' n i).z x) + ℓ n x
-- (c : ℕ → ℝ is a further parameter; omitted for brevity)

/-- Proposition 3.1 (existence, after passing to a subsequence φ : ℕ → ℕ StrictMono). -/
theorem exists_clustering {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : Clustering d N Ω (a ∘ φ) (θ ∘ φ) (c ∘ φ), True := sorry
-- plus (i) vanishing of clusters with H_k ∩ Ω = ∅ locally uniformly and
-- (ii) #K = N → ℓ n constant; state as fields/extra lemmas on `Clustering`.

/-! ### Section 4 -/
/-- Proposition 4.1: P_{k,n} → A_k z_k (coefficientwise, hence pointwise). Here `u` is the L¹loc limit,
`hk : (θlim k).H ∩ Ω ≠ ∅`. -/
theorem cluster_affine_limit {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ} (C : Clustering d N Ω a θ c)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, ∀ x ∈ Ω, un n x = ∑ i, a n i * relu ((θ n i).z x) + c n)
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) (k : Fin C.L)
    (hk : ((C.θlim k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, ∀ x, Tendsto (fun n => ∑ i with C.cls i = some k, a n i * (C.θ' n i).z x) atTop
      (𝓝 (A * (C.θlim k).z x)) := sorry

/-! ### Section 5 -/
/-- Proposition 5.1 (same hypotheses): the limit has the form (5.1). -/
theorem limit_representation {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ} (C : Clustering d N Ω a θ c)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, ∀ x ∈ Ω, un n x = ∑ i, a n i * relu ((θ n i).z x) + c n)
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    ∃ (A : Fin C.L → ℝ) (ℓ : E d → ℝ), ℓ ∈ affineSet d ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k with ((C.θlim k).H ∩ Ω).Nonempty, A k * relu ((C.θlim k).z x) + ℓ x := sorry

/-- Theorem 1.1 -/
theorem main {d N : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) {Ω : Set (E d)}
    (hO : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, un n ∈ NN d N Ω)
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) : u ∈ NN d N Ω := sorry

end ShallowReLU
