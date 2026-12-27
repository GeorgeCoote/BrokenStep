import Mathlib
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section
open Classical
namespace ShallowReLU
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU -/
def relu (t : ℝ) : ℝ := max t 0

/-- A network `(1.1)` as an actual function on `E d`. -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  unit : ∀ i, ‖w i‖ = 1

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (⟪p.w i, x⟫ + p.b i) + p.c

/-- `𝒩_N`: a.e. on Ω equal to a network. -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, u =ᵐ[volume.restrict Ω] p.eval}

/-- `L¹_loc(Ω)` convergence. -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `u ∈ W^{1,1}_loc(Ω)`: `u ∈ L¹_loc` with a locally integrable weak gradient `g`. -/
def InW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧
  ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, ⟪g x, v⟫ * φ x

/-- hyperplane data `θ = (w,b)` and `z_θ`. -/
def Theta (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}
def z (θ : Theta d) (x : E d) : ℝ := ⟪θ.1.1, x⟫ + θ.1.2
def H (θ : Theta d) : Set (E d) := {x | z θ x = 0}
def Theta.neg (θ : Theta d) : Theta d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩

/-- the space `A` of affine functions, as pairs `(v,q)`. -/
def affine (ℓ : E d × ℝ) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-! ### Preliminaries -/
lemma relu_eq (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right] <;> linarith [neg_nonneg.2 h]

/-- (2.2): affine = one neuron on bounded Ω. -/
lemma affine_one_neuron (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (v : E d) (q : ℝ) (hv : v ≠ 0) :
    ∃ ρ : ℝ, ∀ x ∈ Ω, ⟪v, x⟫ + q = ‖v‖ * relu (⟪‖v‖⁻¹ • v, x⟫ + ρ) + (q - ‖v‖ * ρ) := sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖affine (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ L : E d × ℝ, Tendsto ℓ atTop (𝓝 L) ∧ ∀ᵐ x ∂(volume.restrict K), g x = affine L x := sorry

/-- Lemma 2.2 -/
lemma halfspace_affine (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (θ : Theta d)
    (hmeet : (H θ ∩ B).Nonempty) (q : E d × ℝ)
    (hW : InW11loc B (fun x => if 0 < z θ x then affine q x else 0))
    (hint : IntegrableOn (fun x => if 0 < z θ x then affine q x else 0) B) :
    ∃ A : ℝ, ∀ x, affine q x = A * z θ x := sorry

/-! ### Section 3: sorting -/

/-- Output of Proposition 3.1 (data after passing to a subsequence). -/
structure Clustering (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  σ : ℕ → ℕ                       -- subsequence
  hσ : StrictMono σ
  p : ℕ → Params d N              -- re-signed parameters
  L : ℕ
  cls : Fin N → Option (Fin L)    -- cluster of each neuron (none: absorbed into ℓ)
  θ : Fin L → Theta d
  ℓ : ℕ → E d × ℝ
  hdiff : ∀ k k', k ≠ k' → H (θ k) ≠ H (θ k')
  hconv : ∀ i k, cls i = some k →
    Tendsto (fun n => ((p n).w i, (p n).b i)) atTop (𝓝 (θ k).1)
  hrep : ∀ n x, x ∈ Ω → u (σ n) x =
    ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (cls · = some k),
        (p n).a i * relu (⟪(p n).w i, x⟫ + (p n).b i) + affine (ℓ n) x
  hsurj : ∀ k, ∃ i, cls i = some k

def Clustering.v {d} {Ω : Set (E d)} {N u} (C : Clustering Ω N u) (k : Fin C.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (C.cls · = some k), (C.p n).a i * relu (⟪(C.p n).w i, x⟫ + (C.p n).b i)

def Clustering.K {d} {Ω : Set (E d)} {N u} (C : Clustering Ω N u) : Finset (Fin C.L) :=
  Finset.univ.filter (fun k => (H (C.θ k) ∩ Ω).Nonempty)

theorem exists_clustering (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (N : ℕ) (hN : 1 ≤ N) (u : ℕ → E d → ℝ) (hu : ∀ n, ∃ p : Params d N, ∀ x, u n x = p.eval x) :
    ∃ C : Clustering Ω N u,
      (∀ k ∉ C.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0) ∧
      (C.K.card = N → ∀ n, ∃ c, ∀ x, affine (C.ℓ n) x = c) := sorry

/-! ### Section 4 -/
def Clustering.P {d} {Ω : Set (E d)} {N u} (C : Clustering Ω N u) (k : Fin C.L) (n : ℕ) : E d × ℝ :=
  (∑ i ∈ Finset.univ.filter (C.cls · = some k), (C.p n).a i • (C.p n).w i,
   ∑ i ∈ Finset.univ.filter (C.cls · = some k), (C.p n).a i * (C.p n).b i)

theorem cluster_affine_limit {Ω : Set (E d)} (hΩ : IsOpen Ω) {N} {u : ℕ → E d → ℝ} (C : Clustering Ω N u)
    (U : E d → ℝ) (hU : InW11loc Ω U) (hconv : TendstoL1loc Ω (fun n => u (C.σ n)) U)
    (k : Fin C.L) (hk : k ∈ C.K) :
    ∃ A : ℝ, Tendsto (C.P k) atTop (𝓝 (A • (C.θ k).1.1, A * (C.θ k).1.2)) := sorry

/-! ### Section 5 -/
theorem cluster_uniform_limit {Ω : Set (E d)} {N} {u : ℕ → E d → ℝ} (C : Clustering Ω N u)
    (k : Fin C.L) (hk : k ∈ C.K) (A : ℝ)
    (hA : Tendsto (C.P k) atTop (𝓝 (A • (C.θ k).1.1, A * (C.θ k).1.2)))
    (D : Set (E d)) (hD : D ⊆ Ω) (hDc : IsCompact D) :
    TendstoUniformlyOn (fun n x => C.v k n x) (fun x => A * relu (z (C.θ k) x)) atTop D := sorry

theorem limit_representation {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω) {N}
    {u : ℕ → E d → ℝ} (C : Clustering Ω N u) (U : E d → ℝ) (hU : InW11loc Ω U)
    (hconv : TendstoL1loc Ω (fun n => u (C.σ n)) U) :
    ∃ (A : Fin C.L → ℝ) (ℓ : E d × ℝ), Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), U x = ∑ k ∈ C.K, A k * relu (z (C.θ k) x) + affine ℓ x := sorry

/-- **Theorem 1.1 (first part)** -/
theorem closed_shallow (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (N : ℕ) (hN : 1 ≤ N) (u : ℕ → E d → ℝ) (U : E d → ℝ)
    (hu : ∀ n, u n ∈ NN Ω N) (hconv : TendstoL1loc Ω u U) (hU : InW11loc Ω U) :
    U ∈ NN Ω N := sorry

end ShallowReLU
end
