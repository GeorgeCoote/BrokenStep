import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ShallowReLU

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable section

def relu (t : ℝ) : ℝ := max t 0

abbrev Θ (d : ℕ) := {θ : Rd d × ℝ // ‖θ.1‖ = 1}

namespace Θ
variable {d : ℕ}
def z (θ : Θ d) (x : Rd d) : ℝ := inner ℝ θ.1.1 x + θ.1.2
def neg (θ : Θ d) : Θ d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩
def H (θ : Θ d) : Set (Rd d) := {x | θ.z x = 0}
end Θ

def aff {d : ℕ} (ℓ : Rd d × ℝ) (x : Rd d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

def netFun {d N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Θ d) (c : ℝ) (x : Rd d) : ℝ :=
  ∑ i, a i * relu ((θ i).z x) + c

def InNN {d : ℕ} (Ω : Set (Rd d)) (N : ℕ) (u : Rd d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Θ d) (c : ℝ),
    u =ᵐ[volume.restrict Ω] netFun a θ c

def IsWeakGrad {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) (g : Rd d → Rd d) : Prop :=
  ∀ φ : Rd d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : Rd d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

def InW11loc {d : ℕ} (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : Rd d → Rd d, LocallyIntegrableOn g Ω ∧ IsWeakGrad Ω u g

def InW1p {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) (g : Rd d → Rd d) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ IsWeakGrad Ω u g

def sobNorm {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞) (u : Rd d → ℝ) (g : Rd d → Rd d) : ℝ :=
  (eLpNorm u p (volume.restrict Ω)).toReal + (eLpNorm g p (volume.restrict Ω)).toReal

def WeakConvW1p {d : ℕ} (Ω : Set (Rd d)) (p : ℝ≥0∞)
    (un : ℕ → Rd d → ℝ) (gn : ℕ → Rd d → Rd d) (u : Rd d → ℝ) (g : Rd d → Rd d) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ φ : Rd d → ℝ, MemLp φ q (volume.restrict Ω) →
    (Tendsto (fun n => ∫ x in Ω, un n x * φ x) atTop (𝓝 (∫ x in Ω, u x * φ x))) ∧
    ∀ v : Rd d, Tendsto (fun n => ∫ x in Ω, inner ℝ (gn n x) v * φ x) atTop
      (𝓝 (∫ x in Ω, inner ℝ (g x) v * φ x))

lemma relu_neg_identity (a t : ℝ) : a * relu t = a * relu (-t) + a * t := by
  unfold relu
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma aff_eq_neuron {d : ℕ} {Ω : Set (Rd d)} (hΩ : Bornology.IsBounded Ω)
    (v : Rd d) (q : ℝ) (hv : v ≠ 0) :
    ∃ (θ : Θ d) (a c : ℝ), ∀ x ∈ Ω, aff (v, q) x = a * relu (θ.z x) + c := by
  sorry

lemma affine_L1_limit {d : ℕ} {K : Set (Rd d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Rd d × ℝ) (g : Rd d → ℝ)
    (h : Tendsto (fun n => eLpNorm (fun x => aff (ℓ n) x - g x) 1 (volume.restrict K))
      atTop (𝓝 0)) :
    ∃ ℓ₀ : Rd d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := by
  sorry

lemma affine_halfspace_sobolev {d : ℕ} {B : Set (Rd d)} (hB : ∃ c r, B = Metric.ball c r)
    (θ : Θ d) (hH : (θ.H ∩ B).Nonempty) (q : Rd d × ℝ)
    (hW : InW11loc B (Set.indicator {x | 0 < θ.z x} (aff q))) :
    ∃ A : ℝ, q = (A • θ.1.1, A * θ.1.2) := by
  sorry

structure Sorting {d : ℕ} (Ω : Set (Rd d)) (N : ℕ) (u : ℕ → Rd d → ℝ) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  θ' : Fin L → Θ d
  a : ℕ → Fin N → ℝ
  ϑ : ℕ → Fin N → Θ d
  ℓ : ℕ → Rd d × ℝ
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k j, k ≠ j → Disjoint (C k) (C j)
  H_ne : ∀ k j, k ≠ j → θ' k ≠ θ' j ∧ θ' k ≠ (θ' j).neg
  decomp : ∀ n, ∀ x ∈ Ω,
    u n x = ∑ k, ∑ i ∈ C k, a n i * relu ((ϑ n i).z x) + aff (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => ϑ n i) atTop (𝓝 (θ' k))

def Sorting.K {d N : ℕ} {Ω : Set (Rd d)} {u : ℕ → Rd d → ℝ} (S : Sorting Ω N u) : Set (Fin S.L) :=
  {k | (Θ.H (S.θ' k) ∩ Ω).Nonempty}

def Sorting.v {d N : ℕ} {Ω : Set (Rd d)} {u : ℕ → Rd d → ℝ} (S : Sorting Ω N u)
    (k : Fin S.L) (n : ℕ) (x : Rd d) : ℝ := ∑ i ∈ S.C k, S.a n i * relu ((S.ϑ n i).z x)

theorem sorting_exists {d N : ℕ} {Ω : Set (Rd d)} (hΩ : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Θ d) (c : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ S : Sorting Ω N (fun n => netFun (a (φ n)) (θ (φ n)) (c (φ n))),
        (∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
        (S.K.ncard = N → ∀ n, (S.ℓ n).1 = 0) := by
  sorry

def Sorting.P {d N : ℕ} {Ω : Set (Rd d)} {u : ℕ → Rd d → ℝ} (S : Sorting Ω N u)
    (k : Fin S.L) (n : ℕ) : Rd d × ℝ :=
  (∑ i ∈ S.C k, S.a n i • (S.ϑ n i).1.1, ∑ i ∈ S.C k, S.a n i * (S.ϑ n i).1.2)

theorem cluster_affine {d N : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω)
    {un : ℕ → Rd d → ℝ} (S : Sorting Ω N un) (u : Rd d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict D)) atTop (𝓝 0))
    (hu : InW11loc Ω u) (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop
      (𝓝 (A • (S.θ' k).1.1, A * (S.θ' k).1.2)) := by
  sorry

theorem limit_decomposition {d N : ℕ} {Ω : Set (Rd d)} (hΩo : IsOpen Ω)
    {un : ℕ → Rd d → ℝ} (S : Sorting Ω N un) (u : Rd d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict D)) atTop (𝓝 0))
    (hu : InW11loc Ω u)
    (hi : ∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) :
    ∃ (A : Fin S.L → ℝ) (ℓ : Rd d × ℝ), Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ᶠ k ∈ S.K, A k * relu ((S.θ' k).z x) + aff ℓ x := by
  sorry

theorem main_theorem {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, InNN Ω N (un n)) (u : Rd d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict D)) atTop (𝓝 0))
    (hu : InW11loc Ω u) : InNN Ω N u := by
  sorry

axiom rellich_ball {d : ℕ} {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (gn : ℕ → Rd d → Rd d) (u : Rd d → ℝ) (g : Rd d → Rd d)
    (hn : ∀ n, InW1p Ω p (un n) (gn n)) (h : InW1p Ω p u g)
    (hw : WeakConvW1p Ω p un gn u g)
    (B : Set (Rd d)) (hB : ∃ c r, B = Metric.ball c r) (hBΩ : closure B ⊆ Ω) :
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict B)) atTop (𝓝 0)

axiom W1p_weak_compact {d : ℕ} {Ω : Set (Rd d)} {p : ℝ≥0∞} (hp : 1 < p)
    (un : ℕ → Rd d → ℝ) (gn : ℕ → Rd d → Rd d) (hn : ∀ n, InW1p Ω p (un n) (gn n))
    (R : ℝ) (hR : ∀ n, sobNorm Ω p (un n) (gn n) ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u g, InW1p Ω p u g ∧
      WeakConvW1p Ω p (un ∘ φ) (gn ∘ φ) u g

theorem main_theorem_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (Rd d)}
    (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, InNN Ω N (un n))
    (gn : ℕ → Rd d → Rd d) (u : Rd d → ℝ) (g : Rd d → Rd d)
    (hn : ∀ n, InW1p Ω p (un n) (gn n)) (h : InW1p Ω p u g)
    (hw : WeakConvW1p Ω p un gn u g) : InNN Ω N u := by
  sorry

lemma netFun_mem_W1p {d N : ℕ} {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (p : ℝ≥0∞) (hp : 1 ≤ p) {u : Rd d → ℝ} (hu : InNN Ω N u) : ∃ g, InW1p Ω p u g := by
  sorry

theorem exists_minimiser {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (Rd d)}
    (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {p : ℝ≥0∞} (hp : 1 < p) (E : (Rd d → ℝ) → EReal) (hbot : ∀ u, E u ≠ ⊥)
    (hae : ∀ u v, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ u g, InW1p Ω p u g → E u ≤ M → sobNorm Ω p u g ≤ R)
    (hlsc : ∀ un gn u g, (∀ n, InW1p Ω p (un n) (gn n)) → InW1p Ω p u g →
        WeakConvW1p Ω p un gn u g → E u ≤ liminf (fun n => E (un n)) atTop) :
    ∃ u, InNN Ω N u ∧ ∀ v, InNN Ω N v → E u ≤ E v := by
  sorry

def InPhiNN {d : ℕ} (Ω : Set (Rd d)) (N : ℕ) (φ : Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∃ v, InNN Ω N v ∧ u =ᵐ[volume.restrict Ω] fun x => φ x * v x

theorem phi_closed {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (Rd d)} (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (φ : Rd d → ℝ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, InPhiNN Ω N φ (un n)) (u : Rd d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict D)) atTop (𝓝 0))
    (hu : InW11loc Ω u) : InPhiNN Ω N φ u := by
  sorry

/-- Example 6.3 (Ω=(-1,1), N=2): the Heaviside function is not in 𝒩₂. -/
example : ¬ InNN (d := 1) {x | |x 0| < 1} 2 (fun x => if 0 < x 0 then 1 else 0) := by
  sorry

end
end ShallowReLU
