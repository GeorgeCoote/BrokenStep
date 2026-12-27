import Mathlib
open scoped Classical
open MeasureTheory Filter Topology ENNReal
noncomputable section
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU -/
def relu (t : ℝ) : ℝ := max t 0

/-- parameters θ = (w,b), |w| = 1 -/
structure Param (d : ℕ) where
  w : E d
  b : ℝ
  norm_w : ‖w‖ = 1

/-- z_θ(x) = w·x + b -/
def Param.z {d} (θ : Param d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
def Param.neg {d} (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by simpa using θ.norm_w⟩
def Param.hyp {d} (θ : Param d) : Set (E d) := {x | θ.z x = 0}

/-- the network (1.1), pointwise -/
def netFun {d N} (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu ((θ i).z x) + c

/-- N_N: a.e. equal to a function (1.1) on Ω -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
      u =ᵐ[volume.restrict Ω] netFun a θ c}

/-! ### Sobolev notions (not in Mathlib) -/

/-- `g` is a weak gradient of `u` on the open set `U`. -/
def HasWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, inner ℝ (g x) v * φ x

/-- u ∈ W^{1,1}_loc(U) -/
def InW11loc {d} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u U ∧ ∃ g : E d → E d, LocallyIntegrableOn g U ∧ HasWeakGrad U u g

/-- u ∈ W^{1,1}(U) -/
def InW11 {d} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u U ∧ ∃ g, IntegrableOn g U ∧ HasWeakGrad U u g

/-- weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω): test (u,∇u) against L^q, q dual. -/
def WeakConvW1p {d} (p : ℝ≥0∞) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u₀ : E d → ℝ) (g₀ : E d → E d) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ ψ : E d → ℝ, MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * ψ x) atTop (𝓝 (∫ x in Ω, u₀ x * ψ x)) ∧
    ∀ v : E d, Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) v * ψ x) atTop
      (𝓝 (∫ x in Ω, inner ℝ (g₀ x) v * ψ x))

/-! ### Affine functions -/

/-- A = E × ℝ, (v,q) ↦ x ↦ v·x+q ; topology = product (coefficientwise) -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d} (ℓ : Aff d) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := by
  sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {d} {B : Set (E d)} {x₀ : E d} {r : ℝ}
    (hB : B = Metric.ball x₀ r) (θ : Param d) (hmeet : (θ.hyp ∩ B).Nonempty) (q : Aff d)
    (hW : InW11 B (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, ∀ x, q.eval x = A * θ.z x := by
  sorry

/-! ### Section 3 : sorting neurons -/

/-- Data of Proposition 3.1 along a (sub)sequence of networks. -/
structure Clusters {d : ℕ} (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  L : ℕ
  /-- κ i = some k : neuron i lies in cluster C_k ; none : absorbed in ℓ_n -/
  κ : Fin N → Option (Fin L)
  θlim : Fin L → Param d
  a : Fin N → ℕ → ℝ
  θ : Fin N → ℕ → Param d          -- after the sign changes
  ℓ : ℕ → Aff d
  nonempty : ∀ k, ∃ i, κ i = some k
  distinct : ∀ k k', k ≠ k' → (θlim k).hyp ≠ (θlim k').hyp
  repr : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ i, (if κ i = none then 0 else a i n * relu ((θ i n).z x)) + (ℓ n).eval x
  conv : ∀ i k, κ i = some k → Tendsto (fun n => (θ i n).w) atTop (𝓝 (θlim k).w) ∧ Tendsto (fun n => (θ i n).b) atTop (𝓝 (θlim k).b)

/-- the set 𝒦 of clusters whose limit hyperplane meets Ω -/
def Clusters.K {d Ω N u} (C : Clusters (d := d) Ω N u) : Set (Fin C.L) :=
  {k | ((C.θlim k).hyp ∩ Ω).Nonempty}

/-- v_{k,n} -/
def Clusters.v {d Ω N u} (C : Clusters (d := d) Ω N u) (k : Fin C.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i, if C.κ i = some k then C.a i n * relu ((C.θ i n).z x) else 0

/-- Proposition 3.1 -/
theorem prop_3_1 {d} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {N} (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (C : Clusters Ω N (u ∘ φ)),
      (∀ k ∉ C.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0) ∧
      ((Finset.univ.filter (· ∈ C.K)).card = N → ∀ n, ∃ c : ℝ, ∀ x, (C.ℓ n).eval x = c) := by
  sorry
-- (hu needs "everywhere" representatives: first replace u n by the genuine formula (1.1) on Ω.)

/-! ### Section 4 -/

/-- Pₖ,ₙ -/
def Clusters.P {d Ω N u} (C : Clusters (d := d) Ω N u) (k : Fin C.L) (n : ℕ) : Aff d :=
  (∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k), C.a i n • (C.θ i n).w,
   ∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k), C.a i n * (C.θ i n).b)

/-- Proposition 4.1 -/
theorem prop_4_1 {d} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) {N}
    {u : ℕ → E d → ℝ} (C : Clusters Ω N u) (u₀ : E d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, |u n x - u₀ x|) atTop (𝓝 0))
    (hW : InW11loc Ω u₀) (k : Fin C.L) (hk : k ∈ C.K) :
    ∃ A : ℝ, Tendsto (C.P k) atTop (𝓝 (A • (C.θlim k).w, A * (C.θlim k).b)) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {N} {u : ℕ → E d → ℝ} (C : Clusters Ω N u) (u₀ : E d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, |u n x - u₀ x|) atTop (𝓝 0))
    (hW : InW11loc Ω u₀)
    (hvanish : ∀ k ∉ C.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0)
    (A : Fin C.L → ℝ) (hA : ∀ k ∈ C.K, Tendsto (C.P k) atTop
        (𝓝 (A k • (C.θlim k).w, A k * (C.θlim k).b))) :
    ∃ ℓ : Aff d, Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u₀ x = ∑ k ∈ Finset.univ.filter (· ∈ C.K), A k * relu ((C.θlim k).z x) + ℓ.eval x := by
  sorry

/-- (2.2): an affine function costs at most one neuron on bounded Ω -/
theorem affine_one_neuron {d} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (ℓ : Aff d) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, ℓ.eval x = a * relu (θ.z x) + c := by
  sorry

/-- Theorem 1.1, first statement -/
theorem main {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N) (u₀ : E d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, |u n x - u₀ x|) atTop (𝓝 0))
    (hW : InW11loc Ω u₀) : u₀ ∈ NN Ω N := by
  sorry

/-! ### Axioms (standard results) -/

/-- Rellich–Kondrachov on a ball plus weak compactness of the unit-ball embedding:
 weak convergence in W^{1,1}(B) ⇒ strong L¹(B) convergence. -/
axiom rellich_ball {d} (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (u₀ : E d → ℝ) (g₀ : E d → E d)
    (hu : ∀ n, InW11 B (u n)) (hu₀ : InW11 B u₀)
    (hw : WeakConvW1p 1 B u g u₀ g₀) :
    Tendsto (fun n => ∫ x in B, |u n x - u₀ x|) atTop (𝓝 0)

/-- Theorem 1.1, second statement -/
theorem main_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hu : ∀ n, u n ∈ NN Ω N)
    (hg : ∀ n, HasWeakGrad Ω (u n) (g n))
    (u₀ : E d → ℝ) (g₀ : E d → E d) (hg₀ : HasWeakGrad Ω u₀ g₀)
    (hw : WeakConvW1p p Ω u g u₀ g₀) (h0 : MemLp u₀ p (volume.restrict Ω)) :
    u₀ ∈ NN Ω N := by
  sorry

/-! ### Corollaries -/

/-- Corollary 6.2 -/
theorem cor_6_2 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφL : LocallyLipschitzOn Ω φ) (u : ℕ → E d → ℝ)
    (hu : ∀ n, ∃ v ∈ NN Ω N, u n =ᵐ[volume.restrict Ω] fun x => φ x * v x) (u₀ : E d → ℝ)
    (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, |u n x - u₀ x|) atTop (𝓝 0))
    (hW : InW11loc Ω u₀) : ∃ v ∈ NN Ω N, u₀ =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

end ReLUClosed
