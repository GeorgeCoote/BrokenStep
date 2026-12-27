import Mathlib
open MeasureTheory Set Filter Topology

noncomputable section
open Classical
namespace ShallowReLU

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Basic definitions -/

def relu (t : ℝ) : ℝ := max t 0

/-- Parameters θ = (w,b) with |w| = 1. -/
abbrev Θ (d : ℕ) := Metric.sphere (0 : Eu d) 1 × ℝ

def Θ.neg {d} (θ : Θ d) : Θ d := (⟨-θ.1.1, by simp⟩, -θ.2)
instance {d} : Neg (Θ d) := ⟨Θ.neg⟩

/-- z_θ(x) = w·x + b -/
def z {d} (θ : Θ d) (x : Eu d) : ℝ := inner ℝ (θ.1 : Eu d) x + θ.2
/-- H_θ -/
def H {d} (θ : Θ d) : Set (Eu d) := {x | z θ x = 0}

/-- Parameters of a one-hidden-layer network of width N, as in (1.1). -/
structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Θ d
  c : ℝ

def NetParams.eval {d N} (P : NetParams d N) (x : Eu d) : ℝ :=
  ∑ i, P.a i * relu (z (P.θ i) x) + P.c

/-- `u ∈ 𝒩_N` (a.e. on Ω). -/
def InNN {d} (Ω : Set (Eu d)) (N : ℕ) (u : Eu d → ℝ) : Prop :=
  ∃ P : NetParams d N, u =ᵐ[volume.restrict Ω] P.eval

/-- L¹_loc convergence on Ω. -/
def TendstoL1loc {d} (Ω : Set (Eu d)) (u : ℕ → Eu d → ℝ) (v : Eu d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- Weak gradient `g` of `u` on the open set `U`. -/
def HasWeakGrad {d} (U : Set (Eu d)) (u : Eu d → ℝ) (g : Eu d → Eu d) : Prop :=
  LocallyIntegrableOn u U ∧ LocallyIntegrableOn g U ∧
  ∀ φ : Eu d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : Eu d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

def W11loc {d} (U : Set (Eu d)) (u : Eu d → ℝ) : Prop := ∃ g, HasWeakGrad U u g

/-- `u ∈ W^{1,1}(B)` -/
def W11 {d} (B : Set (Eu d)) (u : Eu d → ℝ) : Prop :=
  ∃ g, HasWeakGrad B u g ∧ IntegrableOn u B ∧ IntegrableOn g B

/-- Weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω); `q` is the conjugate exponent. -/
def WeakConvW1p {d} (Ω : Set (Eu d)) (q : ENNReal) (u : ℕ → Eu d → ℝ) (g : ℕ → Eu d → Eu d)
    (u₀ : Eu d → ℝ) (g₀ : Eu d → Eu d) : Prop :=
  (∀ h : Eu d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, u₀ x * h x))) ∧
  (∀ h : Eu d → Eu d, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (h x)) atTop
        (𝓝 (∫ x in Ω, inner ℝ (g₀ x) (h x))))

/-! ## Standard results used as axioms -/

/-- Rellich–Kondrachov on a ball, in the form: weak W^{1,1}(B) convergence ⇒ strong L¹(B). -/
axiom rellich_ball {d} (B : Set (Eu d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
    (u : ℕ → Eu d → ℝ) (g : ℕ → Eu d → Eu d) (u₀ : Eu d → ℝ) (g₀ : Eu d → Eu d)
    (hu : ∀ n, HasWeakGrad B (u n) (g n)) (hu0 : HasWeakGrad B u₀ g₀)
    (hint : ∀ n, IntegrableOn (u n) B ∧ IntegrableOn (g n) B)
    (hint₀ : IntegrableOn u₀ B ∧ IntegrableOn g₀ B)
    (hw : WeakConvW1p B ⊤ u g u₀ g₀) :
    Tendsto (fun n => ∫⁻ x in B, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- Banach–Alaoglu / reflexivity: bounded sequences in W^{1,p}, 1<p≤∞, have weakly(-*)
convergent subsequences (q = conjugate exponent). -/
axiom W1p_weak_compact {d} (Ω : Set (Eu d)) (hΩ : IsOpen Ω) (p q : ENNReal)
    (hpq : p.HolderConjugate q) (hp : 1 < p) (R : ℝ)
    (u : ℕ → Eu d → ℝ) (g : ℕ → Eu d → Eu d)
    (hg : ∀ n, HasWeakGrad Ω (u n) (g n))
    (hb : ∀ n, eLpNorm (u n) p (volume.restrict Ω) + eLpNorm (fun x => ‖g n x‖) p (volume.restrict Ω)
              ≤ ENNReal.ofReal R) :
    ∃ (φ : ℕ → ℕ) (u₀ : Eu d → ℝ) (g₀ : Eu d → Eu d), StrictMono φ ∧ HasWeakGrad Ω u₀ g₀ ∧
      MemLp u₀ p (volume.restrict Ω) ∧ MemLp g₀ p (volume.restrict Ω) ∧
      WeakConvW1p Ω q (u ∘ φ) (g ∘ φ) u₀ g₀

/-! ## §2 Preliminaries -/

/-- Affine functions are encoded as pairs `(v,q)` ↔ `x ↦ v·x + q`. -/
def aff {d} (l : Eu d × ℝ) (x : Eu d) : ℝ := inner ℝ l.1 x + l.2

/-- (2.1) -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

lemma z_neg {d} (θ : Θ d) (x : Eu d) : z (-θ) x = - z θ x := by
  sorry

/-- (2.2): an affine function with `v ≠ 0` costs at most one neuron on Ω. -/
lemma aff_eq_neuron {d} (Ω : Set (Eu d)) (hΩ : Bornology.IsBounded Ω) (v : Eu d) (hv : v ≠ 0) (q : ℝ) :
    ∃ θ : Θ d, ∃ (a c : ℝ), ∀ x ∈ Ω, aff (v, q) x = a * relu (z θ x) + c := by
  sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (Eu d)) (hK : IsCompact K) (hK' : (interior K).Nonempty)
    (l : ℕ → Eu d × ℝ) (g : Eu d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (l n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ l₀ : Eu d × ℝ, Tendsto l atTop (𝓝 l₀) ∧ g =ᵐ[volume.restrict K] aff l₀ := by
  sorry

/-- Lemma 2.2 -/
lemma halfspace_W11 {d} (B : Set (Eu d)) (x₀ : Eu d) (r : ℝ) (hB : B = Metric.ball x₀ r)
    (θ : Θ d) (hθ : (H θ ∩ B).Nonempty) (q : Eu d × ℝ)
    (h : W11 B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, ∀ x, aff q x = A * z θ x := by
  sorry

/-! ## §3 Sorting the neurons -/

/-- The data produced by Proposition 3.1 for a sequence of networks `P n`.
`κ i = none` : neuron `i` was absorbed into the affine part; `κ i = some k`: neuron `i ∈ C_k`.
`a', θ'` are the parameters after the sign flips. -/
structure Clustering {d N : ℕ} (Ω : Set (Eu d)) (P : ℕ → NetParams d N) where
  L : ℕ
  hL : L ≤ N
  κ : Fin N → Option (Fin L)
  surj : ∀ k, ∃ i, κ i = some k
  θk : Fin L → Θ d
  distinct : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ -θk k'
  a' : ℕ → Fin N → ℝ
  θ' : ℕ → Fin N → Θ d
  lin : ℕ → Eu d × ℝ                       -- ℓ_n
  decomp : ∀ n, ∀ x ∈ Ω, (P n).eval x =
      ∑ i, (if κ i = none then 0 else a' n i * relu (z (θ' n i) x)) + aff (lin n) x       -- (3.2)
  conv : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θk k))
  /-- (i) -/
  vanish : ∀ k, (H (θk k) ∩ Ω = ∅) → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop,
      ∀ i, κ i = some k → ∀ x ∈ D, a' n i * relu (z (θ' n i) x) = 0
  /-- (ii) -/
  const_of_full : Nat.card {k // (H (θk k) ∩ Ω).Nonempty} = N → ∀ n, (lin n).1 = 0

namespace Clustering
variable {d N : ℕ} {Ω : Set (Eu d)} {P : ℕ → NetParams d N}
/-- `K = {k | H_k ∩ Ω ≠ ∅}` -/
def Kset (C : Clustering Ω P) : Set (Fin C.L) := {k | (H (C.θk k) ∩ Ω).Nonempty}
/-- `P_{k,n}` of (4.1), as the pair (Σ a w, Σ a b). -/
def Pk (C : Clustering Ω P) (k : Fin C.L) (n : ℕ) : Eu d × ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k), C.a' n i • ((C.θ' n i).1 : Eu d),
   ∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k), C.a' n i * (C.θ' n i).2)
end Clustering

/-- Proposition 3.1 (compactness of θ on ones meeting Ω, grouping, sign flips). -/
theorem prop_3_1 {d N : ℕ} (Ω : Set (Eu d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (P : ℕ → NetParams d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Clustering Ω (P ∘ φ)) := by
  sorry

/-! ## §4 -/

/-- Proposition 4.1 -/
theorem prop_4_1 {d N : ℕ} {Ω : Set (Eu d)} (hΩo : IsOpen Ω) {P : ℕ → NetParams d N}
    (C : Clustering Ω P) (u : Eu d → ℝ) (hu : W11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (P n).eval) u) (k : Fin C.L) (hk : k ∈ C.Kset) :
    ∃ A : ℝ, Tendsto (C.Pk k) atTop
      (𝓝 (A • ((C.θk k).1 : Eu d), A * (C.θk k).2)) := by
  sorry

/-! ## §5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d N : ℕ} {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {P : ℕ → NetParams d N} (C : Clustering Ω P) (u : Eu d → ℝ) (hu : W11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (P n).eval) u) :
    ∃ (A : Fin C.L → ℝ) (l : Eu d × ℝ), Tendsto C.lin atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ Finset.univ.filter (fun k => k ∈ C.Kset), A k * relu (z (C.θk k) x) + aff l x := by
  sorry

/-- **Theorem 1.1 (first part).** -/
theorem theorem_1_1 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (Eu d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (u : ℕ → Eu d → ℝ) (u₀ : Eu d → ℝ) (hn : ∀ n, InNN Ω N (u n))
    (hconv : TendstoL1loc Ω u u₀) (hu₀ : W11loc Ω u₀) : InNN Ω N u₀ := by
  sorry

/-- **Theorem 1.1 (second part).** `p ∈ [1,∞]`, `q` conjugate exponent. -/
theorem theorem_1_1_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (Eu d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p q : ENNReal)
    (hpq : p.HolderConjugate q)
    (u : ℕ → Eu d → ℝ) (g : ℕ → Eu d → Eu d) (u₀ : Eu d → ℝ) (g₀ : Eu d → Eu d)
    (hn : ∀ n, InNN Ω N (u n)) (hgn : ∀ n, HasWeakGrad Ω (u n) (g n)) (hg₀ : HasWeakGrad Ω u₀ g₀)
    (hw : WeakConvW1p Ω q u g u₀ g₀) : InNN Ω N u₀ := by
  sorry

/-! ## §6 -/

/-- Networks lie in W^{1,p}(Ω) for every p (bounded Ω): they are Lipschitz. -/
lemma NN_mem_W1p {d N : ℕ} (Ω : Set (Eu d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (P : NetParams d N) : ∃ g, HasWeakGrad Ω P.eval g ∧ ∃ M, ∀ x, ‖g x‖ ≤ M := by
  sorry

/-- Corollary 6.1. `E : (functions) → EReal`, never `⊥`. -/
theorem cor_6_1 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (Eu d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p q : ENNReal)
    (hpq : p.HolderConjugate q) (hp : 1 < p) (E : (Eu d → ℝ) → EReal) (hE : ∀ u, E u ≠ ⊥)
    (coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u g, HasWeakGrad Ω u g → E u ≤ M →
        eLpNorm u p (volume.restrict Ω) + eLpNorm (fun x => ‖g x‖) p (volume.restrict Ω)
          ≤ ENNReal.ofReal R)
    (lsc : ∀ u g u₀ g₀, (∀ n, HasWeakGrad Ω (u n) (g n)) → HasWeakGrad Ω u₀ g₀ →
        WeakConvW1p Ω q u g u₀ g₀ → E u₀ ≤ liminf (fun n => E (u n)) atTop)
    (hfin : ∃ v, InNN Ω N v ∧ E v ≠ ⊤) :
    ∃ v, InNN Ω N v ∧ ∀ w, InNN Ω N w → E v ≤ E w := by
  sorry

/-- Corollary 6.2. -/
theorem cor_6_2 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (Eu d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (φ : Eu d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hφl : LocallyLipschitzOn Ω φ)
    (u : ℕ → Eu d → ℝ) (u₀ : Eu d → ℝ)
    (hn : ∀ n, ∃ v, InNN Ω N v ∧ u n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : TendstoL1loc Ω u u₀) (hu₀ : W11loc Ω u₀) :
    ∃ v, InNN Ω N v ∧ u₀ =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

end ShallowReLU
