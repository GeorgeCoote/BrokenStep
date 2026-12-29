import Mathlib
open MeasureTheory Set Filter Topology

noncomputable section
open Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- z_θ(x) = w·x + b -/
def z {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b

/-- network with parameters (a,w,b,c): ∑ aᵢ σ(wᵢ·x+bᵢ) + c -/
def net {d N} (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (w i) (b i) x) + c

/-- 𝒩_N(Ω): a.e. on Ω equal to a network with ≤ N unit-weight neurons. -/
def IsNet {d} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ),
    (∀ i, ‖w i‖ = 1) ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = net a w b c x

/-- affine functions, as a (d+1)-dimensional space -/
def affine {d} (v : E d) (q : ℝ) : E d → ℝ := fun x => inner ℝ v x + q

/-- u ∈ W^{1,1}_loc(Ω), via weak gradient g (Mathlib has no Sobolev spaces). -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ e : E d, ∫ x in Ω, u x * fderiv ℝ φ x e = - ∫ x in Ω, inner ℝ (g x) e * φ x

def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- L¹_loc convergence -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, ‖u n x - v x‖) atTop (𝓝 0)

/-! ### Preliminaries -/

/-- (2.2): an affine function costs at most one neuron on bounded Ω. -/
theorem affine_is_net {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (hd : 1 ≤ d)
    (v : E d) (q : ℝ) : IsNet Ω 1 (affine v q) := sorry

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (v : ℕ → E d) (q : ℕ → ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖affine (v n) (q n) x - g x‖) atTop (𝓝 0)) :
    ∃ (v₀ : E d) (q₀ : ℝ), Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = affine v₀ q₀ x := sorry

/-- Lemma 2.2: q·1_{z_θ>0} ∈ W^{1,1}(B) ⇒ q = A z_θ. -/
theorem lemma_2_2 {d} (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
    (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (hH : ∃ x ∈ B, z w b x = 0)
    (v : E d) (q : ℝ)
    (hW : InW11loc B (fun x => if 0 < z w b x then affine v q x else 0))  -- W^{1,1}(B) in fact
    : ∃ A : ℝ, ∀ x, affine v q x = A * z w b x := sorry

/-! ### Section 3 : clusters -/

/-- Output of Proposition 3.1 (after passing to a subsequence φ). -/
structure Clustering {d} (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  L : ℕ
  hL : L ≤ N
  cls : Fin N → Option (Fin L)             -- cluster of neuron i (none: absorbed in ℓₙ)
  a : ℕ → Fin N → ℝ
  w : ℕ → Fin N → E d
  b : ℕ → Fin N → ℝ
  hw : ∀ n i, ‖w n i‖ = 1
  wθ : Fin L → E d
  bθ : Fin L → ℝ
  ℓv : ℕ → E d
  ℓq : ℕ → ℝ
  decomp : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), u n x =
      ∑ i with (cls i).isSome, a n i * relu (z (w n i) (b n i) x) + affine (ℓv n) (ℓq n) x
  conv : ∀ i k, cls i = some k → Tendsto (fun n => (w n i, b n i)) atTop (𝓝 (wθ k, bθ k))
  distinct : ∀ k k', k ≠ k' → ∀ s : ℝ, s = 1 ∨ s = -1 →  ¬ (wθ k' = s • wθ k ∧ bθ k' = s * bθ k)
  nonempty : ∀ k, ∃ i, cls i = some k

def Clustering.K {d Ω N u} (C : Clustering (d := d) Ω N u) : Set (Fin C.L) :=
  {k | ∃ x ∈ Ω, z (C.wθ k) (C.bθ k) x = 0}

def Clustering.v {d Ω N u} (C : Clustering (d := d) Ω N u) (k : Fin C.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i with C.cls i = some k, C.a n i * relu (z (C.w n i) (C.b n i) x)

def Clustering.P {d Ω N u} (C : Clustering (d := d) Ω N u) (k : Fin C.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i with C.cls i = some k, C.a n i * z (C.w n i) (C.b n i) x

/-- Proposition 3.1 (existence, after a subsequence) -/
theorem prop_3_1 {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (N : ℕ) (u : ℕ → E d → ℝ) (hu : ∀ n, IsNet Ω N (u n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : Clustering Ω N (u ∘ φ),
      (∀ k ∉ C.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0) ∧   -- (i)
      (C.K.ncard = N → ∀ n, ∃ c, ∀ x, affine (C.ℓv n) (C.ℓq n) x = c)                -- (ii)
    := sorry

/-! ### Section 4 -/

/-- Proposition 4.1 -/
theorem prop_4_1 {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (N : ℕ) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (hconv : TendstoL1loc Ω u u₀)
    (hW : InW11loc Ω u₀) (C : Clustering Ω N u) (k : Fin C.L) (hk : k ∈ C.K) :
    ∃ A : ℝ, ∀ R : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∀ x, ‖x‖ ≤ R → |C.P k n x - A * z (C.wθ k) (C.bθ k) x| ≤ ε n := sorry

/-! ### Section 5 -/

/-- Corrected (5.2): uniform convergence away from the hyperplanes only. -/
theorem cluster_converges_off_hyperplanes {d} (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ)
    (C : Clustering Ω N u) (k : Fin C.L) (A : ℝ)
    (hP : Tendsto (fun n => sSup ((fun x => |C.P k n x - A * z (C.wθ k) (C.bθ k) x|) '' (Metric.closedBall 0 1))) atTop (𝓝 0))
    (D : Set (E d)) (hD : IsCompact D) (hDz : ∀ x ∈ D, z (C.wθ k) (C.bθ k) x ≠ 0) :
    TendstoUniformlyOn (fun n x => C.v k n x) (fun x => A * relu (z (C.wθ k) (C.bθ k) x)) atTop D := sorry

/-- Proposition 5.1 -/
theorem prop_5_1 {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (N : ℕ) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (hconv : TendstoL1loc Ω u u₀)
    (hW : InW11loc Ω u₀) (C : Clustering Ω N u) :
    ∃ (A : Fin C.L → ℝ) (ℓv : E d) (ℓq : ℝ),
      Tendsto C.ℓv atTop (𝓝 ℓv) ∧ Tendsto C.ℓq atTop (𝓝 ℓq) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u₀ x =
        ∑ k ∈ Finset.univ.filter (· ∈ C.K), A k * relu (z (C.wθ k) (C.bθ k) x) + affine ℓv ℓq x := sorry

/-- Theorem 1.1, first statement -/
theorem main {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (hd : 1 ≤ d) (N : ℕ) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (hu : ∀ n, IsNet Ω N (u n)) (hconv : TendstoL1loc Ω u u₀) (hW : InW11loc Ω u₀) :
    IsNet Ω N u₀ := sorry

/-! ### Second statement: Rellich as axiom -/

/-- Standard: Rellich–Kondrachov for W^{1,1}(ball) ↪ L¹(ball) compact (not in Mathlib). -/
axiom rellich_ball {d} (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (C : ℝ)
    (hg : ∀ n, HasWeakGrad B (f n) (g n))
    (hC : ∀ n, ∫ x in B, ‖f n x‖ + ∫ x in B, ‖g n x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f₀ : E d → ℝ, Integrable f₀ (volume.restrict B) ∧
      Tendsto (fun n => ∫ x in B, ‖f (φ n) x - f₀ x‖) atTop (𝓝 0)

/-- Hypothesis packaging "u_ₙ ⇀ u in W^{1,p}(Ω) (weak-* if p=∞)": bounded + convergence in 𝒟'. -/
def WeaklyConvW1p {d} (Ω : Set (E d)) (p : ENNReal) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u₀ : E d → ℝ) (g₀ : E d → E d) : Prop :=
  (∃ C, ∀ n, (eLpNorm (u n) p (volume.restrict Ω)).toReal + (eLpNorm (fun x => ‖g n x‖) p (volume.restrict Ω)).toReal ≤ C) ∧
  (∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
     Tendsto (fun n => ∫ x in Ω, u n x * φ x) atTop (𝓝 (∫ x in Ω, u₀ x * φ x))) ∧
  (∀ n, HasWeakGrad Ω (u n) (g n)) ∧ HasWeakGrad Ω u₀ g₀

theorem main_weak {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (hd : 1 ≤ d) (N : ℕ) (p : ENNReal) (hp : 1 ≤ p) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u₀ : E d → ℝ) (g₀ : E d → E d) (hu : ∀ n, IsNet Ω N (u n))
    (hw : WeaklyConvW1p Ω p u g u₀ g₀) : IsNet Ω N u₀ := sorry

/-! ### Corollaries -/
theorem cor_6_2 {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (hd : 1 ≤ d) (N : ℕ) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hlip : LocallyLipschitzOn Ω φ)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (hu : ∀ n, ∃ v, IsNet Ω N v ∧ ∀ᵐ x ∂(volume.restrict Ω), u n x = φ x * v x)
    (hconv : TendstoL1loc Ω u u₀) (hW : InW11loc Ω u₀) :
    ∃ v, IsNet Ω N v ∧ ∀ᵐ x ∂(volume.restrict Ω), u₀ x = φ x * v x := sorry

end ShallowReLU
