import Mathlib
open MeasureTheory Filter Topology
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- affine function from a pair (v,q) -/
def aff {d} (p : E d × ℝ) (x : E d) : ℝ := inner ℝ p.1 x + p.2
/-- z_θ -/
def z {d} (θ : E d × ℝ) : E d → ℝ := aff θ

/-- the network (1.1) -/
def netFun {d N} (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- N_N: a.e.-classes on Ω agreeing with a network with ≤ N neurons (unit weights). -/
def IsNet {d} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
    ∀ᵐ x ∂(volume.restrict Ω), u x = netFun a w b c x

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- g is a weak gradient of u on the open set U (test functions: C^∞_c(U)). -/
def HasWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  IntegrableOn u U ∧ IntegrableOn g U ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, inner ℝ (g x) v * φ x

/-- W^{1,1}(U) -/
def InW11 {d} (U : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad U u g

/-- W^{1,1}_loc(Ω): in W^{1,1}(B) for every ball with closure in Ω -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∀ (x : E d) (r : ℝ), Metric.closedBall x r ⊆ Ω → InW11 (Metric.ball x r) u

/-- Weak convergence in W^{1,p}(Ω), 1 ≤ p < ∞, via the embedding u ↦ (u,∇u) into L^p × (L^p)^d. -/
def WeakW1p {d} (Ω : Set (E d)) (p : ENNReal) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∃ (g : ℕ → E d → E d) (h : E d → E d),
   (∀ n, HasWeakGrad Ω (u n) (g n)) ∧ HasWeakGrad Ω v h ∧
   (∀ n, MemLp (u n) p (volume.restrict Ω) ∧ MemLp (g n) p (volume.restrict Ω)) ∧
   ∀ q : ENNReal, p.HolderConjugate q → 
    (∀ f : E d → ℝ, MemLp f q (volume.restrict Ω) →
       Tendsto (fun n => ∫ x in Ω, u n x * f x) atTop (𝓝 (∫ x in Ω, v x * f x))) ∧
    (∀ G : E d → E d, MemLp G q (volume.restrict Ω) →
       Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (G x)) atTop (𝓝 (∫ x in Ω, inner ℝ (h x) (G x))))

/-! ### Standard results used as axioms -/

/-- Rellich–Kondrachov on a ball, in the form: weak W^{1,1}(B) convergence ⇒ strong L¹(B). -/
axiom rellich_ball {d} (x : E d) (r : ℝ) (u : ℕ → E d → ℝ) (v : E d → ℝ)
  (h : WeakW1p (Metric.ball x r) 1 u v) :
  Tendsto (fun n => ∫⁻ y in Metric.ball x r, ‖u n y - v y‖ₑ) atTop (𝓝 0)

-- Lemma 2.2 needs: ∫_{z>0} ∂_w(qφ) = -∫_H qφ (Fubini along w); can be bypassed, see plan.

/-! ### Section 2 -/

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff ℓ₀ x := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {d} (B : Set (E d)) (x₀ : E d) (r : ℝ) (hB : B = Metric.ball x₀ r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hmeet : ∃ x ∈ B, z θ x = 0) (q : E d × ℝ)
    (hW : InW11 B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := sorry

/-- (2.2): on bounded Ω an affine function is a network with ≤ 1 neuron. -/
theorem affine_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (p : E d × ℝ) :
    ∃ (a b c : ℝ) (w : E d), ‖w‖ = 1 ∧ ∀ x ∈ Ω, aff p x = a * relu (inner ℝ w x + b) + c := sorry

/-! ### Section 3: sorting neurons -/

/-- Data of the network sequence u_n. -/
structure Params (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  w : ℕ → Fin N → E d
  b : ℕ → Fin N → ℝ
  c : ℕ → ℝ
  unit : ∀ n i, ‖w n i‖ = 1

def Params.fn {d N} (P : Params d N) (n : ℕ) : E d → ℝ := netFun (P.a n) (P.w n) (P.b n) (P.c n)

/-- Output of Prop 3.1 (after passing to a subsequence φ). -/
structure Clustering {d N} (Ω : Set (E d)) (P : Params d N) (φ : ℕ → ℕ) where
  L : ℕ
  L_le : L ≤ N
  cl : Fin N → Option (Fin L)           -- none: neuron absorbed into ℓ_n
  θ : Fin L → E d × ℝ                   -- limit parameters θ^{(k)}
  ε : Fin N → ℝ                         -- sign flips (±1), independent of n
  ε_sign : ∀ i, ε i = 1 ∨ ε i = -1
  ℓ : ℕ → E d × ℝ                       -- affine remainder
  θ_unit : ∀ k, ‖(θ k).1‖ = 1
  nonempty : ∀ k, ∃ i, cl i = some k
  distinct : ∀ k j, k ≠ j → (θ k ≠ θ j ∧ θ k ≠ -θ j)   -- H_k ≠ H_j
  conv : ∀ i k, cl i = some k →
    Tendsto (fun n => ε i • (P.w (φ n) i, P.b (φ n) i)) atTop (𝓝 (θ k))
  decomp : ∀ n, ∀ x ∈ Ω, P.fn (φ n) x =
    ∑ k, ∑ i ∈ Finset.univ.filter (fun i => cl i = some k),
        P.a (φ n) i * relu (inner ℝ (ε i • P.w (φ n) i) x + ε i * P.b (φ n) i) + aff (ℓ n) x

/-- K = {k : H_k ∩ Ω ≠ ∅} -/
def Clustering.K {d N} {Ω : Set (E d)} {P : Params d N} {φ} (C : Clustering Ω P φ) : Finset (Fin C.L) :=
  open Classical in Finset.univ.filter (fun k => ∃ x ∈ Ω, z (C.θ k) x = 0)

/-- v_{k,n} -/
def Clustering.v {d N} {Ω : Set (E d)} {P : Params d N} {φ} (C : Clustering Ω P φ)
    (k : Fin C.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => C.cl i = some k),
        P.a (φ n) i * relu (inner ℝ (C.ε i • P.w (φ n) i) x + C.ε i * P.b (φ n) i)

/-- Proposition 3.1 -/
theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (P : Params d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (C : Clustering Ω P φ),
      (∀ k, k ∉ C.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0) ∧
      (C.K.card = N → ∀ n, ∃ c, ∀ x, aff (C.ℓ n) x = c) := sorry
-- NB: Prop 3.1 for a *given* subsequence of an already-extracted sequence: state it for arbitrary P
-- and compose subsequences with `Filter.Tendsto.comp`/`StrictMono`.

/-! ### Section 4 -/

/-- P_{k,n} = Σ a_{i,n} z_{i,n}  (as a pair) -/
def Clustering.Pk {d N} {Ω : Set (E d)} {P : Params d N} {φ} (C : Clustering Ω P φ)
    (k : Fin C.L) (n : ℕ) : E d × ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => C.cl i = some k),
     P.a (φ n) i • (C.ε i • (P.w (φ n) i, P.b (φ n) i))

/-- Proposition 4.1 -/
theorem prop_4_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (P : Params d N) {φ} (u : E d → ℝ)
    (hu : InW11loc Ω u) (hconv : TendstoL1loc Ω (fun n => P.fn (φ n)) u)
    (C : Clustering Ω P φ) (k : Fin C.L) (hk : k ∈ C.K) :
    ∃ A : ℝ, Tendsto (fun n => C.Pk k n) atTop (𝓝 (A • C.θ k)) := sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (P : Params d N) {φ}
    (u : E d → ℝ) (hu : InW11loc Ω u) (hconv : TendstoL1loc Ω (fun n => P.fn (φ n)) u)
    (C : Clustering Ω P φ)
    (hv0 : ∀ k, k ∉ C.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0)
    (A : Fin C.L → ℝ) (hA : ∀ k ∈ C.K, Tendsto (fun n => C.Pk k n) atTop (𝓝 (A k • C.θ k))) :
    ∃ ℓ₀ : E d × ℝ, Tendsto C.ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ C.K, A k * relu (z (C.θ k) x) + aff ℓ₀ x := sorry

/-- Theorem 1.1, first part -/
theorem theorem_1_1 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (u : ℕ → E d → ℝ) (hn : ∀ n, IsNet Ω N (u n)) (v : E d → ℝ)
    (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) : IsNet Ω N v := sorry

/-- Theorem 1.1, second part (p < ∞). -/
theorem theorem_1_1_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (p : ENNReal) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (u : ℕ → E d → ℝ) (hn : ∀ n, IsNet Ω N (u n)) (v : E d → ℝ)
    (hw : WeakW1p Ω p u v) : IsNet Ω N v := sorry

/-- Corollary 6.2 -/
theorem corollary_6_2 {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (φ : E d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφ : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K : NNReal, LipschitzOnWith K φ U)
    (u : ℕ → E d → ℝ) (hn : ∀ n, ∃ v, IsNet Ω N v ∧ ∀ x ∈ Ω, u n x = φ x * v x)
    (v : E d → ℝ) (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) :
    ∃ w, IsNet Ω N w ∧ ∀ᵐ x ∂(volume.restrict Ω), v x = φ x * w x := sorry

end ShallowReLU
