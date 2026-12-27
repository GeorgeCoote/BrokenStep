import Mathlib
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open Classical

namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- θ = (w,b) with |w| = 1 -/
structure Neuron (d : ℕ) where
  w : E d
  b : ℝ
  hw : ‖w‖ = 1

namespace Neuron
variable {d : ℕ}
noncomputable def z (θ : Neuron d) (x : E d) : ℝ := inner ℝ (θ.w) (x) + θ.b
def H (θ : Neuron d) : Set (E d) := {x | θ.z x = 0}
def neg (θ : Neuron d) : Neuron d := ⟨-θ.w, -θ.b, by simpa using θ.hw⟩
/-- (2.1) -/
lemma relu_neg (θ : Neuron d) (a x) :
    a * relu (θ.z x) = a * relu (θ.neg.z x) + a * θ.z x := sorry
end Neuron

variable {d : ℕ}

/-- Affine functions: A ≃ E d × ℝ (dimension d+1), with its product topology. -/
abbrev Aff (d : ℕ) := E d × ℝ
noncomputable def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := inner ℝ (ℓ.1) (x) + ℓ.2

/-- a network with parameters (a,θ,c) -/
noncomputable def net {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Neuron d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu ((θ i).z x) + c

/-- N_N : classes of functions a.e. on Ω equal to a network (1.1). -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Neuron d) (c : ℝ),
      u =ᵐ[volume.restrict Ω] net a θ c}

/-- u_n → u in L¹_loc(Ω) -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)

/-- weak gradient g of u on Ω (test functions C_c^∞(Ω)) -/
def HasWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, φ x * inner ℝ (g x) (v)

/-- u ∈ W^{1,1}_loc(Ω) -/
def InW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- u ∈ W^{1,1}(B) -/
def InW11 (B : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad B u g ∧ Integrable u (volume.restrict B) ∧ Integrable g (volume.restrict B)

/-! ### Standard results not in Mathlib (axioms) -/

/-- Rellich–Kondrachov for W^{1,1}(B), B a ball: bounded ⇒ L¹-precompact. -/
axiom rellich_W11_ball (B : Set (E d)) (hB : ∃ x r, B = ball x r) (u : ℕ → E d → ℝ)
    (g : ℕ → E d → E d) (hg : ∀ n, HasWeakGrad B (u n) (g n)) (M : ℝ)
    (hM : ∀ n, ∫ x in B, (|u n x| + ‖g n x‖) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧
      Tendsto (fun n => eLpNorm (u (φ n) - v) 1 (volume.restrict B)) atTop (𝓝 0)

/-- Product rule: W^{1,1}_loc · locally Lipschitz ⊂ W^{1,1}_loc (used in Cor. 6.2). -/
axiom W11loc_mul_locLipschitz (Ω : Set (E d)) (hΩ : IsOpen Ω) (u f : E d → ℝ)
    (hu : InW11loc Ω u) (hf : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K f U) :
    InW11loc Ω (fun x => f x * u x)

/-! ### Section 2 -/

/-- (2.2): an affine function costs ≤ 1 neuron on Ω. -/
lemma affine_mem_NN1 {Ω : Set (E d)} (hbd : Bornology.IsBounded Ω) (ℓ : Aff d) :
    (fun x => ℓ.eval x) ∈ NN Ω 1 := sorry

/-- Lemma 2.1 -/
lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm ((fun x => (ℓ n).eval x) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] fun x => ℓ₀.eval x := sorry

/-- Lemma 2.2 -/
lemma lemma_2_2 {x₀ : E d} {r : ℝ} (θ : Neuron d) (hH : (ball x₀ r ∩ θ.H).Nonempty)
    (q : Aff d)
    (hW : InW11 (ball x₀ r) (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, q = (A • θ.w, A * θ.b) := sorry

/-! ### Section 3 -/

/-- Proposition 3.1 (cluster decomposition).  `κ i = some k` : neuron i lies in cluster C_k,
`none`: neuron never kinks in Ω (absorbed in ℓ_n). Sign flips θ' n i = ±θ (φ n) i. -/
theorem prop_3_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ}
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Neuron d) (c : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (_ : L ≤ N) (κ : Fin N → Option (Fin L))
      (θ' : ℕ → Fin N → Neuron d) (θbar : Fin L → Neuron d) (ℓ : ℕ → Aff d),
      (∀ k, ∃ i, κ i = some k) ∧                                   -- classes non-empty
      (∀ k k', k ≠ k' → (θbar k).H ≠ (θbar k').H) ∧               -- distinct hyperplanes
      (∀ n i, θ' n i = θ (φ n) i ∨ θ' n i = (θ (φ n) i).neg) ∧
      (∀ i k, κ i = some k → Tendsto (fun n => (θ' n i).w) atTop (𝓝 (θbar k).w) ∧
         Tendsto (fun n => (θ' n i).b) atTop (𝓝 (θbar k).b)) ∧
      (∀ n, ∀ x ∈ Ω, net (a (φ n)) (θ (φ n)) (c (φ n)) x =
          ∑ i, (if κ i = none then 0 else a (φ n) i * relu ((θ' n i).z x)) + (ℓ n).eval x) ∧
      -- (i)
      (∀ k, (θbar k).H ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ i, κ i = some k →
          ∀ x ∈ D, relu ((θ' n i).z x) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k => ((θbar k).H ∩ Ω).Nonempty)).card = N →
          ∀ n, (ℓ n).1 = 0) := sorry

/-! ### Section 4 -/

/-- P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} -/
noncomputable def P {N L : ℕ} (κ : Fin N → Option (Fin L)) (a : Fin N → ℝ)
    (θ : Fin N → Neuron d) (k : Fin L) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), (a i • (θ i).w, a i * (θ i).b)

/-- Proposition 4.1: for k ∈ K (hyperplane meets Ω), P_{k,n} → A_k z_k in A. -/
theorem prop_4_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) {N L : ℕ}
    (u : E d → ℝ) (hu : InW11loc Ω u) (un : ℕ → E d → ℝ) (hun : TendstoL1loc Ω un u)
    (a : ℕ → Fin N → ℝ) (κ : Fin N → Option (Fin L)) (θ' : ℕ → Fin N → Neuron d)
    (θbar : Fin L → Neuron d) (ℓ : ℕ → Aff d)
    -- hypotheses = conclusions of prop_3_1 (bundled as a structure `Sorted` in the real file)
    (k : Fin L) (hk : ((θbar k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => P κ (a n) (θ' n) k) atTop
      (𝓝 (A • (θbar k).w, A * (θbar k).b)) := sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 : True := sorry -- ℓ_n → ℓ and u = ∑_{k∈K} A_k σ(z_k) + ℓ a.e.

/-- **Theorem 1.1** -/
theorem main_theorem {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (u : E d → ℝ) (un : ℕ → E d → ℝ) (hn : ∀ n, un n ∈ NN Ω N)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) : u ∈ NN Ω N := sorry

/-- weak W^{1,p} convergence: (u_n, ∇u_n) → (u, g) weakly in L^p × L^p -/
def WeakW1p (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → Lp ℝ p (volume.restrict Ω))
    (gn : ℕ → Lp (E d) p (volume.restrict Ω)) : Prop := sorry

theorem main_theorem_weak : True := sorry -- second statement: Rellich on balls + main_theorem

/-! ### Section 6 -/

/-- Corollary 6.1 (abstract form) -/
theorem cor_6_1 : True := sorry
/-- Corollary 6.2 -/
theorem cor_6_2 {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (φ : E d → ℝ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφ : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K φ U)
    (u : E d → ℝ) (un : ℕ → E d → ℝ)
    (hn : ∀ n, ∃ v ∈ NN Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := sorry

end ShallowReLU
