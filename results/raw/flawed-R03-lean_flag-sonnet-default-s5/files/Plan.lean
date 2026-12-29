import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- hyperplane parameter θ=(w,b) -/
abbrev Param (d : ℕ) := E d × ℝ
def Param.z {d} (θ : Param d) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def Param.H {d} (θ : Param d) : Set (E d) := {x | θ.z x = 0}
def Param.IsUnit {d} (θ : Param d) : Prop := ‖θ.1‖ = 1

/-- affine function x ↦ v·x+q, coded by (v,q) ∈ A := E × ℝ -/
def aff {d} (ℓ : E d × ℝ) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- a network of width N, as an explicit function -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ
  unit : ∀ i, (θ i).IsUnit
def Net.eval {d N} (f : Net d N) (x : E d) : ℝ := ∑ i, f.a i * relu ((f.θ i).z x) + f.c

/-- (1.1): N_N(Ω), modulo a.e. equality, as in the paper -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ f : Net d N, u =ᵐ[volume.restrict Ω] f.eval}

/-! ### Sobolev notions (not in Mathlib) -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x
def W11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ ∃ g, LocallyIntegrableOn g Ω volume ∧ HasWeakGrad Ω u g
def L1locConv {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, ‖un n x - u x‖) atTop (𝓝 0)

/-! ### Section 2 -/
/-- Lemma 2.1 -/
theorem lemma_2_1 {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖aff (ℓ n) x - g x‖) atTop (𝓝 0)) :
    ∃ L : E d × ℝ, Tendsto ℓ atTop (𝓝 L) ∧ g =ᵐ[volume.restrict K] aff L := sorry

/-- Lemma 2.2 (W^{1,1}(B) hypothesis: u has an integrable weak gradient on the ball). -/
theorem lemma_2_2 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (θ : Param d) (hθ : θ.IsUnit) (hH : (θ.H ∩ B).Nonempty) (q : E d × ℝ)
    (hW : ∃ g, IntegrableOn g B volume ∧
      HasWeakGrad B (fun x => aff q x * (if 0 < θ.z x then 1 else 0)) g)
    (hI : IntegrableOn (fun x => aff q x * (if 0 < θ.z x then 1 else 0)) B volume) :
    ∃ A : ℝ, ∀ x, aff q x = A * θ.z x := sorry

/-- (2.2): an affine function on bounded Ω costs ≤ 1 neuron -/
theorem affine_one_neuron {d} {Ω : Set (E d)} (ℓ : E d × ℝ) (ρ : ℝ) (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (hv : ℓ.1 ≠ 0) : ∀ x ∈ Ω, aff ℓ x =
      ‖ℓ.1‖ * relu (Param.z (‖ℓ.1‖⁻¹ • ℓ.1, ρ) x) + (ℓ.2 - ‖ℓ.1‖ * ρ) := sorry
-- (precise form: ℓ.1 = 0 → constant; else (2.2) with ρ = sup‖x‖.)

/-! ### Section 3 -/
/-- data of u_n = ∑ a_{i,n} σ(z_{i,n}) + c_n -/
abbrev Seq (d N : ℕ) := ℕ → Net d N

/-- Proposition 3.1.  `κ i = some k` : neuron i lies in cluster C_k; `none` : neuron is
absorbed into ℓ_n.  `ε i = ±1` records the sign flip (it is independent of n). -/
theorem prop_3_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (f : Seq d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (κ : Fin N → Option (Fin L))
      (ε : Fin N → ℝ) (θ : Fin L → Param d) (ℓ : ℕ → E d × ℝ),
      (∀ k, (θ k).IsUnit) ∧ (∀ k l, k ≠ l → θ k ≠ θ l ∧ θ k ≠ (-(θ l).1, -(θ l).2)) ∧
      (∀ k, ∃ i, κ i = some k) ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i k, κ i = some k →
          Tendsto (fun n => (ε i • (f (φ n)).θ i).1) atTop (𝓝 (θ k).1) ∧
          Tendsto (fun n => (ε i • (f (φ n)).θ i).2) atTop (𝓝 (θ k).2)) ∧
      (∀ n x, x ∈ Ω → (f (φ n)).eval x =
          ∑ k, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
             (f (φ n)).a i * relu ((ε i • (f (φ n)).θ i).z x) + aff (ℓ n) x) ∧
      -- (i) clusters whose limit hyperplane misses Ω vanish locally uniformly
      (∀ k, (θ k).H ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
             (f (φ n)).a i * relu ((ε i • (f (φ n)).θ i).z x) = 0) ∧
      -- (ii)
      (Set.ncard {k | ((θ k).H ∩ Ω).Nonempty} = N → ∀ n, (ℓ n).1 = 0) := sorry

/-! ### Section 4–5 (statements in the notation of Prop 3.1, abbreviated) -/
/- Prop 4.1: P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} → A_k z_k in A. -/
-- ∃ A, Tendsto (fun n => (∑ i∈C k, a i n • (ε i • θ i n)))  (𝓝 (A • θ k))   [as (v,q) ∈ E×ℝ]

/- Prop 5.1 (the form that is actually provable; see the remarks on (5.2)):
for every x₀ ∈ Ω off all pairwise intersections H_j ∩ H_k there is a ball B ∋ x₀ with
v_{k,n} → A_k σ(z_k) in L¹(B) for every k. -/
-- theorem prop_5_1_local ...

/-- Theorem 1.1 -/
theorem theorem_1_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : E d → ℝ)
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u) : u ∈ NN Ω N := sorry

/-- Rellich–Kondrachov (W^{1,1}(B) ↪↪ L¹(B)), standard, not in Mathlib -/
axiom rellich_ball {d} (c : E d) (r : ℝ) (v : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hv : ∀ n, HasWeakGrad (Metric.ball c r) (v n) (g n))
    (hbd : ∃ C, ∀ n, ∫ x in Metric.ball c r, (‖v n x‖ + ‖g n x‖) ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : E d → ℝ), StrictMono φ ∧
      Tendsto (fun n => ∫ x in Metric.ball c r, ‖v (φ n) x - w x‖) atTop (𝓝 0)

end ShallowReLU
