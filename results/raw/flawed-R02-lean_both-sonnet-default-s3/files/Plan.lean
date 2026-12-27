import Mathlib
open MeasureTheory Set Metric Filter Topology
noncomputable section
open scoped Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- a network of width ≤ N, as a function on all of ℝ^d (formula (1.1)) -/
def IsNet {d : ℕ} (N : ℕ) (g : E d → ℝ) : Prop :=
  ∃ (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
    ∀ x, g x = ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- `NN Ω N`: classes in L¹loc(Ω) that agree a.e. on Ω with a network -/
def NN {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {f | ∃ g, IsNet N g ∧ f =ᵐ[volume.restrict Ω] g}

/-- `g` is the weak gradient of `u` on Ω (test functions: C^∞_c(Ω)) -/
def IsWeakGrad {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

def W11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧ IsWeakGrad Ω u g

def W11 {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : E d → E d, IntegrableOn g Ω ∧ IsWeakGrad Ω u g

/-- affine functions, parametrised by coefficients (v,q) -/
def aff {d : ℕ} (p : E d × ℝ) : E d → ℝ := fun x => inner ℝ p.1 x + p.2
def z {d : ℕ} (θ : E d × ℝ) : E d → ℝ := fun x => inner ℝ θ.1 x + θ.2
def Hyp {d : ℕ} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- (2.1) -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right]

/-- (2.2) an affine function costs one neuron on Ω ⊂ closedBall 0 ρ -/
lemma affine_one_neuron {d : ℕ} {Ω : Set (E d)} {ρ : ℝ} (hΩ : Ω ⊆ closedBall 0 ρ)
    (v : E d) (hv : v ≠ 0) (q : ℝ) :
    ∀ x ∈ Ω, inner ℝ v x + q =
      ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (p : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |aff (p n) x - g x|) atTop (𝓝 0)) :
    ∃ pLim : E d × ℝ, Tendsto p atTop (𝓝 pLim) ∧ g =ᵐ[volume.restrict K] aff pLim := by
  sorry

/-- Lemma 2.2 -/
lemma half_space_W11 {d : ℕ} {B : Set (E d)} {x₀ : E d} {r : ℝ} (hB : B = ball x₀ r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hmeet : (Hyp θ ∩ B).Nonempty) (q : E d × ℝ)
    (hW : W11 B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, aff q = fun x => A * z θ x := by
  sorry

/-! ### Section 3 -/

/-- the data of Proposition 3.1 -/
structure Sorting {d : ℕ} (N : ℕ) (Ω : Set (E d)) (a : Fin N → ℕ → ℝ) (θ : Fin N → ℕ → E d × ℝ)
    (c : ℕ → ℝ) (L : ℕ) where
  C : Fin L → Finset (Fin N)
  θlim : Fin L → E d × ℝ
  aff0 : ℕ → E d × ℝ                          -- coefficients of the affine part
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θ' : Fin N → ℕ → E d × ℝ                  -- parameters after sign changes
  hyp_ne : ∀ k k', k ≠ k' → Hyp (θlim k) ≠ Hyp (θlim k')
  conv : ∀ k, ∀ i ∈ C k, Tendsto (θ' i) atTop (𝓝 (θlim k))
  decomp : ∀ n, ∀ x ∈ Ω, ∑ i, a i n * relu (z (θ i n) x) + c n =
      ∑ k, ∑ i ∈ C k, a i n * relu (z (θ' i n) x) + aff (aff0 n) x

/-- Proposition 3.1, existence part -/
theorem sorting_exists {d N : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω)
    (a : Fin N → ℕ → ℝ) (θ : Fin N → ℕ → E d × ℝ) (hθ : ∀ i n, ‖(θ i n).1‖ = 1) (c : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (L : ℕ) (S : Sorting N Ω (fun i n => a i (φ n))
        (fun i n => θ i (φ n)) (fun n => c (φ n)) L),
      (∀ k, ‖(S.θlim k).1‖ = 1) ∧
      -- (i) clusters whose limit hyperplane misses Ω die on compacts
      (∀ k, Hyp (S.θlim k) ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D →
        ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ S.C k, a i (φ n) * relu (z (S.θ' i n) x) = 0) ∧
      -- (ii) if N clusters meet Ω then ℓ_n is constant
      ((Finset.univ.filter (fun k => (Hyp (S.θlim k) ∩ Ω).Nonempty)).card = N →
        ∀ n, (S.aff0 n).1 = 0) := by
  sorry

/-! ### Sections 4–5 -/

/-- `P_{k,n}` -/
def Pk {d N : ℕ} (a : Fin N → ℕ → ℝ) (θ' : Fin N → ℕ → E d × ℝ) (C : Finset (Fin N)) (n : ℕ) :
    E d × ℝ := ∑ i ∈ C, a i n • (((θ' i n).1, (θ' i n).2))

/-- Proposition 4.1 -/
theorem cluster_affine {d N L : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {a : Fin N → ℕ → ℝ} {θ : Fin N → ℕ → E d × ℝ} {c : ℕ → ℝ}
    (S : Sorting N Ω a θ c L) (u : E d → ℝ) (hu : W11loc Ω u)
    (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D,
       |(∑ i, a i n * relu (z (θ i n) x) + c n) - u x|) atTop (𝓝 0))
    (k : Fin L) (hk : (Hyp (S.θlim k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (Pk a S.θ' (S.C k)) atTop (𝓝 (A • S.θlim k)) := by
  sorry

/-- Proposition 5.1 -/
theorem limit_representation {d N L : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {a : Fin N → ℕ → ℝ} {θ : Fin N → ℕ → E d × ℝ} {c : ℕ → ℝ}
    (S : Sorting N Ω a θ c L) (u : E d → ℝ) (hu : W11loc Ω u)
    (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D,
       |(∑ i, a i n * relu (z (θ i n) x) + c n) - u x|) atTop (𝓝 0)) :
    ∃ (A : Fin L → ℝ) (ℓ₀ : E d × ℝ), Tendsto S.aff0 atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ Finset.univ.filter (fun k => (Hyp (S.θlim k) ∩ Ω).Nonempty),
                A k * relu (z (S.θlim k) x) + aff ℓ₀ x := by
  sorry

/-! ### Theorem 1.1 -/

theorem main {d : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hu : ∀ n, u n ∈ NN Ω N)
    (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, |u n x - v x|) atTop (𝓝 0))
    (hv : W11loc Ω v) : v ∈ NN Ω N := by
  sorry

/-! ### weak-convergence consequences -/

/-- weak (resp. weak-*) convergence in W^{1,p}(Ω), tested against L^q, q the conjugate exponent -/
def WeakW1p {d : ℕ} (Ω : Set (E d)) (p q : ENNReal) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  p.HolderConjugate q ∧ ∀ (h0 : E d → ℝ) (h1 : E d → E d),
    MemLp h0 q (volume.restrict Ω) → MemLp h1 q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ((un n x - u x) * h0 x + inner ℝ (gn n x - g x) (h1 x)))
      atTop (𝓝 0)

/-- AXIOM (Rellich–Kondrachov on a ball, plus: compact operators map weakly convergent
sequences to norm convergent ones) -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ x r, B = ball x r) (un : ℕ → E d → ℝ)
    (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hun : ∀ n, IsWeakGrad B (un n) (gn n)) (hu : IsWeakGrad B u g)
    (hweak : WeakW1p B 1 ⊤ un gn u g) :
    Tendsto (fun n => ∫ x in B, |un n x - u x|) atTop (𝓝 0)

/-- the "in particular" part of Theorem 1.1 -/
theorem main_weak {d : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {p q : ENNReal}
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hun : ∀ n, un n ∈ NN Ω N) (hgn : ∀ n, IsWeakGrad Ω (un n) (gn n))
    (hu : IsWeakGrad Ω u g) (hug : MemLp g p (volume.restrict Ω))
    (hweak : WeakW1p Ω p q un gn u g) : u ∈ NN Ω N := by
  sorry

/-! ### Corollaries -/
theorem mul_fixed_function {d : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v ∈ NN Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (u : E d → ℝ) (hconv : ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, |un n x - u x|) atTop (𝓝 0))
    (hu : W11loc Ω u) : ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry
end ShallowReLU
