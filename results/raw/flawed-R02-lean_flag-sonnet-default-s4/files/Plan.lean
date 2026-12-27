import Mathlib
open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable section
open Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU -/
def relu (t : ℝ) : ℝ := max t 0

/-- A parameter θ = (w,b); `z θ x = w·x + b`. -/
def z {d : ℕ} (θ : E d × ℝ) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2
/-- zero hyperplane H_θ -/
def hyp {d : ℕ} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}
/-- affine function with coefficients p = (v,q) ∈ A ≅ E × ℝ -/
def aff {d : ℕ} (p : E d × ℝ) (x : E d) : ℝ := ⟪p.1, x⟫ + p.2

/-- The function (1.1) -/
def netFun {d N : ℕ} (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- `NN d N Ω`: restrictions to Ω of (1.1), with ‖w_i‖ = 1 -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ), (∀ i, ‖(θ i).1‖ = 1) ∧
        ∀ x ∈ Ω, u x = netFun a θ c x}

/-- "belongs to NN" up to a.e. equality, as in the paper -/
def MemNNae (d N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ v ∈ NN d N Ω, u =ᵐ[volume.restrict Ω] v

/-! ### Sobolev notions (not in Mathlib): weak partial derivatives -/

/-- `g` is the weak i-th partial derivative of `u` on the open set `Ω`. -/
def HasWeakPartial {d : ℕ} (Ω : Set (E d)) (u g : E d → ℝ) (i : Fin d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = - ∫ x in Ω, g x * φ x

/-- u ∈ W^{1,1}_loc(Ω) -/
def W11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ i, ∃ g, HasWeakPartial Ω u g i

/-- u ∈ W^{1,p}(Ω) -/
def Wp {d : ℕ} (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
  ∀ i, ∃ g, HasWeakPartial Ω u g i ∧ MemLp g p (volume.restrict Ω)

/-- weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω): test against L^q, q the conjugate
exponent (dual pairing of W^{1,p} ⊂ (L^p)^{d+1}). -/
def WeakConvW {d : ℕ} (p : ℝ≥0∞) (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (gn : ℕ → Fin d → E d → ℝ) (g : Fin d → E d → ℝ),
    (∀ n i, HasWeakPartial Ω (un n) (gn n i) i) ∧ (∀ i, HasWeakPartial Ω u (g i) i) ∧
    ∀ q, p.HolderConjugate q → ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x)) ∧
      ∀ i, Tendsto (fun n => ∫ x in Ω, gn n i x * h x) atTop (𝓝 (∫ x in Ω, g i x * h x))

/-- L¹_loc convergence on Ω -/
def L1locConv {d : ℕ} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ D ⊆ Ω, IsCompact D → Tendsto (fun n => ∫ x in D, ‖un n x - u x‖) atTop (𝓝 0)

/-! ### Axiom from the literature (Rellich–Kondrachov for W^{1,1}(ball)) -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : WeakConvW 1 B un u) :
    Tendsto (fun n => ∫ x in B, ‖un n x - u x‖) atTop (𝓝 0)
-- For a ball B ⊂⊂ Ω, `WeakConvW p Ω un u → WeakConvW 1 B un u` is a (routine) lemma to prove:
-- restrict test functions, using L^∞(B) ⊂ L^q(B) hmm (q conj. of p) ⊂ L^1... see notes.

/-! ### Section 2 -/

lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2) -/
lemma affine_eq_relu {d : ℕ} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (q : ℝ) (hv : v ≠ 0) (x : E d) (hx : x ∈ Ω) :
    ⟪v, x⟫ + q = ‖v‖ * relu (⟪‖v‖⁻¹ • v, x⟫ + ρ) + (q - ‖v‖ * ρ) := by sorry

/-- Lemma 2.1 -/
lemma lemma_2_1 {d : ℕ} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖aff (ℓ n) x - g x‖) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := by sorry

/-- Lemma 2.2 -/
lemma lemma_2_2 {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hH : (hyp θ ∩ B).Nonempty) (q : E d × ℝ)
    (hW : W11loc B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = (A • θ.1, A * θ.2) := by sorry

/-! ### Section 3 -/

/-- Proposition 3.1.  Data: `a i n, θ i n, c n` give u_n as in (3.1). -/
theorem prop_3_1 {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω)
    (a : Fin N → ℕ → ℝ) (θ : Fin N → ℕ → E d × ℝ) (c : ℕ → ℝ)
    (hθ : ∀ i n, ‖(θ i n).1‖ = 1) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (_ : L ≤ N)
      (cls : Fin N → Option (Fin L)) (θk : Fin L → E d × ℝ) (θ' : Fin N → ℕ → E d × ℝ)
      (ℓ : ℕ → E d × ℝ),
      (∀ k, ∃ i, cls i = some k) ∧
      (∀ k, ‖(θk k).1‖ = 1) ∧
      (∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ -θk k') ∧
      (∀ i n, θ' i n = θ i (φ n) ∨ θ' i n = -θ i (φ n)) ∧
      (∀ i k, cls i = some k → Tendsto (θ' i) atTop (𝓝 (θk k))) ∧
      (∀ n, ∀ x ∈ Ω, netFun (fun i => a i (φ n)) (fun i => θ i (φ n)) (c (φ n)) x
          = ∑ i, (if cls i ≠ none then a i (φ n) * relu (z (θ' i n) x) else 0) + aff (ℓ n) x) ∧
      -- (i)
      (∀ k, (hyp (θk k) ∩ Ω = ∅) → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i, (if cls i = some k then a i (φ n) * relu (z (θ' i n) x) else 0) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k => (hyp (θk k) ∩ Ω).Nonempty)).card = N →
          ∀ n, (ℓ n).1 = 0) := by sorry

/-! ### Sections 4–5, stated for the output of Prop 3.1 -/

/-- Prop 4.1: `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` converges to `A_k z_k` in A -/
theorem prop_4_1 {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (a : Fin N → ℕ → ℝ) (L : ℕ) (cls : Fin N → Option (Fin L)) (θk : Fin L → E d × ℝ)
    (θ' : Fin N → ℕ → E d × ℝ) (ℓ : ℕ → E d × ℝ) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, ∀ x ∈ Ω, un n x =
        ∑ i, (if cls i ≠ none then a i n * relu (z (θ' i n) x) else 0) + aff (ℓ n) x)
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u)
    (hθk : ∀ k, ‖(θk k).1‖ = 1) (hdist : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ -θk k')
    (hlim : ∀ i k, cls i = some k → Tendsto (θ' i) atTop (𝓝 (θk k)))
    (k : Fin L) (hk : (hyp (θk k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto
      (fun n => ∑ i, if cls i = some k then a i n • ((θ' i n).1, (θ' i n).2) else 0)
      atTop (𝓝 (A • (θk k).1, A * (θk k).2)) := by sorry

/-- Prop 5.1 -/
theorem prop_5_1 {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (a : Fin N → ℕ → ℝ) (L : ℕ) (cls : Fin N → Option (Fin L)) (θk : Fin L → E d × ℝ)
    (θ' : Fin N → ℕ → E d × ℝ) (ℓ : ℕ → E d × ℝ) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, ∀ x ∈ Ω, un n x =
        ∑ i, (if cls i ≠ none then a i n * relu (z (θ' i n) x) else 0) + aff (ℓ n) x)
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u)
    (hθk : ∀ k, ‖(θk k).1‖ = 1) (hdist : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ -θk k')
    (hlim : ∀ i k, cls i = some k → Tendsto (θ' i) atTop (𝓝 (θk k)))
    (hi : ∀ k, (hyp (θk k) ∩ Ω = ∅) → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i, (if cls i = some k then a i n * relu (z (θ' i n) x) else 0) = 0) :
    ∃ (A : Fin L → ℝ) (ℓ₀ : E d × ℝ), Tendsto ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ Finset.univ.filter (fun k => (hyp (θk k) ∩ Ω).Nonempty),
                A k * relu (z (θk k) x) + aff ℓ₀ x := by sorry

/-! ### Main theorem -/
theorem main_theorem {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN d N Ω) (u : E d → ℝ)
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u) : MemNNae d N Ω u := by sorry

theorem main_theorem_weak {d N : ℕ} (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p) (Ω : Set (E d))
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN d N Ω) (u : E d → ℝ)
    (hconv : WeakConvW p Ω un u) : MemNNae d N Ω u := by sorry

/-! ### Section 6 -/
theorem exists_minimiser {d N : ℕ} (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 < p) (Ω : Set (E d))
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (Ener : (E d → ℝ) → ℝ≥0∞)
    (nrm : (E d → ℝ) → ℝ)  -- the W^{1,p}(Ω) norm
    (hcoer : ∀ M : ℝ≥0∞, M < ⊤ → ∃ R, ∀ v, Wp p Ω v → Ener v ≤ M → nrm v ≤ R)
    (hlsc : ∀ (vn : ℕ → E d → ℝ) v, WeakConvW p Ω vn v →
        Ener v ≤ liminf (fun n => Ener (vn n)) atTop) :
    ∃ u ∈ NN d N Ω, ∀ v ∈ NN d N Ω, Ener u ≤ Ener v := by sorry

theorem hard_constraint {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v ∈ NN d N Ω, ∀ x ∈ Ω, un n x = φ x * v x)
    (u : E d → ℝ) (hconv : L1locConv Ω un u) (hu : W11loc Ω u) :
    ∃ v ∈ NN d N Ω, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := by sorry

end ShallowReLU
