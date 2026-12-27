import Mathlib
open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace ReluClosed
open scoped Classical
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Definitions -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- affine functions `x ↦ v·x + q`, coordinates `(v,q)` -/
abbrev Aff (d : ℕ) := E d × ℝ
noncomputable def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- `z_θ(x) = w·x + b` -/
noncomputable def z (θ : E d × ℝ) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2

/-- the function (1.1) -/
noncomputable def netFun {N : ℕ} (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ)
    (x : E d) : ℝ := ∑ i, a i * relu (⟪w i, x⟫ + b i) + c

/-- `u ∈ 𝒩_N`: a.e. equal on Ω to a function of the form (1.1) with `|w_i| = 1`. -/
def IsNet (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ),
    (∀ i, ‖w i‖ = 1) ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = netFun a w b c x

/-- `u ∈ W^{1,1}_loc(Ω)`, via weak derivatives against `C_c^∞(Ω)` test functions. -/
def IsWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, ⟪g x, v⟫ * φ x

def InW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧ IsWeakGrad Ω u g

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g`. -/
def IsW1p (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ IsWeakGrad Ω u g

/-- weak (`p<∞`) / weak-* (`p=∞`) convergence in `W^{1,p}(Ω)`, tested against the
(Riesz-type) representation of the dual by `L^q × L^q` pairings, `1/p+1/q=1`. -/
def WeakConvW1p (p q : ℝ≥0∞) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u₀ : E d → ℝ) (g₀ : E d → E d) : Prop :=
  (∀ n, IsW1p p Ω (u n) (g n)) ∧ IsW1p p Ω u₀ g₀ ∧
  ∀ (f₀ : E d → ℝ) (f : E d → E d), MemLp f₀ q (volume.restrict Ω) → MemLp f q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, (u n x * f₀ x + ⟪g n x, f x⟫)) atTop
      (𝓝 (∫ x in Ω, (u₀ x * f₀ x + ⟪g₀ x, f x⟫)))

/-! ## Standard results (not proved in the paper) -/

/-- Rellich–Kondrachov in `W^{1,1}(B)` for a ball: weak convergence ⇒ strong `L¹` convergence. -/
axiom rellich_ball (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (u₀ : E d → ℝ) (g₀ : E d → E d)
    (h : WeakConvW1p 1 ∞ B u g u₀ g₀) :
    Tendsto (fun n => ∫ x in B, |u n x - u₀ x|) atTop (𝓝 0)

/-! ## Section 2 -/

/-- (2.1) -/
lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  sorry

/-- (2.2): on Ω, with ρ = sup |x|, an affine function with `v ≠ 0` costs one neuron. -/
lemma affine_as_neuron (Ω : Set (E d)) (ρ : ℝ) (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) (v : E d) (q : ℝ)
    (hv : v ≠ 0) (x : E d) (hx : x ∈ Ω) :
    ⟪v, x⟫ + q = ‖v‖ * relu (⟪‖v‖⁻¹ • v, x⟫ + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
lemma lemma_2_1 (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ₀.eval x := by
  sorry

/-- Lemma 2.2 -/
lemma lemma_2_2 (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hmeet : ∃ x ∈ B, z θ x = 0) (q : Aff d)
    (hW : InW11loc B (fun x => if 0 < z θ x then q.eval x else 0)) -- W^{1,1}(B) ⊇ this
    : ∃ A : ℝ, q = (A • θ.1, A * θ.2) := by
  sorry

/-! ## Section 3 -/

/-- Data of the decomposition (3.2) and the conclusions (i), (ii) of Proposition 3.1.
Neurons in cluster `k` are `{i | κ i = some k}`. -/
theorem prop_3_1 {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω)
    (a : ℕ → Fin N → ℝ) (w : ℕ → Fin N → E d) (b : ℕ → Fin N → ℝ) (c : ℕ → ℝ)
    (hw : ∀ n i, ‖w n i‖ = 1) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (_ : L ≤ N) (κ : Fin N → Option (Fin L))
      (θ : Fin L → E d × ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ) (ℓ : ℕ → Aff d),
      (∀ k, ∃ i, κ i = some k) ∧
      (∀ k, ‖(θ k).1‖ = 1) ∧
      (∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ (-(θ k').1, -(θ k').2)) ∧   -- distinct hyperplanes
      (∀ n i, ‖w' n i‖ = 1) ∧
      -- only sign changes were made
      (∀ n i, (w' n i, b' n i) = (w (φ n) i, b (φ n) i) ∨
              (w' n i, b' n i) = (-(w (φ n) i), -(b (φ n) i))) ∧
      -- (3.2)
      (∀ n, ∀ x ∈ Ω, netFun (a (φ n)) (w (φ n)) (b (φ n)) (c (φ n)) x =
          ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
              a (φ n) i * relu (⟪w' n i, x⟫ + b' n i) + (ℓ n).eval x) ∧
      (∀ i k, κ i = some k → Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k))) ∧
      -- (i)
      (∀ k, (¬ ∃ x ∈ Ω, z (θ k) x = 0) →
         (∀ x ∈ Ω, z (θ k) x < 0) ∧
         ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D,
           ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
              a (φ n) i * relu (⟪w' n i, x⟫ + b' n i) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k => ∃ x ∈ Ω, z (θ k) x = 0)).card = N →
         ∀ n, (ℓ n).1 = 0) := by
  sorry

/-! ## Section 4 -/

/-- cluster output `P_{k,n} = ∑ a_i z_{i,n}` as an affine function. -/
def clusterAff {N L : ℕ} (κ : Fin N → Option (Fin L)) (a : Fin N → ℝ)
    (w : Fin N → E d) (b : Fin N → ℝ) (k : Fin L) : Aff d :=
  (∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i • w i,
   ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i * b i)

/-- Proposition 4.1: for `k ∈ K` there is `A_k` with `P_{k,n} → A_k z_k`.
Hypotheses are the conclusions of Prop 3.1 (packaged for the one fixed subsequence). -/
theorem prop_4_1 {N L : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (a : ℕ → Fin N → ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ) (ℓ : ℕ → Aff d)
    (κ : Fin N → Option (Fin L)) (θ : Fin L → E d × ℝ)
    (hθ : ∀ k, ‖(θ k).1‖ = 1)
    (hdist : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ (-(θ k').1, -(θ k').2))
    (hw' : ∀ n i, ‖w' n i‖ = 1)
    (hconv : ∀ i k, κ i = some k → Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k)))
    (u : E d → ℝ) (hu : InW11loc Ω u)
    (un : ℕ → E d → ℝ)
    (hdec : ∀ n, ∀ x ∈ Ω, un n x =
          ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
              a n i * relu (⟪w' n i, x⟫ + b' n i) + (ℓ n).eval x)
    (hL1 : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (k : Fin L) (hk : ∃ x ∈ Ω, z (θ k) x = 0) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff κ (a n) (w' n) (b' n) k) atTop
      (𝓝 (A • (θ k).1, A * (θ k).2)) := by
  sorry

/-! ## Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {N L : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (a : ℕ → Fin N → ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ) (ℓ : ℕ → Aff d)
    (κ : Fin N → Option (Fin L)) (θ : Fin L → E d × ℝ)
    (hθ : ∀ k, ‖(θ k).1‖ = 1)
    (hdist : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ (-(θ k').1, -(θ k').2))
    (hconv : ∀ i k, κ i = some k → Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k)))
    (hout : ∀ k, (¬ ∃ x ∈ Ω, z (θ k) x = 0) → ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop,
        ∀ x ∈ D, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
              a n i * relu (⟪w' n i, x⟫ + b' n i) = 0)
    (u : E d → ℝ) (un : ℕ → E d → ℝ)
    (hdec : ∀ n, ∀ x ∈ Ω, un n x =
          ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
              a n i * relu (⟪w' n i, x⟫ + b' n i) + (ℓ n).eval x)
    (hL1 : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (A : Fin L → ℝ)
    (hA : ∀ k, (∃ x ∈ Ω, z (θ k) x = 0) →
       Tendsto (fun n => clusterAff κ (a n) (w' n) (b' n) k) atTop
         (𝓝 (A k • (θ k).1, A k * (θ k).2))) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x =
        ∑ k ∈ Finset.univ.filter (fun k => ∃ x ∈ Ω, z (θ k) x = 0),
          A k * relu (z (θ k) x) + ℓ₀.eval x := by
  sorry

/-- Theorem 1.1, first statement. -/
theorem theorem_1_1 {N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (un : ℕ → E d → ℝ) (hun : ∀ n, IsNet N Ω (un n)) (u : E d → ℝ)
    (hL1 : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : IsNet N Ω u := by
  sorry

/-- Theorem 1.1, second statement (`p<∞` weak, `p=∞` weak-*). -/
theorem theorem_1_1_weak {N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p.HolderConjugate q)
    (un : ℕ → E d → ℝ) (hun : ∀ n, IsNet N Ω (un n)) (u : E d → ℝ)
    (g : ℕ → E d → E d) (g₀ : E d → E d) (hw : WeakConvW1p p q Ω un g u g₀) :
    IsNet N Ω u := by
  sorry

/-! ## Section 6 -/

/-- Corollary 6.1 (existence of minimisers); `p>1` so bounded sequences have weakly
convergent subsequences (reflexivity / Banach–Alaoglu, taken as an axiom). -/
axiom w1p_bounded_compact (p q : ℝ≥0∞) (hp : 1 < p) (hpq : p.HolderConjugate q)
    (Ω : Set (E d)) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (M : ℝ)
    (h : ∀ n, IsW1p p Ω (u n) (g n) ∧
      (eLpNorm (u n) p (volume.restrict Ω) + eLpNorm (g n) p (volume.restrict Ω)) ≤ ENNReal.ofReal M) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (u₀ : E d → ℝ) (g₀ : E d → E d),
      WeakConvW1p p q Ω (u ∘ φ) (g ∘ φ) u₀ g₀

/-- Corollary 6.2 -/
theorem corollary_6_2 {N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (φ : E d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v, IsNet N Ω v ∧ ∀ᵐ x ∂(volume.restrict Ω), un n x = φ x * v x)
    (u : E d → ℝ)
    (hL1 : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : ∃ v, IsNet N Ω v ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := by
  sorry

end ReluClosed
