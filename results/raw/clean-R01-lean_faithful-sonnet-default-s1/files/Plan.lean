import Mathlib
open MeasureTheory Filter Topology Set ENNReal
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters of a one-hidden-layer network with ≤ N neurons, normalised |w_i| = 1 (eq. 1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  hw : ∀ i, ‖w i‖ = 1
  b : Fin N → ℝ
  c : ℝ

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- 𝒩_N as a set of (a.e. classes of) functions on Ω: agrees a.e. on Ω with some (1.1). -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x}

/-- z_θ(x) = w·x + b and H_θ. -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def H {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- Convergence in L¹_loc(Ω). -/
def L1locConv {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, ‖u n x - v x‖) atTop (𝓝 0)

/-- u ∈ W^{1,1}_loc(Ω): u and a weak gradient g are locally integrable on Ω. -/
def W11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω volume ∧
  ∃ g : E d → E d, LocallyIntegrableOn g Ω volume ∧
    ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

/-- Weak convergence in W^{1,p}(Ω), 1 ≤ p < ∞ (u_n ⇀ u and ∇u_n ⇀ ∇u in L^p,
tested against L^q, q the conjugate exponent). -/
def WeakW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∃ (g : ℕ → E d → E d) (g₀ : E d → E d) , 
    (∀ n, MemLp (u n) p (volume.restrict Ω)) ∧ MemLp v p (volume.restrict Ω) ∧
    (∀ q, p.HolderConjugate q → ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, v x * h x))) ∧
    (∀ q, p.HolderConjugate q → ∀ (h : E d → E d), MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (h x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g₀ x) (h x)))) ∧
    (∀ n, W11loc Ω (u n)) -- and g n is its weak gradient (omitted in the plan)

/-! ### Section 2 -/

/-- Affine functions on ℝᵈ (dimension d+1). -/
abbrev Aff (d : ℕ) := E d →ᵃ[ℝ] ℝ

/-- Lemma 2.1. -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖ℓ n x - g x‖) atTop (𝓝 0)) :
    ∃ m : Aff d, (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (m x))) ∧
      (∀ R, TendstoUniformlyOn (fun n => ⇑(ℓ n)) m atTop (Metric.closedBall 0 R)) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = m x := by sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hHB : (H θ ∩ B).Nonempty) (q : Aff d)
    (hW : W11loc B (fun x => if 0 < z θ x then q x else 0)
          ∧ IntegrableOn (fun x => if 0 < z θ x then q x else 0) B) :
    ∃ A : ℝ, ∀ x, q x = A * z θ x := by sorry

/-- Identity (2.2): an affine function costs at most one neuron on Ω (ρ = sup |x|). -/
theorem affine_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω)
    (v : E d) (hv : v ≠ 0) (q : ℝ) (ρ : ℝ) (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) :
    ∀ x ∈ Ω, inner ℝ v x + q = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := by sorry

/-! ### Section 3 -/

/-- Conclusion of Proposition 3.1 for a sequence of parameters `θ n`. -/
structure Sorting {d N} (Ω : Set (E d)) (θ : ℕ → Params d N) (φ : ℕ → ℕ) {L : ℕ}
    (cl : Fin N → Option (Fin L)) (ϑ : Fin L → E d × ℝ) (ε : Fin N → ℝ)
    (ℓ : ℕ → Aff d) : Prop where
  strictMono : StrictMono φ
  L_le : L ≤ N
  surj : ∀ k, ∃ i, cl i = some k                       -- non-empty classes C_k
  distinct : ∀ k k', k ≠ k' → H (ϑ k) ≠ H (ϑ k')       -- pairwise different hyperplanes
  unit : ∀ k, ‖(ϑ k).1‖ = 1
  sign : ∀ i, ε i = 1 ∨ ε i = -1
  conv : ∀ i k, cl i = some k →
    Tendsto (fun n => (ε i • (θ (φ n)).w i, ε i * (θ (φ n)).b i)) atTop (𝓝 (ϑ k))
  decomp : ∀ n, ∀ x ∈ Ω, (θ (φ n)).eval x =
    ∑ k, ∑ i ∈ Finset.univ.filter (fun i => cl i = some k),
        (θ (φ n)).a i * relu (ε i * (inner ℝ ((θ (φ n)).w i) x + (θ (φ n)).b i)) + ℓ n x

/-- K = {k : H_{θ(k)} ∩ Ω ≠ ∅} -/
def Kset {d L} (Ω : Set (E d)) (ϑ : Fin L → E d × ℝ) : Finset (Fin L) :=
  open Classical in Finset.univ.filter (fun k => (H (ϑ k) ∩ Ω).Nonempty)

/-- Proposition 3.1 (Ω bounded, open, connected). -/
theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (θ : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ) (L : ℕ) (cl : Fin N → Option (Fin L)) (ϑ : Fin L → E d × ℝ)
      (ε : Fin N → ℝ) (ℓ : ℕ → Aff d),
      Sorting (L := L) Ω θ φ cl ϑ ε ℓ ∧
      -- (i)
      (∀ k ∉ Kset Ω ϑ, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => cl i = some k),
            (θ (φ n)).a i * relu (ε i * (inner ℝ ((θ (φ n)).w i) x + (θ (φ n)).b i)) = 0) ∧
      -- (ii)
      ((Kset Ω ϑ).card = N → ∀ n x y, ℓ n x = ℓ n y) := by sorry

/-! ### Section 4 -/

/-- cluster polynomial P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} (affine function). -/
def clusterAffine {d N L} (θ : ℕ → Params d N) (φ : ℕ → ℕ) (cl : Fin N → Option (Fin L))
    (ε : Fin N → ℝ) (k : Fin L) (n : ℕ) : E d → ℝ :=
  fun x => ∑ i ∈ Finset.univ.filter (fun i => cl i = some k),
     (θ (φ n)).a i * (ε i * (inner ℝ ((θ (φ n)).w i) x + (θ (φ n)).b i))

/-- Proposition 4.1: P_{k,n} → A_k z_k, locally uniformly (convergence in Aff). -/
theorem prop_4_1 {d N L} (Ω : Set (E d)) (hΩo : IsOpen Ω) (θ : ℕ → Params d N)
    {φ cl ϑ ε ℓ} (hS : Sorting Ω θ φ cl ϑ ε ℓ)
    (u : E d → ℝ) (hu : W11loc Ω u)
    (hconv : L1locConv Ω (fun n x => (θ (φ n)).eval x) u)
    (k : Fin L) (hk : k ∈ Kset Ω ϑ) :
    ∃ A : ℝ, ∀ R, TendstoUniformlyOn (fun n => clusterAffine θ φ cl ε k n)
        (fun x => A * z (ϑ k) x) atTop (Metric.closedBall 0 R) := by sorry

/-! ### Section 5 -/

/-- Proposition 5.1. -/
theorem prop_5_1 {d N L} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (θ : ℕ → Params d N) {φ cl ϑ ε ℓ} (hS : Sorting Ω θ φ cl ϑ ε ℓ)
    (u : E d → ℝ) (hu : W11loc Ω u)
    (hconv : L1locConv Ω (fun n x => (θ (φ n)).eval x) u) :
    ∃ (ℓ₀ : Aff d) (A : Fin L → ℝ),
      (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (ℓ₀ x))) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ Kset Ω ϑ, A k * relu (z (ϑ k) x) + ℓ₀ x := by sorry

/-- Theorem 1.1, first statement. -/
theorem theorem_1_1 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hn : ∀ n, un n ∈ NN Ω N) (hconv : L1locConv Ω un u) (hu : W11loc Ω u) :
    u ∈ NN Ω N := by sorry

/-- Rellich–Kondrachov on a ball (standard; not in Mathlib). Weak W^{1,1}(B) convergence
implies strong L¹(B) convergence. -/
axiom rellich {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r) (hr : 0 < r)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : WeakW1p B 1 un u) :
    Tendsto (fun n => ∫ x in B, ‖un n x - u x‖) atTop (𝓝 0)

/-- Theorem 1.1, second statement (1 ≤ p < ∞; the weak-* case p = ∞ is analogous, using
that bounded sets of W^{1,∞}(Ω) are bounded in W^{1,1}(B)). -/
theorem theorem_1_1_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hn : ∀ n, un n ∈ NN Ω N) (hw : WeakW1p Ω p un u) (hu : W11loc Ω u) :
    u ∈ NN Ω N := by sorry

/-! ### Section 6 -/

/-- Corollary 6.1 (existence of minimisers), E : W^{1,p} → (-∞,∞] as a function on
functions with values in EReal-free `WithTop ℝ`. -/
theorem corollary_6_1 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 < p) (hpt : p ≠ ⊤)
    (Ener : (E d → ℝ) → WithTop ℝ)
    (coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ v, W11loc Ω v → MemLp v p (volume.restrict Ω) → 
        Ener v ≤ M → eLpNorm v p (volume.restrict Ω) ≤ ENNReal.ofReal R) -- plus gradient bound
    (lsc : ∀ (un : ℕ → E d → ℝ) u, WeakW1p Ω p un u → 
        Ener u ≤ liminf (fun n => Ener (un n)) atTop) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, Ener u ≤ Ener v := by sorry
-- (p = ∞ analogous with weak-*; coercivity should bound the full W^{1,p} norm, to be refined.)

/-- Corollary 6.2. -/
theorem corollary_6_2 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (ψ : E d → ℝ) (hψ : ∀ x ∈ Ω, 0 < ψ x)
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ C : NNReal, LipschitzOnWith C ψ K)
    (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hn : ∀ n, ∃ v ∈ NN Ω N, ∀ᵐ x ∂(volume.restrict Ω), un n x = ψ x * v x)
    (hconv : L1locConv Ω un u) (hu : W11loc Ω u) :
    ∃ v ∈ NN Ω N, ∀ᵐ x ∂(volume.restrict Ω), u x = ψ x * v x := by sorry

end ShallowReLU
