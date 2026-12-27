import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
open scoped ENNReal
open Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- parameter θ = (w,b) with |w| = 1 ; z_θ(x) = w·x + b -/
abbrev Param (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}
def Param.z {d} (θ : Param d) (x : E d) : ℝ := inner ℝ θ.1.1 x + θ.1.2
def Param.neg {d} (θ : Param d) : Param d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩
def Param.hyp {d} (θ : Param d) : Set (E d) := {x | θ.z x = 0}

/-- affine function v·x+q, coded by (v,q) ∈ A ≅ E d × ℝ; convergence in A = convergence in E d × ℝ -/
def aff {d} (p : E d × ℝ) (x : E d) : ℝ := inner ℝ p.1 x + p.2

/-- the function (1.1) -/
def net {d N} (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu ((θ i).z x) + c

/-- N_N : functions a.e. equal on Ω to a network with ≤ N neurons -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
        u =ᵐ[volume.restrict Ω] net a θ c}

/-- weak gradient on Ω (so that u ∈ W^{1,1}_loc(Ω)) -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- the set of regions: bounded open connected -/
structure Dom {d} (Ω : Set (E d)) : Prop where
  bdd : Bornology.IsBounded Ω
  open_ : IsOpen Ω
  conn : IsConnected Ω

/-! ### Section 2 -/

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ p, Tendsto ℓ atTop (𝓝 p) ∧ g =ᵐ[volume.restrict K] aff p := by sorry

/-- Lemma 2.2 (B an open ball, q ∈ A, q·1_{z_θ>0} ∈ W^{1,1}(B)). -/
theorem lemma_2_2 {d} (B : Set (E d)) (hB : ∃ c r, 0 < r ∧ B = Metric.ball c r)
    (θ : Param d) (hθ : (θ.hyp ∩ B).Nonempty) (q : E d × ℝ)
    (hW : InW11loc B (fun x => if 0 < θ.z x then aff q x else 0))  -- plus integrability of f, ∇f on B (bounded on B, automatic)
    : ∃ A : ℝ, ∀ x, aff q x = A * θ.z x := by sorry

/-- (2.2): an affine function costs at most one neuron on bounded Ω -/
theorem affine_cost {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (p : E d × ℝ) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, aff p x = a * relu (θ.z x) + c := by sorry

theorem relu_neg {d} (θ : Param d) (x : E d) : relu (θ.z x) = relu ((θ.neg).z x) + θ.z x := by sorry

/-! ### Section 3: sorting the neurons -/

/-- Output of Prop 3.1.  After a subsequence `φ`, the family (a,θ) is re-parametrised
(signs flipped, affine parts moved to ℓ) as (a', θ', ℓ), a cluster label κ : Fin N → Option (Fin L)
(`none` = neuron absorbed into ℓ), and limits θ^{(k)}. -/
structure SortedData {d N} (Ω : Set (E d)) (a : Fin N → ℕ → ℝ) (θ : Fin N → ℕ → Param d) (c : ℕ → ℝ)
    (φ : ℕ → ℕ) (L : ℕ) (κ : Fin N → Option (Fin L)) (a' : Fin N → ℕ → ℝ)
    (θ' : Fin N → ℕ → Param d) (ℓ : ℕ → E d × ℝ) (lim : Fin L → Param d) : Prop where
  mono : StrictMono φ
  surj : ∀ k, ∃ i, κ i = some k
  decomp : ∀ n, ∀ x ∈ Ω, net (fun i => a i (φ n)) (fun i => θ i (φ n)) (c (φ n)) x
      = ∑ k, ∑ i with κ i = some k, a' i n * relu ((θ' i n).z x) + aff (ℓ n) x
  conv : ∀ i k, κ i = some k → Tendsto (θ' i) atTop (𝓝 (lim k))
  distinct : ∀ k k', k ≠ k' → (lim k).hyp ≠ (lim k').hyp

/-- Prop 3.1 -/
theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩ : Dom Ω) (a : Fin N → ℕ → ℝ)
    (θ : Fin N → ℕ → Param d) (c : ℕ → ℝ) :
    ∃ φ L κ a' θ' ℓ lim, SortedData Ω a θ c φ L κ a' θ' ℓ lim ∧
      -- (i)
      (∀ k, (lim k).hyp ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i with κ i = some k, a' i n * relu ((θ' i n).z x) = 0) ∧
      -- (ii)  (K has N elements ⇒ ℓ_n constant)
      (Fintype.card {k // ((lim k).hyp ∩ Ω).Nonempty} = N → ∀ n, (ℓ n).1 = 0) := by sorry

/-! ### Section 4 -/

/-- P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} as an element of E d × ℝ -/
def P {d N L} (κ : Fin N → Option (Fin L)) (a' : Fin N → ℕ → ℝ) (θ' : Fin N → ℕ → Param d)
    (k : Fin L) (n : ℕ) : E d × ℝ :=
  (∑ i with κ i = some k, a' i n • (θ' i n).1.1, ∑ i with κ i = some k, a' i n * (θ' i n).1.2)

/-- Prop 4.1 : hypotheses = u_n → u in L¹_loc, u ∈ W^{1,1}_loc, and the Sorted structure. -/
theorem prop_4_1 {d N L} (Ω : Set (E d)) (hΩ : Dom Ω) (u : E d → ℝ) (un : ℕ → E d → ℝ)
    (hu : InW11loc Ω u)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0))
    (κ : Fin N → Option (Fin L)) (a' : Fin N → ℕ → ℝ) (θ' : Fin N → ℕ → Param d)
    (ℓ : ℕ → E d × ℝ) (lim : Fin L → Param d)
    (hun : ∀ n, ∀ x ∈ Ω, un n x = ∑ k, ∑ i with κ i = some k, a' i n * relu ((θ' i n).z x) + aff (ℓ n) x)
    (hθ : ∀ i k, κ i = some k → Tendsto (θ' i) atTop (𝓝 (lim k)))
    (hdist : ∀ k k', k ≠ k' → (lim k).hyp ≠ (lim k').hyp)
    (k : Fin L) (hk : ((lim k).hyp ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (P κ a' θ' k) atTop (𝓝 (A • ((lim k).1.1, (lim k).1.2))) := by sorry

/-! ### Section 5 -/

/-- Prop 5.1, including claim (5.2) as `neuron_cluster_uniform` -/
theorem neuron_cluster_uniform {d N L} (Ω : Set (E d)) (κ : Fin N → Option (Fin L))
    (a' : Fin N → ℕ → ℝ) (θ' : Fin N → ℕ → Param d) (lim : Fin L → Param d) (k : Fin L) (A : ℝ)
    (hθ : ∀ i, κ i = some k → Tendsto (θ' i) atTop (𝓝 (lim k)))
    (hP : Tendsto (P κ a' θ' k) atTop (𝓝 (A • ((lim k).1.1, (lim k).1.2))))
    (D : Set (E d)) (hD : IsCompact D) (hDΩ : D ⊆ interior Ω) :
    TendstoUniformlyOn (fun n x => ∑ i with κ i = some k, a' i n * relu ((θ' i n).z x))
      (fun x => A * relu ((lim k).z x)) atTop D := by sorry

theorem prop_5_1 {d N L} (Ω : Set (E d)) (hΩ : Dom Ω) (u : E d → ℝ) (un : ℕ → E d → ℝ)
    (hu : InW11loc Ω u)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0))
    (κ : Fin N → Option (Fin L)) (a' : Fin N → ℕ → ℝ) (θ' : Fin N → ℕ → Param d)
    (ℓ : ℕ → E d × ℝ) (lim : Fin L → Param d)
    (hun : ∀ n, ∀ x ∈ Ω, un n x = ∑ k, ∑ i with κ i = some k, a' i n * relu ((θ' i n).z x) + aff (ℓ n) x)
    (hθ : ∀ i k, κ i = some k → Tendsto (θ' i) atTop (𝓝 (lim k)))
    (hdist : ∀ k k', k ≠ k' → (lim k).hyp ≠ (lim k').hyp)
    (hout : ∀ k, (lim k).hyp ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i with κ i = some k, a' i n * relu ((θ' i n).z x) = 0) :
    ∃ (ℓ₀ : E d × ℝ) (A : Fin L → ℝ), Tendsto ℓ atTop (𝓝 ℓ₀) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k with ((lim k).hyp ∩ Ω).Nonempty, A k * relu ((lim k).z x) + aff ℓ₀ x := by sorry

/-- Theorem 1.1, first statement -/
theorem theorem_1_1 {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : Dom Ω) (u : E d → ℝ)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0))
    (hu : InW11loc Ω u) : u ∈ NN N Ω := by sorry

/-! ### Second statement: Rellich–Kondrachov as an axiom -/

/-- W^{1,1}(B) norm bound, via weak gradients on B -/
def W11Bound {d} (B : Set (E d)) (M : ℝ) (f : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad B f g ∧ ∫ x in B, ‖f x‖ + ∫ x in B, ‖g x‖ ≤ M

axiom rellich_kondrachov {d} (B : Set (E d)) (hB : ∃ c r, 0 < r ∧ B = Metric.ball c r)
    (f : ℕ → E d → ℝ) (M : ℝ) (hf : ∀ n, W11Bound B M (f n)) :
    ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧
      Tendsto (fun n => ∫⁻ x in B, ‖f (φ n) x - v x‖ₑ) atTop (𝓝 0)

/-- weak convergence in W^{1,p}(Ω), 1 ≤ p < ∞ (tested against L^q functions; q = conjugate) -/
def WeakW1p {d} (p : ℝ≥0∞) (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (g : ℕ → E d → E d) (g₀ : E d → E d),
    (∀ n, HasWeakGrad Ω (un n) (g n)) ∧ HasWeakGrad Ω u g₀ ∧
    MemLp u p (volume.restrict Ω) ∧ MemLp g₀ p (volume.restrict Ω) ∧
    (∀ n, MemLp (un n) p (volume.restrict Ω) ∧ MemLp (g n) p (volume.restrict Ω)) ∧
    (∀ ψ : E d → ℝ, MemLp ψ (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * ψ x) atTop (𝓝 (∫ x in Ω, u x * ψ x))) ∧
    (∀ ψ : E d → E d, MemLp ψ (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (ψ x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g₀ x) (ψ x))))

/-- Theorem 1.1, second statement (weak case, p<∞; p=∞ analogous with weak-* ) -/
theorem theorem_1_1_weak {d N} (Ω : Set (E d)) (hΩ : Dom Ω) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p < ⊤)
    (u : E d → ℝ) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω) (h : WeakW1p p Ω un u) :
    u ∈ NN N Ω := by sorry

/-! ### Section 6 -/
theorem corollary_6_2 {d N} (Ω : Set (E d)) (hΩ : Dom Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hloc : LocallyLipschitzOn Ω φ) (u : E d → ℝ) (un : ℕ → E d → ℝ)
    (hun : ∀ n, ∃ v ∈ NN N Ω, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0))
    (hu : InW11loc Ω u) : ∃ v ∈ NN N Ω, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by sorry

end ShallowReLU
