import Mathlib

open MeasureTheory Set Filter Topology ENNReal
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section
namespace ReluClosed

variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Definitions -/

/-- The ReLU activation. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Affine function `x ↦ v·x + q`, coded by `(v,q) ∈ E × ℝ` (the space `A` of the paper). -/
def aff (p : E d × ℝ) : E d → ℝ := fun x => ⟪p.1, x⟫ + p.2

/-- `z_θ`, for `θ = (w,b)`. -/
def z (θ : E d × ℝ) : E d → ℝ := aff θ

/-- The hyperplane `H_θ`. -/
def hyp (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- Parameters of a shallow ReLU network (1.1), with `|w_i| = 1`. -/
structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

/-- The function (1.1). -/
def NetParams.eval {N : ℕ} (p : NetParams d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (⟪p.w i, x⟫ + p.b i) + p.c

/-- `𝒩_N` : functions a.e. on `Ω` equal to a network with `≤ N` neurons. -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : NetParams d N, u =ᵐ[volume.restrict Ω] p.eval}

/-- `L¹_loc(Ω)` convergence. -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `g` is a weak gradient of `u` on the open set `Ω` (both locally integrable). -/
def HasWeakGradOn (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
  ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, φ x * ⟪g x, v⟫

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def InW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGradOn Ω u g

/-- `u ∈ W^{1,p}(Ω)`, `p ∈ [1,∞]`. -/
def InW1p (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGradOn Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

/-- `‖u‖_{W^{1,p}} ≤ R` (with `‖u‖ = ‖u‖_p + ‖∇u‖_p`). -/
def W1pBound (p : ℝ≥0∞) (Ω : Set (E d)) (R : ℝ≥0∞) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGradOn Ω u g ∧
    eLpNorm u p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω) ≤ R

/-- Weak (`p<∞`) resp. weak-* (`p=∞`) convergence in `W^{1,p}(Ω)`, tested against `L^q`,
`q` the conjugate exponent, for `u` and for the weak gradients. -/
def WeakConvW1p (p : ℝ≥0∞) (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (gn : ℕ → E d → E d) (g : E d → E d),
    (∀ n, HasWeakGradOn Ω (un n) (gn n)) ∧ HasWeakGradOn Ω u g ∧
    (∀ n, MemLp (un n) p (volume.restrict Ω) ∧ MemLp (gn n) p (volume.restrict Ω)) ∧
    MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧
    ∀ q, p.HolderConjugate q →
      (∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))) ∧
      (∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, ⟪gn n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, h x⟫)))

/-! ## Main theorem -/

theorem main_closedness {Ω : Set (E d)} (hd : 0 < d) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} (hN : 1 ≤ N)
    {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hun : ∀ n, un n ∈ NN Ω N) (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    u ∈ NN Ω N := sorry

theorem main_weak {Ω : Set (E d)} (hd : 0 < d) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hun : ∀ n, un n ∈ NN Ω N) (hw : WeakConvW1p p Ω un u) : u ∈ NN Ω N := sorry

/-! ## Section 2 -/

/-- Lemma 2.1. -/
theorem affine_L1_limit {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    {ℓ : ℕ → E d × ℝ} {g : E d → ℝ}
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := sorry

/-- Lemma 2.2. -/
theorem halfspace_W11 {θ : E d × ℝ} (hθ : ‖θ.1‖ = 1) {x₀ : E d} {r : ℝ}
    (hB : (hyp θ ∩ Metric.ball x₀ r).Nonempty) {q : E d × ℝ}
    (hW : InW1p 1 (Metric.ball x₀ r) (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := sorry

/-- (2.2) : an affine function on `Ω` costs at most one neuron. -/
theorem affine_one_neuron {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ℓ : E d × ℝ)
    (hℓ : ℓ.1 ≠ 0) : ∃ (a : ℝ) (w : E d) (b c : ℝ), ‖w‖ = 1 ∧
      ∀ x ∈ Ω, aff ℓ x = a * relu (⟪w, x⟫ + b) + c := sorry

/-! ## Section 3 : sorting the neurons -/

/-- The data of the decomposition (3.2): cluster `k` evaluated with the (sign-corrected)
parameters `w' b'`. -/
def clusterFun {N L : ℕ} (a : Fin N → ℝ) (C : Fin L → Finset (Fin N))
    (w' : Fin N → E d) (b' : Fin N → ℝ) (k : Fin L) (x : E d) : ℝ :=
  ∑ i ∈ C k, a i * relu (⟪w' i, x⟫ + b' i)

/-- Proposition 3.1 (sorting). `K = {k | H_{θ(k)} ∩ Ω ≠ ∅}`. -/
theorem sorting {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} (un : ℕ → NetParams d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (_ : L ≤ N) (C : Fin L → Finset (Fin N))
      (θ : Fin L → E d × ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ) (ℓ : ℕ → E d × ℝ),
      (∀ k, (C k).Nonempty) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (∀ k, ‖(θ k).1‖ = 1) ∧
      (∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k') ∧
      (∀ k, ∀ i ∈ C k, Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k))) ∧
      (∀ n, ∀ x ∈ Ω, (un (φ n)).eval x =
          ∑ k, clusterFun (un (φ n)).a C (w' n) (b' n) k x + aff (ℓ n) x) ∧
      (∀ k, hyp (θ k) ∩ Ω = ∅ → ∀ x ∈ Ω, z (θ k) x < 0) ∧
      -- (i)
      (∀ k, hyp (θ k) ∩ Ω = ∅ → ∀ D, IsCompact D → D ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun (un (φ n)).a C (w' n) (b' n) k x = 0) ∧
      -- (ii)
      (Set.ncard {k : Fin L | (hyp (θ k) ∩ Ω).Nonempty} = N → ∀ n, (ℓ n).1 = 0) := sorry

/-! ## Section 4 : the affine function produced by a cluster -/

/-- Proposition 4.1.  `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n}` as an element of `E × ℝ`. -/
theorem cluster_affine_limit {Ω : Set (E d)} (hΩ : IsOpen Ω) {N L : ℕ}
    {a : ℕ → Fin N → ℝ} {C : Fin L → Finset (Fin N)} {θ : Fin L → E d × ℝ}
    {w' : ℕ → Fin N → E d} {b' : ℕ → Fin N → ℝ} {ℓ : ℕ → E d × ℝ} {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hθ : ∀ k, ‖(θ k).1‖ = 1)
    (hdist : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k')
    (hlim : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k)))
    (hdec : ∀ n, ∀ x ∈ Ω, un n x = ∑ k, clusterFun (a n) C (w' n) (b' n) k x + aff (ℓ n) x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u)
    (k : Fin L) (hk : (hyp (θ k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => ∑ i ∈ C k, a n i • (w' n i, b' n i)) atTop (𝓝 (A • θ k)) := sorry

/-! ## Section 5 -/

/-- Representation (5.1) of the limit, with the neuron count. -/
theorem limit_representation {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} {un : ℕ → NetParams d N} {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => (un n).eval) u) (hu : InW11loc Ω u) :
    ∃ (m : ℕ) (_ : m ≤ N) (A : Fin m → ℝ) (θ : Fin m → E d × ℝ) (ℓ : E d × ℝ),
      (∀ k, ‖(θ k).1‖ = 1) ∧ (∀ k, (hyp (θ k) ∩ Ω).Nonempty) ∧ (m = N → ℓ.1 = 0) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k, A k * relu (z (θ k) x) + aff ℓ x := sorry

/-- Counting: a representation as in (5.1) is a network with `≤ N` neurons. -/
theorem representation_mem_NN {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) {N m : ℕ} (hm : m ≤ N)
    (A : Fin m → ℝ) (θ : Fin m → E d × ℝ) (ℓ : E d × ℝ) (hθ : ∀ k, ‖(θ k).1‖ = 1)
    (hmN : m = N → ℓ.1 = 0) {u : E d → ℝ}
    (hu : u =ᵐ[volume.restrict Ω] fun x => ∑ k, A k * relu (z (θ k) x) + aff ℓ x) :
    u ∈ NN Ω N := sorry

/-! ## Section 6 : consequences, standard facts used as axioms -/

/-- Networks lie in `W^{1,p}(Ω)` (`Ω` bounded): weak gradient `∑ aᵢ 1_{zᵢ>0} wᵢ`. -/
theorem NN_subset_W1p {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (N : ℕ)
    (p : ℝ≥0∞) {u : E d → ℝ} (hu : u ∈ NN Ω N) : InW1p p Ω u := sorry

/-- Rellich–Kondrachov on a ball (not in Mathlib). -/
axiom rellich_kondrachov_ball (x₀ : E d) (r : ℝ) (hr : 0 < r) (M : ℝ≥0∞) (hM : M < ⊤)
    (f : ℕ → E d → ℝ) (hf : ∀ n, W1pBound 1 (Metric.ball x₀ r) M (f n)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (F : E d → ℝ),
      Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖f (φ n) x - F x‖ₑ) atTop (𝓝 0)

/-- Weakly convergent sequences are bounded (uniform boundedness + Riesz). -/
axiom weakConv_bounded {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (E d)} {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (h : WeakConvW1p p Ω un u) : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n, W1pBound p Ω M (un n)

/-- Reflexivity/separability+Banach–Alaoglu for `W^{1,p}`, `1 < p ≤ ∞`. -/
axiom W1p_seq_compact {p : ℝ≥0∞} (hp : 1 < p) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {un : ℕ → E d → ℝ} {M : ℝ≥0∞} (hM : M < ⊤) (h : ∀ n, W1pBound p Ω M (un n)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (u : E d → ℝ), WeakConvW1p p Ω (un ∘ φ) u

/-- `W^{1,1}_loc · Lip_loc ⊂ W^{1,1}_loc` (product rule). -/
axiom W11loc_mul_locLipschitz {Ω : Set (E d)} (hΩ : IsOpen Ω) {u ψ : E d → ℝ}
    (hu : InW11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : InW11loc Ω (fun x => u x * ψ x)

/-- Boundedness of weak limits already inside `main_weak` : `L¹_loc` convergence. -/
theorem weakConv_L1loc {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {un : ℕ → E d → ℝ} {u : E d → ℝ} (h : WeakConvW1p p Ω un u) :
    TendstoL1loc Ω un u := sorry

/-- Corollary 6.1. -/
theorem exists_minimiser {Ω : Set (E d)} (hd : 0 < d) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 < p)
    (J : (E d → ℝ) → EReal) (hJ_bot : ∀ u, J u ≠ ⊥)
    (hJ_ae : ∀ u v, u =ᵐ[volume.restrict Ω] v → J u = J v)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ u, InW1p p Ω u → J u ≤ M → W1pBound p Ω R u)
    (hlsc : ∀ un u, WeakConvW1p p Ω un u → J u ≤ liminf (fun n => J (un n)) atTop) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, J u ≤ J v := sorry

/-- Corollary 6.2. -/
theorem main_closedness_boundary {Ω : Set (E d)} (hd : 0 < d) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} (hN : 1 ≤ N) {φ : E d → ℝ}
    (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hun : ∀ n, ∃ v ∈ NN Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := sorry

/-! ## Sanity checks (sharpness and necessity of hypotheses) -/

/-- Remark 5.2: `|x| ∈ 𝒩₂ ∖ 𝒩₁` on `(-1,1)`. -/
example : (fun x : E 1 => |x 0|) ∈ NN (d := 1) {x | ‖x‖ < 1} 2 ∧
    (fun x : E 1 => |x 0|) ∉ NN (d := 1) {x | ‖x‖ < 1} 1 := sorry

end ReluClosed
