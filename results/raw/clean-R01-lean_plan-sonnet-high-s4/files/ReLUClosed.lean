import Mathlib

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace ReLUClosed

/-- ambient space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A neuron parameter `θ = (w,b)` with `|w| = 1`. Topology/compactness come for free:
`Θ d` is a proper metric space (product of the compact sphere and `ℝ`). -/
abbrev Θ (d : ℕ) := Metric.sphere (0 : E d) 1 × ℝ

instance (d : ℕ) : ProperSpace (Θ d) := inferInstance

/-- `z_θ(x) = w·x + b`. -/
def z {d} (θ : Θ d) (x : E d) : ℝ := ⟪(θ.1 : E d), x⟫ + θ.2

/-- the hyperplane `H_θ` -/
def hyp {d} (θ : Θ d) : Set (E d) := {x | z θ x = 0}

/-- `-θ` (as a function, `Neg` on the sphere × ℝ). -/
def negΘ {d} (θ : Θ d) : Θ d := (⟨-(θ.1 : E d), by simp⟩, -θ.2)

/-- The width-`N` shallow network with parameters `(a, θ, c)`, as a function on all of `ℝ^d`. -/
def netFun {d N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Θ d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- `𝒩_N` as in (1.1): functions on `Ω` given by a network with at most `N` neurons
(`a i = 0` allowed). -/
def NN {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Θ d) (c : ℝ), ∀ x ∈ Ω, u x = netFun a θ c x}

/-- "`u ∈ 𝒩_N` as an element of `L¹_loc(Ω)`": a.e. equal on `Ω` to a network. -/
def NNae {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] v}

/-- `uₙ → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-! ### Weak derivatives and Sobolev spaces (not in Mathlib for open `Ω`) -/

/-- Test functions on `Ω`. (Alternatively reuse Mathlib's `TestFunction` `𝓓(Ω, ℝ)`.) -/
def IsTest {d : ℕ} (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak derivative of `u` on `Ω` in direction `v`. -/
def HasWeakDirDeriv {d : ℕ} (Ω : Set (E d)) (u g : E d → ℝ) (v : E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ, IsTest Ω φ → ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, g x * φ x

/-- `G` is the weak gradient of `u`. -/
def HasWeakGrad {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (G : E d → E d) : Prop :=
  ∀ i : Fin d, HasWeakDirDeriv Ω u (fun x => G x i) (EuclideanSpace.single i 1)

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def InW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ G, HasWeakGrad Ω u G

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `G`. -/
def HasW1p {d : ℕ} (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ) (G : E d → E d) : Prop :=
  HasWeakGrad Ω u G ∧ MemLp u p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω)

/-- Weak (`p<∞`) / weak-∗ (`p=∞`) convergence in `W^{1,p}(Ω)`, in its concrete form
(duality with `L^q × L^q`, via the isometric embedding `u ↦ (u,∇u)` into `L^p × (L^p)^d`;
equivalent to the abstract notion by Hahn–Banach / Riesz). -/
def WeakConvW1p {d : ℕ} (p : ℝ≥0∞) (Ω : Set (E d))
    (u : ℕ → E d → ℝ) (G : ℕ → E d → E d) (u₀ : E d → ℝ) (G₀ : E d → E d) : Prop :=
  (∀ n, HasW1p p Ω (u n) (G n)) ∧ HasW1p p Ω u₀ G₀ ∧
  ∀ (q : ℝ≥0∞), q.HolderConjugate p → ∀ (h : E d → ℝ) (H : E d → E d),
    MemLp h q (volume.restrict Ω) → MemLp H q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, (u n x * h x + ⟪G n x, H x⟫)) atTop
      (𝓝 (∫ x in Ω, (u₀ x * h x + ⟪G₀ x, H x⟫)))


/-! ### Affine functions -/

/-- The space `A` of affine functions `x ↦ v·x + q` (finite-dimensional normed space,
dimension `d+1`; convergence "in `A`" is convergence in this topology). -/
abbrev Aff (d : ℕ) := (E d →L[ℝ] ℝ) × ℝ

def evalAff {d} (ℓ : Aff d) (x : E d) : ℝ := ℓ.1 x + ℓ.2

/-- `z_θ` as an element of `A`. -/
def zAff {d} (θ : Θ d) : Aff d := (innerSL ℝ (θ.1 : E d), θ.2)

/-! ### Standard results from the literature, not in Mathlib (axioms) -/

/-- Rellich–Kondrachov on a ball: bounded sequences in `W^{1,1}(B)` have `L¹(B)`-convergent
subsequences. -/
axiom rellich_ball {d : ℕ} (c : E d) (r : ℝ) (hr : 0 < r) (u : ℕ → E d → ℝ) (G : ℕ → E d → E d)
    (hW : ∀ n, HasW1p 1 (ball c r) (u n) (G n))
    (hb : ∃ M : ℝ, ∀ n, ∫ x in ball c r, (|u n x| + ‖G n x‖) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧
      Tendsto (fun n => ∫⁻ x in ball c r, ‖u (φ n) x - v x‖ₑ) atTop (𝓝 0)

/-- Weakly (weak-∗) convergent sequences in `W^{1,p}` are bounded (Banach–Steinhaus). -/
axiom weakConv_bounded {d : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p) (Ω : Set (E d))
    (u : ℕ → E d → ℝ) (G : ℕ → E d → E d) (u₀ : E d → ℝ) (G₀ : E d → E d)
    (h : WeakConvW1p p Ω u G u₀ G₀) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n, eLpNorm (u n) p (volume.restrict Ω) + eLpNorm (G n) p (volume.restrict Ω) ≤ M

/-- Weak (`1<p<∞`, reflexivity) / weak-∗ (`p=∞`, separability of `L¹`) sequential compactness
of bounded sets of `W^{1,p}(Ω)`. -/
axiom weak_seq_compact {d : ℕ} (p : ℝ≥0∞) (hp : 1 < p) (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (u : ℕ → E d → ℝ) (G : ℕ → E d → E d) (M : ℝ≥0∞) (hM : M < ⊤)
    (hW : ∀ n, HasW1p p Ω (u n) (G n))
    (hb : ∀ n, eLpNorm (u n) p (volume.restrict Ω) + eLpNorm (G n) p (volume.restrict Ω) ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : E d → ℝ) (G₀ : E d → E d), StrictMono φ ∧
      WeakConvW1p p Ω (u ∘ φ) (G ∘ φ) u₀ G₀

/-- Product rule: `W^{1,1}_loc · Lipschitz_loc ⊆ W^{1,1}_loc` (Lipschitz functions are in
`W^{1,∞}_loc`; Rademacher). Needed only for Corollary 6.2. -/
axiom InW11loc.mul_locLipschitz {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {u ψ : E d → ℝ}
    (hu : InW11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : InW11loc Ω (fun x => u x * ψ x)

/-! ### Section 2: preliminaries -/

/-- Eq. (2.1) -/
theorem relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2) on a bounded set: an affine function costs at most one neuron. -/
theorem affine_one_neuron {d : ℕ} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (ℓ : Aff d) (hℓ : ℓ.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Θ d) (c : ℝ), ∀ x ∈ Ω, evalAff ℓ x = a * relu (z θ x) + c := by
  sorry

/-- Lemma 2.1. -/
theorem lemma_2_1 {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖evalAff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = evalAff ℓ₀ x := by
  sorry

/-- Parametrisation of the hyperplane `H_θ` by `w^⊥`. -/
def hypPt {d : ℕ} (θ : Θ d) (y : (ℝ ∙ (θ.1 : E d))ᗮ) : E d := (y : E d) - θ.2 • (θ.1 : E d)

/-- Half-space integration by parts, in coordinates (so no surface measure is needed):
`∫_{z_θ>0} ∂_w F = - ∫_{w^⊥} F(y - b w) dy`.  Proof: isometry `E d ≃ₗᵢ ℝ × w^⊥`, Fubini,
1-D FTC. Used by Lemma 2.2 and by `relu_hasWeakGrad`. -/
theorem halfspace_ibp {d : ℕ} (θ : Θ d) (F : E d → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ∫ x in {x | 0 < z θ x}, fderiv ℝ F x (θ.1 : E d) = - ∫ y : (ℝ ∙ (θ.1 : E d))ᗮ, F (hypPt θ y) := by
  sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 {d : ℕ} (c : E d) (r : ℝ) (θ : Θ d) (hH : (hyp θ ∩ ball c r).Nonempty)
    (q : Aff d)
    (hq : ∃ G, HasW1p 1 (ball c r) (fun x => if 0 < z θ x then evalAff q x else 0) G) :
    ∃ A : ℝ, q = A • zAff θ := by
  sorry

/-- The ReLU of an affine form is weakly differentiable with gradient `1_{z>0} w`
(needed for `NN ⊆ W^{1,p}`, Cor. 6.1). -/
theorem relu_hasWeakGrad {d : ℕ} (Ω : Set (E d)) (θ : Θ d) :
    HasWeakGrad Ω (fun x => relu (z θ x)) (fun x => if 0 < z θ x then (θ.1 : E d) else 0) := by
  sorry

theorem NN_hasW1p {d : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (N : ℕ) (p : ℝ≥0∞)
    {u : E d → ℝ} (hu : u ∈ NN Ω N) : ∃ G, HasW1p p Ω u G := by
  sorry

/-! ### Section 3: sorting the neurons -/

/-- Data of a cluster decomposition (3.2) of a sequence of networks `u n` on `Ω`.
`κ i = some k` means neuron `i` lies in cluster `C_k`; `κ i = none` means the neuron is
absorbed into the affine part `ℓ n`.  `θ n i` are the parameters after the sign flips. -/
structure Decomp {d : ℕ} (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  L : ℕ
  κ : Fin N → Option (Fin L)
  κ_surj : ∀ k, ∃ i, κ i = some k                          -- clusters non-empty
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Θ d
  θlim : Fin L → Θ d
  ℓ : ℕ → Aff d
  distinct : ∀ k k', k ≠ k' → θlim k ≠ θlim k' ∧ θlim k ≠ negΘ (θlim k')   -- pairwise different `H_k`
  conv : ∀ i k, κ i = some k → Tendsto (fun n => θ n i) atTop (𝓝 (θlim k))
  neg_outside : ∀ k, hyp (θlim k) ∩ Ω = ∅ → ∀ x ∈ Ω, z (θlim k) x < 0
  repr : ∀ n, ∀ x ∈ Ω,
    u n x = ∑ i, (if κ i = none then 0 else a n i * relu (z (θ n i) x)) + evalAff (ℓ n) x

namespace Decomp
variable {d N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ} (D : Decomp Ω N u)

/-- `v_{k,n}` -/
def v (k : Fin D.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i with D.κ i = some k, D.a n i * relu (z (D.θ n i) x)

/-- `P_{k,n}` (4.1) -/
def P (k : Fin D.L) (n : ℕ) : Aff d :=
  ∑ i with D.κ i = some k, D.a n i • zAff (D.θ n i)

/-- `K = {k : H_k ∩ Ω ≠ ∅}` -/
def Kset (Ω : Set (E d)) : Set (Fin D.L) := {k | (hyp (D.θlim k) ∩ Ω).Nonempty}

theorem repr' (n : ℕ) (x : E d) (hx : x ∈ Ω) :
    u n x = ∑ k, D.v k n x + evalAff (D.ℓ n) x := by
  sorry

/-- Prop 3.1 (i). -/
theorem vanish_outside {k : Fin D.L} (hk : k ∉ D.Kset Ω) {Dc : Set (E d)} (hD : IsCompact Dc)
    (hDΩ : Dc ⊆ Ω) : ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0 := by
  sorry

end Decomp

/-- Proposition 3.1. -/
theorem prop_3_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Θ d) (c : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (D : Decomp Ω N (fun n => netFun (a (φ n)) (θ (φ n)) (c (φ n)))),
      StrictMono φ ∧ ((D.Kset Ω).ncard = N → ∀ n, (D.ℓ n).1 = 0) := by
  sorry

/-! ### Section 4 -/

/-- the local form (4.2) -/
theorem local_form {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {un : ℕ → E d → ℝ} (D : Decomp Ω N un) {u : E d → ℝ}
    (hu : TendstoL1loc Ω un u) {k : Fin D.L} (hk : k ∈ D.Kset Ω) :
    ∃ (x₀ : E d) (r : ℝ) (m q : Aff d), x₀ ∈ hyp (D.θlim k) ∧ 0 < r ∧ closedBall x₀ r ⊆ Ω ∧
      (∀ j, j ≠ k → Disjoint (closedBall x₀ r) (hyp (D.θlim j))) ∧
      Tendsto (D.P k) atTop (𝓝 q) ∧
      (fun x => u x) =ᵐ[volume.restrict (ball x₀ r)]
        fun x => evalAff m x + if 0 < z (D.θlim k) x then evalAff q x else 0 := by
  sorry

/-- Proposition 4.1. -/
theorem prop_4_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {un : ℕ → E d → ℝ} (D : Decomp Ω N un) {u : E d → ℝ}
    (hu : TendstoL1loc Ω un u) (hW : InW11loc Ω u) {k : Fin D.L} (hk : k ∈ D.Kset Ω) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • zAff (D.θlim k))) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1. -/
theorem prop_5_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {un : ℕ → E d → ℝ} (D : Decomp Ω N un) {u : E d → ℝ}
    (hu : TendstoL1loc Ω un u) (A : Fin D.L → ℝ)
    (hA : ∀ k ∈ D.Kset Ω, Tendsto (D.P k) atTop (𝓝 (A k • zAff (D.θlim k)))) :
    ∃ ℓ₀ : Aff d, Tendsto D.ℓ atTop (𝓝 ℓ₀) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ (D.Kset Ω).toFinite.toFinset, A k * relu (z (D.θlim k) x) + evalAff ℓ₀ x := by
  sorry

/-- Neuron counting at the end of the proof of Thm 1.1. -/
theorem mem_NN_of_cluster_form {d N L : ℕ} {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    (θlim : Fin L → Θ d) (K : Finset (Fin L)) (hK : K.card ≤ N) (A : Fin L → ℝ) (ℓ : Aff d)
    (hℓ : K.card = N → ℓ.1 = 0) :
    (fun x => ∑ k ∈ K, A k * relu (z (θlim k) x) + evalAff ℓ x) ∈ NN Ω N := by
  sorry

theorem TendstoL1loc.congr_ae {d : ℕ} {Ω : Set (E d)} {u u' : ℕ → E d → ℝ} {v : E d → ℝ}
    (h : TendstoL1loc Ω u v) (h' : ∀ n, u n =ᵐ[volume.restrict Ω] u' n) : TendstoL1loc Ω u' v := by
  sorry

theorem TendstoL1loc.comp_strictMono {d : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (h : TendstoL1loc Ω u v) {φ : ℕ → ℕ} (hφ : StrictMono φ) : TendstoL1loc Ω (u ∘ φ) v := by
  sorry

/-- **Theorem 1.1, first statement.** -/
theorem main_theorem {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (hN : 1 ≤ N) {un : ℕ → E d → ℝ} (hn : ∀ n, un n ∈ NNae Ω N)
    {u : E d → ℝ} (hu : TendstoL1loc Ω un u) (hW : InW11loc Ω u) : u ∈ NNae Ω N := by
  sorry

/-- From weak convergence to `L¹_loc` convergence (Rellich on balls + boundedness + subsequence
argument). -/
theorem weakConv_L1loc {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → E d → ℝ} {G : ℕ → E d → E d} {u₀ : E d → ℝ} {G₀ : E d → E d}
    (h : WeakConvW1p p Ω u G u₀ G₀) : TendstoL1loc Ω u u₀ := by
  sorry

/-- **Theorem 1.1, second statement** (weak for `p<∞`, weak-∗ for `p=∞`). -/
theorem main_theorem_weak {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {un : ℕ → E d → ℝ} {G : ℕ → E d → E d} {u : E d → ℝ} {G₀ : E d → E d}
    (hn : ∀ n, un n ∈ NNae Ω N) (h : WeakConvW1p p Ω un G u G₀) : u ∈ NNae Ω N := by
  sorry

/-! ### Section 6 -/

/-- Corollary 6.1 (`E : W^{1,p} → (-∞,∞]`, modelled on `EReal` with `E ≠ ⊥`; it must be
a.e.-invariant since `W^{1,p}` consists of classes). -/
theorem cor_6_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 < p)
    (Φ : (E d → ℝ) → EReal) (hbot : ∀ u, Φ u ≠ ⊥)
    (hae : ∀ u v, u =ᵐ[volume.restrict Ω] v → Φ u = Φ v)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ u G, HasW1p p Ω u G → Φ u ≤ M →
      eLpNorm u p (volume.restrict Ω) + eLpNorm G p (volume.restrict Ω) ≤ R)
    (hlsc : ∀ u G u₀ G₀, WeakConvW1p p Ω u G u₀ G₀ → Φ u₀ ≤ liminf (fun n => Φ (u n)) atTop) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, Φ u ≤ Φ v := by
  sorry

/-- Corollary 6.2. -/
theorem cor_6_2 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (hN : 1 ≤ N) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφL : LocallyLipschitzOn Ω φ) {un : ℕ → E d → ℝ}
    (hn : ∀ n, ∃ v ∈ NNae Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    {u : E d → ℝ} (hu : TendstoL1loc Ω un u) (hW : InW11loc Ω u) :
    ∃ v ∈ NNae Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

/-- `Ω = (-1,1) ⊂ ℝ^1`. -/
def I1 : Set (E 1) := {x | -1 < x 0 ∧ x 0 < 1}

/-- Example 6.3 (`d = 1`, `Ω = (-1,1)`): the `W^{1,1}_loc` hypothesis is needed. -/
example : ∃ (un : ℕ → E 1 → ℝ) (u : E 1 → ℝ),
    (∀ n, un n ∈ NN (I1) 2) ∧ TendstoL1loc (I1) un u ∧
    ¬ InW11loc (I1) u ∧ ∀ M, u ∉ NNae (I1) M := by
  sorry

/-- Remark 5.2: sharpness `|x| ∈ 𝒩₂ \ 𝒩₁`. -/
example : (fun x : E 1 => |x 0|) ∈ NN (I1) 2 ∧
    (fun x : E 1 => |x 0|) ∉ NNae (I1) 1 := by
  sorry

end ReLUClosed
