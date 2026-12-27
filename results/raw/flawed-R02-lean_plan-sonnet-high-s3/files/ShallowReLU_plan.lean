import Mathlib

open MeasureTheory Set Filter Topology ENNReal
open scoped InnerProductSpace ContDiff

set_option autoImplicit false

noncomputable section
namespace ShallowReLU

/-! ## 0. Basic definitions -/

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Affine function `x ↦ v ⬝ x + q`, encoded by the pair `(v, q)`; the space `𝒜` of the paper
is `Ed d × ℝ`, with its product topology (= coefficientwise convergence). -/
def aff {d : ℕ} (ℓ : Ed d × ℝ) (x : Ed d) : ℝ := ⟪ℓ.1, x⟫_ℝ + ℓ.2

/-- `z_θ`, the hyperplane `H_θ`; `θ = (w, b)`. -/
abbrev z {d : ℕ} (θ : Ed d × ℝ) : Ed d → ℝ := aff θ
def Hyp {d : ℕ} (θ : Ed d × ℝ) : Set (Ed d) := {x | aff θ x = 0}

/-- Parameters of a one–hidden–layer ReLU network of width `N` (formula (1.1)), `|w i| = 1`. -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → Ed d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Params.eval {d N : ℕ} (P : Params d N) (x : Ed d) : ℝ :=
  ∑ i, P.a i * relu (z (P.w i, P.b i) x) + P.c

/-- `𝒩_N` : functions on `Ω` that agree a.e. on `Ω` with a network (a_i = 0 allowed). -/
def NN (d N : ℕ) (Ω : Set (Ed d)) : Set (Ed d → ℝ) :=
  {u | ∃ P : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = P.eval x}

/-! ### Sobolev notions (Mathlib has no Sobolev spaces on domains) -/

/-- `g` is the weak gradient of `u` on the open set `U`; so `u ∈ W^{1,1}_loc(U)`. -/
def HasWeakGradOn {d : ℕ} (u : Ed d → ℝ) (g : Ed d → Ed d) (U : Set (Ed d)) : Prop :=
  LocallyIntegrableOn u U ∧ LocallyIntegrableOn g U ∧
  ∀ φ : Ed d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i : Fin d, ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x, g x i * φ x

def InW11loc {d : ℕ} (u : Ed d → ℝ) (U : Set (Ed d)) : Prop := ∃ g, HasWeakGradOn u g U

/-- Convergence in `L¹_loc(Ω)`. -/
def TendstoL1loc {d : ℕ} (u : ℕ → Ed d → ℝ) (v : Ed d → ℝ) (Ω : Set (Ed d)) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `‖u‖_{W^{1,p}(Ω)}`, `= ⊤` if `u` has no weak gradient (the infimum is over the a.e.-unique
weak gradient). -/
def sobNorm {d : ℕ} (p : ℝ≥0∞) (Ω : Set (Ed d)) (u : Ed d → ℝ) : ℝ≥0∞ :=
  ⨅ (g : Ed d → Ed d) (_ : HasWeakGradOn u g Ω),
    eLpNorm u p (volume.restrict Ω) + eLpNorm (fun x => ‖g x‖) p (volume.restrict Ω)

/-- Weak convergence in `W^{1,p}(Ω)` (`q` the conjugate exponent; for `p = ∞`, `q = 1` and this is
weak-* convergence).  Formulated through the standard description of the (pre)dual of `W^{1,p}`
by pairs `(f₀, f) ∈ L^q × (L^q)^d`; genuine weak convergence implies this, since these are
bounded linear functionals. -/
def WeakConvW1p {d : ℕ} (p q : ℝ≥0∞) (Ω : Set (Ed d)) (u : ℕ → Ed d → ℝ) (u' : Ed d → ℝ) : Prop :=
  ∃ (g : ℕ → Ed d → Ed d) (g' : Ed d → Ed d),
    (∀ n, HasWeakGradOn (u n) (g n) Ω) ∧ HasWeakGradOn u' g' Ω ∧
    (∀ n, MemLp (u n) p (volume.restrict Ω) ∧ MemLp (g n) p (volume.restrict Ω)) ∧
    MemLp u' p (volume.restrict Ω) ∧ MemLp g' p (volume.restrict Ω) ∧
    ∀ (f₀ : Ed d → ℝ) (f : Ed d → Ed d),
      MemLp f₀ q (volume.restrict Ω) → MemLp f q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, (u n x * f₀ x + ⟪g n x, f x⟫_ℝ)) atTop
        (𝓝 (∫ x in Ω, (u' x * f₀ x + ⟪g' x, f x⟫_ℝ)))

/-! ## 1. Standard results used as axioms -/

/-- Rellich–Kondrachov on a ball, in the form "the compact embedding `W^{1,1}(B) ↪ L¹(B)` maps
weakly convergent sequences to norm convergent ones". -/
axiom rellich_ball {d : ℕ} (c : Ed d) (r : ℝ) (hr : 0 < r)
    (v : ℕ → Ed d → ℝ) (v' : Ed d → ℝ)
    (h : WeakConvW1p 1 ∞ (Metric.ball c r) v v') :
    Tendsto (fun n => ∫⁻ x in Metric.ball c r, ‖v n x - v' x‖ₑ) atTop (𝓝 0)

/-- Reflexivity of `W^{1,p}` for `1 < p < ∞`, and sequential weak-* compactness of bounded sets for
`p = ∞` (`W^{1,p}(Ω)` is a closed subspace of `(L^p)^{d+1}`). -/
axiom exists_weakly_convergent_subseq {d : ℕ} (Ω : Set (Ed d)) (hΩ : IsOpen Ω)
    (p q : ℝ≥0∞) (hp : 1 < p) (hpq : p.HolderConjugate q)
    (u : ℕ → Ed d → ℝ) (R : ℝ≥0∞) (hR : R < ⊤) (hu : ∀ n, sobNorm p Ω (u n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (u' : Ed d → ℝ), StrictMono φ ∧ sobNorm p Ω u' < ⊤ ∧
      WeakConvW1p p q Ω (u ∘ φ) u'

/-- Lipschitz functions are `W^{1,∞}_loc` with weak gradient the a.e. gradient (Rademacher). -/
axiom lipschitz_hasWeakGrad {d : ℕ} {K : NNReal} {u : Ed d → ℝ} (hu : LipschitzWith K u)
    (U : Set (Ed d)) : HasWeakGradOn u (fun x => gradient u x) U

/-- Product rule for `W^{1,1}_loc` functions times locally Lipschitz functions (Evans, Gilbarg–Trudinger):
`∇(ψ u) = ψ ∇u + u ∇ψ`, where `ψ` is locally Lipschitz on `U` and `∇ψ` its a.e. gradient. -/
axiom hasWeakGrad_mul_locLipschitz {d : ℕ} {U : Set (Ed d)} (hU : IsOpen U)
    {u : Ed d → ℝ} {g : Ed d → Ed d} (hu : HasWeakGradOn u g U)
    {ψ : Ed d → ℝ} (hψ : LocallyLipschitzOn U ψ) :
    HasWeakGradOn (fun x => ψ x * u x) (fun x => ψ x • g x + u x • gradient ψ x) U

/-! ## 2. Elementary lemmas on weak gradients (all provable from Mathlib's fundamental lemma
`IsOpen.ae_eq_of_integral_contDiff_smul_eq`, `LocallyIntegrableOn` API) -/

section weak
variable {d : ℕ}

lemma HasWeakGradOn.mono {u : Ed d → ℝ} {g : Ed d → Ed d} {U V : Set (Ed d)} (hUV : V ⊆ U)
    (hV : IsOpen V) (h : HasWeakGradOn u g U) : HasWeakGradOn u g V := sorry

lemma HasWeakGradOn.congr_ae {u v : Ed d → ℝ} {g : Ed d → Ed d} {U : Set (Ed d)}
    (h : HasWeakGradOn u g U) (huv : u =ᵐ[volume.restrict U] v) : HasWeakGradOn v g U := sorry

lemma HasWeakGradOn.sub_aff {u : Ed d → ℝ} {g : Ed d → Ed d} {U : Set (Ed d)}
    (h : HasWeakGradOn u g U) (m : Ed d × ℝ) :
    HasWeakGradOn (fun x => u x - aff m x) (fun x => g x - m.1) U := sorry

/-- weak gradient is a.e. unique -/
lemma HasWeakGradOn.unique {u : Ed d → ℝ} {g g' : Ed d → Ed d} {U : Set (Ed d)} (hU : IsOpen U)
    (h : HasWeakGradOn u g U) (h' : HasWeakGradOn u g' U) : g =ᵐ[volume.restrict U] g' := sorry

/-- A network is Lipschitz hence in every `W^{1,p}(Ω)`, `Ω` bounded open. -/
lemma Params.lipschitz {N : ℕ} (P : Params d N) : ∃ K : NNReal, LipschitzWith K P.eval := sorry

lemma NN_subset_sob {N : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) {u : Ed d → ℝ} (hu : u ∈ NN d N Ω) : sobNorm p Ω u < ⊤ := sorry

end weak

/-! ## 3. Section 2 of the paper: affine functions -/

section prelim
variable {d : ℕ}

/-- (2.1) -/
lemma relu_neg_identity (a t : ℝ) : a * relu t = a * relu (-t) + a * t := sorry

/-- (2.2): an affine function on a bounded set costs at most one neuron. -/
lemma aff_eq_one_neuron {Ω : Set (Ed d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) (v : Ed d) (q : ℝ)
    (hv : v ≠ 0) : ∀ x ∈ Ω, aff (v, q) x = ‖v‖ * relu (⟪‖v‖⁻¹ • v, x⟫_ℝ + ρ) + (q - ‖v‖ * ρ) := sorry

/-- **Lemma 2.1.**  Proof: `L¹(K)`-seminorm is a norm on the finite-dimensional space `𝒜`
(`LinearMap.antilipschitz_of_...`/`LinearEquiv.toContinuousLinearEquiv`, injective since a
continuous function vanishing a.e. on `interior K ≠ ∅` vanishes there, then everywhere). -/
theorem lemma21 {K : Set (Ed d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Ed d × ℝ) (g : Ed d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ' : Ed d × ℝ, Tendsto ℓ atTop (𝓝 ℓ') ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff ℓ' x := sorry

/-- An affine function vanishing on a hyperplane is a multiple of its equation. -/
lemma aff_eq_smul_of_vanish_on_hyp {θ q : Ed d × ℝ} (hθ : ‖θ.1‖ = 1)
    (h : ∀ x ∈ Hyp θ, aff q x = 0) : ∃ A : ℝ, q = A • θ := sorry

/-- **Lemma 2.2.**  (The paper states it for a ball `B`; any open `B` works.)
Proof plan: rotate coordinates so `w = e₁` (orthonormal basis extension,
`OrthonormalBasis.measurePreserving_measurableEquiv`, `volume_preserving_piFinSuccAbove`);
identity (2.3) via Fubini and 1-D integration by parts on `Ioi` (`integral_Ioi_mul_deriv_eq_deriv_mul`);
test with `φ = ψ · χ(m z)` and dominated convergence ⟹ `q = 0` on `H ∩ B`. -/
theorem lemma22 {B : Set (Ed d)} (hB : IsOpen B) {θ : Ed d × ℝ} (hθ : ‖θ.1‖ = 1)
    (hne : (Hyp θ ∩ B).Nonempty) (q : Ed d × ℝ)
    (h : InW11loc (fun x => if 0 < z θ x then aff q x else 0) B) :
    ∃ A : ℝ, q = A • θ := sorry

end prelim

/-! ## 4. Section 3: sorting the neurons -/

section sorting
variable {d N : ℕ}

/-- Output of Proposition 3.1 (data after passing to a subsequence).  Neurons `i` with
`cls i = none` have been absorbed in the affine part `ℓ n`; the others are grouped into `L`
clusters; signs `θ_{i,n} ↦ -θ_{i,n}` have been performed. -/
structure Decomp (d N : ℕ) where
  L : ℕ
  hL : L ≤ N
  cls : Fin N → Option (Fin L)
  surj : ∀ k : Fin L, ∃ i, cls i = some k
  θ : Fin L → Ed d × ℝ                       -- limit parameters `θ^{(k)}`
  hθ : ∀ k, ‖(θ k).1‖ = 1
  distinct : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k'     -- pairwise different hyperplanes
  a : Fin N → ℕ → ℝ
  par : Fin N → ℕ → Ed d × ℝ                 -- (θ_{i,n}) after sign changes
  hpar : ∀ i n, ‖(par i n).1‖ = 1
  ℓ : ℕ → Ed d × ℝ                           -- affine part ℓ_n
  conv : ∀ i k, cls i = some k → Tendsto (fun n => par i n) atTop (𝓝 (θ k))

namespace Decomp
variable (D : Decomp d N)

/-- `v_{k,n}` -/
def v (k : Fin D.L) (n : ℕ) (x : Ed d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.cls i = some k), D.a i n * relu (z (D.par i n) x)

/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n}` as an element of `𝒜 = Ed d × ℝ`. -/
def P (k : Fin D.L) (n : ℕ) : Ed d × ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.cls i = some k), D.a i n • D.par i n

/-- `K = {k | H_k ∩ Ω ≠ ∅}` -/
def K (Ω : Set (Ed d)) : Set (Fin D.L) := {k | (Hyp (D.θ k) ∩ Ω).Nonempty}

end Decomp

/-- **Proposition 3.1.**  `Ω` bounded, open, connected. -/
theorem prop31 {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (P : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ) (D : Decomp d N), StrictMono φ ∧
      -- parameters are those of the subsequence, up to sign
      (∀ i n, D.a i n = (P (φ n)).a i) ∧
      (∀ i n, D.par i n = ((P (φ n)).w i, (P (φ n)).b i) ∨
              D.par i n = -((P (φ n)).w i, (P (φ n)).b i)) ∧
      -- decomposition (3.2)
      (∀ n, ∀ x ∈ Ω, (P (φ n)).eval x = ∑ k, D.v k n x + aff (D.ℓ n) x) ∧
      -- (i)
      (∀ k, k ∉ D.K Ω → ∀ Dc : Set (Ed d), IsCompact Dc → Dc ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0) ∧
      -- (ii)
      ((D.K Ω).ncard = N → ∀ n, (D.ℓ n).1 = 0) := sorry

end sorting

/-! ## 5. Sections 4–5 -/

section main
variable {d N : ℕ} {Ω : Set (Ed d)}

/-- **Proposition 4.1.** -/
theorem prop41 (D : Decomp d N) (hΩo : IsOpen Ω)
    (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (hdec : ∀ n, ∀ x ∈ Ω, un n x = ∑ k, D.v k n x + aff (D.ℓ n) x)
    (hconv : TendstoL1loc un u Ω) (hu : InW11loc u Ω) (k : Fin D.L) (hk : k ∈ D.K Ω) :
    ∃ A : ℝ, Tendsto (fun n => D.P k n) atTop (𝓝 (A • D.θ k)) := sorry

open Classical in
/-- **Proposition 5.1.** -/
theorem prop51 (D : Decomp d N) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (hdec : ∀ n, ∀ x ∈ Ω, un n x = ∑ k, D.v k n x + aff (D.ℓ n) x)
    (hvanish : ∀ k, k ∉ D.K Ω → ∀ Dc : Set (Ed d), IsCompact Dc → Dc ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0)
    (hconv : TendstoL1loc un u Ω) (hu : InW11loc u Ω)
    (A : Fin D.L → ℝ) (hA : ∀ k ∈ D.K Ω, Tendsto (fun n => D.P k n) atTop (𝓝 (A k • D.θ k))) :
    ∃ ℓ : Ed d × ℝ, Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ Finset.univ.filter (fun k => k ∈ D.K Ω), A k * relu (z (D.θ k) x) + aff ℓ x := sorry

/-- Counting step: `∑_{k ∈ S} A_k σ(z_k) + ℓ ∈ 𝒩_N` when `|S| < N`, or `|S| ≤ N` and `ℓ` constant
(use (2.2) for `ℓ`). -/
lemma count_neurons (hΩb : Bornology.IsBounded Ω) {ι : Type} (S : Finset ι) (hS : S.card ≤ N)
    (θ : ι → Ed d × ℝ) (hθ : ∀ k, ‖(θ k).1‖ = 1) (A : ι → ℝ) (ℓ : Ed d × ℝ)
    (hℓ : S.card < N ∨ ℓ.1 = 0) :
    (fun x => ∑ k ∈ S, A k * relu (z (θ k) x) + aff ℓ x) ∈ NN d N Ω := sorry

/-- **Theorem 1.1 (first statement).** -/
theorem theorem11 (hd : 1 ≤ d) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (hN : 1 ≤ N) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (hn : ∀ n, un n ∈ NN d N Ω) (hconv : TendstoL1loc un u Ω) (hu : InW11loc u Ω) :
    u ∈ NN d N Ω := sorry

/-- Weak `W^{1,p}(Ω)` convergence restricts to weak `W^{1,1}(B)` convergence on balls `B ⋐ Ω`. -/
lemma weakConv_restrict_ball (hΩo : IsOpen Ω) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p.HolderConjugate q)
    {un : ℕ → Ed d → ℝ} {u : Ed d → ℝ} (h : WeakConvW1p p q Ω un u)
    (c : Ed d) (r : ℝ) (hB : Metric.closedBall c r ⊆ Ω) :
    WeakConvW1p 1 ∞ (Metric.ball c r) un u := sorry

/-- Weak convergence in `W^{1,p}(Ω)` (`1 ≤ p < ∞`) or weak-* (`p = ∞`) gives `L¹_loc` convergence
and `u ∈ W^{1,1}_loc`. -/
lemma weakConv_imp_L1loc (hΩo : IsOpen Ω) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p.HolderConjugate q)
    {un : ℕ → Ed d → ℝ} {u : Ed d → ℝ} (h : WeakConvW1p p q Ω un u) :
    TendstoL1loc un u Ω ∧ InW11loc u Ω := sorry

/-- **Theorem 1.1 (second statement).** -/
theorem theorem11_weak (hd : 1 ≤ d) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p.HolderConjugate q)
    (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ) (hn : ∀ n, un n ∈ NN d N Ω)
    (h : WeakConvW1p p q Ω un u) : u ∈ NN d N Ω := sorry

/-! ## 6. Consequences -/

/-- **Corollary 6.1.**  `E : W^{1,p} → (-∞, ∞]` is encoded as a function on all functions that is
a.e.-invariant. -/
theorem corollary61 (hd : 1 ≤ d) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p.HolderConjugate q)
    (E : (Ed d → ℝ) → WithTop ℝ)
    (hE_ae : ∀ u v, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ u, sobNorm p Ω u < ⊤ → E u ≤ M → sobNorm p Ω u ≤ R)
    (hlsc : ∀ (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ), (∀ n, sobNorm p Ω (un n) < ⊤) →
        sobNorm p Ω u < ⊤ → WeakConvW1p p q Ω un u → E u ≤ liminf (fun n => E (un n)) atTop) :
    ∃ u ∈ NN d N Ω, ∀ v ∈ NN d N Ω, E u ≤ E v := sorry

/-- **Corollary 6.2.** -/
theorem corollary62 (hd : 1 ≤ d) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) (φ : Ed d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφ : LocallyLipschitzOn Ω φ)
    (un : ℕ → Ed d → ℝ) (hn : ∀ n, ∃ v ∈ NN d N Ω, ∀ x ∈ Ω, un n x = φ x * v x)
    (u : Ed d → ℝ) (hconv : TendstoL1loc un u Ω) (hu : InW11loc u Ω) :
    ∃ v ∈ NN d N Ω, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := sorry

/-! ### Examples (sharpness) -/

/-- Example 6.3: `n σ(x+1/n) - n σ(x) → 1_{x>0}` in `L¹_loc(-1,1)`, a limit not in `𝒩_2`. -/
example : ∃ (un : ℕ → Ed 1 → ℝ) (u : Ed 1 → ℝ),
    (∀ n, un n ∈ NN 1 2 (Metric.ball 0 1)) ∧ TendstoL1loc un u (Metric.ball 0 1) ∧
    u ∉ NN 1 2 (Metric.ball 0 1) := sorry

/-- Remark 5.2: `|x| ∈ 𝒩₂ \ 𝒩₁` on `(-1,1)`. -/
example : (fun x : Ed 1 => |x 0|) ∈ NN 1 2 (Metric.ball 0 1) ∧
    (fun x : Ed 1 => |x 0|) ∉ NN 1 1 (Metric.ball 0 1) := sorry

end main
end ShallowReLU
