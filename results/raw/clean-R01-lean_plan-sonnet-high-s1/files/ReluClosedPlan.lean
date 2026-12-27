import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace ReluClosed

/-! ## 0. Basic definitions -/

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU `σ(t) = max t 0`. -/
def relu (t : ℝ) : ℝ := max t 0

variable {d N : ℕ} {Ω : Set (Rd d)}

/-- Hyperplane parameters `θ = (w, b)`, `|w| = 1`. -/
@[ext] structure Param (d : ℕ) where
  w : Rd d
  b : ℝ
  norm_w : ‖w‖ = 1

instance : TopologicalSpace (Param d) :=
  TopologicalSpace.induced (fun θ => (θ.w, θ.b)) inferInstance

namespace Param
/-- `z_θ(x) = w ⬝ x + b`. -/
def z (θ : Param d) (x : Rd d) : ℝ := ⟪θ.w, x⟫ + θ.b
/-- `H_θ`. -/
def hyperplane (θ : Param d) : Set (Rd d) := {x | θ.z x = 0}
/-- `-θ`. -/
def neg (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by simp [θ.norm_w]⟩
end Param

/-- A shallow network `x ↦ ∑ aᵢ σ(zθᵢ x) + c` with `N` neurons. -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval (n : Net d N) (x : Rd d) : ℝ :=
  ∑ i, n.a i * relu ((n.θ i).z x) + n.c

/-- The set `𝒩_N` of the paper: a.e. on `Ω` equal to a network of width `N`. -/
def NN (d N : ℕ) (Ω : Set (Rd d)) : Set (Rd d → ℝ) :=
  {u | ∃ n : Net d N, ∀ᵐ x ∂(volume.restrict Ω), u x = n.eval x}

/-- Affine functions `x ↦ v ⬝ x + q`, as the vector space `ℝ^d × ℝ` (dimension `d+1`,
product topology = coefficientwise convergence). -/
abbrev Aff (d : ℕ) := Rd d × ℝ
def Aff.eval (ℓ : Aff d) (x : Rd d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2
def Param.toAff (θ : Param d) : Aff d := (θ.w, θ.b)   -- so `z_θ = (θ.toAff).eval`

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def L1locConv (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-! ### Sobolev spaces on open sets (not in Mathlib: defined via weak derivatives) -/

/-- test functions `C_c^∞(Ω)`. -/
def IsTestFn (Ω : Set (Rd d)) (φ : Rd d → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- partial derivative `∂ᵢ φ`. -/
def pd (i : Fin d) (φ : Rd d → ℝ) (x : Rd d) : ℝ := fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `g` is the weak gradient of `u` in `Ω`. -/
def HasWeakGrad (Ω : Set (Rd d)) (u : Rd d → ℝ) (g : Fin d → Rd d → ℝ) : Prop :=
  ∀ φ, IsTestFn Ω φ → ∀ i, ∫ x in Ω, u x * pd i φ x = - ∫ x in Ω, g i x * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW11loc (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
    ∃ g : Fin d → Rd d → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω) ∧ HasWeakGrad Ω u g

/-- `u ∈ W^{1,p}(Ω)`. -/
def IsW1p (p : ℝ≥0∞) (Ω : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
    ∃ g : Fin d → Rd d → ℝ, (∀ i, MemLp (g i) p (volume.restrict Ω)) ∧ HasWeakGrad Ω u g

open Classical in
/-- a chosen weak gradient (unique a.e.). -/
def weakGrad (Ω : Set (Rd d)) (u : Rd d → ℝ) : Fin d → Rd d → ℝ :=
  if h : ∃ g, HasWeakGrad Ω u g then h.choose else 0

/-- `‖u‖_{W^{1,p}}`. -/
def w1pNorm (p : ℝ≥0∞) (Ω : Set (Rd d)) (u : Rd d → ℝ) : ℝ :=
  (eLpNorm u p (volume.restrict Ω)).toReal +
    ∑ i, (eLpNorm (weakGrad Ω u i) p (volume.restrict Ω)).toReal

/-- weak convergence in `W^{1,p}(Ω)` (weak-* for `p = ∞`, `q = 1`): test `u_n` and `∇u_n`
against `L^q`, `q` the conjugate exponent. -/
def WeakConvW1p (p q : ℝ≥0∞) (Ω : Set (Rd d)) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ) : Prop :=
  ∀ h : Rd d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x)) ∧
    ∀ i, Tendsto (fun n => ∫ x in Ω, weakGrad Ω (un n) i x * h x) atTop
      (𝓝 (∫ x in Ω, weakGrad Ω u i x * h x))

/-! ## Axioms: standard results not in Mathlib -/

/-- Rellich–Kondrachov on a ball, in the form: weak convergence in `W^{1,1}(B)`
(= weak convergence in `L¹(B)^{d+1}`, tested against `L^∞(B)`) implies strong `L¹(B)` convergence
(compact operators map weakly convergent sequences to strongly convergent ones). -/
axiom rellich_kondrachov (x₀ : Rd d) (r : ℝ) (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, IsW1p 1 (Metric.ball x₀ r) (un n)) (hu : IsW1p 1 (Metric.ball x₀ r) u)
    (hw : WeakConvW1p 1 ∞ (Metric.ball x₀ r) un u) :
    Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- Sequential weak(-*) compactness of bounded sets of `W^{1,p}(Ω)`, `1 < p ≤ ∞`
(reflexivity for `p < ∞`, Banach–Alaoglu + separability of `L¹` for `p = ∞`). -/
axiom w1p_seq_compact (p q : ℝ≥0∞) (hpq : p.HolderConjugate q) (hp : 1 < p)
    (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (un : ℕ → Rd d → ℝ) (hun : ∀ n, IsW1p p Ω (un n))
    (hb : ∃ R, ∀ n, w1pNorm p Ω (un n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (u : Rd d → ℝ), StrictMono φ ∧ IsW1p p Ω u ∧
      WeakConvW1p p q Ω (un ∘ φ) u

/-- Product rule: `W^{1,1}_loc · locally Lipschitz ⊆ W^{1,1}_loc` (Evans–Gariepy). -/
axiom W11loc_mul_locLip (Ω : Set (Rd d)) (hΩ : IsOpen Ω) (u ψ : Rd d → ℝ)
    (hu : IsW11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : IsW11loc Ω (fun x => u x * ψ x)

/-! ## 2. Preliminaries -/

/-- (2.1) -/
lemma relu_neg_identity (a t : ℝ) : a * relu t = a * relu (-t) + a * t := sorry

/-- (2.2): an affine function costs at most one neuron on bounded `Ω`. -/
lemma affine_one_neuron (Ω : Set (Rd d)) (hΩ : Bornology.IsBounded Ω) (hd : 1 ≤ d) (ℓ : Aff d) :
    ∃ (a c : ℝ) (θ : Param d), ∀ x ∈ Ω, ℓ.eval x = a * relu (θ.z x) + c := sorry

/-- Lemma 2.1. -/
lemma affine_L1_limit (K : Set (Rd d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓn : ℕ → Aff d) (g : Rd d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖(ℓn n).eval x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ : Aff d, Tendsto ℓn atTop (𝓝 ℓ) ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ.eval x := sorry

/-- Lemma 2.2. (`W^{1,1}_loc(B)` suffices; proof: rotate so `w = e₀`, `volume_preserving_piFinSuccAbove`,
Fubini + FTC, test function `ψ(x) χ(m z_θ(x))`, `m → ∞`.) -/
lemma halfspace_affine_W11 (θ : Param d) (x₀ : Rd d) (r : ℝ)
    (hmeet : (θ.hyperplane ∩ Metric.ball x₀ r).Nonempty) (q : Aff d)
    (hW : IsW11loc (Metric.ball x₀ r) (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, ∀ x, q.eval x = A * θ.z x := sorry

/-- finite unions of distinct hyperplanes: complement of the union is dense, hyperplane null. -/
lemma hyperplane_null (θ : Param d) : volume θ.hyperplane = 0 := sorry
lemma open_not_covered (U : Set (Rd d)) (hU : IsOpen U) (hne : U.Nonempty) (s : Finset (Param d)) :
    ∃ x ∈ U, ∀ θ ∈ s, θ.z x ≠ 0 := sorry

/-! ## 3. Sorting the neurons -/

/-- Output of Proposition 3.1 (after passing to the subsequence `φ`). `κ i = none` means the
neuron `i` was absorbed in `ℓ_n`; `θ'` are the sign-adjusted parameters (via (2.1)). -/
structure ClusterData (net : ℕ → Net d N) (Ω : Set (Rd d)) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  κ : Fin N → Option (Fin L)
  κ_surj : ∀ k, ∃ i, κ i = some k
  θ' : ℕ → Fin N → Param d
  θlim : Fin L → Param d
  θlim_distinct : ∀ k k', k ≠ k' → θlim k ≠ θlim k' ∧ θlim k ≠ (θlim k').neg
  tendsto_θ : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))
  ℓ : ℕ → Aff d

namespace ClusterData
variable {net : ℕ → Net d N} (C : ClusterData net Ω)

/-- `v_{k,n}`. -/
def v (k : Fin C.L) (n : ℕ) (x : Rd d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k), (net (C.φ n)).a i * relu ((C.θ' n i).z x)

/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n}` (4.1). -/
def P (k : Fin C.L) (n : ℕ) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k), (net (C.φ n)).a i • (C.θ' n i).toAff

open Classical in
/-- `K = {k | H_{θ(k)} ∩ Ω ≠ ∅}`. -/
def K : Finset (Fin C.L) := Finset.univ.filter (fun k => ((C.θlim k).hyperplane ∩ Ω).Nonempty)

/-- (3.2) -/
def Decomp : Prop :=
  ∀ n, ∀ x ∈ Ω, (net (C.φ n)).eval x = ∑ k, C.v k n x + (C.ℓ n).eval x
end ClusterData

/-- Proposition 3.1 (needs: `Ω` open, connected, bounded). -/
theorem sorting_neurons (hΩ : IsOpen Ω ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω)
    (net : ℕ → Net d N) :
    ∃ C : ClusterData net Ω, C.Decomp ∧
      -- (i)
      (∀ k, k ∉ C.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0) ∧
      -- (ii)
      (C.K.card = N → ∀ n, (C.ℓ n).1 = 0) ∧
      -- also: `L ≤ N`, hence `K.card ≤ N`
      C.L ≤ N := sorry

/-! ## 4. The affine function produced by a cluster -/

/-- Proposition 4.1. -/
theorem cluster_affine_limit (hΩ : IsOpen Ω ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω)
    (net : ℕ → Net d N) (C : ClusterData net Ω) (hdec : C.Decomp)
    (u : Rd d → ℝ) (hconv : L1locConv Ω (fun n => (net (C.φ n)).eval) u)
    (hu : IsW11loc Ω u) :
    ∃ A : Fin C.L → ℝ, ∀ k ∈ C.K,
      Tendsto (fun n => C.P k n) atTop (𝓝 (A k • (C.θlim k).toAff)) := sorry

/-! ## 5. Proof of the main theorem -/

/-- Proposition 5.1. -/
theorem limit_representation (hΩ : IsOpen Ω ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω)
    (net : ℕ → Net d N) (C : ClusterData net Ω) (hdec : C.Decomp)
    (hi : ∀ k, k ∉ C.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, C.v k n x = 0)
    (u : Rd d → ℝ) (hconv : L1locConv Ω (fun n => (net (C.φ n)).eval) u)
    (A : Fin C.L → ℝ)
    (hA : ∀ k ∈ C.K, Tendsto (fun n => C.P k n) atTop (𝓝 (A k • (C.θlim k).toAff))) :
    ∃ ℓ : Aff d, Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ C.K, A k * relu ((C.θlim k).z x) + ℓ.eval x := sorry

/-- Pad a sum over a finset of at most `N` neurons: networks with `≤ N` neurons are in `𝒩_N`. -/
lemma exists_net_of_sum (m : ℕ) (hm : m ≤ N) (a : Fin m → ℝ) (θ : Fin m → Param d) (c : ℝ) :
    ∃ n : Net d N, ∀ x, n.eval x = ∑ i, a i * relu ((θ i).z x) + c := sorry

/-- Theorem 1.1, first statement. -/
theorem main (hd : 1 ≤ d) (hN : 1 ≤ N) {Ω : Set (Rd d)}
    (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, un n ∈ NN d N Ω)
    (u : Rd d → ℝ) (hconv : L1locConv Ω un u) (hu : IsW11loc Ω u) :
    u ∈ NN d N Ω := sorry

/-- weak convergence in `W^{1,p}(Ω)` on bounded `Ω` restricts to weak convergence in `W^{1,1}(B)`. -/
lemma weakConv_restrict (p q : ℝ≥0∞) (hpq : p.HolderConjugate q) (Ω B : Set (Rd d))
    (hB : B ⊆ Ω) (hΩ : Bornology.IsBounded Ω) (hBo : IsOpen B)
    (un : ℕ → Rd d → ℝ) (u : Rd d → ℝ)
    (hun : ∀ n, IsW1p p Ω (un n)) (hu : IsW1p p Ω u) (hw : WeakConvW1p p q Ω un u) :
    (∀ n, IsW1p 1 B (un n)) ∧ IsW1p 1 B u ∧ WeakConvW1p 1 ∞ B un u := sorry

/-- Theorem 1.1, second statement. -/
theorem main_weak (hd : 1 ≤ d) (hN : 1 ≤ N) {Ω : Set (Rd d)}
    (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p.HolderConjugate q)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, un n ∈ NN d N Ω) (hunW : ∀ n, IsW1p p Ω (un n))
    (u : Rd d → ℝ) (huW : IsW1p p Ω u) (hw : WeakConvW1p p q Ω un u) :
    u ∈ NN d N Ω := sorry

/-! ## 6. Consequences -/

/-- networks are Lipschitz, hence in `W^{1,p}(Ω)` (weak gradient `∑ aᵢ 1_{zᵢ>0} wᵢ`). -/
lemma Net.isW1p (n : Net d N) (Ω : Set (Rd d)) (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞) :
    IsW1p p Ω n.eval := sorry

/-- Corollary 6.1 (`E` valued in `(-∞, ∞]` ⊂ `EReal`). -/
theorem exists_minimiser (hd : 1 ≤ d) (hN : 1 ≤ N) {Ω : Set (Rd d)}
    (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) (hp : 1 < p) (hpq : p.HolderConjugate q)
    (E : (Rd d → ℝ) → EReal) (hE : ∀ u, E u ≠ ⊥)
    (hcoer : ∀ M : ℝ, ∃ R, ∀ u, IsW1p p Ω u → E u ≤ M → w1pNorm p Ω u ≤ R)
    (hlsc : ∀ (un : ℕ → Rd d → ℝ) u, (∀ n, IsW1p p Ω (un n)) → IsW1p p Ω u →
        WeakConvW1p p q Ω un u → E u ≤ liminf (fun n => E (un n)) atTop) :
    ∃ u ∈ NN d N Ω, ∀ v ∈ NN d N Ω, E u ≤ E v := sorry

/-- Corollary 6.2. -/
theorem main_hard_constraint (hd : 1 ≤ d) (hN : 1 ≤ N) {Ω : Set (Rd d)}
    (hΩ : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (φ : Rd d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    (un : ℕ → Rd d → ℝ) (hun : ∀ n, ∃ v ∈ NN d N Ω, ∀ᵐ x ∂(volume.restrict Ω), un n x = φ x * v x)
    (u : Rd d → ℝ) (hconv : L1locConv Ω un u) (hu : IsW11loc Ω u) :
    ∃ v ∈ NN d N Ω, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := sorry

/-! ### Sanity checks: sharpness / necessity of hypotheses (Remark 5.2, Examples 6.3, 6.4) -/

example : (fun x : Rd 1 => |x 0|) ∈ NN 1 2 (Metric.ball 0 1) := sorry
example : (fun x : Rd 1 => |x 0|) ∉ NN 1 1 (Metric.ball 0 1) := sorry

end ReluClosed
