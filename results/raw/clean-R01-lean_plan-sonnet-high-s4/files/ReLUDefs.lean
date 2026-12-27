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

end ReLUClosed
