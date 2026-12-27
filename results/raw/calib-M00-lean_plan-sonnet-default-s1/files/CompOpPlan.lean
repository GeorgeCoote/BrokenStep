import Mathlib
open Set Function

noncomputable section
namespace CompOp

/-- The composition operator `[f] : g ↦ g ∘ f` on `C(X, ℂ)`, of norm ≤ 1. -/
def compOp {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X, X)) :
    C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous (ContinuousMap.compRightAlgHom ℂ ℂ f).toLinearMap 1 (by
    intro g
    simp only [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
    exact ContinuousMap.norm_coe_le_norm g (f x))

abbrev E := Set.Icc (0 : ℝ) 1

/-- Definition 1 -/
def UltSurj (f : E → E) : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ J : Set E, ∀ k : ℕ, 0 < k →
    (f^[n₀ + k]) '' univ = J ∧ (f^[n₀]) '' univ = J

/-- Definition 2 -/
def UltInj (f : E → E) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → ∀ x y : E, f^[n + k] x = f^[n + k] y → f^[n] x = f^[n] y

/-- the eventual image `J = f^{n₀}(E)` -/
def stableImage (f : E → E) (n₀ : ℕ) : Set E := (f^[n₀]) '' univ

theorem opNorm_compOp_le {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X, X)) :
    ‖compOp f‖ ≤ 1 := sorry

theorem spectrum_subset_closedBall {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X, X)) :
    spectrum ℂ (compOp f) ⊆ Metric.closedBall 0 1 := sorry

theorem one_mem_spectrum {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : C(X, X)) : (1:ℂ) ∈ spectrum ℂ (compOp f) := sorry

theorem zero_mem_spectrum_of_not_surjective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (f : C(X, X)) (h : ¬ Surjective f) : (0:ℂ) ∈ spectrum ℂ (compOp f) := sorry

/-- restriction to the stable image -/
theorem ultSurj_ultInj_bijOn {f : C(E, E)} (hs : UltSurj f) (hi : UltInj f) :
    ∃ n₀, 0 < n₀ ∧ BijOn f (stableImage f n₀) (stableImage f n₀) ∧
      ∀ k, stableImage f (n₀ + k) = stableImage f n₀ := sorry

/-- Setting for the reduction: `J` a compact subset of `X`, `p : X → J` retraction-like
 iterate `f^{n}` mapping onto `J`, with `f|J` bijective. -/
structure Reduction (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] where
  f : C(X, X)
  J : Set X
  hJ : IsClosed J
  n : ℕ
  maps : ∀ x, f^[n] x ∈ J
  onto : ∀ y ∈ J, ∃ x, f^[n] x = y
  inv : MapsTo f J J

instance Reduction.compactJ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (R : Reduction X) : CompactSpace R.J := isCompact_iff_compactSpace.mp R.hJ.isCompact

/-- `f|_J` as a map of the subtype -/
def Reduction.fJ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (R : Reduction X) : C(R.J, R.J) := sorry

/-- `σ([f|J]) ⊆ σ([f])` (via Tietze + eigenfunctions `g ∘ fⁿ`) -/
theorem Reduction.spectrum_restrict_subset {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (R : Reduction X) :
    spectrum ℂ (compOp R.fJ) ⊆ spectrum ℂ (compOp R.f) := sorry

/-- `σ([f]) ⊆ σ([f|J]) ∪ {0}` (explicit inverse `Σ λ^{-i-1} h∘f^i + λ^{-n} g₀∘f^n`) -/
theorem Reduction.spectrum_subset_restrict {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (R : Reduction X) :
    spectrum ℂ (compOp R.f) ⊆ spectrum ℂ (compOp R.fJ) ∪ {0} := sorry

/-! ### Homeomorphisms of a compact interval -/

section Interval
variable {X : Type*} [TopologicalSpace X] [LinearOrder X] [OrderTopology X] [CompactSpace X]
  [ConnectedSpace X] [Nonempty X]

theorem spectrum_homeo_subset_sphere (f : X ≃ₜ X) :
    spectrum ℂ (compOp f.toContinuousMap) ⊆ Metric.sphere 0 1 := sorry

theorem spectrum_of_eq_id (f : C(X, X)) (h : ∀ x, f x = x) :
    spectrum ℂ (compOp f) = {1} := sorry

theorem spectrum_of_involutive (f : C(X, X)) (h : ∀ x, f (f x) = x) (h' : ∃ y, f y ≠ y) :
    spectrum ℂ (compOp f) = {1, -1} := sorry

/-- key non-surjectivity criterion: `|λ| = 1`, an orbit `yⱼ = f^j y₀`, `h ∈ C(X)` with
  `h(yⱼ) = λ^j cⱼ`, `cⱼ ≥ 0`, `Σ cⱼ = ∞`  ⟹  `h ∉ range (λ - [f])`. -/
theorem not_mem_range_of_divergent {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, X)) {l : ℂ} (hl : ‖l‖ = 1) (y₀ : X) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hdiv : ¬ Summable c) (h : C(X, ℂ)) (hh : ∀ j, h (f^[j] y₀) = l ^ j * c j) :
    h ∉ Set.range (fun g : C(X, ℂ) => l • g - compOp f g) := sorry

/-- existence of `h` : Tietze on the closure of the orbit (aperiodic case). -/
theorem exists_prescribed_on_orbit (f : X ≃ₜ X) (y₀ : X) (hy : f (f y₀) ≠ y₀)
    (l : ℂ) (hl : ‖l‖ = 1) :
    ∃ (c : ℕ → ℝ) (h : C(X, ℂ)), (∀ j, 0 ≤ c j) ∧ ¬ Summable c ∧
      ∀ j, h (f^[j] y₀) = l ^ j * c j := sorry

theorem sphere_subset_spectrum_of_not_involutive (f : X ≃ₜ X) (y : X) (hy : f (f y) ≠ y) :
    Metric.sphere (0:ℂ) 1 ⊆ spectrum ℂ (compOp f.toContinuousMap) := sorry

end Interval

/-- Main theorem -/
theorem main (f : C(E, E)) (hs : UltSurj f) (hi : UltInj f) (hne : ¬ Surjective f) :
    ∀ n₀, 0 < n₀ → stableImage f (n₀+1) = stableImage f n₀ →
    ((∀ x ∈ stableImage f n₀, f x = x) → spectrum ℂ (compOp f) = {1, 0}) ∧
    ((∀ x ∈ stableImage f n₀, f (f x) = x) → (∃ y ∈ stableImage f n₀, f y ≠ y) →
        spectrum ℂ (compOp f) = {1, -1, 0}) ∧
    ((∃ y ∈ stableImage f n₀, f (f y) ≠ y) →
        spectrum ℂ (compOp f) = {0} ∪ Metric.sphere 0 1) := sorry

end CompOp
