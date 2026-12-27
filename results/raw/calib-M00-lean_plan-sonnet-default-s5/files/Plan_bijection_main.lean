import Mathlib
open Set Function ContinuousMap
namespace Montador
noncomputable def compOp {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (f : C(X, Y)) : C(Y, ℂ) →L[ℂ] C(X, ℂ) := sorry
abbrev E := unitInterval

section Bijection
variable {X : Type} [ConditionallyCompleteLinearOrder X] [DenselyOrdered X] [TopologicalSpace X]
  [OrderTopology X] [CompactSpace X] [Nonempty X]

theorem spectrum_subset_sphere (f : X ≃ₜ X) :
    spectrum ℂ (compOp f.toContinuousMap) ⊆ Metric.sphere 0 1 := sorry
theorem one_mem_spectrum {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (f : C(Y, Y)) : (1 : ℂ) ∈ spectrum ℂ (compOp f) := sorry
theorem spectrum_id : spectrum ℂ (compOp (ContinuousMap.id X)) = {1} := sorry
theorem spectrum_invol (f : X ≃ₜ X) (h2 : ∀ x, f (f x) = x) (h1 : ∃ y, f y ≠ y) :
    spectrum ℂ (compOp f.toContinuousMap) = {1, -1} := sorry

/-- Orbit lemma: for `f²` strictly increasing, `f²(y₀) ≠ y₀`: the even iterates `y_{2n}` are strictly
monotone and converge to `x` with `f² x = x`; `y_{2n+1} → f x`. -/
theorem exists_test_function (f : X ≃ₜ X) (y₀ : X) (hy : f (f y₀) ≠ y₀) (l : ℂ) :
    ∃ x : X, f (f x) = x ∧
      ∃ h : C(X, ℂ), h x = 0 ∧ h (f x) = 0 ∧
        (∀ n, h (f^[2 * n] y₀) = l ^ (2 * n) / (2 * n + 1)) ∧ (∀ n, h (f^[2 * n + 1] y₀) = 0) := sorry

/-- For `|l| = 1`, `l² ≠ 1`: `l - [f]` is not surjective (telescoping + harmonic series). -/
theorem not_surjective_of_orbit (f : X ≃ₜ X) (y₀ : X) (hy : f (f y₀) ≠ y₀) {l : ℂ}
    (hl : ‖l‖ = 1) (hl2 : l ^ 2 ≠ 1) :
    ¬ Surjective (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)) l - compOp f.toContinuousMap) := sorry

theorem spectrum_circle (f : X ≃ₜ X) (y₀ : X) (hy : f (f y₀) ≠ y₀) :
    spectrum ℂ (compOp f.toContinuousMap) = Metric.sphere 0 1 := sorry   -- closedness of σ gives ±1
end Bijection

/-- Final statement, `J = Icc a b` is the stable image. -/
theorem main (f : C(E, E)) (n₀ : ℕ) (J : Set E) (hn : 0 < n₀) (hJ : f^[n₀] '' univ = J)
    (hJ' : ∀ k, 0 < k → f^[n₀ + k] '' univ = J)
    (hi : ∃ n : ℕ, 0 < n ∧ ∀ k, 0 < k → ∀ x y, f^[n + k] x = f^[n + k] y → f^[n] x = f^[n] y)
    (hfE : f '' univ ≠ univ) :
    (( ∀ x ∈ J, f x = x) → spectrum ℂ (compOp f) = {1, 0}) ∧
    ((∀ x ∈ J, f (f x) = x) → (∃ y ∈ J, f y ≠ y) → spectrum ℂ (compOp f) = {1, -1, 0}) ∧
    ((∃ y ∈ J, f (f y) ≠ y) → spectrum ℂ (compOp f) = insert 0 (Metric.sphere 0 1)) := sorry
end Montador
