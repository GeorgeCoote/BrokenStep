import Mathlib
open Set Function ContinuousMap

namespace Montador
noncomputable def compOp {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (f : C(X, Y)) : C(Y, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (fun g => by
      simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x; exact ContinuousMap.norm_coe_le_norm g (f x))

abbrev E := unitInterval
def UltSurj (f : E → E) (n₀ : ℕ) (J : Set E) : Prop :=
  0 < n₀ ∧ f^[n₀] '' univ = J ∧ ∀ k, 0 < k → f^[n₀ + k] '' univ = J
def UltInj (f : E → E) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ k, 0 < k → ∀ x y, f^[n + k] x = f^[n + k] y → f^[n] x = f^[n] y

/-! Step 1 -/
section Structure
variable {f : C(E, E)} {n₀ : ℕ} {J : Set E}
theorem J_isClosed (h : UltSurj f n₀ J) : IsClosed J := sorry
theorem J_eq_Icc (h : UltSurj f n₀ J) : ∃ a b : E, a ≤ b ∧ J = Icc a b := sorry
theorem mapsTo_J (h : UltSurj f n₀ J) : MapsTo f J J := sorry
theorem surjOn_J (h : UltSurj f n₀ J) : SurjOn f J J := sorry
theorem injOn_J (h : UltSurj f n₀ J) (hi : UltInj f) : InjOn f J := sorry
end Structure

/-! Step 2: reduction -/
section Reduction
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- eigenvalue 0 -/
theorem zero_mem_spectrum_of_not_surjective (f : C(X, X)) (hf : ¬ Surjective f) :
    (0 : ℂ) ∈ spectrum ℂ (compOp f) := sorry

/-- `f|J` as a self-map of the subtype `J`. -/
def restrSelf (f : C(X, X)) (J : Set X) (h : MapsTo f J J) : C(J, J) :=
  ⟨h.restrict f J J, f.continuous.restrict h⟩

variable (J : Set X) [CompactSpace J]

/-- `g ↦ g|J`: surjective by Tietze (`ContinuousMap.exists_restrict_eq`), intertwines
`[f]` and `[f|J]`. -/
def restrJ : C(X, ℂ) →L[ℂ] C(J, ℂ) := sorry
theorem restrJ_surjective (hJ : IsClosed J) : Surjective (restrJ J) := sorry
theorem restrJ_intertwine (f : C(X, X)) (h : MapsTo f J J) (g : C(X, ℂ)) :
    restrJ J (compOp f g) = compOp (restrSelf f J h) (restrJ J g) := sorry

/-- Resolvent formula (paper §2(b)): for `l ≠ 0` not in `σ([f|J])`,
`g = ∑_{i<n₀} l^{-i-1} h∘f^i + l^{-n₀} g₀∘f^{n₀}`, `g₀ = (l - [f|J])⁻¹ (h|J)`. Valid for all `l ≠ 0`
(the paper only writes `0<|l|<1`). -/
theorem not_mem_spectrum_of_restriction (f : C(X, X)) (n₀ : ℕ) (hJ : f^[n₀] '' univ = J)
    (hm : MapsTo f J J) {l : ℂ} (hl : l ≠ 0)
    (hres : l ∉ spectrum ℂ (compOp (restrSelf f J hm))) : l ∉ spectrum ℂ (compOp f) := sorry

/-- converse (via injectivity/surjectivity transfer; eigenvector `g = l^{-n₀} u ∘ f^{n₀}`) -/
theorem mem_spectrum_of_restriction (f : C(X, X)) (n₀ : ℕ) (hJ : f^[n₀] '' univ = J)
    (hm : MapsTo f J J) {l : ℂ} (hl : l ≠ 0)
    (hres : l ∈ spectrum ℂ (compOp (restrSelf f J hm))) : l ∈ spectrum ℂ (compOp f) := sorry

theorem spectrum_diff_zero (f : C(X, X)) (n₀ : ℕ) (hJ : f^[n₀] '' univ = J) (hm : MapsTo f J J) :
    spectrum ℂ (compOp f) \ {0} = spectrum ℂ (compOp (restrSelf f J hm)) \ {0} := sorry
end Reduction

end Montador
