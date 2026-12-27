import Mathlib

/-!
Why the paper's proof of Lemma 5.1 is invalid.  Its argument uses only:
`S` commutes with multiplication by `q(z)`, `q' ≠ 0`, and the ring is a domain.
All three hold over `F[z]` (without `z⁻¹`), where the conclusion is false.
Here `a = m²/u²`, and `q = 2 - m² z + u² z² = 2 + u² z (z - a)`.
-/

open Polynomial

example (F : Type*) [Field F] (u a : F) (ha : a ≠ 0) :
    ∃ S : F[X] →ₗ[F] F[X],
      (∀ f, S ((2 + C (u ^ 2) * X * (X - C a)) * f)
              = (2 + C (u ^ 2) * X * (X - C a)) * S f) ∧
      S (X * 1) ≠ X * S 1 := by
  refine ⟨(aeval (C a - X : F[X])).toLinearMap, fun f => ?_, fun h => ?_⟩
  · simp only [AlgHom.toLinearMap_apply, map_mul, map_add, map_sub, map_ofNat, aeval_C, aeval_X,
      algebraMap_eq]
    ring
  · have := congrArg (eval 0) h
    simp [ha] at this
