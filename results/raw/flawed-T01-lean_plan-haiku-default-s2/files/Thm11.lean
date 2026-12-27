import Mathlib

/-!
# Lean skeleton for Theorem 1.1

Statements only: every proof is `sorry`, to be discharged according to the plan.
No axioms are used: the paper's proof is self-contained (the results of [6], [7], [1], [2]
only appear in Remark 8.4, which is not part of the theorem).

Index conventions: the paper's e_1, e_2, ... are 0-based here, so the paper's e_{2k+1} is
`b (2*k)` and the paper's e_{2k+2} is `b (2*k+1)`. Matrices are `ℕ → ℕ → F`, 0-based.
-/

open LaurentPolynomial
noncomputable section

namespace Thm11

/-- Ambient space `V = F[t, t⁻¹]` (Laurent polynomials). `T n` is `t^n`, `C a` is `a ∈ F`. -/
abbrev V (F : Type*) [Field F] : Type _ := LaurentPolynomial F

/-- `Λ = F[z, z⁻¹]` with `z = t²`, as a subalgebra of `V`. -/
def Lam (F : Type*) [Field F] : Subalgebra F (LaurentPolynomial F) :=
  Algebra.adjoin F {T 2, T (-2)}

/-- `z = t²`. -/
def zEl (F : Type*) [Field F] : LaurentPolynomial F := T 2

/-- `u` is admissible: `u ∉ {0, 1, -1}`, i.e. `u ≠ 0`, `m := u - 1 ≠ 0`, `u + 1 ≠ 0`. -/
def Admissible {F : Type*} [Field F] (u : F) : Prop :=
  u ≠ 0 ∧ u - 1 ≠ 0 ∧ u + 1 ≠ 0

/-- Hypothesis of the theorem: at least four elements. -/
theorem exists_admissible (F : Type*) [Field F] (hF : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ u : F, Admissible u := by
  sorry

section params
variable {F : Type*} [Field F]

/-- `m = u - 1`. -/
def mEl (u : F) : F := u - 1

/-- `c = -m/u`. -/
def cEl (u : F) : F := -(u - 1) / u

/-- `p = 1 + (2u-1) z + u² z²` (3.1). -/
def pEl (u : F) : LaurentPolynomial F := 1 + C (2 * u - 1) * T 2 + C (u ^ 2) * T 4

/-- `r = m + u² z` (3.1). -/
def rEl (u : F) : LaurentPolynomial F := C (u - 1) + C (u ^ 2) * T 2

/-- `s = 1 - u² z` (3.1). -/
def sEl (u : F) : LaurentPolynomial F := 1 - C (u ^ 2) * T 2

/-- `w = u² z - m²` (3.3). -/
def wEl (u : F) : LaurentPolynomial F := C (u ^ 2) * T 2 - C ((u - 1) ^ 2)

/-- `q = 2 + z w = 2 - m² z + u² z²` (3.3). -/
def qEl (u : F) : LaurentPolynomial F := 2 + T 2 * wEl u

/-- `h = t - c² t⁻¹` (4.2). -/
def hEl (u : F) : LaurentPolynomial F := T 1 - C ((cEl u) ^ 2) * T (-1)

/-- Λ-linearity: `S (g f) = g S f` for all `g ∈ Λ`. -/
def IsLamLinear (S : LaurentPolynomial F →ₗ[F] LaurentPolynomial F) : Prop :=
  ∀ g ∈ Lam F, ∀ f, S (g * f) = g * S f

/-- Since `V` is free over `Λ` on `1, t`, a Λ-linear map is determined by, and can be
prescribed on, the images of `1` and `t`. (Standard: `V = Λ ⊕ Λ t`.) -/
theorem exists_unique_lamLinear (x y : LaurentPolynomial F) :
    ∃! S : LaurentPolynomial F →ₗ[F] LaurentPolynomial F,
      IsLamLinear S ∧ S 1 = x ∧ S (T 1) = y := by
  sorry

/-- The Λ-linear map with matrix `[[p, -zr], [r, s]]` (3.2): `A 1 = p + t r`, `A t = -zr + t s`. -/
def Aop (u : F) : LaurentPolynomial F →ₗ[F] LaurentPolynomial F :=
  (exists_unique_lamLinear (pEl u + T 1 * rEl u) (-(T 2 * rEl u) + T 1 * sEl u)).exists.choose

/-- `N = A - id`, as an F-linear endomorphism of `V`. -/
def Nop (u : F) : LaurentPolynomial F →ₗ[F] LaurentPolynomial F := Aop u - LinearMap.id

/-- Its inverse, with matrix `[[s, zr], [-r, p]]`: `A⁻¹ 1 = s - t r`, `A⁻¹ t = zr + t p`. -/
def Ainv (u : F) : LaurentPolynomial F →ₗ[F] LaurentPolynomial F :=
  (exists_unique_lamLinear (sEl u - T 1 * rEl u) (T 2 * rEl u + T 1 * pEl u)).exists.choose

/-- `A ∈ GL(V)` for admissible `u`. -/
def Ae (u : F) (hu : Admissible u) : LaurentPolynomial F ≃ₗ[F] LaurentPolynomial F :=
  LinearEquiv.ofLinearMap (Aop u) (Ainv u) sorry sorry

/-! ### Section 3: the automorphism (Lemma 3.1) -/

theorem det_formula (u : F) : pEl u * sEl u + T 2 * rEl u ^ 2 = 1 := by
  sorry

theorem trace_formula (u : F) : pEl u + sEl u = qEl u := by
  sorry

/-- `A + A⁻¹ = q` (Lemma 3.1(b)). -/
theorem A_add_inv (u : F) (hu : Admissible u) (f : LaurentPolynomial F) :
    Aop u f + Ainv u f = qEl u * f := by
  sorry

/-- `(A - id)² = z w A` (Lemma 3.1(b)). -/
theorem A_sub_id_sq (u : F) (hu : Admissible u) (f : LaurentPolynomial F) :
    (Nop u) ((Nop u) f) = (T 2 * wEl u) * Aop u f := by
  sorry

/-- `t A = A⁻¹ t`, i.e. `t A t⁻¹ = A⁻¹` (Lemma 3.1(c)). -/
theorem t_conj_A (u : F) (hu : Admissible u) (f : LaurentPolynomial F) :
    T 1 * Aop u f = Ainv u (T 1 * f) := by
  sorry

/-- Lemma 3.1 (`Aop` is Λ-linear, `Ainv` is its inverse). -/
theorem Aop_isLamLinear (u : F) : IsLamLinear (Aop u) := by
  sorry

/-! ### Section 4: a triangular basis (Lemma 4.1, Proposition 4.2) -/

/-- `W_n = (A - id)^n (V)`. -/
def Wsub (u : F) (n : ℕ) : Submodule F (LaurentPolynomial F) :=
  LinearMap.range ((Nop u) ^ n)

theorem Wsub_even (u : F) (hu : Admissible u) (k : ℕ) (f : LaurentPolynomial F) :
    f ∈ Wsub u (2 * k) ↔ ∃ g, f = wEl u ^ k * g := by
  sorry

theorem Wsub_odd (u : F) (hu : Admissible u) (k : ℕ) (f : LaurentPolynomial F) :
    f ∈ Wsub u (2 * k + 1) ↔ ∃ g, f = wEl u ^ k * (T 1 - C (cEl u)) * g := by
  sorry

/-- Generic filtration lemma (Lemma 2.1), 0-based. -/
theorem filtration_basis {M : Type*} [AddCommGroup M] [Module F M]
    (X : ℕ → Submodule F M) (hX : Antitone X) (e : ℕ → M)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1))
    (hspan : Submodule.span F (Set.range e) = ⊤) :
    LinearIndependent F e ∧ ∀ n, X n = Submodule.span F (e '' {j | n ≤ j}) := by
  sorry

/-- The basis `e` of Proposition 4.2 (0-based: `b (2k) = h^k`, `b (2k+1) = h^k (t - c)`). -/
theorem exists_basis_e (u : F) (hu : Admissible u) :
    ∃ b : Module.Basis ℕ F (LaurentPolynomial F), ∀ k : ℕ,
      b (2 * k) = hEl u ^ k ∧ b (2 * k + 1) = hEl u ^ k * (T 1 - C (cEl u)) := by
  sorry

/-- Matrix of a linear map in basis `b`: column `j` is the image of `b j`. -/
def colMat (b : Module.Basis ℕ F (LaurentPolynomial F)) (φ : LaurentPolynomial F →ₗ[F] LaurentPolynomial F)
    (i j : ℕ) : F :=
  b.repr (φ (b j)) i

/-- Proposition 4.2, multiplication by `t` (0-based form of (4.3)). -/
theorem t_on_basis (u : F) (b : Module.Basis ℕ F (LaurentPolynomial F)) (hb : ∀ k : ℕ,
      b (2 * k) = hEl u ^ k ∧ b (2 * k + 1) = hEl u ^ k * (T 1 - C (cEl u))) (k : ℕ) :
    T 1 * b (2 * k) = C (cEl u) * b (2 * k) + b (2 * k + 1) ∧
    T 1 * b (2 * k + 1) =
      -C (cEl u) * b (2 * k + 1) + C (cEl u) * b (2 * k + 2) + b (2 * k + 3) := by
  sorry

/-- Proposition 4.2: `A` is unitriangular (in `LT(F)`). -/
theorem Aop_unitriangular (u : F) (hu : Admissible u) (b : Module.Basis ℕ F (LaurentPolynomial F))
    (hb : ∀ k : ℕ, b (2 * k) = hEl u ^ k ∧ b (2 * k + 1) = hEl u ^ k * (T 1 - C (cEl u))) :
    (∀ i, colMat b (Aop u) i i = 1) ∧ ∀ i j, i < j → colMat b (Aop u) i j = 0 := by
  sorry

/-- `h² = t⁻² (t² - c²)²` lies in Λ and shifts the basis by 4. -/
theorem hEl_sq_mem_Lam (u : F) : hEl u ^ 2 ∈ Lam F := by
  sorry

theorem hEl_sq_shift (u : F) (hu : Admissible u) (b : Module.Basis ℕ F (LaurentPolynomial F))
    (hb : ∀ k : ℕ, b (2 * k) = hEl u ^ k ∧ b (2 * k + 1) = hEl u ^ k * (T 1 - C (cEl u)))
    (i : ℕ) : hEl u ^ 2 * b i = b (i + 4) := by
  sorry

/-- Periodicity (Proposition 4.2) for any Λ-linear `φ`; applies to `A` and to `t`. -/
theorem colMat_periodic (u : F) (hu : Admissible u) (b : Module.Basis ℕ F (LaurentPolynomial F))
    (hb : ∀ k : ℕ, b (2 * k) = hEl u ^ k ∧ b (2 * k + 1) = hEl u ^ k * (T 1 - C (cEl u)))
    (φ : LaurentPolynomial F →ₗ[F] LaurentPolynomial F)
    (hφ : ∀ f, φ (hEl u ^ 2 * f) = hEl u ^ 2 * φ f) (i j : ℕ) :
    colMat b φ (i + 4) (j + 4) = colMat b φ i j := by
  sorry

/-- Multiplication by `t` is lower triangular in `b` (for `P` in Theorem 1.1). -/
theorem mulT_lower (u : F) (hu : Admissible u) (b : Module.Basis ℕ F (LaurentPolynomial F))
    (hb : ∀ k : ℕ, b (2 * k) = hEl u ^ k ∧ b (2 * k + 1) = hEl u ^ k * (T 1 - C (cEl u)))
    (i j : ℕ) (hij : i < j) :
    colMat b (LinearMap.mulLeft F (T 1 : LaurentPolynomial F)) i j = 0 := by
  sorry

/-! ### Section 5: Λ-linearity of the conjugating maps (Lemma 5.1) -/

/-- Key step: if `S A = A⁻¹ S` then `S` commutes with `q`, hence with `z`-twisted relation. -/
theorem conj_commutes_q (u : F) (hu : Admissible u) (S : LaurentPolynomial F →ₗ[F] LaurentPolynomial F)
    (hS : ∀ f, S (Aop u f) = Ainv u (S f)) (f : LaurentPolynomial F) :
    S (qEl u * f) = qEl u * S f := by
  sorry

/-- REPAIRED step (the paper's `D(g) = g' D(z)` is not justified). With `X := S z - z S` we get
`X (z f) = (κ - z) X f`, `κ = (u-1)²/u²`. -/
theorem twisted_relation (u : F) (hu : Admissible u)
    (S : LaurentPolynomial F →ₗ[F] LaurentPolynomial F)
    (hS : ∀ f, S (Aop u f) = Ainv u (S f)) (f : LaurentPolynomial F) :
    S (zEl F * (zEl F * f)) - zEl F * S (zEl F * f)
      = (C ((u - 1) ^ 2 / u ^ 2) - zEl F) * (S (zEl F * f) - zEl F * S f) := by
  sorry

/-- Width argument: a linear `X` with `X (z f) = (κ - z) X f`, `κ ≠ 0`, is zero.
Proof: `g_m := X (t^m)` satisfies `g_{m+2} = (κ - t²) g_m`; each multiplication by `κ - t²`
raises the width `maxExp - minExp` by exactly 2, which is impossible going down the chain. -/
theorem twisted_zero (κ : F) (hκ : κ ≠ 0)
    (X : LaurentPolynomial F →ₗ[F] LaurentPolynomial F)
    (hX : ∀ f, X (zEl F * f) = (C κ - zEl F) * X f) : X = 0 := by
  sorry

/-- Lemma 5.1: an F-linear `S` with `S A = A⁻¹ S` is Λ-linear. -/
theorem lamLinear_of_conj (u : F) (hu : Admissible u)
    (S : LaurentPolynomial F →ₗ[F] LaurentPolynomial F)
    (hS : ∀ f, S (Aop u f) = Ainv u (S f)) : IsLamLinear S := by
  sorry

/-! ### Section 6: commutant of `A` over Λ (Lemmas 6.1, 6.2, Proposition 6.3) -/

/-- `ord_z`: least exponent of `z` (`⊤` for `0`). Defined via exponents `n/2` of `t`. -/
def ordZ (g : LaurentPolynomial F) : WithTop ℤ :=
  ((g.coeff.support).image (fun n => n / 2)).min

/-- Lemma 6.1: a Λ-linear `T'` commuting with `A` is `α + β A` with `α, β ∈ Λ`. -/
theorem commutant_form (u : F) (hu : Admissible u)
    (T' : LaurentPolynomial F →ₗ[F] LaurentPolynomial F) (hT : IsLamLinear T')
    (hc : ∀ f, T' (Aop u f) = Aop u (T' f)) :
    ∃ α β : LaurentPolynomial F, α ∈ Lam F ∧ β ∈ Lam F ∧
      ∀ f, T' f = α * f + β * Aop u f := by
  sorry

/-- Lemma 6.2: order formula. -/
theorem ord_formula (u : F) (hu : Admissible u) (α β : LaurentPolynomial F)
    (hα : α ∈ Lam F) (hβ : β ∈ Lam F) (hβ0 : β ≠ 0) :
    ordZ (α ^ 2 + qEl u * α * β + β ^ 2)
      = min (2 * ordZ (α + β)) (2 * ordZ β + 1) := by
  sorry

/-- Units of Λ are `λ z^n` (used to turn "det ∈ Λ*" into a monomial condition). -/
theorem units_Lam (g : LaurentPolynomial F) (hg : g ∈ Lam F) :
    (∃ μ : F, μ ≠ 0 ∧ ∃ n : ℤ, g = C μ * T (2 * n)) ↔
      ∃ w : (Lam F)ˣ, (w : LaurentPolynomial F) = g := by
  sorry

/-- Proposition 6.3: invertible elements of the commutant are `λ z^j A^i`. -/
theorem units_in_commutant (u : F) (hu : Admissible u) (α β : LaurentPolynomial F)
    (hα : α ∈ Lam F) (hβ : β ∈ Lam F)
    (hdet : ∃ μ : F, μ ≠ 0 ∧ ∃ n : ℤ, α ^ 2 + qEl u * α * β + β ^ 2 = C μ * T (2 * n)) :
    ∃ (μ : F) (j i : ℤ), μ ≠ 0 ∧
      ∀ f, α * f + β * Aop u f = C μ * T (2 * j) * ((Ae u hu ^ i) f) := by
  sorry

/-! ### Section 7: proof of the theorem -/

/-- Proposition 7.1: any `S ∈ GL(V)` with `S A S⁻¹ = A⁻¹` has the form `λ z^j A^i t`, and
`S² = λ² t^{4j+2}`, so `S² ≠ id`. -/
theorem prop_7_1 (u : F) (hu : Admissible u) (S : LaurentPolynomial F ≃ₗ[F] LaurentPolynomial F)
    (hS : S * Ae u hu * S⁻¹ = (Ae u hu)⁻¹) :
    (∃ (μ : F) (j i : ℤ), μ ≠ 0 ∧
        (∀ f, S f = C μ * T (2 * j) * ((Ae u hu ^ i) (T 1 * f))) ∧
        (∀ f, (S * S) f = C (μ ^ 2) * T (4 * j + 2) * f)) ∧
    S * S ≠ 1 := by
  sorry

/-- **Theorem 1.1** (in the basis `b` of Proposition 4.2, with `A`, `P` as operators on `V`).
Matrices are 0-based; `P` is multiplication by `t`.
The non-factorisation is stated in `GL(V)`; transfer to `GLcf(F)` via `b` is a separate lemma. -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ (b : Module.Basis ℕ F (LaurentPolynomial F)) (A P : LaurentPolynomial F ≃ₗ[F] LaurentPolynomial F),
      (∀ i, colMat b A i i = 1) ∧ (∀ i j, i < j → colMat b A i j = 0) ∧
      (∀ i j, i < j → colMat b P i j = 0) ∧
      (∀ i j, colMat b A (i + 4) (j + 4) = colMat b A i j) ∧
      (∀ i j, colMat b P (i + 4) (j + 4) = colMat b P i j) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : LaurentPolynomial F ≃ₗ[F] LaurentPolynomial F,
          S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ A = S₁ * S₂ := by
  sorry

end params

end Thm11
