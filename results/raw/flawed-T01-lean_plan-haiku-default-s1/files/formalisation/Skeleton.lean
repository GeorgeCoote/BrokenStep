import Mathlib

/-!
# Formalisation skeleton: Theorem 1.1 of the note (lower triangular `A`, `P A P⁻¹ = A⁻¹`,
# `A` not a product of two involutions).

Conventions
* Every `theorem` with proof `sorry` is a PROOF OBLIGATION (planned, not yet proved).
* Every `def` with body `sorry` is a CONSTRUCTION OBLIGATION (planned, not yet built).
* No result from outside Mathlib is assumed: the argument is self-contained, so there are
  no `axiom`s in this skeleton.
* Gap: `lin_of_conjugates` (Lemma 5.1) is NOT provable from the argument as written; see PLAN.md.
-/

open LaurentPolynomial

noncomputable section

namespace LTInv

variable {F : Type*} [Field F]

/-! ## 0. Ambient space, Λ, matrices -/

/-- `V = F[t, t⁻¹]`, with F-basis `t^n`. -/
abbrev Vsp (F : Type*) [Field F] := LaurentPolynomial F

/-- `Λ = F[z, z⁻¹]` with `z = t²`, as a subalgebra of `V`. -/
def Lam (F : Type*) [Field F] : Subalgebra F (Vsp F) :=
  Algebra.adjoin F {T 2, T (-2)}

/-- Λ-linearity of an F-linear endomorphism of `V`. -/
def IsLamLin (S : Vsp F →ₗ[F] Vsp F) : Prop :=
  ∀ g ∈ Lam F, ∀ v, S (g * v) = g * S v

/-- Column-finite matrices, indexed by positive integers (paper's indices 1,2,3,...). -/
def IsColFin (M : ℕ+ → ℕ+ → F) : Prop :=
  ∀ j, {i | M i j ≠ 0}.Finite

/-- Product of column-finite matrices (well defined: finite sums). -/
def cfMul (M N : ℕ+ → ℕ+ → F) : ℕ+ → ℕ+ → F :=
  fun i j => ∑ᶠ k, M i k * N k j

def cfOne : ℕ+ → ℕ+ → F :=
  fun i j => if i = j then 1 else 0

/-- `GLcf(F)`: invertible elements of the algebra of column-finite matrices. -/
def IsGLcf (M : ℕ+ → ℕ+ → F) : Prop :=
  IsColFin M ∧ ∃ N, IsColFin N ∧ cfMul M N = cfOne ∧ cfMul N M = cfOne

/-- Involution in `GLcf(F)`. -/
def IsCFInvol (M : ℕ+ → ℕ+ → F) : Prop :=
  IsGLcf M ∧ cfMul M M = cfOne

/-- Product of two involutions in `GLcf(F)`. -/
def IsProdTwoInvol (A : ℕ+ → ℕ+ → F) : Prop :=
  ∃ S₁ S₂, IsCFInvol S₁ ∧ IsCFInvol S₂ ∧ cfMul S₁ S₂ = A

/-- Lower triangular: `M i j = 0` for `i < j`. -/
def IsLowerTri (M : ℕ+ → ℕ+ → F) : Prop :=
  ∀ i j, i < j → M i j = 0

/-- Lower unitriangular, i.e. `LT(F)` of the paper. -/
def IsLowerUni (M : ℕ+ → ℕ+ → F) : Prop :=
  IsLowerTri M ∧ ∀ i, M i i = 1

/-- Periodicity along the diagonal with period 4 (the `i+4, j+4` condition). -/
def Periodic4 (M : ℕ+ → ℕ+ → F) : Prop :=
  ∀ i j, M (i + 4) (j + 4) = M i j

/-- `Λ*` in the form `{λ z^n}` inside `V`, i.e. units of Λ (`z^n = t^(2n)`). -/
def IsUnitLam (x : Vsp F) : Prop :=
  ∃ k0 : F, k0 ≠ 0 ∧ ∃ n : ℤ, x = C k0 * T (2 * n)

/-! ## 0'. Field hypothesis -/

/-- "At least four elements" gives `u ∉ {0, 1, -1}` (paper §3). -/
theorem exists_u_of_four (h : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by
  sorry

/-! ## 1. Basic data (§3) -/

variable (u : F)

/-- `m = u - 1`. -/
def mm : F := u - 1

/-- `c = -m/u` (§4). -/
def cc : F := -(u - 1) / u

/-- `p = 1 + (2u-1) z + u² z²`. -/
def pp : Vsp F := 1 + C (2 * u - 1) * T 2 + C (u ^ 2) * T 2 ^ 2

/-- `r = m + u² z`. -/
def rr : Vsp F := C (u - 1) + C (u ^ 2) * T 2

/-- `s = 1 - u² z`. -/
def ss : Vsp F := 1 - C (u ^ 2) * T 2

/-- `w = u² z - m²`. -/
def ww : Vsp F := C (u ^ 2) * T 2 - C ((u - 1) ^ 2)

/-- `q = 2 + z w`. -/
def qq : Vsp F := 2 + T 2 * ww u

/-- `h = t - c² t⁻¹` (4.2). -/
def hh : Vsp F := T 1 - C (cc u ^ 2) * T (-1)

/-- Basis vectors `e_{2k+1} = h^k`, `e_{2k+2} = h^k (t - c)` (4.2), indexed from 1. -/
def ee : ℕ+ → Vsp F := fun n =>
  if (n : ℕ) % 2 = 1 then hh u ^ (((n : ℕ) - 1) / 2)
  else hh u ^ (((n : ℕ) - 2) / 2) * (T 1 - C (cc u))

/-! ## 1'. The automorphism A (§3) -/

/-- SPEC (construction): the F-linear projection of `V` onto the span of the even powers
`t^{2k}`, i.e. the Λ-component of `1`. Built from `Finsupp.filter`. -/
def evenPart (F : Type*) [Field F] : Vsp F →ₗ[F] Vsp F := sorry

/-- SPEC (construction): projection onto the span of the odd powers `t^{2k+1}`. -/
def oddPart (F : Type*) [Field F] : Vsp F →ₗ[F] Vsp F := sorry

/-- `A`: the Λ-linear map with `A(1) = p + t r`, `A(t) = -z r + t s` (3.2),
extended Λ-linearly: `A(a + t b) = a·A(1) + b·A(t)` with `a = even part`, `b = t⁻¹·odd part`. -/
def AA (u : F) : Vsp F →ₗ[F] Vsp F :=
  (LinearMap.mulLeft F (pp u + T 1 * rr u)).comp (evenPart F) +
  (LinearMap.mulLeft F (-(T 2 * rr u) + T 1 * ss u)).comp
    ((LinearMap.mulLeft F (T (-1))).comp (oddPart F))

/-- `A⁻¹`: Λ-linear with matrix `[[s, z r], [-r, p]]`, i.e. `A⁻¹(1) = s - t r`,
`A⁻¹(t) = z r + t p`. -/
def AAinv (u : F) : Vsp F →ₗ[F] Vsp F :=
  (LinearMap.mulLeft F (ss u - T 1 * rr u)).comp (evenPart F) +
  (LinearMap.mulLeft F (T 2 * rr u + T 1 * pp u)).comp
    ((LinearMap.mulLeft F (T (-1))).comp (oddPart F))

/-- Lemma 3.1(a), determinant: `det A = p s + z r² = 1`. -/
theorem det_fact : pp u * ss u + T 2 * rr u ^ 2 = 1 := by
  sorry

/-- Lemma 3.1(a): `p + s = q`, so `tr A = q`. -/
theorem trace_fact : pp u + ss u = qq u := by
  sorry

/-- `A` is invertible with inverse `AAinv`. -/
theorem AA_comp_AAinv : (AA u) ∘ₗ (AAinv u) = LinearMap.id := by
  sorry

theorem AAinv_comp_AA : (AAinv u) ∘ₗ (AA u) = LinearMap.id := by
  sorry

/-- Lemma 3.1(b): `A + A⁻¹ = q·id`. -/
theorem AA_add_AAinv (v : Vsp F) : AA u v + AAinv u v = qq u * v := by
  sorry

/-- Lemma 3.1(b): `(A - id)² = z w A`. -/
theorem AA_sub_one_sq (v : Vsp F) :
    (AA u - LinearMap.id : Vsp F →ₗ[F] Vsp F) ((AA u - LinearMap.id : Vsp F →ₗ[F] Vsp F) v) = T 2 * ww u * AA u v := by
  sorry

/-- Lemma 3.1(c): `t A = A⁻¹ t`, i.e. `t A t⁻¹ = A⁻¹`. -/
theorem t_conj_AA (v : Vsp F) : T 1 * AA u v = AAinv u (T 1 * v) := by
  sorry

/-- `A` as an automorphism of `V`. -/
def AAe : Vsp F ≃ₗ[F] Vsp F :=
  LinearEquiv.ofLinearMap (AA u) (AAinv u) (AA_comp_AAinv u) (AAinv_comp_AA u)

/-- Multiplication by `t` as an automorphism. -/
def tEquiv (F : Type*) [Field F] : Vsp F ≃ₗ[F] Vsp F :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft F (T 1)) (LinearMap.mulLeft F (T (-1)))
    (by sorry) (by sorry)

/-! ## 2. Filtrations and bases (§2) -/

/-- Lemma 2.1 (general, for any F-vector space). Independence part and spanning part. -/
theorem filtration_basis {V : Type*} [AddCommGroup V] [Module F V]
    (X : ℕ+ → Submodule F V) (hX : Antitone X) (e : ℕ+ → V)
    (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1)) :
    LinearIndependent F e := by
  sorry

theorem filtration_span {V : Type*} [AddCommGroup V] [Module F V]
    (X : ℕ+ → Submodule F V) (hX : Antitone X) (e : ℕ+ → V)
    (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1))
    (hspan : Submodule.span F (Set.range e) = ⊤) :
    ∀ n, X n = Submodule.span F (e '' {j | n ≤ j}) := by
  sorry

/-! ## 3. Triangular basis (§4) -/

/-- Lemma 4.1: the images `W_n = (A - id)^n V`. -/
def Wn (u : F) (n : ℕ) : Submodule F (Vsp F) :=
  LinearMap.range (((AA u - LinearMap.id : Vsp F →ₗ[F] Vsp F)) ^ n)

theorem W_even (k : ℕ) : Wn u (2 * k) = LinearMap.range (LinearMap.mulLeft F (ww u ^ k)) := by
  sorry

theorem W_odd (k : ℕ) :
    Wn u (2 * k + 1) = LinearMap.range (LinearMap.mulLeft F (ww u ^ k * (T 1 - C (cc u)))) := by
  sorry

/-- Prop 4.2 (linear independence). -/
theorem ee_linIndep : LinearIndependent F (ee u) := by
  sorry

/-- Prop 4.2 (spanning): `M = F[h] + F[h] t` is all of `V`. -/
theorem ee_span : Submodule.span F (Set.range (ee u)) = ⊤ := by
  sorry

/-- The basis `(e_n)` of `V`. -/
def bas (u : F) : Module.Basis ℕ+ F (Vsp F) :=
  Module.Basis.mk (ee_linIndep u) (by rw [ee_span u])

/-- Matrix of an automorphism of `V` in the basis `(e_n)`: `φ(e_j) = Σ_i M i j e_i`. -/
def matOf (u : F) (φ : Vsp F ≃ₗ[F] Vsp F) : ℕ+ → ℕ+ → F :=
  fun i j => (bas u).repr (φ (bas u j)) i

/-- The `t`-recursion (4.3), first formula: `t·h^k = c h^k + h^k(t-c)`. -/
theorem t_mul_even (k : ℕ) :
    T 1 * hh u ^ k = C (cc u) * hh u ^ k + hh u ^ k * (T 1 - C (cc u)) := by
  sorry

/-- The `t`-recursion (4.3), second formula. -/
theorem t_mul_odd (k : ℕ) :
    T 1 * (hh u ^ k * (T 1 - C (cc u))) =
      -C (cc u) * (hh u ^ k * (T 1 - C (cc u))) + C (cc u) * hh u ^ (k + 1)
        + hh u ^ (k + 1) * (T 1 - C (cc u)) := by
  sorry

/-- Prop 4.2: `A` is lower unitriangular in the basis `(e_n)`. -/
theorem matOf_AA_lowerUni : IsLowerUni (matOf u (AAe u)) := by
  sorry

/-- Prop 4.2: multiplication by `t` is lower triangular in the basis `(e_n)`. -/
theorem matOf_t_lowerTri : IsLowerTri (matOf u (tEquiv F)) := by
  sorry

/-- Prop 4.2: periodicity, from `h² ∈ Λ` and `h² e_j = e_{j+4}`. -/
theorem matOf_periodic : Periodic4 (matOf u (AAe u)) ∧ Periodic4 (matOf u (tEquiv F)) := by
  sorry

/-! ## 4. Linearity of conjugating maps (§5) -/

/-- `S` conjugates `A` to `A⁻¹`: `S A = A⁻¹ S`. -/
def Conjugates (u : F) (S : Vsp F →ₗ[F] Vsp F) : Prop :=
  S ∘ₗ AA u = AAinv u ∘ₗ S

/-- Lemma 5.1. GAP: the proof in the note (derivation argument, `D(g) = g' D(z)`) uses
that `[S, z]` commutes with `z`, which is not justified. See PLAN.md §4. -/
theorem lin_of_conjugates (S : Vsp F →ₗ[F] Vsp F) (hS : Conjugates u S) : IsLamLin S := by
  sorry

/-! ## 5. Matrices over Λ (§6) -/

/-- Matrix of `A` over `V` in the basis `(1, t)` of `V` as a Λ-module. -/
def Amat (u : F) : Matrix (Fin 2) (Fin 2) (Vsp F) :=
  !![pp u, -(T 2 * rr u); rr u, ss u]

theorem det_Amat : (Amat u).det = 1 := by
  sorry

/-- `A` as an element of `SL₂(V)`. -/
def Aug : Matrix.SpecialLinearGroup (Fin 2) (Vsp F) := ⟨Amat u, det_Amat u⟩

/-- Lemma 6.1: `T` over Λ commuting with `A` is `α I + β A`, `α, β ∈ Λ`. -/
theorem lem61 (M : Matrix (Fin 2) (Fin 2) (Vsp F)) (hM : ∀ i j, M i j ∈ Lam F)
    (hc : M * Amat u = Amat u * M) :
    ∃ α β : Vsp F, α ∈ Lam F ∧ β ∈ Lam F ∧
      M = α • (1 : Matrix (Fin 2) (Fin 2) (Vsp F)) + β • Amat u := by
  sorry

/-- `ord_z` on nonzero elements: minimal exponent of `z` (computed from `t`-exponents). -/
def ordZ (g : Vsp F) : WithTop ℤ :=
  ((g.coeff.support).image (fun n => n / 2)).min

/-- Lemma 6.2. -/
theorem ord_quadratic (α β : Vsp F) (hα : α ∈ Lam F) (hβ : β ∈ Lam F) (hβ0 : β ≠ 0) :
    ordZ (α ^ 2 + qq u * α * β + β ^ 2) =
      min (2 * ordZ (α + β)) (2 * ordZ β + 1) := by
  sorry

/-- Proposition 6.3: a Λ-matrix `αI + βA` with unit determinant is `λ z^j A^i`. -/
theorem prop63 (α β : Vsp F) (hα : α ∈ Lam F) (hβ : β ∈ Lam F)
    (hdet : IsUnitLam (α • (1 : Matrix (Fin 2) (Fin 2) (Vsp F)) + β • Amat u).det) :
    ∃ lam : F, lam ≠ 0 ∧ ∃ j i : ℤ,
      α • (1 : Matrix (Fin 2) (Fin 2) (Vsp F)) + β • Amat u =
        (C lam * T (2 * j)) •
          ((Aug u ^ i : Matrix.SpecialLinearGroup (Fin 2) (Vsp F)) :
            Matrix (Fin 2) (Fin 2) (Vsp F)) := by
  sorry

/-! ## 6. Operators and the proof (§7) -/

/-- Lemma 3.1(c) in group form: `t A t⁻¹ = A⁻¹`. -/
theorem tEquiv_conj : tEquiv F * AAe u * (tEquiv F)⁻¹ = (AAe u)⁻¹ := by
  sorry

/-- Proposition 7.1. -/
theorem prop71 (S : Vsp F ≃ₗ[F] Vsp F) (hS : S * AAe u * S⁻¹ = (AAe u)⁻¹) :
    ∃ lam : F, lam ≠ 0 ∧ ∃ j i : ℤ,
      (∀ v, S v = C lam * T (2 * j) * (AAe u ^ i) (T 1 * v)) ∧
      (∀ v, S (S v) = C (lam ^ 2) * T (4 * j + 2) * v) ∧
      S * S ≠ 1 := by
  sorry

/-- Theorem 1.1 at the level of operators on `V`. -/
theorem main_operator (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    tEquiv F * AAe u * (tEquiv F)⁻¹ = (AAe u)⁻¹ ∧
    ¬ ∃ S₁ S₂ : Vsp F ≃ₗ[F] Vsp F, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ S₁ * S₂ = AAe u := by
  sorry

/-! ## 7. Theorem 1.1 in matrix form -/

/-- Theorem 1.1, matrix form: the statement of the paper. -/
theorem theorem_1_1 (h : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ A P : ℕ+ → ℕ+ → F,
      IsGLcf A ∧ IsGLcf P ∧ IsLowerUni A ∧ IsLowerTri P ∧
      Periodic4 A ∧ Periodic4 P ∧
      (∃ Ai Pi : ℕ+ → ℕ+ → F, IsColFin Ai ∧ IsColFin Pi ∧
          cfMul A Ai = cfOne ∧ cfMul Ai A = cfOne ∧
          cfMul P Pi = cfOne ∧ cfMul Pi P = cfOne ∧
          cfMul (cfMul P A) Pi = Ai) ∧
      ¬ IsProdTwoInvol A := by
  sorry

end LTInv

end
