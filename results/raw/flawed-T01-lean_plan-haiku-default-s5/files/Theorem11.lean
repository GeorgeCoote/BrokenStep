import Mathlib

/-!
# Lean skeleton for Theorem 1.1 ("a lower triangular matrix similar to its inverse
# but not a product of two involutions")

Source: `paper.pdf`. Section numbers in comments refer to the paper.

Conventions
* `V F = F[t, t⁻¹]` is Mathlib's `LaurentPolynomial F`; `T n` is `t^n`.
* `zz = t²`; `Λ = F[z, z⁻¹]` is `{x | every nonzero coefficient sits at an even exponent}` (`InLam`).
* Operators on V are `Module.End F (V F)`; the invertible ones form `GLf F (V F)`.
* Matrices are taken with respect to a basis `e : Module.Basis ℕ F (V F)` (0-indexed: paper's `e_n`
  is `e (n-1)`). `coeffM e φ i j` is the (i,j) entry of φ, i.e. the i-th coordinate of φ(e_j).
* Section 2 of the paper identifies GL(V) with GL_cf(F) via a basis, so "not a product of two
  involutions in GL(V)" is the same statement as in GL_cf(F).
* The field hypothesis "at least four elements" is `(4 : Cardinal) ≤ Cardinal.mk F`
  (not `Nat.card`, which is 0 for infinite fields).

Status: every statement typechecks; `sorry` marks an unproved item. Items marked
`GAP` are places where the paper's argument, as written, does not go through.
No `axiom` declarations are used.
-/

open LaurentPolynomial Classical

noncomputable section

namespace LowerTriInvol

variable {F : Type*} [Field F] {u : F}

/-! ## 0. Ambient space, basic operators, and the parameter set -/

/-- `V = F[t, t⁻¹]`. -/
abbrev V (F : Type*) [Field F] := F[T;T⁻¹]

/-- `z = t²`. -/
def zz : V F := T 2

/-- `t`. -/
def tt : V F := T 1

/-- The scalar `u ∈ F` viewed in `V`. -/
def uu (u : F) : V F := algebraMap F (V F) u

/-- Coefficient of `t^n` in `x`. -/
def coeff' (x : V F) (n : ℤ) : F := AddMonoidAlgebra.coeffEquiv x n

/-- `Λ = F[z, z⁻¹]` as the subset of `V` supported on even exponents of `t`. -/
def InLam (x : V F) : Prop := ∀ n : ℤ, coeff' x n ≠ 0 → Even n

/-- `S` is Λ-linear (paper: `Sz = zS`; for F-linear S this is equivalent to commuting with
all of Λ, because z is a unit of V). -/
def IsLam (S : Module.End F (V F)) : Prop := ∀ x : V F, S (zz * x) = zz * S x

/-- Multiplication by `α ∈ V` as an F-linear endomorphism. -/
def mulOp (α : V F) : Module.End F (V F) := LinearMap.mulLeft F α

/-- Admissible parameter `u`: `u ∉ {0, 1, -1}`. -/
def Adm (u : F) : Prop := u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1

/-- `m = u - 1`. -/
def mm (u : F) : V F := uu u - 1

/-- (3.1) `p = 1 + (2u-1) z + u² z²`. -/
def pp (u : F) : V F := 1 + (2 * uu u - 1) * zz + uu u ^ 2 * zz ^ 2

/-- (3.1) `r = m + u² z`. -/
def rr (u : F) : V F := mm u + uu u ^ 2 * zz

/-- (3.1) `s = 1 - u² z`. -/
def ss (u : F) : V F := 1 - uu u ^ 2 * zz

/-- (3.3) `w = u² z - m²`. -/
def ww (u : F) : V F := uu u ^ 2 * zz - mm u ^ 2

/-- (3.3) `q = 2 + z w = 2 - m² z + u² z²`. -/
def qq (u : F) : V F := 2 + zz * ww u

/-- Λ-linear operator `A` with matrix `[[p, -z r], [r, s]]` in the basis `1, t` (3.2):
`A(1) = p + t r`, `A(t) = -z r + t s`, extended Λ-linearly, i.e. `A(t^n) = z^{⌊n/2⌋} A(t^{n mod 2})`. -/
def Aval (u : F) (n : ℤ) : V F :=
  T (2 * (n / 2)) *
    (if n % 2 = 0 then pp u + tt * rr u else -(zz * rr u) + tt * ss u)

/-- The operator `A` of (3.2), as an F-linear endomorphism of `V`. -/
def Aop (u : F) : Module.End F (V F) :=
  (Finsupp.linearCombination F (Aval u)).comp
    (AddMonoidAlgebra.coeffLinearEquiv (R := F) (M := ℤ) (S := F)).toLinearMap

/-- Inverse operator, from the adjugate matrix `[[s, z r], [-r, p]]` (proof of Lemma 6.1 / 3.1(c)). -/
def Aval' (u : F) (n : ℤ) : V F :=
  T (2 * (n / 2)) *
    (if n % 2 = 0 then ss u - tt * rr u else zz * rr u + tt * pp u)

def Ainv (u : F) : Module.End F (V F) :=
  (Finsupp.linearCombination F (Aval' u)).comp
    (AddMonoidAlgebra.coeffLinearEquiv (R := F) (M := ℤ) (S := F)).toLinearMap

/-- The group `GL(V)` (= `GL_cf(F)` after choosing a basis, paper §2). -/
abbrev GLf (F : Type*) [Field F] (M : Type*) [AddCommGroup M] [Module F M] :=
  LinearMap.GeneralLinearGroup F M

/-- `A` as an element of GL(V). Uses `A⁻¹ = Ainv` (paper Lemma 3.1(a)). -/
def Aunit (u : F) : GLf F (V F) :=
  Units.mk (Aop u) (Ainv u) (sorry) (sorry)   -- sorry: Aop u * Ainv u = 1 (Lemma 3.1(a), by
                                             -- checking on the Λ-basis {1,t})

/-- Multiplication by `t` as a unit of GL(V). -/
def tUnit : GLf F (V F) :=
  Units.mk (mulOp tt) (mulOp (T (-1)))
    (LinearMap.ext fun x => by simp [mulOp, tt, ← mul_assoc])
    (LinearMap.ext fun x => by simp [mulOp, tt, ← mul_assoc])

/-- (4.1) `c = -m/u`. -/
def cc (u : F) : F := -(u - 1) / u

/-- `c` viewed in V. -/
def cV (u : F) : V F := algebraMap F (V F) (cc u)

/-- (4.2) `h = t - c² t⁻¹`. -/
def hh (u : F) : V F := tt - algebraMap F (V F) (cc u ^ 2) * T (-1)

/-- (4.2) The vectors `e_{2k+1} = h^k`, `e_{2k+2} = h^k (t - c)`, 0-indexed:
`eB u (2k) = h^k`, `eB u (2k+1) = h^k (t - c)`. -/
def eB (u : F) (n : ℕ) : V F :=
  if n % 2 = 0 then hh u ^ (n / 2) else hh u ^ (n / 2) * (tt - cV u)

/-! ## 0'. Column-finite matrix coordinates, and the statement's notions -/

/-- The (i,j) entry (0-indexed) of φ with respect to a basis `e`: the i-th coordinate of φ(e_j). -/
def coeffM (e : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) (i j : ℕ) : F :=
  e.repr (φ (e j)) i

/-- Lower triangular (paper: φ(span{e_j : j ≥ n}) ⊆ itself). -/
def IsLowerTri (e : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : Prop :=
  ∀ i j : ℕ, i < j → coeffM e φ i j = 0

/-- Lower unitriangular, i.e. `LT(F)` of the paper. -/
def IsUnitriLower (e : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : Prop :=
  IsLowerTri e φ ∧ ∀ i : ℕ, coeffM e φ i i = 1

/-- Periodicity along the diagonal: `a_{i+4, j+4} = a_{i,j}` (0-indexed, all i, j ≥ 0). -/
def IsPeriodic (e : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : Prop :=
  ∀ i j : ℕ, coeffM e φ (i + 4) (j + 4) = coeffM e φ i j

/-- `g` is a product of two involutions in the group. -/
def IsProdTwoInvol (g : GLf F (V F)) : Prop :=
  ∃ s₁ s₂ : GLf F (V F), s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ g = s₁ * s₂

/-! ## 0''. Arithmetic helper -/

/-- A field with at least four elements contains an admissible `u`. -/
theorem exists_adm_of_four (hF : (4 : Cardinal) ≤ Cardinal.mk F) : ∃ u : F, Adm u := by
  sorry -- If every u lies in {0, 1, -1}, then #F ≤ 3.

/-! ## 2. Filtrations (Lemma 2.1) -/

/-- Lemma 2.1. -/
theorem lem21_filtration {M : Type*} [AddCommGroup M] [Module F M]
    (X : ℕ → Submodule F M) (hX : Antitone X) (e : ℕ → M)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ →
        ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := by
  sorry

/-! ## 3. The automorphism A (Lemma 3.1) -/

/-- Lemma 3.1(a), polynomial part: `p s + z r² = 1` (so det A = 1). -/
theorem lem31a_det (u : F) : pp u * ss u + zz * rr u ^ 2 = 1 := by
  unfold pp ss rr mm; ring

/-- Lemma 3.1(a): `p + s = q`. -/
theorem lem31a_trace (u : F) : pp u + ss u = qq u := by
  unfold pp ss qq ww mm; ring

/-- Lemma 3.1(b), Cayley–Hamilton form: `A² = qA - 1`. -/
theorem lem31b_CH (hu : Adm u) : Aop u * Aop u = mulOp (qq u) * Aop u - 1 := by
  sorry

/-- Lemma 3.1(b): `(A - id)² = z w A`. -/
theorem lem31b_sq (hu : Adm u) :
    (Aop u - 1) ^ 2 = mulOp (zz * ww u) * Aop u := by
  sorry -- from lem31b_CH: (q - 2) A = z w A

/-- Lemma 3.1(c): `t A t⁻¹ = A⁻¹`, in operator form `t A = A⁻¹ t`. -/
theorem lem31c (hu : Adm u) : mulOp tt * Aop u = Ainv u * mulOp tt := by
  sorry

/-! ## 4. A triangular basis -/

/-- Lemma 4.1: `W_n = range (A - id)^n`. -/
def Wsub (u : F) (n : ℕ) : Submodule F (V F) := LinearMap.range ((Aop u - 1) ^ n)

theorem lem41_even (hu : Adm u) (k : ℕ) :
    Wsub u (2 * k) = LinearMap.range (mulOp (ww u ^ k)) := by
  sorry

theorem lem41_odd (hu : Adm u) (k : ℕ) :
    Wsub u (2 * k + 1) = LinearMap.range (mulOp (ww u ^ k * (tt - cV u))) := by
  sorry

/-- Proposition 4.2, first part: `(e_n)` is a basis. -/
theorem prop42_basis (hu : Adm u) :
    LinearIndependent F (eB u) ∧ Submodule.span F (Set.range (eB u)) = ⊤ := by
  sorry

/-- The basis of Proposition 4.2. -/
def eBasis (hu : Adm u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (prop42_basis hu).1 (le_of_eq (prop42_basis hu).2.symm)

/-- Proposition 4.2, multiplication by `t` (0-indexed version of (4.3)). -/
theorem prop42_t_even (hu : Adm u) (k : ℕ) :
    tt * eB u (2 * k) = cV u * eB u (2 * k) + eB u (2 * k + 1) := by
  sorry

theorem prop42_t_odd (hu : Adm u) (k : ℕ) :
    tt * eB u (2 * k + 1) =
      -cV u * eB u (2 * k + 1) + cV u * eB u (2 * k + 2) + eB u (2 * k + 3) := by
  sorry

/-- `h²` shifts the basis by 4: `h² e_n = e_{n+4}`. -/
theorem prop42_shift (hu : Adm u) (n : ℕ) : hh u ^ 2 * eB u n = eB u (n + 4) := by
  sorry

/-- Proposition 4.2: the matrices of A and of t in the basis (e_n). -/
theorem prop42_matrices (hu : Adm u) :
    IsUnitriLower (eBasis hu) (Aop u) ∧ IsLowerTri (eBasis hu) (mulOp tt) ∧
      IsPeriodic (eBasis hu) (Aop u) ∧ IsPeriodic (eBasis hu) (mulOp tt) := by
  sorry

/-! ## 5. Linearity of the conjugating maps -/

/-- Lemma 5.1. **GAP:** the paper's proof does not go through as written.
It uses `D(g) = g' D(z)` where `D(g) = Sg - gS`, which needs `D(z)` to commute with `z`
(false in general: `D(z²) = z D(z) + D(z) z`). The step `0 = D(q) = (2u²z - m²) D(z)`
therefore has no justification. What is provable without extra input: with `X = Sz - zS`,
one gets `X A = A⁻¹ X` (so X lies in the same solution space as S), and
`u² (z X + X z) = m² X`. A new argument is needed here. -/
theorem lem51_linear (hu : Adm u) (S : Module.End F (V F))
    (hS : S * Aop u = Ainv u * S) : IsLam S := by
  sorry

/-! ## 6. Matrices commuting with A -/

/-- Lemma 6.1: a Λ-linear S commuting with A has the form `α + β A`, α, β ∈ Λ. -/
theorem lem61 (hu : Adm u) (S : Module.End F (V F)) (hSL : IsLam S)
    (hSA : S * Aop u = Aop u * S) :
    ∃ α β : V F, InLam α ∧ InLam β ∧ S = mulOp α + mulOp β * Aop u := by
  sorry

/-- Order of a Laurent polynomial in `z` (smallest exponent of `z`); `⊤` for `0`. -/
def zOrd (x : V F) : WithTop ℤ := ⨅ (n : ℤ) (_ : coeff' x n ≠ 0), ((n / 2 : ℤ) : WithTop ℤ)

/-- Lemma 6.2. -/
theorem lem62 (hu : Adm u) (α β : V F) (hα : InLam α) (hβ : InLam β) (hβ0 : β ≠ 0) :
    zOrd (α ^ 2 + qq u * α * β + β ^ 2) = min (2 * zOrd (α + β)) (2 * zOrd β + 1) := by
  sorry

/-- Proposition 6.3: if `det(αI + βA) ∈ Λ^*` then `αI + βA = λ z^j A^i`. -/
theorem prop63 (hu : Adm u) (α β : V F) (hα : InLam α) (hβ : InLam β)
    (hdet : IsUnit (α ^ 2 + qq u * α * β + β ^ 2)) :
    ∃ (c : F) (_ : c ≠ 0) (j i : ℤ),
      mulOp α + mulOp β * Aop u =
        mulOp (algebraMap F (V F) c * T (2 * j)) *
          ((Aunit u ^ i : GLf F (V F)) : Module.End F (V F)) := by
  sorry

/-! ## 7. Proof of the theorem -/

/-- Proposition 7.1. -/
theorem prop71 (hu : Adm u) (S : GLf F (V F))
    (hS : S * Aunit u * S⁻¹ = (Aunit u)⁻¹) :
    ∃ (c : F) (_ : c ≠ 0) (j i : ℤ),
      (S : Module.End F (V F)) =
        mulOp (algebraMap F (V F) c * T (2 * j)) *
          ((Aunit u ^ i : GLf F (V F)) : Module.End F (V F)) * mulOp tt ∧
      (S : Module.End F (V F)) * (S : Module.End F (V F)) = mulOp (algebraMap F (V F) (c ^ 2) * T (4 * j + 2)) ∧
      (S : Module.End F (V F)) * (S : Module.End F (V F)) ≠ 1 := by
  sorry
  -- Proof plan: (i) lem51_linear gives S Λ-linear; St⁻¹ is Λ-linear too (commutativity).
  -- (ii) T := S * mulOp (T (-1)) commutes with A (uses t⁻¹At = A⁻¹ and SA⁻¹S⁻¹ = A).
  -- (iii) lem61 gives T = α + βA; det T = unit, so prop63 gives T = λ z^j A^i.
  -- (iv) S = λ z^j A^i t and S² = λ² z^{2j} t² = λ² t^{4j+2} ≠ 1.

/-- Product of the two-involution obstruction: `A` is not a product of two involutions. -/
theorem no_factorization (hu : Adm u) : ¬ IsProdTwoInvol (Aunit u) := by
  rintro ⟨s₁, s₂, h1, h2, hA⟩
  have hs₁ : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h1)
  have hs₂ : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h2)
  have hconj : s₁ * Aunit u * s₁⁻¹ = (Aunit u)⁻¹ := by
    have key : s₁ * (s₁ * s₂) * s₁ = (s₁ * s₁) * s₂ * s₁ := by group
    rw [hA, mul_inv_rev, hs₁, hs₂, key, ← pow_two, h1, one_mul]
  obtain ⟨_, _, _, _, _, _, hne⟩ := prop71 hu s₁ hconj
  apply hne
  have := congrArg Units.val h1
  simpa [pow_two] using this

/-- Construction: the matrices of Theorem 1.1 for an admissible `u`. -/
theorem construction (hu : Adm u) :
    IsUnitriLower (eBasis hu) (Aunit u : Module.End F (V F)) ∧
      IsLowerTri (eBasis hu) ((tUnit : GLf F (V F)) : Module.End F (V F)) ∧
      IsPeriodic (eBasis hu) (Aunit u : Module.End F (V F)) ∧
      IsPeriodic (eBasis hu) ((tUnit : GLf F (V F)) : Module.End F (V F)) ∧
      tUnit * Aunit u * tUnit⁻¹ = (Aunit u)⁻¹ := by
  refine ⟨(prop42_matrices hu).1, (prop42_matrices hu).2.1, (prop42_matrices hu).2.2.1,
    (prop42_matrices hu).2.2.2, ?_⟩
  sorry -- from lem31c, by `Units.ext` and `mul_inv_eq_iff_eq_mul`

/-- **Theorem 1.1.** Over any field with at least four elements there are an infinite
column-finite lower unitriangular A and an invertible lower triangular P with
`P A P⁻¹ = A⁻¹`, periodic with period 4, such that A is not a product of two involutions.
Here the matrices are taken with respect to a basis `e` of `V = F[t, t⁻¹]`. -/
theorem theorem_1_1 (hF : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ (e : Module.Basis ℕ F (V F)) (A P : GLf F (V F)),
      IsUnitriLower e (A : Module.End F (V F)) ∧
      IsLowerTri e (P : Module.End F (V F)) ∧
      IsPeriodic e (A : Module.End F (V F)) ∧
      IsPeriodic e (P : Module.End F (V F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProdTwoInvol A := by
  obtain ⟨u, hu⟩ := exists_adm_of_four hF
  obtain ⟨h1, h2, h3, h4, h5⟩ := construction hu
  exact ⟨eBasis hu, Aunit u, tUnit, h1, h2, h3, h4, h5, no_factorization hu⟩

end LowerTriInvol
