import Mathlib

/-!
# Formalisation skeleton for Theorem 1.1

Over a field `F` with `|F| ≥ 4` there are a column-finite lower unitriangular `A` and an
invertible column-finite lower triangular `P` with `P A P⁻¹ = A⁻¹`, such that `A` is not a
product of two involutions in `GLcf(F)`.

This file contains *statements and definitions only*.  Every theorem is proved by `sorry`,
with the intended proof recorded in a comment above it.  No axioms are introduced: every
ingredient of the paper's proof is in Mathlib or elementary enough to prove directly.

Conventions
* `V F = F[t, t⁻¹]` is `LaurentPolynomial F`; `T n` is the monomial `t^n`.
* `R F = F[X, X⁻¹]` is a second copy of `LaurentPolynomial F`; Section 6 is written over it.
  The paper's `z = t²` is `X` in `R F` and `T 2` in `V F`.
* `ι : R F →ₐ[F] V F` sends `X ↦ z` (i.e. `T n ↦ T (2n)`); its range is `Λ = F[z, z⁻¹]`.
* Matrices are 0-based: the paper's `e₁, e₂, …` are `eVec 0, eVec 1, …`.  Every condition in
  Theorem 1.1 is invariant under this shift.
* Section convention: `F` is explicit where it cannot be inferred from the arguments
  (`V F`, `ι F`, `cfMul F`, `colMat F`); it is implicit elsewhere.
-/

open LaurentPolynomial

noncomputable section

namespace Thm11

/-! ## 0. Ambient objects and the parameter `u` -/

section Setup

variable (F : Type*) [Field F]

/-- `V = F[t, t⁻¹]`, the space on which everything acts. -/
abbrev V := LaurentPolynomial F

/-- `R = F[X, X⁻¹]`, the coefficient ring of Section 6 (`X` plays the role of `z`). -/
abbrev R := LaurentPolynomial F

/-- The variable `t` in `V`. -/
def tV : V F := T 1

/-- The variable `z = t²` in `V`. -/
def zV : V F := T 2

/-- The ring map `R → V`, `X ↦ z`.  Its range is `Λ = F[z, z⁻¹]`. -/
def ι : R F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

/-- `Λ = F[z, z⁻¹] ⊆ V`. -/
def Lam : Subalgebra F (V F) := (ι F).range

/-- Coefficients of `f ∈ F[t,t⁻¹]` as a finitely supported function `ℤ → F`. -/
def coeffsV (f : LaurentPolynomial F) : ℤ →₀ F := AddMonoidAlgebra.coeffLinearEquiv F f

/-- Order in the variable: the smallest exponent occurring in `f`; `ordE 0 = ⊤`. -/
def ordE (f : LaurentPolynomial F) : WithTop ℤ :=
  (coeffsV F f).support.inf fun n => (n : WithTop ℤ)

/-- Degree in the variable: the largest exponent occurring in `f`; `degE 0 = ⊥`. -/
def degE (f : LaurentPolynomial F) : WithBot ℤ :=
  (coeffsV F f).support.sup fun n => (n : WithBot ℤ)

end Setup

/-- The hypotheses on `u` used throughout (paper, Section 3): `u ∉ {0, 1, -1}`.
Equivalently `u ≠ 0`, `m = u - 1 ≠ 0`, `u + 1 ≠ 0`. -/
structure Admissible {F : Type*} [Field F] (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

/-- Existence of an admissible `u` when `|F| ≥ 4` (the only use of the cardinality hypothesis
in the whole argument). Proof: otherwise `F ⊆ {0, 1, -1}` has at most 3 elements. -/
theorem exists_admissible (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ u : F, Admissible u := by
  sorry

/-! ## 1. Column-finite matrices (paper, Section 2)

Matrices are functions `ℕ → ℕ → F`, column-finite as in the paper.  `cfMul` is the matrix
product; it is well defined because every column of the right factor is finitely supported. -/

section CFMatrices

variable (F : Type*) [Field F]

/-- Column-finite: each column has finitely many nonzero entries. -/
def IsColFinite (M : ℕ → ℕ → F) : Prop :=
  ∀ j : ℕ, ({i : ℕ | M i j ≠ 0} : Set ℕ).Finite

/-- Matrix product, `(MN)_{ij} = ∑_k M_{ik} N_{kj}` (a finite sum for column-finite `N`). -/
def cfMul (M N : ℕ → ℕ → F) : ℕ → ℕ → F :=
  fun i j => ∑ᶠ k : ℕ, M i k * N k j

/-- Identity matrix. -/
def cfOne : ℕ → ℕ → F := fun i j => if i = j then 1 else 0

/-- `N` is a two-sided inverse of `M`. -/
def IsCFInverse (M N : ℕ → ℕ → F) : Prop :=
  cfMul F M N = cfOne F ∧ cfMul F N M = cfOne F

/-- `M` is a unit of the algebra of column-finite matrices, i.e. `M ∈ GLcf(F)`. -/
def IsCFUnit (M : ℕ → ℕ → F) : Prop :=
  IsColFinite F M ∧ ∃ N : ℕ → ℕ → F, IsColFinite F N ∧ IsCFInverse F M N

/-- An involution of `GLcf(F)`: `S ∈ GLcf(F)` and `S² = 1`. -/
def IsCFInvolution (S : ℕ → ℕ → F) : Prop :=
  IsCFUnit F S ∧ cfMul F S S = cfOne F

/-- Lower triangular: `M i j = 0` whenever `i < j`. -/
def IsLowerTri (M : ℕ → ℕ → F) : Prop := ∀ i j : ℕ, i < j → M i j = 0

/-- Lemma 2.1 (paper).  A decreasing chain `X n` with `e n ∈ X n \ X (n+1)` is linearly
independent; if the `e n` span, then `X n = span {e j | j ≥ n}`.
Proof sketch: the smallest index with a nonzero coefficient, as in the paper. -/
theorem lem_2_1 {W : Type*} [AddCommGroup W] [Module F W]
    (X : ℕ → Submodule F W) (hX : Antitone X) (e : ℕ → W)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ →
        ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := by
  sorry

/-- Matrix of an endomorphism of `V` in a basis `e`: column `j` is the coordinate vector of
`φ (e j)`.  (Section 2: this identifies `GL(V)` with `GLcf(F)`.) -/
def colMat (φ : Module.End F (V F)) (e : Module.Basis ℕ F (V F)) : ℕ → ℕ → F :=
  fun i j => e.repr (φ (e j)) i

/-- `colMat` sends composition to `cfMul`. -/
theorem colMat_mul (φ ψ : Module.End F (V F)) (e : Module.Basis ℕ F (V F)) :
    colMat F (φ * ψ) e = cfMul F (colMat F φ e) (colMat F ψ e) := by
  sorry

theorem colMat_one (e : Module.Basis ℕ F (V F)) : colMat F 1 e = cfOne F := by
  sorry

/-- `colMat` is injective. -/
theorem colMat_injective (e : Module.Basis ℕ F (V F)) :
    Function.Injective (fun φ : Module.End F (V F) => colMat F φ e) := by
  sorry

/-- Every column-finite matrix is `colMat` of an endomorphism.  With the two lemmas above,
`GLcf(F) ≅ GL(V)` and involutions correspond to involutions. -/
theorem colMat_surj (e : Module.Basis ℕ F (V F)) (M : ℕ → ℕ → F) (hM : IsColFinite F M) :
    ∃ φ : Module.End F (V F), colMat F φ e = M := by
  sorry

end CFMatrices

/-! ## 2. The automorphism (paper, Section 3)

Section 3 is written over `R` (with `X = z`); the operators on `V` are obtained by
`opOfMatrix`.  Here `F` is implicit. -/

section Automorphism

variable {F : Type*} [Field F]

/-- `m = u - 1`. -/
def mm (u : F) : F := u - 1

/-- `p = 1 + (2u-1) z + u² z²`, with `z = X`. -/
def pR (u : F) : R F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2

/-- `r = m + u² z`. -/
def rR (u : F) : R F := C (mm u) + C (u ^ 2) * T 1

/-- `s = 1 - u² z`. -/
def sR (u : F) : R F := 1 - C (u ^ 2) * T 1

/-- `q = 2 + z w = 2 - m² z + u² z²`, the trace of `A`. -/
def qR (u : F) : R F := 2 - C (mm u ^ 2) * T 1 + C (u ^ 2) * T 2

/-- `w = u² z - m²`. -/
def wR (u : F) : R F := C (u ^ 2) * T 1 - C (mm u ^ 2)

/-- The matrix `[[p, -zr], [r, s]]` of `A` over `R`, (3.2). -/
def AmatR (u : F) : Matrix (Fin 2) (Fin 2) (R F) :=
  !![pR u, -(T 1 * rR u); rR u, sR u]

/-- `[[s, zr], [-r, p]]`, the inverse matrix of `AmatR u`. -/
def AinvR (u : F) : Matrix (Fin 2) (Fin 2) (R F) :=
  !![sR u, T 1 * rR u; -(rR u), pR u]

/-- Matrix of multiplication by `t` on the `Λ`-basis `(1, t)`: `J = [[0, z], [1, 0]]`. -/
def Jmat (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) (R F) := !![0, T 1; 1, 0]

/-- `A` as a unit of the matrix ring over `R` (`det A = 1`). -/
def AU (u : F) : (Matrix (Fin 2) (Fin 2) (R F))ˣ where
  val := AmatR u
  inv := AinvR u
  val_inv := by sorry  -- from lem_3_1a / direct ring computation
  inv_val := by sorry

/-- Lemma 3.1(a): `det A = 1` and `p + s = q`. -/
theorem lem_3_1a (u : F) : (AmatR u).det = 1 ∧ pR u + sR u = qR u := by
  sorry

/-- Lemma 3.1(b): `A + A⁻¹ = q I` and `(A - I)² = z w A`. -/
theorem lem_3_1b (u : F) :
    AmatR u + AinvR u = qR u • (1 : Matrix (Fin 2) (Fin 2) (R F)) ∧
    (AmatR u - 1) ^ 2 = (T 1 * wR u) • AmatR u := by
  sorry

/-- Lemma 3.1(c) in matrix form: `J A = A⁻¹ J`, i.e. `t A t⁻¹ = A⁻¹`. -/
theorem lem_3_1c (u : F) : Jmat F * AmatR u = AinvR u * Jmat F := by
  sorry

/-- The `F`-linear endomorphism of `V` whose `Λ`-matrix (w.r.t. the basis `1, t`) is `M`:
`A(1) = M₀₀ + t M₁₀`, `A(t) = M₀₁ + t M₁₁`, extended `Λ`-linearly.  Concretely,
`T n ↦ T (2 ⌊n/2⌋) · (col₁ if n even, col₂ if n odd)`. -/
def opOfMatrix (M : Matrix (Fin 2) (Fin 2) (R F)) : Module.End F (V F) :=
  (Finsupp.linearCombination F (fun n : ℤ =>
      (T (2 * (n / 2)) : V F) *
        (if n % 2 = 0 then ι F (M 0 0) + tV F * ι F (M 1 0)
         else ι F (M 0 1) + tV F * ι F (M 1 1)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap

/-- Sanity lemma: `opOfMatrix M` acts on the monomial `t^n` as the definition says.
Proof: unfold; `coeffLinearEquiv (T n) = single n 1` (checked to go through by `simp`/`rw`),
then `Finsupp.linearCombination_single`. -/
theorem opOfMatrix_T (M : Matrix (Fin 2) (Fin 2) (R F)) (n : ℤ) :
    opOfMatrix M (T n) =
      (T (2 * (n / 2)) : V F) *
        (if n % 2 = 0 then ι F (M 0 0) + tV F * ι F (M 1 0)
         else ι F (M 0 1) + tV F * ι F (M 1 1)) := by
  sorry

/-- `opOfMatrix` respects products (so the `Λ`-matrix calculus of Section 6 transfers to
operators on `V`). -/
theorem opOfMatrix_mul (M N : Matrix (Fin 2) (Fin 2) (R F)) :
    opOfMatrix (M * N) = opOfMatrix M * opOfMatrix N := by
  sorry

theorem opOfMatrix_one : opOfMatrix (1 : Matrix (Fin 2) (Fin 2) (R F)) = 1 := by
  sorry

/-- The operator `A` of (3.2) on `V`. -/
def Aop (u : F) : Module.End F (V F) := opOfMatrix (AmatR u)

/-- The operator `A⁻¹` on `V`. -/
def AopInv (u : F) : Module.End F (V F) := opOfMatrix (AinvR u)

/-- `A` as a unit of `End_F(V)`. -/
def AUop (u : F) : (Module.End F (V F))ˣ where
  val := Aop u
  inv := AopInv u
  val_inv := by sorry  -- from opOfMatrix_mul, opOfMatrix_one, lem_3_1a
  inv_val := by sorry

/-- Lemma 3.1(c) for operators: `t A t⁻¹ = A⁻¹`, i.e. `t A = A⁻¹ t`. -/
theorem tA_eq_AinvT (u : F) :
    LinearMap.mulLeft F (tV F) * Aop u = AopInv u * LinearMap.mulLeft F (tV F) := by
  sorry

/-- `A` is `Λ`-linear: it commutes with multiplication by `z`. -/
theorem Aop_commutes_z (u : F) (f : V F) :
    Aop u (zV F * f) = zV F * Aop u f := by
  sorry

end Automorphism

/-! ## 3. A triangular basis (paper, Section 4) -/

section Basis

variable {F : Type*} [Field F]

/-- `c = -m/u`. -/
def cconst (u : F) : F := -(mm u) / u

/-- `h = t - c² t⁻¹` in `V`. -/
def hV (u : F) : V F := tV F - C (cconst u ^ 2) * T (-1)

/-- The basis of (4.2), 0-based: `eVec (2k) = h^k`, `eVec (2k+1) = h^k (t - c)`. -/
def eVec (u : F) (n : ℕ) : V F :=
  hV u ^ (n / 2) * (if n % 2 = 0 then 1 else tV F - C (cconst u))

/-- The subspaces `Wₙ = (A - id)ⁿ V`. -/
def Wsub (u : F) (n : ℕ) : Submodule F (V F) :=
  LinearMap.range ((Aop u - 1) ^ n)

/-- Lemma 4.1: `W₂ₖ = wᵏ V` and `W₂ₖ₊₁ = wᵏ (t - c) V`.
Proof: `(A - id)² = zwA` (Lemma 3.1(b)), `A` and `z` are bijective, and `A - id` maps
`V` onto `(t-c)V` since `A - id = ut(t-c)C` with `C` of determinant `-1`. -/
theorem lem_4_1 (u : F) (hu : Admissible u) (k : ℕ) :
    Wsub u (2 * k) = LinearMap.range (LinearMap.mulLeft F (ι F (wR u) ^ k)) ∧
    Wsub u (2 * k + 1) =
      LinearMap.range (LinearMap.mulLeft F (ι F (wR u) ^ k * (tV F - C (cconst u)))) := by
  sorry

/-- Proposition 4.2 (basis): `eVec` is a basis of `V`.
Proof: independence by Lemma 2.1 applied to `Xₙ = Wₙ₋₁`; spanning since the span `M` of
the `eVec` contains `1` and is stable under `t` and `t⁻¹`. -/
theorem prop_4_2_basis (u : F) (hu : Admissible u) :
    LinearIndependent F (eVec u) ∧ Submodule.span F (Set.range (eVec u)) = ⊤ := by
  sorry

/-- The basis `e` of `V` as a `Basis`. -/
def eBasis (u : F) (hu : Admissible u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (prop_4_2_basis u hu).1 (le_of_eq (prop_4_2_basis u hu).2.symm)

/-- Proposition 4.2 (action of `t`), 0-based form of (4.3). -/
theorem prop_4_2_t_action (u : F) (k : ℕ) :
    tV F * eVec u (2 * k) = C (cconst u) * eVec u (2 * k) + eVec u (2 * k + 1) ∧
    tV F * eVec u (2 * k + 1) =
      -(C (cconst u)) * eVec u (2 * k + 1) + C (cconst u) * eVec u (2 * k + 2)
        + eVec u (2 * k + 3) := by
  sorry

/-- Periodicity: `e (n+4) = h² · e n`, and `h² = z⁻¹(z - c²)² ∈ Λ`. -/
theorem eVec_periodic (u : F) (n : ℕ) : eVec u (n + 4) = hV u ^ 2 * eVec u n := by
  sorry

/-- Proposition 4.2 (shape of `A`): `A e_j` lies in the span of `e_i` with `i ≥ j`. -/
theorem A_lower_tri (u : F) (hu : Admissible u) (j : ℕ) :
    Aop u (eVec u j) ∈ Submodule.span F (eVec u '' {i | j ≤ i}) := by
  sorry

end Basis

/-! ## 4. Linearity of the conjugating maps (paper, Section 5) -/

section Linearity

variable {F : Type*} [Field F]

/-- Lemma 5.1: an `F`-linear `S` with `S A = A⁻¹ S` commutes with multiplication by `z`.
Proof: `S` commutes with `q = A + A⁻¹`; the commutator `D = Sz - zS` satisfies
`D z = (c² - z) D`, hence `D(V) ⊆ ⋂ₙ (c² - z)ⁿ V = 0` by the `t`-degree count. -/
theorem lem_5_1 (u : F) (hu : Admissible u) (S : Module.End F (V F))
    (hS : S * Aop u = AopInv u * S) (f : V F) :
    S (zV F * f) = zV F * S f := by
  sorry

end Linearity

/-! ## 5. Matrices over `R` (paper, Section 6) -/

section OverR

variable {F : Type*} [Field F]

/-- Order in `X` (= `z`) of an element of `R`. -/
def ordX (f : R F) : WithTop ℤ := ordE F f

/-- Degree in `X` (= `z`) of an element of `R`. -/
def degX (f : R F) : WithBot ℤ := degE F f

/-- Lemma 6.1: a `2×2` matrix over `R` commuting with `A` is `α I + β A`. -/
theorem lem_6_1 (u : F) (hu : Admissible u) (M : Matrix (Fin 2) (Fin 2) (R F))
    (hM : M * AmatR u = AmatR u * M) :
    ∃ α β : R F, M = α • (1 : Matrix (Fin 2) (Fin 2) (R F)) + β • AmatR u := by
  sorry

/-- Formula (6.1): `det (α I + β A) = α² + q α β + β²`. -/
theorem det_alpha_beta (u : F) (α β : R F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (R F)) + β • AmatR u).det
      = α ^ 2 + qR u * α * β + β ^ 2 := by
  sorry

/-- Lemma 6.2: for `β ≠ 0`,
`ord (α² + q α β + β²) = min {2 ord (α + β), 2 ord β + 1}`. -/
theorem lem_6_2 (u : F) (hu : Admissible u) (α β : R F) (hβ : β ≠ 0) :
    ordX (α ^ 2 + qR u * α * β + β ^ 2) =
      min (2 * ordX (α + β)) (2 * ordX β + 1) := by
  sorry

/-- Units of `R`: exactly the elements `λ Xⁿ` with `λ ∈ F*`. -/
theorem isUnit_R_iff (f : R F) :
    IsUnit f ↔ ∃ (a : F) (n : ℤ), a ≠ 0 ∧ f = C a * T n := by
  sorry

/-- Proposition 6.3: if `α I + β A` has unit determinant then `α I + β A = λ z^j A^i`
for some `λ ∈ F*` and `i, j ∈ ℤ` (`z^j = T j` in `R`). -/
theorem prop_6_3 (u : F) (hu : Admissible u) (α β : R F)
    (hdet : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) (R F)) + β • AmatR u).det) :
    ∃ (lam : F) (j i : ℤ), lam ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (R F)) + β • AmatR u =
        (C lam * T j) •
          (((AU u) ^ i : (Matrix (Fin 2) (Fin 2) (R F))ˣ) : Matrix (Fin 2) (Fin 2) (R F)) := by
  sorry

end OverR

/-! ## 6. Proof of Theorem 1.1 (paper, Section 7) -/

section Main

variable {F : Type*} [Field F]

/-- A `Λ`-linear endomorphism of `V` is `opOfMatrix` of its `2×2` matrix over `R` in the
`Λ`-basis `(1, t)` (uses that `V` is free over `Λ` with basis `1, t`: every `f` is uniquely
`a + b t` with `a, b ∈ Λ`). -/
theorem lam_linear_is_opOfMatrix (S : Module.End F (V F))
    (hS : ∀ f : V F, S (zV F * f) = zV F * S f) :
    ∃ M : Matrix (Fin 2) (Fin 2) (R F), S = opOfMatrix M := by
  sorry

/-- Proposition 7.1: if `S ∈ GL(V)` with `S A S⁻¹ = A⁻¹`, then `S = λ z^j A^i t` for some
`λ ∈ F*`, `i, j ∈ ℤ`; in particular `S² = λ² t^{4j+2} ≠ id`. -/
theorem prop_7_1 (u : F) (hu : Admissible u) (S Si : Module.End F (V F))
    (hSSi : S * Si = 1) (hSiS : Si * S = 1) (hconj : S * Aop u = AopInv u * S) :
    ∃ (lam : F) (j i : ℤ), lam ≠ 0 ∧
      S = LinearMap.mulLeft F (C lam * T (2 * j)) *
            ((AUop u ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) *
            LinearMap.mulLeft F (tV F) ∧
      S * S = LinearMap.mulLeft F (C (lam ^ 2) * T (4 * j + 2)) ∧
      S * S ≠ 1 := by
  sorry

/-- Theorem 1.1 (paper's statement, 0-based indices, with `GLcf` written via `cfMul`).

* `A` is column-finite, lower triangular, unitriangular, and `A` is a unit;
* `P` is column-finite, lower triangular and a unit;
* `P A P⁻¹ = A⁻¹`;
* `A i+4 j+4 = A i j` and `P (i+4) (j+4) = P i j`;
* `A` is not a product of two involutions of `GLcf(F)`. -/
theorem main_theorem (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : ℕ → ℕ → F,
      IsColFinite F A ∧ IsLowerTri F A ∧ (∀ i : ℕ, A i i = 1) ∧
      IsColFinite F P ∧ IsLowerTri F P ∧
      (∀ i j : ℕ, A (i + 4) (j + 4) = A i j) ∧
      (∀ i j : ℕ, P (i + 4) (j + 4) = P i j) ∧
      IsCFUnit F A ∧ IsCFUnit F P ∧
      (∀ Pi Ai : ℕ → ℕ → F,
          IsCFInverse F P Pi → IsCFInverse F A Ai → cfMul F (cfMul F P A) Pi = Ai) ∧
      ¬ ∃ S₁ S₂ : ℕ → ℕ → F, IsCFInvolution F S₁ ∧ IsCFInvolution F S₂ ∧
          cfMul F S₁ S₂ = A := by
  sorry

end Main

end Thm11
