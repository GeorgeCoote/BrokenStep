import Mathlib

/-!
# Skeleton: a lower triangular matrix similar to its inverse, not a product of two involutions

Statements only. Every `sorry` is a proof obligation (see PLAN.md). No axioms are used.
Notation follows the paper: `t = T 1`, `z = t^2`, `Λ = F[z, z⁻¹]`.

Indexing: matrices are indexed by ℕ starting at 0, so paper index `e_n` is Lean index `n-1`.
Lower triangular means `M i j = 0` for `i < j` (the statement is shift-invariant).
-/

open LaurentPolynomial

noncomputable section

namespace NhanLT

variable (F : Type*) [Field F]

/-! ## 0. Ambient objects -/

/-- The space `V = F[t, t⁻¹]` of Laurent polynomials. Its F-basis is `(T n)_{n ∈ ℤ}`. -/
abbrev V := F[T;T⁻¹]

/-- The ring `Λ = F[z, z⁻¹]`. We model it by `LaurentPolynomial F` with the variable `z = T 1`.
Its elements are sent into `V` by `iota`, which sends `z ↦ t²`. -/
abbrev Lam := F[T;T⁻¹]

/-- The ring embedding `Λ → V`, `z ↦ t²`. Degrees are doubled. -/
def iota : Lam F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

/-- The element `t`. -/
def tT : V F := T 1

/-- The element `z` of `Λ` (the variable of `Lam`). -/
def zL : Lam F := T 1

/-- The group of invertible F-linear endomorphisms (the paper's GL(V)). -/
abbrev GLV := V F ≃ₗ[F] V F

/-- Degree and order (in the variable `z`) of a Laurent polynomial in `Λ`, as the largest
and smallest exponent in its support. Only meaningful for `γ ≠ 0`. -/
def degL (γ : Lam F) : WithBot ℤ := γ.coeff.support.max
def ordL (γ : Lam F) : WithTop ℤ := γ.coeff.support.min

/-! ## 1. Column-finite matrices and the two groups -/

/-- Column-finite: each column has finitely many nonzero entries. -/
def ColFin (M : ℕ → ℕ → F) : Prop := ∀ j, Set.Finite {i | M i j ≠ 0}

/-- The paper's `LT(F)`: lower unitriangular, column-finite. -/
def IsLT (M : ℕ → ℕ → F) : Prop :=
  ColFin F M ∧ (∀ i j, i < j → M i j = 0) ∧ (∀ i, M i i = 1)

/-- Lower triangular and column-finite (used for `P`, which need not be unitriangular). -/
def IsLowerTriCF (M : ℕ → ℕ → F) : Prop :=
  ColFin F M ∧ ∀ i j, i < j → M i j = 0

/-- Period-4 periodicity along the diagonal: `M (i+4) (j+4) = M i j`. -/
def Period4 (M : ℕ → ℕ → F) : Prop := ∀ i j, M (i + 4) (j + 4) = M i j

/-- Matrix of an F-linear map `φ` with respect to a basis `b` indexed by ℕ:
the `(i,j)` entry is the `e_i`-coefficient of `φ (e_j)`. -/
def matOf (b : Module.Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) : ℕ → ℕ → F :=
  fun i j => b.repr (φ (b j)) i

/-- An element of `GLV` is an involution. -/
def IsInvol (s : GLV F) : Prop := s * s = 1

/-- `g` is a product of two involutions in `GLV`. -/
def IsProdTwoInvol (g : GLV F) : Prop :=
  ∃ s₁ s₂ : GLV F, IsInvol F s₁ ∧ IsInvol F s₂ ∧ g = s₁ * s₂

/-! ## 2. Chains of subspaces give bases (Lemma 2.1) -/

/-- Lemma 2.1. If `X n` is decreasing, `e n ∈ X n \ X (n+1)`, and the `e n` span, then the `e n`
are linearly independent and `X n = span {e j | j ≥ n}`. -/
theorem chain_basis {W : Type*} [AddCommGroup W] [Module F W]
    (X : ℕ → Submodule F W) (hX : Antitone X) (e : ℕ → W)
    (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1))
    (hspan : ⊤ ≤ Submodule.span F (Set.range e)) :
    LinearIndependent F e ∧
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j}) := by
  sorry

/-! ## 3. The automorphism A -/

/-- `p = 1 + (2u-1) z + u² z²`. -/
def pL (u : F) : Lam F := 1 + (2 * u - 1) • zL F + (u ^ 2) • zL F ^ 2
/-- `r = m + u² z`, where `m = u - 1`. -/
def rL (u : F) : Lam F := (u - 1) • (1 : Lam F) + (u ^ 2) • zL F
/-- `s = 1 - u² z`. -/
def sL (u : F) : Lam F := 1 - (u ^ 2) • zL F
/-- `q = 2 + z w = 2 - m² z + u² z²`. -/
def qL (u : F) : Lam F := 2 - ((u - 1) ^ 2) • zL F + (u ^ 2) • zL F ^ 2
/-- `w = u² z - m²`. -/
def wL (u : F) : Lam F := (u ^ 2) • zL F - ((u - 1) ^ 2) • (1 : Lam F)

/-- The Λ-matrix `[[p, -z r], [r, s]]` of `A` in the basis `(1, t)` of `V` over `Λ`. -/
def Amat (u : F) : Matrix (Fin 2) (Fin 2) (Lam F) :=
  !![pL F u, -(zL F * rL F u); rL F u, sL F u]

/-- The Λ-matrix `J` of multiplication by `t`. -/
def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, zL F; 1, 0]

/-- Lemma 3.1(a): `det A = 1` and `p + s = q`. -/
theorem lem3_1a (u : F) :
    (Amat F u).det = 1 ∧ pL F u + sL F u = qL F u := by
  sorry

/-- Lemma 3.1(b): `A + A⁻¹ = q` and `(A - 1)² = z w A`, as Λ-matrices. -/
theorem lem3_1b (u : F) :
    (Amat F u).adjugate + Amat F u = (qL F u) • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) ∧
      (Amat F u - 1) ^ 2 = (zL F * wL F u) • Amat F u := by
  sorry

/-- Lemma 3.1(c): `t A t⁻¹ = A⁻¹`, as Λ-matrices: `J A = A⁻¹ J`. -/
theorem lem3_1c (u : F) :
    Jmat F * Amat F u = (Amat F u).adjugate * Jmat F := by
  sorry

/-- A Λ-linear F-endomorphism of `V`: `φ (γ g) = γ φ g` for `γ ∈ Λ` (acting via `iota`). -/
def IsLamLinear (φ : V F →ₗ[F] V F) : Prop :=
  ∀ (γ : Lam F) (g : V F), φ (iota F γ * g) = iota F γ * φ g

/-- Existence of the Λ-linear map `A` with `A(1) = p + t r` and `A(t) = -z r + t s`
(paper (3.2)). The Λ-linearity pins it down, since `V` is free over `Λ` on `1, t`. -/
theorem exists_opA (u : F) :
    ∃ A : GLV F, IsLamLinear F (A : V F →ₗ[F] V F) ∧
      A (1 : V F) = iota F (pL F u) + tT F * iota F (rL F u) ∧
      A (tT F) = -(iota F (zL F * rL F u)) + tT F * iota F (sL F u) := by
  sorry

/-- Every `g ∈ V` is `a + b t` with `a, b ∈ Λ` (V is free over Λ on `1, t`). -/
theorem V_free_over_Lam (g : V F) :
    ∃ a b : Lam F, g = iota F a + tT F * iota F b := by
  sorry

/-! ## 4. A triangular basis -/

/-- `c = -m/u`. -/
def cc (u : F) : F := -((u - 1) / u)

/-- `h = t - c² t⁻¹`. -/
def hh (u : F) : V F := tT F - (cc F u) ^ 2 • T (-1)

/-- Lemma 4.1: with `W_n = range ((A - 1)^n)`, we have `W_{2k} = w^k V` and
`W_{2k+1} = w^k (t - c) V`. Here `w^k V` is `range (mulLeft (iota (w^k)))`. -/
theorem lem4_1 (u : F) (A : GLV F) (hA : IsLamLinear F (A : V F →ₗ[F] V F))
    (hA1 : A (1 : V F) = iota F (pL F u) + tT F * iota F (rL F u))
    (hAt : A (tT F) = -(iota F (zL F * rL F u)) + tT F * iota F (sL F u))
    (k : ℕ) :
    LinearMap.range (((A : V F →ₗ[F] V F) - LinearMap.id) ^ (2 * k)) =
        LinearMap.range (LinearMap.mulLeft F (iota F (wL F u) ^ k)) ∧
      LinearMap.range (((A : V F →ₗ[F] V F) - LinearMap.id) ^ (2 * k + 1)) =
        LinearMap.range (LinearMap.mulLeft F (iota F (wL F u) ^ k *
          (tT F - (cc F u) • (1 : V F)))) := by
  sorry

/-- Proposition 4.2. There is a basis `e` of `V` with `e (2k) = h^k` and `e (2k+1) = h^k (t - c)`
(0-based version of `e_{2k+1}, e_{2k+2}`), and in it `A` is lower unitriangular and `t` is
lower triangular, both with period 4. -/
theorem prop4_2 (u : F) (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    ∃ b : Module.Basis ℕ F (V F), (∀ k : ℕ, b (2 * k) = (hh F u) ^ k ∧
        b (2 * k + 1) = (hh F u) ^ k * (tT F - (cc F u) • (1 : V F))) ∧
      ∀ (A : GLV F), IsLamLinear F (A : V F →ₗ[F] V F) →
        A (1 : V F) = iota F (pL F u) + tT F * iota F (rL F u) →
        A (tT F) = -(iota F (zL F * rL F u)) + tT F * iota F (sL F u) →
        IsLT F (matOf F b (A : V F →ₗ[F] V F)) ∧
        IsLowerTriCF F (matOf F b (LinearMap.mulLeft F (tT F))) ∧
        Period4 F (matOf F b (A : V F →ₗ[F] V F)) ∧
        Period4 F (matOf F b (LinearMap.mulLeft F (tT F))) := by
  sorry

/-! ## 5. Linearity of conjugating maps (Lemma 5.1)

**GAP IN THE PAPER.** The paper's proof of `lem5_1` says `D(g) = g' D(z)` for the commutator
`D(g) = Sg - gS`. The Leibniz rule gives this only if `D(z)` commutes with `z`, which is not
justified. The argument given yields only `(2u² z - m²) D(z) = 0` after that step. The
statement is correct as far as I can tell. It needs a new argument, and it is left as `sorry`
here. Partial reduction that is valid: `X := D(z)` commutes with `A`, because `Φ(z) = z + X`
commutes with `Φ(A) = A⁻¹`, where `Φ(Y) = S Y S⁻¹`. Also `u² (z X + X z) = m² X`. -/

/-- Lemma 5.1: an F-linear bijection conjugating `A` to `A⁻¹` is Λ-linear. -/
theorem lem5_1 (u : F) (A : GLV F) (hA : IsLamLinear F (A : V F →ₗ[F] V F)) (S : GLV F)
    (hS : S * A = A⁻¹ * S) : IsLamLinear F (S : V F →ₗ[F] V F) := by
  sorry

/-! ## 6. Matrices over Λ -/

/-- Lemma 6.1: a 2×2 Λ-matrix commuting with `A` is `α I + β A`. -/
theorem lem6_1 (u : F) (T2 : Matrix (Fin 2) (Fin 2) (Lam F))
    (h : T2 * Amat F u = Amat F u * T2) :
    ∃ α β : Lam F, T2 = α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat F u := by
  sorry

/-- Lemma 6.2: `ord (α² + q α β + β²) = min {2 ord(α + β), 2 ord β + 1}` for `β ≠ 0`.
Orders are in `WithTop ℤ`, so `⊤` is the order of zero. -/
theorem lem6_2 (u : F) (α β : Lam F) (hβ : β ≠ 0) :
    ordL F (α ^ 2 + qL F u * α * β + β ^ 2) =
      min (2 * ordL F (α + β)) (2 * ordL F β + 1) := by
  sorry

/-- Proposition 6.3 (`(6.1)`, `(6.2)`, `(6.3)` are used inside its proof).
If `T = α I + β A` has unit determinant then `T = λ z^j A^i` for some `λ ∈ F*`, `i, j ∈ ℤ`.
Here `A^i` is taken in the group `GL (Fin 2) Λ`, `Ag` below. -/
def Ag (u : F) : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ :=
  ⟨Amat F u, (Amat F u).adjugate, by sorry, by sorry⟩

theorem prop6_3 (u : F) (T2 : Matrix (Fin 2) (Fin 2) (Lam F))
    (hT : ∃ α β : Lam F, T2 = α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat F u)
    (hdet : IsUnit T2.det) :
    ∃ (c : F) (i j : ℤ), c ≠ 0 ∧
      T2 = (c • (T j : Lam F)) • ((Ag F u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) :
        Matrix (Fin 2) (Fin 2) (Lam F)) := by
  sorry

/-! ## 7. The key proposition and the theorem -/

/-- Proposition 7.1. If `S ∈ GLV` satisfies `S A S⁻¹ = A⁻¹`, then `S = λ z^j A^i t` for some
`λ ∈ F*`, `i, j ∈ ℤ`, and `S² = λ² t^{4j+2}`. In particular `S² ≠ 1`. -/
theorem prop7_1 (u : F) (A : GLV F) (hA : IsLamLinear F (A : V F →ₗ[F] V F))
    (hA1 : A (1 : V F) = iota F (pL F u) + tT F * iota F (rL F u))
    (hAt : A (tT F) = -(iota F (zL F * rL F u)) + tT F * iota F (sL F u))
    (S : GLV F) (hS : S * A = A⁻¹ * S) :
    ∃ (c : F) (i j : ℤ), c ≠ 0 ∧
      (∀ g : V F, S g = iota F (c • T j) * (((A ^ i : GLV F) : V F →ₗ[F] V F) (tT F * g))) ∧
      (∀ g : V F, (S * S) g = (c ^ 2 • T (4 * j + 2) : V F) * g) ∧
      S * S ≠ 1 := by
  sorry

/-- **Theorem 1.1.** For a field `F` with at least four elements, there are a column-finite
lower unitriangular `A ∈ LT(F)` (as the matrix of an element of `GLV F`) and an invertible
lower triangular `P ∈ GLcf(F)`, with `P A P⁻¹ = A⁻¹`, such that `A` is not a product of two
involutions in `GLV F`. The matrices are 4-periodic along the diagonal.

Stated basis-free: `A` is an element of `GLV F` and the matrices are taken in the basis `b`.
`A` not a product of two involutions in `GLV F` is equivalent (paper, §2) to the same
statement in `GLcf(F)`. -/
theorem theorem1_1 (hF : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1) :
    ∃ (b : Module.Basis ℕ F (V F)) (A P : GLV F),
      IsLT F (matOf F b (A : V F →ₗ[F] V F)) ∧
      IsLowerTriCF F (matOf F b (P : V F →ₗ[F] V F)) ∧
      Period4 F (matOf F b (A : V F →ₗ[F] V F)) ∧
      Period4 F (matOf F b (P : V F →ₗ[F] V F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProdTwoInvol F A := by
  sorry

end NhanLT

end
