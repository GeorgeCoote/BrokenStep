import Mathlib

/-!
# Lean skeleton for Theorem 1.1

Lower triangular `A` with `P A P⁻¹ = A⁻¹` (P lower triangular, invertible) such that `A` is
not a product of two involutions.

Conventions
* Index set: the basis and the matrices are indexed by `ℕ`, starting at `0`. The paper's index
  `n ≥ 1` corresponds to our `n - 1`. All statements (triangularity, periodicity `+4`,
  unitriangularity) are invariant under this shift.
* `V F = F[t,t⁻¹]` is `LaurentPolynomial F`; `z = t²`; `Λ = F[z,z⁻¹]` is `Lam F`.
* Operators on `V` are `Module.End F (V F)`; `GL(V)` is its unit group, and this is the group
  `GLcf(F)` after the basis transport in §2 (`mat`).
* Every `sorry` below is a placeholder for a proof from the paper (the paper's lemma number is in
  the docstring). No axioms are used: the paper's proof of Theorem 1.1 is elementary and uses no
  results from the literature (the cited works [1],[2],[6],[7] only appear in Remarks 8.3–8.4).
-/

open LaurentPolynomial

noncomputable section

namespace LTInvol

variable (F : Type*) [Field F]

/-! ## §1  Ambient objects -/

/-- `V = F[t, t⁻¹]`. -/
abbrev V := LaurentPolynomial F

/-- `t`. -/
def tt : V F := T 1

/-- `z = t²`. -/
def zz : V F := T 2

/-- `Λ = F[z, z⁻¹] ⊆ V`. -/
def Lam : Subalgebra F (V F) := Algebra.adjoin F {T 2, T (-2)}

/-- Left multiplication by `x` as an `F`-linear endomorphism. -/
def mulL (x : V F) : Module.End F (V F) := LinearMap.mulLeft F x

/-- The admissible parameter: `u ∉ {0, 1, -1}`. -/
structure GoodU (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

/-- `m = u - 1`. -/
def mm (u : F) : F := u - 1

/-- `c = -m/u`. -/
def cc (u : F) : F := -(mm F u) / u

/-- `p = 1 + (2u-1) z + u² z²` (3.1). -/
def pp (u : F) : V F := 1 + C (2 * u - 1) * zz F + C (u ^ 2) * zz F ^ 2

/-- `r = m + u² z` (3.1). -/
def rr (u : F) : V F := C (mm F u) + C (u ^ 2) * zz F

/-- `s = 1 - u² z` (3.1). -/
def ss (u : F) : V F := 1 - C (u ^ 2) * zz F

/-- `q = 2 + z w = 2 - m² z + u² z²` (3.3). -/
def qq (u : F) : V F := 2 - C (mm F u ^ 2) * zz F + C (u ^ 2) * zz F ^ 2

/-- `w = u² z - m²` (3.3). -/
def ww (u : F) : V F := C (u ^ 2) * zz F - C (mm F u ^ 2)

/-- `h = t - c² t⁻¹` (4.2). -/
def hh (u : F) : V F := tt F - C (cc F u ^ 2) * T (-1)

/-- The basis `e_0, e_1, …` (0-indexed version of (4.2)):
`e_{2k} = h^k`, `e_{2k+1} = h^k (t - c)`. -/
def ee (u : F) (n : ℕ) : V F :=
  if n % 2 = 0 then hh F u ^ (n / 2) else hh F u ^ (n / 2) * (tt F - C (cc F u))

/-! ## §3  The automorphism A -/

/-- `Λ`-elements `p, r, s, q, w` (as elements of the subalgebra). -/
def pL (u : F) : Lam F := ⟨pp F u, by sorry⟩
def rL (u : F) : Lam F := ⟨rr F u, by sorry⟩
def sL (u : F) : Lam F := ⟨ss F u, by sorry⟩
def qL (u : F) : Lam F := ⟨qq F u, by sorry⟩
def zL : Lam F := ⟨zz F, by sorry⟩

/-- Existence of a `Λ`-basis `(1, t)` of `V` (elementary: parity of exponents). Lemma (§3). -/
theorem exists_lamBasis : ∃ b : Module.Basis (Fin 2) (Lam F) (V F), b 0 = 1 ∧ b 1 = tt F := by
  sorry

/-- A chosen `Λ`-basis `(1, t)`. -/
def lamBasis : Module.Basis (Fin 2) (Lam F) (V F) := Classical.choose (exists_lamBasis F)

/-- The `Λ`-linear map with matrix `[[p, -z r], [r, s]]` (3.2):
`A(1) = p + t r`, `A(t) = -z r + t s`. -/
def Alam (u : F) : V F →ₗ[Lam F] V F :=
  (lamBasis F).constr (Lam F) ![pp F u + tt F * rr F u, -(zz F * rr F u) + tt F * ss F u]

/-- `A` viewed as an `F`-linear endomorphism of `V`. -/
def Aop (u : F) : Module.End F (V F) := (Alam F u).restrictScalars F

/-- The inverse `A⁻¹ = q - A` (Cayley–Hamilton, Lemma 3.1(b)). -/
def Ainv (u : F) : Module.End F (V F) := mulL F (qq F u) - Aop F u

/-- Lemma 3.1(a): `det A = ps + z r² = 1`. -/
theorem lem31_det (u : F) : pp F u * ss F u + zz F * rr F u ^ 2 = 1 := by sorry

/-- Lemma 3.1(a): `p + s = q`. -/
theorem lem31_trace (u : F) : pp F u + ss F u = qq F u := by sorry

/-- Lemma 3.1(b): `A⁻¹ = q - A` is a two-sided inverse of `A`. -/
theorem lem31_inv (u : F) : Aop F u * Ainv F u = 1 ∧ Ainv F u * Aop F u = 1 := by sorry

/-- Lemma 3.1(b): `(A - id)² = z w A`. -/
theorem lem31_sq (u : F) :
    (Aop F u - 1) ^ 2 = mulL F (zz F * ww F u) * Aop F u := by sorry

/-- Lemma 3.1(c): `t A = A⁻¹ t`, i.e. `t A t⁻¹ = A⁻¹`. -/
theorem lem31_tconj (u : F) : mulL F (tt F) * Aop F u = Ainv F u * mulL F (tt F) := by sorry

/-- `A` as a unit of `GL(V)`. -/
def AU (u : F) (hu : GoodU F u) : (Module.End F (V F))ˣ :=
  ⟨Aop F u, Ainv F u, (lem31_inv F u).1, (lem31_inv F u).2⟩

/-- Multiplication by `t` as a unit of `GL(V)`, inverse `t⁻¹`. -/
def TU : (Module.End F (V F))ˣ :=
  ⟨mulL F (tt F), mulL F (T (-1)), by sorry, by sorry⟩

/-! ## §2  Filtrations and column-finite matrices -/

/-- Lemma 2.1: if `e_n ∈ X_n \ X_{n+1}` for a decreasing filtration then `(e_n)` is independent,
and if it spans then `X_n = span {e_j : j ≥ n}`. -/
theorem lem21 (X : ℕ → Submodule F (V F)) (hX : Antitone X) (e : ℕ → V F)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (⊤ ≤ Submodule.span F (Set.range e) →
        ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := by
  sorry

/-- `W_n = (A - id)ⁿ V` (§4). -/
def W (u : F) (n : ℕ) : Submodule F (V F) := LinearMap.range ((Aop F u - 1) ^ n)

/-- Lemma 4.1: `W_{2k} = w^k V`. -/
theorem lem41_even (u : F) (k : ℕ) :
    W F u (2 * k) = LinearMap.range (mulL F (ww F u ^ k)) := by sorry

/-- Lemma 4.1: `W_{2k+1} = w^k (t - c) V`. -/
theorem lem41_odd (u : F) (k : ℕ) :
    W F u (2 * k + 1) = LinearMap.range (mulL F (ww F u ^ k * (tt F - C (cc F u)))) := by
  sorry

/-- Lemma 4.1 consequence: `e_n ∈ W_n \ W_{n+1}`. -/
theorem ee_filtration (u : F) (hu : GoodU F u) (n : ℕ) :
    ee F u n ∈ W F u n ∧ ee F u n ∉ W F u (n + 1) := by sorry

theorem ee_linearIndependent (u : F) (hu : GoodU F u) : LinearIndependent F (ee F u) := by
  sorry

theorem ee_span (u : F) (hu : GoodU F u) : ⊤ ≤ Submodule.span F (Set.range (ee F u)) := by
  sorry

/-- Proposition 4.2: `(e_n)` is a basis of `V`. -/
def eBasis (u : F) (hu : GoodU F u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (ee_linearIndependent F u hu) (ee_span F u hu)

/-- Matrix of an endomorphism in a basis: entry `(i, j)` is the `i`-th coordinate of `φ(b_j)`. -/
def mat (b : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : ℕ → ℕ → F :=
  fun i j => b.repr (φ (b j)) i

/-- Column-finiteness. -/
def IsColFinite (M : ℕ → ℕ → F) : Prop := ∀ j, Set.Finite {i | M i j ≠ 0}

/-- Product of column-finite matrices (well defined since columns are finitely supported). -/
def cfMul (M N : ℕ → ℕ → F) : ℕ → ℕ → F := fun i j => ∑ᶠ k, M i k * N k j

def IsLowerTri (M : ℕ → ℕ → F) : Prop := ∀ i j, i < j → M i j = 0

def IsUniLower (M : ℕ → ℕ → F) : Prop := IsLowerTri F M ∧ ∀ i, M i i = 1

def IsPeriodic4 (M : ℕ → ℕ → F) : Prop := ∀ i j, M (i + 4) (j + 4) = M i j

/-- Transport: `mat` is column-finite, multiplicative, and a bijection onto column-finite
matrices. This identifies `GL(V)` with `GLcf(F)`. -/
theorem mat_colFinite (b : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) :
    IsColFinite F (mat F b φ) := by sorry

theorem mat_mul (b : Module.Basis ℕ F (V F)) (φ ψ : Module.End F (V F)) :
    mat F b (φ * ψ) = cfMul F (mat F b φ) (mat F b ψ) := by sorry

theorem mat_bijective (b : Module.Basis ℕ F (V F)) (M : ℕ → ℕ → F) (hM : IsColFinite F M) :
    ∃! φ : Module.End F (V F), mat F b φ = M := by sorry

/-! ## §5  Linearity of conjugating maps -/

/-- Lemma 5.1: an `F`-linear `S` with `S A = A⁻¹ S` commutes with `z`. -/
theorem lem51 (u : F) (S B : Module.End F (V F)) (hB1 : B * Aop F u = 1)
    (hB2 : Aop F u * B = 1) (hS : S * Aop F u = B * S) :
    S * mulL F (zz F) = mulL F (zz F) * S := by sorry

/-- The key intersection in Lemma 5.1: `⋂_n (c² - z)^n V = 0`. -/
theorem lem51_intersection (c : F) (hc : c ≠ 0) :
    (⨅ n : ℕ, LinearMap.range (mulL F ((C (c ^ 2) - zz F) ^ n))) = ⊥ := by sorry

/-! ## §6  Matrices over Λ -/

/-- The matrix `[[p, -z r], [r, s]]` over `Λ`. -/
def AmatL (u : F) : Matrix (Fin 2) (Fin 2) (Lam F) :=
  !![pL F u, -(zL F * rL F u); rL F u, sL F u]

/-- Its inverse `[[s, z r], [-r, p]]`. -/
def AmatLinv (u : F) : Matrix (Fin 2) (Fin 2) (Lam F) :=
  !![sL F u, zL F * rL F u; -rL F u, pL F u]

/-- The matrix of `A` as a unit of `GL₂(Λ)`. -/
def AmatU (u : F) : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ :=
  ⟨AmatL F u, AmatLinv F u, by sorry, by sorry⟩

/-- `z⁻¹ = t⁻²` in `Λ`. -/
def zLinv : Lam F := ⟨T (-2), by sorry⟩

/-- `z` as a unit of `Λ`. -/
def zU : (Lam F)ˣ := ⟨zL F, zLinv F, by sorry, by sorry⟩

/-- Lemma 6.1: a `2×2` matrix over `Λ` commuting with `A` is `α I + β A`. -/
theorem lem61 (u : F) (T₀ : Matrix (Fin 2) (Fin 2) (Lam F))
    (hT : T₀ * AmatL F u = AmatL F u * T₀) :
    ∃ α β : Lam F, T₀ = Matrix.scalar (Fin 2) α + β • AmatL F u := by sorry

/-- Equation (6.1): `det(α I + β A) = α² + q α β + β²`. -/
theorem det_scalar_add (u : F) (α β : Lam F) :
    (Matrix.scalar (Fin 2) α + β • AmatL F u).det = α ^ 2 + qL F u * α * β + β ^ 2 := by
  sorry

/-- `t`-adic order (least exponent of `t` in the support; `⊤` for `0`). For `Λ`-elements,
`ord_t = 2 · ord_z`. -/
def ordT (f : V F) : WithTop ℤ := (AddMonoidAlgebra.coeffEquiv f).support.min

/-- Lemma 6.2, in `t`-units (paper: `ord_z(α²+qαβ+β²) = min{2 ord_z(α+β), 2 ord_z β + 1}`). -/
theorem lem62 (u : F) (α β : Lam F) (hβ : (β : V F) ≠ 0) :
    ordT F ((α : V F) ^ 2 + qq F u * α * β + β ^ 2) =
      min (2 • ordT F ((α + β : Lam F) : V F)) (2 • ordT F (β : V F) + 2) := by
  sorry

/-- Proposition 6.3: an invertible-determinant matrix `α I + β A` over `Λ` is `λ z^j A^i`. -/
theorem prop63 (u : F) (hu : GoodU F u) (T₀ : Matrix (Fin 2) (Fin 2) (Lam F))
    (hT : ∃ α β : Lam F, T₀ = Matrix.scalar (Fin 2) α + β • AmatL F u)
    (hdet : IsUnit T₀.det) :
    ∃ (lam : F) (j i : ℤ), lam ≠ 0 ∧
      T₀ = Matrix.scalar (Fin 2) (algebraMap F (Lam F) lam * ((zU F ^ j : (Lam F)ˣ) : Lam F)) *
        ((AmatU F u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix (Fin 2) (Fin 2) (Lam F)) := by
  sorry

/-! ## §7  Conjugators and the main theorem -/

/-- Proposition 7.1: every `S ∈ GL(V)` with `S A S⁻¹ = A⁻¹` is `λ z^j A^i t`, and `S² ≠ 1`. -/
theorem prop71 (u : F) (hu : GoodU F u) (S : (Module.End F (V F))ˣ)
    (hS : S * AU F u hu * S⁻¹ = (AU F u hu)⁻¹) :
    ∃ (lam : F) (j i : ℤ), lam ≠ 0 ∧
      (S : Module.End F (V F)) =
        mulL F (C lam * T (2 * j)) * ((AU F u hu ^ i : (Module.End F (V F))ˣ) :
          Module.End F (V F)) * mulL F (tt F) ∧
      (S : Module.End F (V F)) ^ 2 = mulL F (C (lam ^ 2) * T (4 * j + 2)) ∧
      (S : Module.End F (V F)) ^ 2 ≠ 1 := by
  sorry

/-- A field with at least four elements has an admissible `u`. -/
theorem exists_good_u (hF : (4 : Cardinal) ≤ Cardinal.mk F) : ∃ u : F, GoodU F u := by
  sorry

/-- **Theorem 1.1** (matrix form, via the basis `(e_n)`). -/
theorem main_theorem (hF : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ (b : Module.Basis ℕ F (V F)) (A P : (Module.End F (V F))ˣ),
      IsUniLower F (mat F b A) ∧
      IsLowerTri F (mat F b P) ∧
      IsPeriodic4 F (mat F b A) ∧
      IsPeriodic4 F (mat F b P) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : (Module.End F (V F))ˣ, S₁ ^ 2 = 1 ∧ S₂ ^ 2 = 1 ∧ A = S₁ * S₂ := by
  sorry

end LTInvol
