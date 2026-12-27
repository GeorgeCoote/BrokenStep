import Mathlib

/-!
# Plan: `P A P⁻¹ = A⁻¹` but `A` is not a product of two involutions (lower triangular matrices)

Everything below compiles with `sorry` for proofs.  No literature result is needed as an axiom:
the proof of Theorem 1.1 is self-contained (Wonenburger / Djokovic / Hoffman–Paige and de Seguins
Pazzis are only used in the introduction and in Remarks 8.3, 8.4, which we do not formalise).

Conventions
* `V = F[T;T⁻¹]` (Mathlib `LaurentPolynomial F`), `t = T 1`, `z = t²`.
* `Λ = F[z,z⁻¹]` is modelled *abstractly* as another copy `Lam F := F[T;T⁻¹]` (so `z = T 1 : Lam F`)
  together with the embedding `ι : Lam F →ₐ[F] V`, `T n ↦ T (2n)`.  Then `V ≃ Λ²` via
  `(f,g) ↦ ι f + t * ι g`, and `Λ`-linear endomorphisms of `V` are `2×2` matrices over `Lam F`.
  This lets Sections 6 be pure statements about `Matrix (Fin 2) (Fin 2) (Lam F)`.
* Matrix indices are `ℕ` (starting at `0`), not `ℕ_{≥1}`; "period 4" is unaffected.
* Column-finite matrices = `Module.End F (ℕ →₀ F)` (Section 2 of the paper), entries `φ (e_j) i`.
-/

open LaurentPolynomial Matrix

noncomputable section
namespace NhanCounterexample

/-! ## 0. Column-finite matrices, triangularity, the statement of Theorem 1.1 -/

section Statement
variable {F : Type*} [Field F]

/-- Entry `(i,j)` of the (column-finite) matrix of `φ` w.r.t. the standard basis of `ℕ →₀ F`. -/
def matrixOf (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

/-- Column-finiteness is automatic (Section 2). -/
lemma matrixOf_colFinite (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) (j : ℕ) :
    {i | matrixOf φ i j ≠ 0}.Finite := by
  sorry

/-- `matrixOf` is a ring isomorphism onto column-finite matrices: it is multiplicative with the
(finite) sums `∑ k, a i k * b k j`.  Only needed as a sanity check of the model. -/
lemma matrixOf_mul (φ ψ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) (i j : ℕ) :
    matrixOf (φ * ψ) i j = ∑ k ∈ (ψ (Finsupp.single j 1)).support,
      matrixOf φ i k * matrixOf ψ k j := by
  sorry

def IsLower (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) : Prop := ∀ i j, i < j → matrixOf φ i j = 0
def IsLowerUni (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) : Prop := IsLower φ ∧ ∀ i, matrixOf φ i i = 1
def Periodic4 (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) : Prop :=
  ∀ i j, matrixOf φ (i + 4) (j + 4) = matrixOf φ i j

/-- `g` is a product of two involutions. -/
def IsProdTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- Reduction from the introduction: a product of two involutions is inverted by an involution. -/
lemma IsProdTwoInvolutions.exists_inverting {G : Type*} [Group G] {g : G}
    (h : IsProdTwoInvolutions g) : ∃ s : G, s * s = 1 ∧ s * g * s⁻¹ = g⁻¹ := by
  sorry

/-- **Theorem 1.1.**  `GLcf(F) = (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)`, a group under composition. -/
theorem main_theorem (hF : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ A P : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F),
      IsLowerUni (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) ∧ IsLower (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvolutions A ∧
      Periodic4 (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) ∧ Periodic4 (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) := by
  sorry

end Statement

/-! ## 2. Filtrations (Lemma 2.1) and transport of structure along a basis -/

section Filtration
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Lemma 2.1. -/
lemma filtration_linearIndependent (X : ℕ → Submodule F V) (hX : Antitone X)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) : LinearIndependent F e := by
  sorry

lemma filtration_eq_span (X : ℕ → Submodule F V) (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) (hspan : Submodule.span F (Set.range e) = ⊤)
    (n : ℕ) : X n = Submodule.span F (e '' Set.Ici n) := by
  sorry

/-- Transport of automorphisms along a linear equivalence (conjugation). -/
def transport {W : Type*} [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) :
    (V ≃ₗ[F] V) ≃* (W ≃ₗ[F] W) where
  toFun φ := e.symm.trans (φ.trans e)
  invFun ψ := e.trans (ψ.trans e.symm)
  left_inv := by intro; ext; simp
  right_inv := by intro; ext; simp
  map_mul' := by intro a b; ext; simp

/-- Triangularity in terms of invariant subspaces (end of Section 2): the matrix of `φ`
in the basis `b` is lower triangular iff `φ` preserves `span {b j | j ≥ n}` for each `n`. -/
lemma isLower_transport_iff (b : Module.Basis ℕ F V) (φ : V ≃ₗ[F] V) :
    IsLower ((transport b.repr φ : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) ↔
      ∀ n, ∀ x ∈ Submodule.span F (b '' Set.Ici n), φ x ∈ Submodule.span F (b '' Set.Ici n) := by
  sorry

end Filtration

/-! ## 3. The automorphism `A` -/

section Construction
variable (F : Type*) [Field F]

abbrev V := LaurentPolynomial F
/-- The ring `Λ = F[z,z⁻¹]`, with `z = T 1`; it sits in `V` via `ι` (`z ↦ t²`). -/
abbrev Lam := LaurentPolynomial F

/-- `Λ ↪ V`, `z ↦ t²`. -/
def ι : Lam F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

variable {F}
lemma ι_T (n : ℤ) : ι F (T n) = T (2 * n) := sorry
lemma ι_injective : Function.Injective (ι F) := sorry

variable (F) in
/-- `Λ²  → V`, `(f, g) ↦ f + t g`.  Makes `V` free over `Λ` with basis `1, t`. -/
def toV : (Fin 2 → Lam F) →ₗ[F] V F :=
  (ι F).toLinearMap ∘ₗ LinearMap.proj 0 +
  (LinearMap.mulLeft F (T 1 : V F)) ∘ₗ (ι F).toLinearMap ∘ₗ LinearMap.proj 1

lemma toV_bijective : Function.Bijective (toV F) := sorry

variable (F) in
def decomp : (Fin 2 → Lam F) ≃ₗ[F] V F := LinearEquiv.ofBijective (toV F) toV_bijective

/-- Transport of a `Λ`-matrix to an `F`-linear endomorphism of `V`. -/
def matToEnd (M : Matrix (Fin 2) (Fin 2) (Lam F)) : V F →ₗ[F] V F :=
  (decomp F : _ →ₗ[F] _) ∘ₗ (Matrix.mulVecLin M).restrictScalars F ∘ₗ ((decomp F).symm : _ →ₗ[F] _)

/-- `matToEnd` is multiplicative. -/
lemma matToEnd_mul (M N : Matrix (Fin 2) (Fin 2) (Lam F)) :
    matToEnd (M * N) = matToEnd M * matToEnd N := sorry

/-- An `F`-linear map is `Λ`-linear iff it commutes with `z = t²`; then it is `matToEnd` of a
unique matrix; and `matToEnd M` is bijective iff `det M` is a unit of `Λ`. -/
lemma exists_matrix_of_commute (S : V F →ₗ[F] V F)
    (hS : S ∘ₗ LinearMap.mulLeft F (T 2 : V F) = LinearMap.mulLeft F (T 2 : V F) ∘ₗ S) :
    ∃! M : Matrix (Fin 2) (Fin 2) (Lam F), matToEnd M = S := sorry

lemma matToEnd_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Lam F)) :
    Function.Bijective (matToEnd M) ↔ IsUnit M.det := sorry

/-- Multiplication by `t` is `matToEnd J` with `J = !![0, z; 1, 0]`. -/
def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, T 1; 1, 0]
lemma matToEnd_J : matToEnd (Jmat (F := F)) = LinearMap.mulLeft F (T 1 : V F) := sorry
lemma matToEnd_scalar (γ : Lam F) : matToEnd (γ • (1 : Matrix (Fin 2) (Fin 2) (Lam F))) =
    LinearMap.mulLeft F (ι F γ) := sorry

/-- Multiplication by the unit `t`, as an element of `GL(V)`. -/
def tAut : V F ≃ₗ[F] V F :=
  { LinearMap.mulLeft F (T 1 : V F) with
    invFun := fun x => T (-1) * x
    left_inv := sorry
    right_inv := sorry }

variable (u : F)
/-- Parameters of Section 3: `u ∉ {0, 1, -1}`, `m = u - 1`. -/
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

lemma exists_admissible (hF : (4 : Cardinal) ≤ Cardinal.mk F) : ∃ u : F, Admissible u := sorry

/-- Elements (3.1), (3.3) of `Λ`; `z = T 1`. -/
def mm : F := u - 1
def pp : Lam F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def rr : Lam F := C (mm u) + C (u ^ 2) * T 1
def ss : Lam F := 1 - C (u ^ 2) * T 1
def ww : Lam F := C (u ^ 2) * T 1 - C (mm u ^ 2)
def qq : Lam F := 2 + T 1 * ww u

/-- The matrix (3.2). -/
def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![pp u, -(T 1 * rr u); rr u, ss u]

/-- The automorphism `A` of `V = F[t,t⁻¹]` (it is bijective by `Lemma 3.1(a)`). -/
def Aend : V F →ₗ[F] V F := matToEnd (Amat u)

lemma qq_eq : qq u = 2 - C (mm u ^ 2) * T 1 + C (u ^ 2) * T 2 := sorry

/-- Lemma 3.1 (a). -/
lemma det_Amat : (Amat u).det = 1 := sorry
lemma trace_Amat : pp u + ss u = qq u := sorry
/-- Lemma 3.1 (b): Cayley–Hamilton form `A² - qA + 1 = 0`, i.e. `A + A⁻¹ = q`, and `(A-1)² = z w A`. -/
lemma Amat_sq : Amat u * Amat u - qq u • Amat u + 1 = 0 := sorry
lemma Amat_sub_one_sq : (Amat u - 1) * (Amat u - 1) = (T 1 * ww u) • Amat u := sorry
/-- Lemma 3.1 (c): `J A = A⁻¹ J`. -/
lemma J_mul_Amat (hu : Admissible u) : Jmat * Amat u = (Amat u)⁻¹ * Jmat := sorry

/-- `A ∈ GL(V)`. -/
def Aaut (hu : Admissible u) : V F ≃ₗ[F] V F :=
  LinearEquiv.ofBijective (Aend u) ((matToEnd_bijective_iff _).2 (by rw [det_Amat]; exact isUnit_one))

/-- Lemma 3.1 (c) in `GL(V)`: `t A t⁻¹ = A⁻¹`. -/
lemma tAut_conj (hu : Admissible u) : tAut * Aaut u hu * tAut⁻¹ = (Aaut u hu)⁻¹ := sorry

end Construction

/-! ## 4. A triangular basis -/

section Basis
variable {F : Type*} [Field F] (u : F)

/-- `c = -m/u`. -/
def cc : F := -(mm u) / u
/-- `h = t - c² t⁻¹`. -/
def hh : V F := T 1 - C (cc u ^ 2) * T (-1)

lemma ww_factor (hu : Admissible u) :
    ι F (ww u) = C (u ^ 2) * (T 1 - C (cc u)) * (T 1 + C (cc u)) := sorry
lemma ww_eq_hh (hu : Admissible u) : ι F (ww u) = C (u ^ 2) * T 1 * hh u := sorry

/-- `W n = (A - id)ⁿ (V)`. -/
def Wsub (hu : Admissible u) (n : ℕ) : Submodule F (V F) :=
  LinearMap.range ((Aend u - 1) ^ n)

/-- Lemma 4.1 (the key computation `A - id = u t (t - c) C` with `C` bijective of det `-1`). -/
lemma Wsub_even (hu : Admissible u) (k : ℕ) :
    Wsub u hu (2 * k) = LinearMap.range (LinearMap.mulLeft F (ι F (ww u) ^ k)) := sorry
lemma Wsub_odd (hu : Admissible u) (k : ℕ) :
    Wsub u hu (2 * k + 1) =
      LinearMap.range (LinearMap.mulLeft F (ι F (ww u) ^ k * (T 1 - C (cc u)))) := sorry

/-- The vectors (4.2), indexed from `0`: `e (2k) = hᵏ`, `e (2k+1) = hᵏ (t - c)`. -/
def evec : ℕ → V F
  | n => if n % 2 = 0 then hh u ^ (n / 2) else hh u ^ (n / 2) * (T 1 - C (cc u))

lemma evec_mem_Wsub (hu : Admissible u) (n : ℕ) : evec u n ∈ Wsub u hu n := sorry
lemma evec_notMem_Wsub (hu : Admissible u) (n : ℕ) : evec u n ∉ Wsub u hu (n + 1) := sorry
/-- `span {e n} = V`: `M = F[h] + F[h] t` is stable under `t^{±1}` since `t² = h t + c²`. -/
lemma span_evec (hu : Admissible u) : Submodule.span F (Set.range (evec u)) = ⊤ := sorry

/-- Proposition 4.2: `(e n)` is a basis. -/
def evBasis (hu : Admissible u) : Module.Basis ℕ F (V F) := sorry
lemma evBasis_apply (hu : Admissible u) (n : ℕ) : evBasis u hu n = evec u n := sorry
lemma span_evBasis_eq_Wsub (hu : Admissible u) (n : ℕ) :
    Submodule.span F (evBasis u hu '' Set.Ici n) = Wsub u hu n := sorry

/-- Matrices of `A` and of `t` in the basis `e`. -/
def Amatrix (hu : Admissible u) : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F) :=
  transport (evBasis u hu).repr (Aaut u hu)
def Pmatrix (hu : Admissible u) : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F) :=
  transport (evBasis u hu).repr tAut

/-- (4.3), in 0-indexed form. -/
lemma t_mul_evec_even (hu : Admissible u) (k : ℕ) :
    T 1 * evec u (2 * k) = C (cc u) * evec u (2 * k) + evec u (2 * k + 1) := sorry
lemma t_mul_evec_odd (hu : Admissible u) (k : ℕ) :
    T 1 * evec u (2 * k + 1) =
      -C (cc u) * evec u (2 * k + 1) + C (cc u) * evec u (2 * k + 2) + evec u (2 * k + 3) := sorry

lemma Amatrix_lowerUni (hu : Admissible u) :
    IsLowerUni (Amatrix u hu : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) := sorry
lemma Pmatrix_lower (hu : Admissible u) :
    IsLower (Pmatrix u hu : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) := sorry

/-- `h² = z⁻¹ (z - c²)² ∈ Λ` and `h² eⱼ = eⱼ₊₄`. -/
lemma hh_sq_mul_evec (hu : Admissible u) (j : ℕ) : hh u ^ 2 * evec u j = evec u (j + 4) := sorry
lemma Amend_comm_hh_sq (hu : Admissible u) (x : V F) :
    Aend u (hh u ^ 2 * x) = hh u ^ 2 * Aend u x := sorry
/-- Periodicity of the matrix of any `h²`-linear `φ`. -/
lemma periodic_of_comm {φ : V F ≃ₗ[F] V F} (hu : Admissible u)
    (h : ∀ x, φ (hh u ^ 2 * x) = hh u ^ 2 * φ x) :
    Periodic4 ((transport (evBasis u hu).repr φ : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) :
      (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) := sorry

end Basis

/-! ## 5. Every conjugator is `Λ`-linear -/

section Linearity
variable {F : Type*} [Field F] (u : F)

/-- Commutator with multiplication by `g`, `D g = S g - g S`. -/
def commutator (S : V F →ₗ[F] V F) (g : V F) : V F →ₗ[F] V F :=
  S ∘ₗ LinearMap.mulLeft F g - LinearMap.mulLeft F g ∘ₗ S

/-- Derivation property, giving `D (zⁿ) = n z^{n-1} D z` (replaces the formal derivative). -/
lemma commutator_mul (S : V F →ₗ[F] V F) (g h : V F) :
    commutator S (g * h) = LinearMap.mulLeft F g ∘ₗ commutator S h
      + LinearMap.mulLeft F h ∘ₗ commutator S g := sorry
lemma commutator_T_two_zpow (S : V F →ₗ[F] V F) (n : ℤ) (x : V F) :
    commutator S (T (2 * n)) x = (n : F) • (T (2 * (n - 1)) * commutator S (T 2) x) := sorry

/-- Lemma 5.1 -/
lemma conj_linear (hu : Admissible u) (S : V F →ₗ[F] V F)
    (hS : S ∘ₗ Aend u = ((Aaut u hu)⁻¹ : V F ≃ₗ[F] V F) ∘ₗ S) :
    S ∘ₗ LinearMap.mulLeft F (T 2 : V F) = LinearMap.mulLeft F (T 2 : V F) ∘ₗ S := sorry

end Linearity

/-! ## 6. Matrices over `Λ = F[z,z⁻¹]` -/

section Matrices
variable {F : Type*} [Field F] (u : F)

/-- Lowest exponent of `z` (`ord 0 = ⊤`). -/
def ord (f : Lam F) : WithTop ℤ := f.coeff.support.inf (fun n => (n : WithTop ℤ))

lemma ord_mul {f g : Lam F} (hf : f ≠ 0) (hg : g ≠ 0) : ord (f * g) = ord f + ord g := sorry
lemma deg_mul {f g : Lam F} (hf : f ≠ 0) (hg : g ≠ 0) : (f * g).degree = f.degree + g.degree := sorry
lemma ord_add_of_ne {f g : Lam F} (h : ord f ≠ ord g) : ord (f + g) = min (ord f) (ord g) := sorry
/-- Units of `Λ` (and of `V`): `λ zⁿ`. -/
lemma isUnit_iff_laurent (f : Lam F) : IsUnit f ↔ ∃ (a : F) (n : ℤ), a ≠ 0 ∧ f = C a * T n := sorry

/-- Lemma 6.1: the commutant of `A` in `M₂(Λ)` is `Λ[A]`. -/
lemma commute_Amat (hu : Admissible u) (Tm : Matrix (Fin 2) (Fin 2) (Lam F))
    (h : Tm * Amat u = Amat u * Tm) : ∃ α β : Lam F, Tm = α • (1 : Matrix _ _ _) + β • Amat u := sorry

/-- (6.1) -/
lemma det_comb (α β : Lam F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u).det = α ^ 2 + qq u * α * β + β ^ 2 := sorry

/-- Lemma 6.2. -/
lemma ord_det_comb (hu : Admissible u) {α β : Lam F} (hβ : β ≠ 0) :
    ord (α ^ 2 + qq u * α * β + β ^ 2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry

/-- Proposition 6.3. -/
lemma unit_comb (hu : Admissible u) {α β : Lam F}
    (h : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u).det) :
    ∃ (a : F) (j i : ℤ), a ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u = (C a * T j) • Amat u ^ i := sorry

end Matrices

/-! ## 7. Proof of the theorem -/

section Proof
variable {F : Type*} [Field F] (u : F)

/-- Proposition 7.1 -/
lemma conjugators (hu : Admissible u) (S : V F ≃ₗ[F] V F)
    (hS : S * Aaut u hu * S⁻¹ = (Aaut u hu)⁻¹) :
    ∃ (a : F) (j i : ℤ), a ≠ 0 ∧
      (∀ x, S x = C a * T (2 * j) * (Aaut u hu ^ i) (T 1 * x)) ∧
      (∀ x, (S * S) x = C (a ^ 2) * T (4 * j + 2) * x) := sorry

lemma conjugators_sq_ne_one (hu : Admissible u) (S : V F ≃ₗ[F] V F)
    (hS : S * Aaut u hu * S⁻¹ = (Aaut u hu)⁻¹) : S * S ≠ 1 := sorry

/-- `A` is not a product of two involutions in `GL(V)`. -/
lemma not_prodTwoInvolutions (hu : Admissible u) : ¬ IsProdTwoInvolutions (Aaut u hu) := sorry

/-- Transfer to matrices (Section 2) and the proof of Theorem 1.1. -/
theorem main_theorem' (hF : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ A P : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F),
      IsLowerUni (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) ∧ IsLower (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvolutions A ∧
      Periodic4 (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) ∧ Periodic4 (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) := by
  obtain ⟨u, hu⟩ := exists_admissible hF
  refine ⟨Amatrix u hu, Pmatrix u hu, Amatrix_lowerUni u hu, Pmatrix_lower u hu, ?_, ?_, ?_, ?_⟩
  · -- `transport` is a `MulEquiv`, so this follows from `tAut_conj`
    sorry
  · -- `transport` preserves products of two involutions, then `not_prodTwoInvolutions`
    sorry
  · exact periodic_of_comm u hu (φ := Aaut u hu) (Amend_comm_hh_sq u hu)
  · sorry -- `t` commutes with `h²`

end Proof
end NhanCounterexample
