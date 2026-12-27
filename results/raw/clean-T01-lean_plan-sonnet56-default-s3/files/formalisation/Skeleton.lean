/-
Skeleton for Theorem 1.1 of
"A lower triangular matrix that is similar to its inverse but is not a product of two involutions".

`sorry` marks work still to be done. No `axiom` is declared: the paper's proof is self-contained.
Indices are 0-based: the paper's e_{2k+1}, e_{2k+2} are `e u (2*k)`, `e u (2*k+1)`.
-/
import Mathlib

open LaurentPolynomial
open scoped Matrix

noncomputable section

namespace TwoInvolutions

variable {F : Type*} [Field F]

/-! ## §0  Column-finite matrices and the statement of Theorem 1.1 -/

/-- The algebra of column-finite `ℕ × ℕ` matrices, as endomorphisms of `F^(ℕ)`. -/
abbrev EndCF (F : Type*) [Field F] := Module.End F (ℕ →₀ F)

/-- The `(i, j)` matrix entry: coefficient of `ε_i` in `φ ε_j`. -/
def entry (φ : EndCF F) (i j : ℕ) : F := φ (Finsupp.single j 1) i

def IsLowerTriangular (φ : EndCF F) : Prop := ∀ i j, i < j → entry φ i j = 0

def IsLowerUnitriangular (φ : EndCF F) : Prop :=
  IsLowerTriangular φ ∧ ∀ i, entry φ i i = 1

def IsDiagPeriodic (d : ℕ) (φ : EndCF F) : Prop := ∀ i j, entry φ (i + d) (j + d) = entry φ i j

def IsProductOfTwoInvolutions {G : Type*} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

/-- The statement of Theorem 1.1. -/
def Theorem11 (F : Type*) [Field F] : Prop :=
  4 ≤ ENat.card F →
    ∃ A P : (EndCF F)ˣ,
      IsLowerUnitriangular (A : EndCF F) ∧
      IsLowerTriangular (P : EndCF F) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProductOfTwoInvolutions A ∧
      IsDiagPeriodic 4 (A : EndCF F) ∧
      IsDiagPeriodic 4 (P : EndCF F)

/-! Faithfulness checks: `EndCF F` really is the column-finite matrix algebra. -/

theorem entry_injective : Function.Injective (entry : EndCF F → ℕ → ℕ → F) := by
  sorry

theorem entry_mul (φ ψ : EndCF F) (i j : ℕ) :
    entry (φ * ψ) i j = ∑ᶠ k, entry φ i k * entry ψ k j := by
  sorry

theorem exists_of_columnFinite (M : ℕ → ℕ → F) (hM : ∀ j, {i | M i j ≠ 0}.Finite) :
    ∃ φ : EndCF F, entry φ = M := by
  sorry

/-! ## §1  The rings `Λ = F[z^±]` and `V = F[t^±]`, `z = t²` -/

/-- Coefficient ring, variable `z = T 1`. -/
abbrev Lam (F : Type*) [Field F] := LaurentPolynomial F
/-- The space acted on, variable `t = T 1`. -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F

/-- The embedding `Λ → V`, `z ↦ t²`. Deliberately *not* registered as an `Algebra` instance:
it would clash with `Algebra.id`. -/
def expand : Lam F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

theorem expand_T (n : ℤ) : expand (F := F) (T n) = T (2 * n) :=
  AddMonoidAlgebra.mapDomain_single

theorem expand_C (a : F) : expand (C a) = C a := by
  show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (0 : ℤ) a) = AddMonoidAlgebra.single 0 a
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

theorem expand_injective : Function.Injective (expand (F := F)) := by
  sorry

/-- Multiplication operator on `V`. -/
abbrev mulV : V F →ₐ[F] Module.End F (V F) := Algebra.lmul F (V F)

def splitMap : (Fin 2 → Lam F) →ₗ[F] V F :=
  expand.toLinearMap ∘ₗ LinearMap.proj 0 +
    mulV (T 1) ∘ₗ expand.toLinearMap ∘ₗ LinearMap.proj 1

/-- `V` is free over `Λ` on `1, t`. -/
theorem splitMap_bijective : Function.Bijective (splitMap (F := F)) := by
  sorry

def split : (Fin 2 → Lam F) ≃ₗ[F] V F := LinearEquiv.ofBijective splitMap splitMap_bijective

/-- A `2×2` matrix over `Λ`, as an `F`-linear endomorphism of `V` (basis `1, t`). -/
def act : Matrix (Fin 2) (Fin 2) (Lam F) →ₐ[F] Module.End F (V F) :=
  AlgHom.ofLinearMap
    { toFun := fun M => split.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars F) ∘ₗ split.symm.toLinearMap
      map_add' := fun M N => LinearMap.ext fun x => by
        show split ((M + N) *ᵥ split.symm x) = split (M *ᵥ split.symm x) + split (N *ᵥ split.symm x)
        rw [Matrix.add_mulVec, map_add]
      map_smul' := fun a M => LinearMap.ext fun x => by
        show split ((a • M) *ᵥ split.symm x) = a • split (M *ᵥ split.symm x)
        rw [Matrix.smul_mulVec, map_smul] }
    (by ext; simp)
    (fun M N => by ext; simp)

theorem act_injective : Function.Injective (act (F := F)) := by
  sorry

theorem act_scalar (γ : Lam F) : act (γ • 1) = mulV (expand γ) := by
  sorry

/-- Matrix of multiplication by `t`. -/
def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, T 1; 1, 0]

theorem act_Jmat : act (Jmat (F := F)) = mulV (T 1) := by
  sorry

/-- `Λ`-linear endomorphisms of `V` are exactly the `2×2` matrices. -/
theorem mem_range_act_iff (S : Module.End F (V F)) :
    S ∈ Set.range (act (F := F)) ↔ Commute S (mulV (T 2)) := by
  sorry

/-! ## §3  The automorphism `A` -/

/-- A parameter `u ∉ {0, 1, -1}`. -/
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

theorem exists_admissible (h : 4 ≤ ENat.card F) : ∃ u : F, Admissible u := by
  sorry

variable (u : F)

def m : F := u - 1
def pp : Lam F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def rr : Lam F := C (m u) + C (u ^ 2) * T 1
def ss : Lam F := 1 - C (u ^ 2) * T 1
def w : Lam F := C (u ^ 2) * T 1 - C (m u ^ 2)
def q : Lam F := 2 + T 1 * w u

def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![pp u, -(T 1) * rr u; rr u, ss u]

theorem T_two : (T 2 : LaurentPolynomial F) = T 1 ^ 2 := by
  rw [T_pow]; norm_num

/-- Lemma 3.1(a). -/
theorem det_Amat : (Amat u).det = 1 := by
  simp only [Amat, Matrix.det_fin_two_of, pp, rr, ss, m, T_two, map_sub, map_mul, map_pow,
    map_one, map_ofNat]
  ring


theorem trace_Amat : (Amat u).trace = q u := by
  simp only [Amat, Matrix.trace_fin_two_of, pp, ss, q, w, m, T_two, map_sub, map_mul, map_pow,
    map_one, map_ofNat]
  ring


/-- Lemma 3.1(b). -/
theorem Amat_add_adjugate : Amat u + (Amat u).adjugate = q u • 1 := by
  rw [Matrix.adjugate_fin_two, ← trace_Amat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two, Amat, add_comm]


theorem Amat_sub_one_sq : (Amat u - 1) ^ 2 = (T 1 * w u) • Amat u := by
  have h1 := det_Amat u
  have h2 := trace_Amat u
  have hq : T 1 * w u = q u - 2 := by simp [q]
  rw [hq, ← h2]
  rw [Matrix.det_fin_two] at h1
  ext1 i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.one_apply]
  · linear_combination (-1 : Lam F) * h1
  · ring
  · ring
  · linear_combination (-1 : Lam F) * h1


/-- Lemma 3.1(c), matrix form. -/
theorem Jmat_mul_Amat : Jmat * Amat u = (Amat u).adjugate * Jmat := by
  rw [Amat, Matrix.adjugate_fin_two_of, Jmat]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]


def AmatU : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ where
  val := Amat u
  inv := (Amat u).adjugate
  val_inv := by rw [Matrix.mul_adjugate, det_Amat, one_smul]
  inv_val := by rw [Matrix.adjugate_mul, det_Amat, one_smul]

/-- The automorphism `A` of `V`. -/
def A : (Module.End F (V F))ˣ := Units.map (act (F := F)).toMonoidHom (AmatU u)

variable (F) in
/-- Multiplication by `t`, as an automorphism of `V`. -/
def tU : (Module.End F (V F))ˣ := Units.map (mulV (F := F)).toMonoidHom (isUnit_T 1).unit

theorem act_AmatU_zpow (i : ℤ) :
    act ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix (Fin 2) (Fin 2) (Lam F)) =
      ((A u ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) := by
  rw [A, ← map_zpow]
  rfl

/-- Lemma 3.1(c). -/
theorem tU_conj : (tU F) * A u * (tU F)⁻¹ = (A u)⁻¹ := by
  sorry

/-- Lemma 3.1(b) for operators. -/
theorem A_add_inv : (A u : Module.End F (V F)) + ((A u)⁻¹ : (Module.End F (V F))ˣ) =
    mulV (expand (q u)) := by
  sorry

/-! ## §4  The triangular basis -/

def c : F := -(m u) / u

/-- Lemma 2.1 (abstract; indices from 0). -/
theorem linearIndependent_of_filtration {E : Type*} [AddCommGroup E] [Module F E]
    (X : ℕ → Submodule F E) (hX : Antitone X) (f : ℕ → E)
    (hmem : ∀ n, f n ∈ X n) (hnmem : ∀ n, f n ∉ X (n + 1)) : LinearIndependent F f := by
  sorry

theorem filtration_eq_span {E : Type*} [AddCommGroup E] [Module F E]
    (X : ℕ → Submodule F E) (hX : Antitone X) (h0 : X 0 = ⊤) (f : ℕ → E)
    (hmem : ∀ n, f n ∈ X n) (hnmem : ∀ n, f n ∉ X (n + 1))
    (hspan : Submodule.span F (Set.range f) = ⊤) (n : ℕ) :
    X n = Submodule.span F (f '' Set.Ici n) := by
  sorry

/-- The matrix of the auxiliary map `C` in Lemma 4.1. -/
def Cmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![1 + C u * T 1, -(C u * T 1); 1, -1]

theorem det_Cmat : (Cmat u).det = -1 := by
  simp only [Cmat, Matrix.det_fin_two_of]; ring

/-- Lemma 4.1, key factorisation: `A - 1 = t (u t + m) C`. -/
theorem Amat_sub_one_factor :
    Amat u - 1 = Jmat * (C u • Jmat + C (m u) • 1) * Cmat u := by
  ext1 i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Cmat, Jmat, pp, rr, ss, m, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Fin.sum_univ_two, map_sub, map_mul, map_pow, map_ofNat] <;> (try simp only [T_two]) <;> ring

/-- `W n = (A - 1)^n V`. -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((A u : Module.End F (V F)) - 1) ^ n)

/-- The principal ideal `g V`, as an `F`-subspace. -/
abbrev mulRange (g : V F) : Submodule F (V F) := (Ideal.span {g}).restrictScalars F

/-- Lemma 4.1, even case. -/
theorem W_even (hu : Admissible u) (k : ℕ) : W u (2 * k) = mulRange (expand (w u) ^ k) := by
  sorry

/-- Lemma 4.1, odd case. -/
theorem W_odd (hu : Admissible u) (k : ℕ) :
    W u (2 * k + 1) = mulRange (expand (w u) ^ k * (T 1 - C (c u))) := by
  sorry

def h : V F := T 1 - C (c u ^ 2) * T (-1)

/-- The basis vectors (4.2). -/
def e (n : ℕ) : V F := h u ^ (n / 2) * (T 1 - C (c u)) ^ (n % 2)

theorem e_mem (hu : Admissible u) (n : ℕ) : e u n ∈ W u n := by
  sorry

theorem e_not_mem (hu : Admissible u) (n : ℕ) : e u n ∉ W u (n + 1) := by
  sorry

theorem span_e (hu : Admissible u) : Submodule.span F (Set.range (e u)) = ⊤ := by
  sorry

theorem W_antitone : Antitone (W u) := by
  sorry

/-- Proposition 4.2: `e` is a basis. -/
def eB (hu : Admissible u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk
    (linearIndependent_of_filtration (W u) (W_antitone u) (e u) (e_mem u hu) (e_not_mem u hu))
    (span_e u hu).ge

theorem eB_apply (hu : Admissible u) (n : ℕ) : eB u hu n = e u n := by
  simp [eB]

theorem W_eq_span (hu : Admissible u) (n : ℕ) :
    W u n = Submodule.span F (e u '' Set.Ici n) := by
  sorry

/-- (4.3), first formula. -/
theorem t_mul_e_even (k : ℕ) :
    T 1 * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) := by
  have h0 : (2 * k) / 2 = k ∧ (2 * k) % 2 = 0 ∧ (2 * k + 1) / 2 = k ∧ (2 * k + 1) % 2 = 1 := by
    omega
  simp only [e, h0, smul_eq_C_mul, pow_zero, pow_one]
  ring


/-- (4.3), second formula. -/
theorem t_mul_e_odd (k : ℕ) :
    T 1 * e u (2 * k + 1) =
      -(c u) • e u (2 * k + 1) + c u • e u (2 * k + 2) + e u (2 * k + 3) := by
  have h0 : (2 * k + 1) / 2 = k ∧ (2 * k + 1) % 2 = 1 ∧ (2 * k + 2) / 2 = k + 1 ∧
      (2 * k + 2) % 2 = 0 ∧ (2 * k + 3) / 2 = k + 1 ∧ (2 * k + 3) % 2 = 1 := by omega
  have ht : h u * T 1 = T 1 ^ 2 - C (c u) ^ 2 := by
    rw [h, sub_mul, mul_assoc, ← T_add (-1), neg_add_cancel, T_zero, mul_one, sq (T 1), map_pow]
  simp only [e, h0, smul_eq_C_mul, pow_zero, pow_one, map_neg, pow_succ (h u) k]
  linear_combination (-(h u ^ k)) * ht


/-- `h² ∈ Λ`, namely `z⁻¹ (z - c²)²`. -/
def hsq : Lam F := T (-1) * (T 1 - C (c u ^ 2)) ^ 2

theorem e_add_four (n : ℕ) : e u (n + 4) = expand (hsq u) * e u n := by
  have h0 : (n + 4) / 2 = n / 2 + 2 ∧ (n + 4) % 2 = n % 2 := by omega
  have h1 : (T (-1) : V F) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have h2 : (T (-2) : V F) = T (-1) ^ 2 := by rw [T_pow]; norm_num
  have h3 : expand (hsq u) = h u ^ 2 := by
    have h4 : h u = T (-1) * (T 1 ^ 2 - C (c u) ^ 2) := by
      rw [h, map_pow]; linear_combination (-(T 1 : V F)) * h1
    rw [h4, hsq, map_mul, map_pow, map_sub, expand_T, expand_T, expand_C, map_pow]
    norm_num only
    rw [h2, T_two]; ring
  simp only [e, h0, h3, pow_add (h u)]
  ring


/-- Transport of an operator on `V` to a column-finite matrix, using the basis `e`. -/
def toCF (hu : Admissible u) : Module.End F (V F) ≃ₐ[F] EndCF F := (eB u hu).repr.conjAlgEquiv F

theorem entry_toCF (hu : Admissible u) (φ : Module.End F (V F)) (i j : ℕ) :
    entry (toCF u hu φ) i j = (eB u hu).repr (φ (eB u hu j)) i := by
  simp [entry, toCF]

theorem A_lowerUnitriangular (hu : Admissible u) :
    IsLowerUnitriangular (toCF u hu (A u)) := by
  sorry

theorem tU_lowerTriangular (hu : Admissible u) : IsLowerTriangular (toCF u hu (tU F)) := by
  sorry

theorem periodic_of_commute (hu : Admissible u) (Y : Module.End F (V F))
    (hY : Commute Y (mulV (expand (hsq u)))) : IsDiagPeriodic 4 (toCF u hu Y) := by
  sorry

theorem A_periodic (hu : Admissible u) : IsDiagPeriodic 4 (toCF u hu (A u)) := by
  sorry

theorem tU_periodic (hu : Admissible u) : IsDiagPeriodic 4 (toCF u hu (tU F)) := by
  sorry

/-! ## §5  Every conjugating map is `Λ`-linear -/

theorem D_mul_z (hu : Admissible u) (S : Module.End F (V F))
    (hS : Commute S (mulV (expand (q u)))) :
    let D := S * mulV (T 2) - mulV (T 2) * S
    D * mulV (T 2) = mulV (C (c u ^ 2) - T 2) * D := by
  sorry

theorem eq_zero_of_forall_pow_dvd (a : F) (ha : a ≠ 0) (f : V F)
    (hf : ∀ n : ℕ, (C a - T 2) ^ n ∣ f) : f = 0 := by
  sorry

/-- Lemma 5.1. -/
theorem commute_z_of_conj (hu : Admissible u) (S : Module.End F (V F))
    (hS : S * (A u : Module.End F (V F)) = ((A u)⁻¹ : (Module.End F (V F))ˣ) * S) :
    Commute S (mulV (T 2)) := by
  sorry

/-! ## §6  Matrices over `Λ` -/

/-- Lowest exponent; `ord 0 = ⊤`. The highest exponent is Mathlib's `LaurentPolynomial.degree`. -/
def ord (f : Lam F) : WithTop ℤ := f.coeff.support.min

theorem ord_mul (f g : Lam F) : ord (f * g) = ord f + ord g := by
  sorry

theorem degree_mul (f g : Lam F) : (f * g).degree = f.degree + g.degree := by
  sorry

theorem isUnit_iff_monomial (f : Lam F) :
    IsUnit f ↔ ∃ (a : F) (n : ℤ), a ≠ 0 ∧ f = C a * T n := by
  sorry

/-- Lemma 6.1. -/
theorem exists_eq_of_commute (hu : Admissible u) (M : Matrix (Fin 2) (Fin 2) (Lam F))
    (hM : Commute M (Amat u)) : ∃ α β : Lam F, M = α • 1 + β • Amat u := by
  sorry

/-- (6.1). -/
theorem det_smul_add (α β : Lam F) :
    (α • 1 + β • Amat u).det = α ^ 2 + q u * α * β + β ^ 2 := by
  have h1 := det_Amat u
  have h2 := trace_Amat u
  rw [Matrix.det_fin_two] at h1
  rw [Matrix.trace_fin_two] at h2
  rw [Matrix.det_fin_two]
  simp
  linear_combination (α * β) * h2 + β ^ 2 * h1


/-- Lemma 6.2. -/
theorem ord_norm (hu : Admissible u) (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) =
      min (ord (α + β) + ord (α + β)) (ord β + ord β + 1) := by
  sorry

/-- The degree descent at the heart of Proposition 6.3. -/
theorem no_positive_orbit (hu : Admissible u) (β : ℤ → Lam F) (μ : F) (n : ℤ) (hn : n ≤ 1)
    (hne : ∀ i, β i ≠ 0) (hord : ∀ i, 0 ≤ ord (β i))
    (hrec : ∀ i, β (i + 1) + β (i - 1) = q u * β i)
    (hinv : ∀ i, β i ^ 2 - β (i - 1) * β (i + 1) = C μ * T n) : False := by
  sorry

/-- The recursion (6.2), (6.3): coordinates of `A^i M` in the basis `I, A`. -/
theorem exists_orbit (hu : Admissible u) (α β : Lam F) :
    ∃ a b : ℤ → Lam F,
      (∀ i : ℤ, (↑(AmatU u ^ i) : Matrix (Fin 2) (Fin 2) (Lam F)) * (α • 1 + β • Amat u)
          = a i • 1 + b i • Amat u) ∧
      (∀ i, a i = -b (i - 1)) ∧
      (∀ i, b (i + 1) + b (i - 1) = q u * b i) := by
  sorry

/-- Proposition 6.3. -/
theorem unit_in_centraliser (hu : Admissible u) (α β : Lam F)
    (hdet : IsUnit (α • 1 + β • Amat u).det) :
    ∃ (lam : F) (j i : ℤ), lam ≠ 0 ∧
      α • 1 + β • Amat u =
        (C lam * T j : Lam F) • (↑(AmatU u ^ i) : Matrix (Fin 2) (Fin 2) (Lam F)) := by
  sorry

/-! ## §7  Conclusion (proved from the statements above) -/

/-- `Λ`-linear invertibility gives a unit determinant. -/
theorem isUnit_det_of_isUnit_act (M : Matrix (Fin 2) (Fin 2) (Lam F)) (hM : IsUnit (act M)) :
    IsUnit M.det := by
  sorry

theorem tU_val : (((tU F) : (Module.End F (V F))ˣ) : Module.End F (V F)) = mulV (T 1) := rfl

theorem tU_zpow_swap (i : ℤ) : ((tU F) : (Module.End F (V F))ˣ) * A u ^ i = A u ^ (-i) * (tU F) := by
  have h1 : (tU F) * A u ^ i * (tU F)⁻¹ = A u ^ (-i) := by
    rw [← conj_zpow, tU_conj, inv_zpow']
  rw [← h1, inv_mul_cancel_right]

/-- Proposition 7.1, normal form. -/
theorem conj_normal_form (hu : Admissible u) (S : (Module.End F (V F))ˣ)
    (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (lam : F) (j i : ℤ), lam ≠ 0 ∧
      (S : Module.End F (V F)) =
        mulV (C lam * T (2 * j)) * ((A u ^ i * (tU F) : (Module.End F (V F))ˣ) : Module.End F (V F)) := by
  have hSA : S * A u = (A u)⁻¹ * S := by rw [← hS, inv_mul_cancel_right]
  have hSz : Commute (S : Module.End F (V F)) (mulV (T 2)) :=
    commute_z_of_conj u hu S (by exact_mod_cast congrArg Units.val hSA)
  have htz : Commute (((tU F)⁻¹ : (Module.End F (V F))ˣ) : Module.End F (V F)) (mulV (T 2)) := by
    apply Commute.units_inv_left
    rw [tU_val]
    exact (Commute.all (T 1 : V F) (T 2)).map mulV
  obtain ⟨M, hM⟩ := (mem_range_act_iff _).2 (hSz.mul_left htz)
  -- `S t⁻¹` commutes with `A`
  have hcomm : Commute (S * (tU F)⁻¹) (A u) := by
    have h1 : (tU F)⁻¹ * A u * (tU F) = (A u)⁻¹ := by
      have h2 : tU F * (A u)⁻¹ * (tU F)⁻¹ = A u := by rw [← conj_inv, tU_conj, inv_inv]
      calc (tU F)⁻¹ * A u * tU F = (tU F)⁻¹ * (tU F * (A u)⁻¹ * (tU F)⁻¹) * tU F := by rw [h2]
        _ = (A u)⁻¹ := by group
    have h4 : (S * (tU F)⁻¹) * A u * (S * (tU F)⁻¹)⁻¹ = A u := by
      calc (S * (tU F)⁻¹) * A u * (S * (tU F)⁻¹)⁻¹ = S * ((tU F)⁻¹ * A u * (tU F)) * S⁻¹ := by group
        _ = (S * A u * S⁻¹)⁻¹ := by rw [h1]; group
        _ = A u := by rw [hS, inv_inv]
    exact mul_inv_eq_iff_eq_mul.mp h4
  have hMA : Commute M (Amat u) := by
    apply act_injective
    rw [map_mul, map_mul, hM]
    exact congrArg Units.val hcomm
  obtain ⟨α, β, rfl⟩ := exists_eq_of_commute u hu M hMA
  have hdet : IsUnit (α • 1 + β • Amat u).det :=
    isUnit_det_of_isUnit_act _ (by rw [hM]; exact S.isUnit.mul (tU F)⁻¹.isUnit)
  obtain ⟨lam, j, i, hlam, hform⟩ := unit_in_centraliser u hu α β hdet
  refine ⟨lam, j, i, hlam, ?_⟩
  have hact : act (α • 1 + β • Amat u) =
      mulV (C lam * T (2 * j)) * ((A u ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) := by
    rw [hform, ← smul_one_mul, map_mul, act_scalar, map_mul expand, expand_C, expand_T, act_AmatU_zpow]
  calc (S : Module.End F (V F))
      = ((S * (tU F)⁻¹ : (Module.End F (V F))ˣ) : Module.End F (V F)) * ((tU F) : (Module.End F (V F))ˣ) := by
        rw [← Units.val_mul, inv_mul_cancel_right]
    _ = _ := by rw [Units.val_mul S, ← hM, hact, Units.val_mul (A u ^ i), mul_assoc]

/-- Proposition 7.1, the conclusion used: no conjugator is an involution. -/
theorem conj_sq_ne_one (hu : Admissible u) (S : (Module.End F (V F))ˣ)
    (hS : S * A u * S⁻¹ = (A u)⁻¹) : S ^ 2 ≠ 1 := by
  obtain ⟨lam, j, i, hlam, hform⟩ := conj_normal_form u hu S hS
  intro hsq1
  have hsqS : (S : Module.End F (V F)) ^ 2 = mulV (C (lam ^ 2) * T (4 * j + 2)) := by
    set g : V F := C lam * T (2 * j)
    have hg : ∀ X : Module.End F (V F), Commute X (mulV (T 2)) → Commute X (mulV g) := by
      intro X hX
      obtain ⟨M, rfl⟩ := (mem_range_act_iff X).2 hX
      have : mulV g = act ((C lam * T j : Lam F) • 1) := by
        rw [act_scalar, map_mul expand, expand_C, expand_T]
      rw [this]
      exact ((Commute.one_right M).smul_right _).map act
    set B : Module.End F (V F) := ((A u ^ i * (tU F) : (Module.End F (V F))ˣ) : Module.End F (V F))
    have hBz : Commute B (mulV (T 2)) := by
      have hAz : Commute (A u ^ i : (Module.End F (V F))ˣ).val (mulV (T 2)) := by
        exact (mem_range_act_iff _).1 ⟨_, act_AmatU_zpow u i⟩
      refine Commute.mul_left hAz ?_
      exact (Commute.all (T 1 : V F) (T 2)).map mulV
    have hBg : Commute B (mulV g) := hg B hBz
    have hBB : (A u ^ i * (tU F)) * (A u ^ i * (tU F)) = (tU F) * (tU F) := by
      rw [mul_assoc, ← mul_assoc (tU F), tU_zpow_swap, mul_assoc, ← mul_assoc (A u ^ i),
        ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    have hBB' : B * B = mulV (T 1) * mulV (T 1) := congrArg Units.val hBB
    rw [hform, sq, hBg.mul_mul_mul_comm, hBB', ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have h4 : (4 * j + 2 : ℤ) = 2 * j + 2 * j + 1 + 1 := by ring
    simp only [g, h4, T_add, map_pow]
    ring
  have h1 : (S : Module.End F (V F)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hsq1, Units.val_one]
  have h2 := LinearMap.congr_fun (hsqS.symm.trans h1) 1
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one, one_apply_eq_self] at h2
  have h3 := congrArg (fun f : V F => f.coeff 0) h2
  have h4 : (4 * j + 2 : ℤ) ≠ 0 := by omega
  rw [← single_eq_C_mul_T, ← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h4.symm, Finsupp.single_eq_same] at h3
  exact zero_ne_one h3

theorem A_not_product (hu : Admissible u) : ¬ IsProductOfTwoInvolutions (A u) := by
  rintro ⟨a, b, ha, hb, hab⟩
  refine conj_sq_ne_one u hu a ?_ ha
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← sq, ha])
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by rw [← sq, hb])
  rw [hab, mul_inv_rev, ha', hb', ← mul_assoc a a, ← sq, ha, one_mul]

theorem IsProductOfTwoInvolutions.map {G H : Type*} [Monoid G] [Monoid H] {g : G}
    (hg : IsProductOfTwoInvolutions g) (f : G →* H) : IsProductOfTwoInvolutions (f g) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hg
  exact ⟨f a, f b, by rw [← map_pow, ha, map_one], by rw [← map_pow, hb, map_one], map_mul ..⟩

theorem theorem_1_1 : Theorem11 F := by
  intro hF
  obtain ⟨u, hu⟩ := exists_admissible hF
  let Φ : (Module.End F (V F))ˣ ≃* (EndCF F)ˣ := Units.mapEquiv (toCF u hu).toMulEquiv
  refine ⟨Φ (A u), Φ (tU F), A_lowerUnitriangular u hu, tU_lowerTriangular u hu, ?_, ?_,
    A_periodic u hu, tU_periodic u hu⟩
  · rw [← map_inv, ← map_mul, ← map_mul, tU_conj, map_inv]
  · intro hP
    have := hP.map Φ.symm.toMonoidHom
    exact A_not_product u hu (by simpa using this)

end TwoInvolutions

#print axioms TwoInvolutions.theorem_1_1
