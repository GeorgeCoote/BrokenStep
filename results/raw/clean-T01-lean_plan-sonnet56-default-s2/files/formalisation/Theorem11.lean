/-
Skeleton for Theorem 1.1 of
"A lower triangular matrix that is similar to its inverse but is not a product of two involutions".

No `axiom` is declared: the proof uses nothing from the literature beyond Mathlib.
`sorry` marks a proof obligation; see PLAN.md for how each is to be discharged.
-/
import Mathlib

open LaurentPolynomial

noncomputable section

namespace Reversible

variable {F : Type*} [Field F]

/-! ## 0. The statement, using only column-finite matrices -/

/-- Every column has finite support. -/
def ColFinite (M : Matrix ℕ ℕ F) : Prop := ∀ j, (Function.support fun i => M i j).Finite

/-- Product of column-finite matrices (`Matrix.mul` needs a finite index type).
The sum is finite when `M` and `N` are column-finite. -/
def cfMul (M N : Matrix ℕ ℕ F) : Matrix ℕ ℕ F := fun i k => ∑ᶠ j, M i j * N j k

/-- The assertion of Theorem 1.1. Indices start at 0. `B = A⁻¹` and `Q = P⁻¹`. -/
def Theorem11Statement (F : Type*) [Field F] : Prop :=
  ∃ A B P Q : Matrix ℕ ℕ F,
    (ColFinite A ∧ ColFinite B ∧ ColFinite P ∧ ColFinite Q) ∧
    (cfMul A B = 1 ∧ cfMul B A = 1 ∧ cfMul P Q = 1 ∧ cfMul Q P = 1) ∧
    ((∀ i, A i i = 1) ∧ (∀ i j, i < j → A i j = 0) ∧ (∀ i j, i < j → P i j = 0)) ∧
    cfMul (cfMul P A) Q = B ∧
    ((∀ i j, A (i + 4) (j + 4) = A i j) ∧ (∀ i j, P (i + 4) (j + 4) = P i j)) ∧
    ¬ ∃ S₁ S₂ : Matrix ℕ ℕ F, ColFinite S₁ ∧ ColFinite S₂ ∧
      cfMul S₁ S₁ = 1 ∧ cfMul S₂ S₂ = 1 ∧ A = cfMul S₁ S₂

/-! ## 1. Laurent polynomials: facts missing from Mathlib -/

abbrev L (F : Type*) [Semiring F] := LaurentPolynomial F

/-- Smallest exponent; `⊤` for `0`. The largest exponent is Mathlib's `degree`. -/
def ord (f : L F) : WithTop ℤ := f.coeff.support.min

theorem ord_eq_top_iff (f : L F) : ord f = ⊤ ↔ f = 0 := by sorry

theorem ord_mul (f g : L F) : ord (f * g) = ord f + ord g := by sorry

theorem degree_mul (f g : L F) : (f * g).degree = f.degree + g.degree := by sorry

theorem ord_add_eq_left {f g : L F} (h : ord f < ord g) : ord (f + g) = ord f := by sorry

theorem degree_add_eq_left {f g : L F} (h : g.degree < f.degree) :
    (f + g).degree = f.degree := by sorry

theorem isUnit_iff_monomial (f : L F) :
    IsUnit f ↔ ∃ a : F, a ≠ 0 ∧ ∃ n : ℤ, f = C a * T n := by sorry

/-- Used in Lemma 5.1: a non-unit has no non-zero multiple of all its powers. -/
theorem eq_zero_of_forall_pow_dvd {a f : L F} (ha : ¬ IsUnit a)
    (h : ∀ n : ℕ, a ^ n ∣ f) : f = 0 := by sorry

/-! ## 2. Column-finite matrices and filtrations -/

section Matrices

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Matrix of an endomorphism in an `ℕ`-indexed basis. -/
def toMat (b : Module.Basis ℕ F V) (φ : Module.End F V) : Matrix ℕ ℕ F :=
  fun i j => b.repr (φ (b j)) i

variable (b : Module.Basis ℕ F V)

theorem colFinite_toMat (φ : Module.End F V) : ColFinite (toMat b φ) := by
  intro j
  refine (b.repr (φ (b j))).support.finite_toSet.subset fun i hi => ?_
  simpa [toMat] using hi

theorem toMat_one : toMat b 1 = 1 := by
  ext i j
  simp [toMat, Matrix.one_apply, Finsupp.single_apply]

theorem toMat_mul (φ ψ : Module.End F V) :
    toMat b (φ * ψ) = cfMul (toMat b φ) (toMat b ψ) := by sorry

theorem toMat_injective : Function.Injective (toMat b) := by sorry

theorem exists_toMat_eq {M : Matrix ℕ ℕ F} (hM : ColFinite M) :
    ∃ φ : Module.End F V, toMat b φ = M := by sorry

/-- A map preserving every tail `span {b j | n ≤ j}` has a lower triangular matrix. -/
theorem toMat_lower (φ : Module.End F V)
    (h : ∀ j, φ (b j) ∈ Submodule.span F (b '' Set.Ici j)) :
    ∀ i j, i < j → toMat b φ i j = 0 := by sorry

/-- Lemma 2.1, first part. -/
theorem linearIndependent_of_filtration (X : ℕ → Submodule F V) (hX : Antitone X)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1)) :
    LinearIndependent F e := by sorry

/-- Lemma 2.1, second part. -/
theorem filtration_eq_span (X : ℕ → Submodule F V) (hX : Antitone X)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1))
    (hspan : Submodule.span F (Set.range e) = ⊤) (n : ℕ) :
    X n = Submodule.span F (e '' Set.Ici n) := by sorry

end Matrices

/-! ## 3. The automorphism

`L F` plays two roles: `V = F[t,t⁻¹]` (with `t = T 1`) and `Λ = F[z,z⁻¹]` (with `z = T 1`).
The embedding `ι : Λ → V` sends `z` to `t²`. -/

/-- The admissibility condition on `u`. -/
structure Adm (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

theorem exists_adm (hF : 4 ≤ ENat.card F) : ∃ u : F, Adm u := by sorry

variable (u : F)

/- Elements of Λ. -/
def pp : L F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def rr : L F := C (u - 1) + C (u ^ 2) * T 1
def ss : L F := 1 - C (u ^ 2) * T 1
def ww : L F := C (u ^ 2) * T 1 - C ((u - 1) ^ 2)
def qq : L F := 2 + T 1 * ww u

def Amat : Matrix (Fin 2) (Fin 2) (L F) := !![pp u, -(T 1 * rr u); rr u, ss u]
def AmatInv : Matrix (Fin 2) (Fin 2) (L F) := !![ss u, T 1 * rr u; -rr u, pp u]
/-- Multiplication by `t` in the Λ-basis `1, t`. -/
def Jmat : Matrix (Fin 2) (Fin 2) (L F) := !![0, T 1; 1, 0]

theorem T_two : (T 2 : L F) = T 1 * T 1 := by rw [← T_add]; rfl

/-- Lemma 3.1(a), trace. -/
theorem pp_add_ss : pp u + ss u = qq u := by
  simp only [pp, ss, qq, ww, T_two, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

theorem det_identity : pp u * ss u + T 1 * rr u ^ 2 = 1 := by
  simp only [pp, rr, ss, T_two, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- Lemma 3.1(a), determinant. -/
theorem det_Amat : (Amat u).det = 1 := by
  rw [Amat, Matrix.det_fin_two_of]
  linear_combination det_identity u

theorem Amat_mul_inv : Amat u * AmatInv u = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Amat, AmatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination det_identity u
  · ring
  · ring
  · linear_combination det_identity u

theorem Amat_inv_mul : AmatInv u * Amat u = 1 :=
  mul_eq_one_comm.mp (Amat_mul_inv u)

/-- Lemma 3.1(b). -/
theorem Amat_add_inv : Amat u + AmatInv u = qq u • 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Amat, AmatInv, ← pp_add_ss]
  ring

/-- Lemma 3.1(b). -/
theorem Amat_sub_one_sq : (Amat u - 1) ^ 2 = (T 1 * ww u) • Amat u := by sorry

/-- Lemma 3.1(c). -/
theorem Jmat_mul_Amat : Jmat * Amat u = AmatInv u * Jmat := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Jmat, Amat, AmatInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    ring

/-- `z ↦ t²`. -/
def ι : L F →ₐ[F] L F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

def splitMap : (Fin 2 → L F) →ₗ[F] L F :=
  (ι (F := F)).toLinearMap ∘ₗ LinearMap.proj 0 +
    LinearMap.mulLeft F (T 1) ∘ₗ (ι (F := F)).toLinearMap ∘ₗ LinearMap.proj 1

/-- `V` is free over Λ with basis `1, t`. -/
theorem splitMap_bijective : Function.Bijective (splitMap (F := F)) := by sorry

def split : (Fin 2 → L F) ≃ₗ[F] L F := LinearEquiv.ofBijective splitMap splitMap_bijective

def resF : Module.End (L F) (Fin 2 → L F) →ₐ[F] Module.End F (Fin 2 → L F) where
  toFun f := f.restrictScalars F
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    refine LinearMap.ext fun v => ?_
    simp [Module.algebraMap_end_apply]

/-- The Λ-linear endomorphism of `V` with a given 2×2 matrix. -/
def opOfMatrix : Matrix (Fin 2) (Fin 2) (L F) →ₐ[F] Module.End F (L F) :=
  (((split (F := F)).conjAlgEquiv F).toAlgHom.comp resF).comp
    (AlgHom.restrictScalars F Matrix.toLinAlgEquiv'.toAlgHom)

/-- Multiplication operators on `V`. -/
def mulOp : L F →ₐ[F] Module.End F (L F) := Algebra.lmul F (L F)

@[simp] theorem mulOp_apply (g f : L F) : mulOp g f = g * f := rfl

theorem ι_T (n : ℤ) : ι (F := F) (T n) = T (2 * n) := by
  exact AddMonoidAlgebra.mapDomain_single

theorem split_apply (v : Fin 2 → L F) : split v = ι (v 0) + T 1 * ι (v 1) := rfl

theorem opOfMatrix_split (M : Matrix (Fin 2) (Fin 2) (L F)) (v : Fin 2 → L F) :
    opOfMatrix M (split v) = split (M.mulVec v) := by
  change split (M.mulVec (split.symm (split v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem opOfMatrix_injective : Function.Injective (opOfMatrix (F := F)) := by sorry

theorem opOfMatrix_scalar (γ : L F) : opOfMatrix (γ • 1) = mulOp (ι γ) := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨v, rfl⟩ := split.surjective f
  rw [opOfMatrix_split, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [mulOp_apply, split_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem opOfMatrix_Jmat : opOfMatrix (Jmat (F := F)) = mulOp (T 1) := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨v, rfl⟩ := split.surjective f
  rw [opOfMatrix_split]
  have h0 : (Jmat.mulVec v) 0 = T 1 * v 1 := by
    simp [Jmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (Jmat.mulVec v) 1 = v 0 := by
    simp [Jmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [mulOp_apply, split_apply, split_apply, h0, h1, map_mul, ι_T,
    show (2 * 1 : ℤ) = 2 by norm_num, T_two]
  ring

/-- An `F`-linear map is Λ-linear iff it commutes with `z = t²`; then it has a matrix. -/
theorem exists_matrix_of_commute (S : Module.End F (L F)) (h : Commute S (mulOp (T 2))) :
    ∃ M, S = opOfMatrix M := by sorry

theorem isUnit_det_of_isUnit (M : Matrix (Fin 2) (Fin 2) (L F))
    (h : IsUnit (opOfMatrix M)) : IsUnit M.det := by sorry

def AmatU : (Matrix (Fin 2) (Fin 2) (L F))ˣ :=
  ⟨Amat u, AmatInv u, Amat_mul_inv u, Amat_inv_mul u⟩

/-- The automorphism `A` of `V`. -/
def AU : (Module.End F (L F))ˣ := Units.map (opOfMatrix (F := F)).toMonoidHom (AmatU u)

/-- The automorphism "multiplication by `t`". -/
def tU (F : Type*) [Field F] : (Module.End F (L F))ˣ :=
  Units.map (mulOp (F := F)).toMonoidHom (isUnit_T (R := F) 1).unit

/-- Lemma 3.1(c) on `V`. -/
theorem tU_conj : tU F * AU u * (tU F)⁻¹ = (AU u)⁻¹ := by
  have h : (tU F : Module.End F (L F)) * (AU u : Module.End F (L F))
      = ((AU u)⁻¹ : (Module.End F (L F))ˣ) * (tU F : Module.End F (L F)) := by
    change mulOp (T 1) * opOfMatrix (Amat u) = opOfMatrix (AmatInv u) * mulOp (T 1)
    rw [← opOfMatrix_Jmat, ← map_mul, ← map_mul, Jmat_mul_Amat]
  rw [mul_inv_eq_iff_eq_mul]
  exact Units.ext h

/-! ## 4. A triangular basis -/

def cc : F := -(u - 1) / u
def hh : L F := T 1 - C (cc u ^ 2) * T (-1)

/-- `ee u n` is the paper's `e_{n+1}`. -/
def ee (n : ℕ) : L F := hh u ^ (n / 2) * (T 1 - C (cc u)) ^ (n % 2)

def Cmat : Matrix (Fin 2) (Fin 2) (L F) := !![1 + C u * T 1, -(C u * T 1); 1, -1]

theorem det_Cmat : (Cmat u).det = -1 := by
  rw [Cmat, Matrix.det_fin_two_of]; ring

/-- The factorisation `A - id = t(ut+m) C`. -/
theorem AU_sub_one :
    (AU u : Module.End F (L F)) - 1
      = mulOp (T 1 * (C u * T 1 + C (u - 1))) * opOfMatrix (Cmat u) := by sorry

/-- `W n = (A - id)ⁿ V`. -/
def W (n : ℕ) : Submodule F (L F) :=
  LinearMap.range (((AU u : Module.End F (L F)) - 1) ^ n)

theorem W_antitone : Antitone (W u) := by sorry

variable {u}

/-- Lemma 4.1, in the uniform form `Wₙ = eₙ V`. -/
theorem W_eq_range (hu : Adm u) (n : ℕ) : W u n = LinearMap.range (mulOp (ee u n)) := by sorry

theorem ee_mem_W (hu : Adm u) (n : ℕ) : ee u n ∈ W u n := by
  rw [W_eq_range hu]
  exact ⟨1, by simp [mulOp]⟩

theorem ee_not_mem_W (hu : Adm u) (n : ℕ) : ee u n ∉ W u (n + 1) := by sorry

theorem span_ee (hu : Adm u) : Submodule.span F (Set.range (ee u)) = ⊤ := by sorry

/-- Proposition 4.2, basis. -/
def basisE (hu : Adm u) : Module.Basis ℕ F (L F) :=
  Module.Basis.mk
    (linearIndependent_of_filtration (W u) (W_antitone u) (ee u)
      (ee_mem_W hu) (ee_not_mem_W hu))
    (span_ee hu).ge

@[simp] theorem basisE_apply (hu : Adm u) (n : ℕ) : basisE hu n = ee u n := by
  simp [basisE]

theorem W_eq_span (hu : Adm u) (n : ℕ) :
    W u n = Submodule.span F (ee u '' Set.Ici n) :=
  filtration_eq_span (W u) (W_antitone u) (ee u) (ee_mem_W hu) (ee_not_mem_W hu)
    (span_ee hu) n

/-- Proposition 4.2: `A - id` is strictly lower triangular. -/
theorem AU_lower (hu : Adm u) :
    (∀ i, toMat (basisE hu) (AU u) i i = 1) ∧
    (∀ i j, i < j → toMat (basisE hu) (AU u) i j = 0) := by sorry

/-- Formulae (4.3). -/
theorem t_mul_ee_even (hu : Adm u) (k : ℕ) :
    T 1 * ee u (2 * k) = C (cc u) * ee u (2 * k) + ee u (2 * k + 1) := by sorry

theorem t_mul_ee_odd (hu : Adm u) (k : ℕ) :
    T 1 * ee u (2 * k + 1)
      = -(C (cc u) * ee u (2 * k + 1)) + C (cc u) * ee u (2 * k + 2) + ee u (2 * k + 3) := by
  sorry

theorem tU_lower (hu : Adm u) : ∀ i j, i < j → toMat (basisE hu) (tU F) i j = 0 := by sorry

/-- `h² ∈ Λ`. -/
theorem hh_sq (hu : Adm u) : hh u ^ 2 = ι (T (-1) * (T 1 - C (cc u ^ 2)) ^ 2) := by sorry

theorem hh_sq_mul_ee (n : ℕ) : hh u ^ 2 * ee u n = ee u (n + 4) := by
  have h2 : (n + 4) % 2 = n % 2 := by omega
  have h4 : (n + 4) / 2 = 2 + n / 2 := by omega
  rw [ee, ee, h2, h4, pow_add, mul_assoc]

/-- Commuting with `h²` gives period 4. -/
theorem toMat_periodic (hu : Adm u) (Y : Module.End F (L F))
    (hY : Commute Y (mulOp (hh u ^ 2))) (i j : ℕ) :
    toMat (basisE hu) Y (i + 4) (j + 4) = toMat (basisE hu) Y i j := by sorry

theorem AU_commute_hh_sq (hu : Adm u) :
    Commute (AU u : Module.End F (L F)) (mulOp (hh u ^ 2)) := by sorry

theorem tU_commute (g : L F) : Commute (tU F : Module.End F (L F)) (mulOp g) :=
  (Commute.all (T 1 : L F) g).map mulOp

/-! ## 5. Linearity of the conjugating maps -/

/-- Lemma 5.1. -/
theorem commute_z_of_reverses (hu : Adm u) (S : Module.End F (L F))
    (hS : S * AU u = ((AU u)⁻¹ : (Module.End F (L F))ˣ) * S) :
    Commute S (mulOp (T 2)) := by sorry

/-! ## 6. Matrices over Λ -/

/-- Lemma 6.1. -/
theorem commutant_Amat (hu : Adm u) (M : Matrix (Fin 2) (Fin 2) (L F))
    (h : Commute M (Amat u)) : ∃ α β : L F, M = α • 1 + β • Amat u := by sorry

/-- Formula (6.1). -/
theorem det_alpha_beta (α β : L F) :
    (α • 1 + β • Amat u).det = α ^ 2 + qq u * α * β + β ^ 2 := by
  simp [Matrix.det_fin_two, Amat, ← pp_add_ss]
  linear_combination β ^ 2 * det_identity u

/-- Lemma 6.2. -/
theorem ord_norm (hu : Adm u) (α β : L F) (hβ : β ≠ 0) :
    ord (α ^ 2 + qq u * α * β + β ^ 2)
      = min (2 • ord (α + β)) (2 • ord β + 1) := by sorry

/-- The recursion in Proposition 6.3 has no solution with all `β i ≠ 0` and `n ≤ 1`.
This is the degree-descent argument, isolated. -/
theorem no_descent (hu : Adm u) (n : ℤ) (hn : n = 0 ∨ n = 1) (μ : F) (hμ : μ ≠ 0)
    (β : ℤ → L F) (hne : ∀ i, β i ≠ 0)
    (hrec : ∀ i, β (i + 1) + β (i - 1) = qq u * β i)
    (hdet : ∀ i, β i ^ 2 - β (i - 1) * β (i + 1) = C μ * T n)
    (hord : ∀ i, 0 ≤ ord (β i)) : False := by sorry

/-- Proposition 6.3. -/
theorem unit_det_classification (hu : Adm u) (α β : L F)
    (h : IsUnit (α • 1 + β • Amat u).det) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ,
      α • 1 + β • Amat u
        = (C a * T j : L F) • ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (L F))ˣ) :
            Matrix (Fin 2) (Fin 2) (L F)) := by sorry

/-! ## 7. Proof of the theorem -/

/-- Proposition 7.1, classification of reversing maps. -/
theorem reverser_classification (hu : Adm u) (S : (Module.End F (L F))ˣ)
    (hS : S * AU u * S⁻¹ = (AU u)⁻¹) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ,
      (S : Module.End F (L F))
        = mulOp (C a * T (2 * j)) * ((AU u ^ i : (Module.End F (L F))ˣ) : Module.End F (L F))
            * (tU F : Module.End F (L F)) := by sorry

/-- Proposition 7.1, the square. -/
theorem reverser_sq (hu : Adm u) (S : (Module.End F (L F))ˣ)
    (hS : S * AU u * S⁻¹ = (AU u)⁻¹) :
    ∃ a : F, a ≠ 0 ∧ ∃ j : ℤ,
      (S : Module.End F (L F)) ^ 2 = mulOp (C (a ^ 2) * T (4 * j + 2)) := by sorry

theorem reverser_sq_ne_one (hu : Adm u) (S : (Module.End F (L F))ˣ)
    (hS : S * AU u * S⁻¹ = (AU u)⁻¹) : (S : Module.End F (L F)) ^ 2 ≠ 1 := by
  obtain ⟨a, ha, j, h⟩ := reverser_sq hu S hS
  rw [h]
  intro h1
  have h2 : (C (a ^ 2) * T (4 * j + 2) : L F) = 1 := by
    simpa [mulOp] using LinearMap.congr_fun h1 1
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [degree_C_mul_T _ _ (pow_ne_zero 2 ha), ← C.map_one, degree_C one_ne_zero] at h3
  have h4 : (4 * j + 2 : ℤ) = 0 := by exact_mod_cast h3
  omega

/-- `A` is not a product of two involutions of `V`. -/
theorem not_product_of_involutions (hu : Adm u) :
    ¬ ∃ S₁ S₂ : Module.End F (L F), S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧
      (AU u : Module.End F (L F)) = S₁ * S₂ := by
  rintro ⟨S₁, S₂, h₁, h₂, hA⟩
  let U₁ : (Module.End F (L F))ˣ := ⟨S₁, S₁, h₁, h₁⟩
  let U₂ : (Module.End F (L F))ˣ := ⟨S₂, S₂, h₂, h₂⟩
  have hA' : AU u = U₁ * U₂ := Units.ext hA
  have i₁ : U₁⁻¹ = U₁ := rfl
  have i₂ : U₂⁻¹ = U₂ := rfl
  have hc : U₁ * U₁ = 1 := Units.ext h₁
  have hrev : U₁ * AU u * U₁⁻¹ = (AU u)⁻¹ := by
    rw [hA', mul_inv_rev, i₁, i₂, ← mul_assoc, hc, one_mul]
  exact reverser_sq_ne_one hu U₁ hrev (by rw [sq]; exact h₁)

/-- Theorem 1.1. -/
theorem theorem_1_1 (hF : 4 ≤ ENat.card F) : Theorem11Statement F := by
  obtain ⟨u, hu⟩ := exists_adm hF
  set b := basisE hu with hb
  have inv : ∀ g : (Module.End F (L F))ˣ,
      cfMul (toMat b g) (toMat b (g⁻¹ : (Module.End F (L F))ˣ)) = 1 ∧
      cfMul (toMat b (g⁻¹ : (Module.End F (L F))ˣ)) (toMat b g) = 1 := fun g => by
    simp only [← toMat_mul, Units.mul_inv, Units.inv_mul, toMat_one, and_self]
  refine ⟨toMat b (AU u), toMat b ((AU u)⁻¹ : (Module.End F (L F))ˣ), toMat b (tU F),
    toMat b ((tU F)⁻¹ : (Module.End F (L F))ˣ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨colFinite_toMat _ _, colFinite_toMat _ _, colFinite_toMat _ _, colFinite_toMat _ _⟩
  · exact ⟨(inv (AU u)).1, (inv (AU u)).2, (inv (tU F)).1, (inv (tU F)).2⟩
  · exact ⟨(AU_lower hu).1, (AU_lower hu).2, tU_lower hu⟩
  · rw [← toMat_mul, ← toMat_mul, ← Units.val_mul, ← Units.val_mul, tU_conj]
  · exact ⟨toMat_periodic hu _ (AU_commute_hh_sq hu), toMat_periodic hu _ (tU_commute _)⟩
  · rintro ⟨M₁, M₂, c₁, c₂, s₁, s₂, hA⟩
    obtain ⟨S₁, rfl⟩ := exists_toMat_eq b c₁
    obtain ⟨S₂, rfl⟩ := exists_toMat_eq b c₂
    rw [← toMat_mul, ← toMat_one b] at s₁ s₂
    rw [← toMat_mul] at hA
    exact not_product_of_involutions hu
      ⟨S₁, S₂, toMat_injective b s₁, toMat_injective b s₂, toMat_injective b hA⟩

end Reversible
