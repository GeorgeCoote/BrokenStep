/-
Formalisation skeleton for Theorem 1.1 of
"A lower triangular matrix that is similar to its inverse but is not a product of
two involutions".

Definitions and the final assembly (Prop. 7.1 ⇒ Thm 1.1) are complete.
Lemmas marked `sorry` are the remaining work; see PLAN.md.
No new `axiom`s are used.
-/
import Mathlib

open LaurentPolynomial Matrix

noncomputable section

namespace Reversible

variable {F : Type*} [Field F]

/-! ## 0. The statement: column-finite matrices

A column-finite ℕ×ℕ matrix is the same thing as an endomorphism of `ℕ →₀ F`
(column `j` is the finitely supported vector `φ (single j 1)`).
Indices are 0-based; the paper's are 1-based. -/

abbrev CFEnd (F : Type*) [Field F] := Module.End F (ℕ →₀ F)

/-- `GL_cf(F)`. -/
abbrev GLcf (F : Type*) [Field F] := (CFEnd F)ˣ

/-- The `(i, j)` matrix entry. -/
def entry (φ : CFEnd F) (i j : ℕ) : F := φ (Finsupp.single j 1) i

def IsLowerTriangular (φ : CFEnd F) : Prop := ∀ i j, i < j → entry φ i j = 0

def IsLowerUnitriangular (φ : CFEnd F) : Prop :=
  IsLowerTriangular φ ∧ ∀ i, entry φ i i = 1

def IsPeriodic (d : ℕ) (φ : CFEnd F) : Prop := ∀ i j, entry φ (i + d) (j + d) = entry φ i j

def IsProductOfTwoInvolutions {G : Type*} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

/-- Sanity check for `entry`: composition is the matrix product (a finite sum). -/
lemma entry_mul (φ ψ : CFEnd F) (i j : ℕ) :
    entry (φ * ψ) i j
      = ∑ k ∈ (ψ (Finsupp.single j 1)).support, entry φ i k * entry ψ k j := by
  sorry

/-- The paper's hypothesis "at least four elements" gives the parameter `u`. -/
lemma exists_u (h : 4 ≤ ENat.card F) : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by
  sorry

/-! ## 1. The space `V = F[t, t⁻¹]` as a free module of rank two over `Λ = F[z, z⁻¹]`, `z = t²`

Both `Λ` and `V` are the type `F[T;T⁻¹]`; `expand2 : Λ → V` is `z ↦ t²`. -/

/-- `z ↦ t²`. -/
def expand2 : F[T;T⁻¹] →ₐ[F] F[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

/-- Even and odd parts: `(v₀, v₁) ↦ v₀(t²) + t · v₁(t²)`. -/
def splitFun : (Fin 2 → F[T;T⁻¹]) →ₗ[F] F[T;T⁻¹] :=
  expand2.toLinearMap ∘ₗ LinearMap.proj 0 +
    LinearMap.mulLeft F (T 1) ∘ₗ expand2.toLinearMap ∘ₗ LinearMap.proj 1

lemma splitFun_bijective : Function.Bijective (splitFun (F := F)) := by
  sorry

def split : (Fin 2 → F[T;T⁻¹]) ≃ₗ[F] F[T;T⁻¹] :=
  LinearEquiv.ofBijective splitFun splitFun_bijective

abbrev Mat2 (F : Type*) [Field F] := Matrix (Fin 2) (Fin 2) F[T;T⁻¹]

/-- A 2×2 matrix over `Λ`, viewed as an `F`-linear endomorphism of `V`. -/
def op : Mat2 F →ₐ[F] Module.End F F[T;T⁻¹] :=
  let toPi : Mat2 F →ₐ[F] Module.End F (Fin 2 → F[T;T⁻¹]) :=
    AlgHom.ofLinearMap
      (LinearMap.restrictScalarsₗ F F[T;T⁻¹] (Fin 2 → F[T;T⁻¹]) (Fin 2 → F[T;T⁻¹]) F ∘ₗ
        (Matrix.toLinAlgEquiv' (R := F[T;T⁻¹]) (n := Fin 2)).toLinearEquiv.toLinearMap.restrictScalars F)
      (LinearMap.ext fun v => by simp)
      (fun M N => LinearMap.ext fun v => by simp)
  (split.conjAlgEquiv F).toAlgHom.comp toPi

lemma op_injective : Function.Injective (op (F := F)) := by
  sorry

/-- The matrix of multiplication by `t`. -/
def Jmat : Mat2 F := !![0, T 1; 1, 0]

lemma op_Jmat : op (Jmat (F := F)) = LinearMap.mulLeft F (T 1) := by
  sorry

lemma op_scalar (g : F[T;T⁻¹]) : op (g • (1 : Mat2 F)) = LinearMap.mulLeft F (expand2 g) := by
  sorry

/-- Multiplication by `z`. -/
abbrev Z : Module.End F F[T;T⁻¹] := op ((T 1 : F[T;T⁻¹]) • 1)

/-- An `F`-linear map commuting with `z` is `Λ`-linear, i.e. comes from a matrix. -/
lemma exists_matrix_of_commute_Z (S : Module.End F F[T;T⁻¹]) (h : Commute S Z) :
    ∃ M : Mat2 F, op M = S := by
  sorry

/-- `Λ`-linear and bijective ⇒ determinant is a unit. -/
lemma isUnit_det_of_isUnit_op (M : Mat2 F) (h : IsUnit (op M)) : IsUnit M.det := by
  sorry

/-! ## 2. Degree and order on `Λ` -/

/-- Lowest exponent, `⊤` for `0`. (`LaurentPolynomial.degree` is the highest.) -/
def ord (f : F[T;T⁻¹]) : WithTop ℤ := f.coeff.support.min

lemma ord_mul (f g : F[T;T⁻¹]) : ord (f * g) = ord f + ord g := by
  sorry

lemma degree_mul (f g : F[T;T⁻¹]) : (f * g).degree = f.degree + g.degree := by
  sorry

/-- The units of `Λ` are the non-zero monomials. -/
lemma isUnit_iff_monomial (f : F[T;T⁻¹]) :
    IsUnit f ↔ ∃ (a : F) (n : ℤ), a ≠ 0 ∧ f = C a * T n := by
  sorry

/-! ## 3. The automorphism (Section 3) -/

section Construction
variable (u : F)

def m : F := u - 1
def p : F[T;T⁻¹] := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def r : F[T;T⁻¹] := C (m u) + C (u ^ 2) * T 1
def s : F[T;T⁻¹] := 1 - C (u ^ 2) * T 1
def w : F[T;T⁻¹] := C (u ^ 2) * T 1 - C (m u ^ 2)
def q : F[T;T⁻¹] := 2 + T 1 * w u

def Amat : Mat2 F := !![p u, -(T 1 * r u); r u, s u]

/- Lemma 3.1 -/
lemma det_Amat : (Amat u).det = 1 := by
  sorry

lemma trace_Amat : p u + s u = q u := by
  sorry

/-- `A` as an invertible matrix; its inverse is the adjugate. -/
def AmatU : (Mat2 F)ˣ where
  val := Amat u
  inv := (Amat u).adjugate
  val_inv := by rw [mul_adjugate, det_Amat, one_smul]
  inv_val := by rw [adjugate_mul, det_Amat, one_smul]

/-- The automorphism `A` of `V`. -/
def A : (Module.End F F[T;T⁻¹])ˣ := Units.map (op (F := F)).toMonoidHom (AmatU u)

/-- Multiplication by `t`. -/
def tU : (Module.End F F[T;T⁻¹])ˣ :=
  Units.map (Algebra.lmul F F[T;T⁻¹]).toMonoidHom (isUnit_T (R := F) 1).unit

lemma A_add_inv :
    (A u).val + (A u)⁻¹.val = op (q u • 1) := by
  sorry

lemma A_sub_one_sq :
    ((A u).val - 1) ^ 2 = op ((T 1 * w u) • 1) * (A u).val := by
  sorry

lemma t_conj_A : tU * A u * tU⁻¹ = (A u)⁻¹ := by
  sorry

/-! ## 4. The triangular basis (Section 4) -/

def c : F := -(m u / u)
def h : F[T;T⁻¹] := T 1 - C (c u ^ 2) * T (-1)

/-- `e₀ = 1, e₁ = t - c, e₂ = h, e₃ = h (t - c), …` -/
def e (n : ℕ) : F[T;T⁻¹] := h u ^ (n / 2) * (if Even n then 1 else T 1 - C (c u))

/-- `Wₙ = (A - 1)ⁿ V`. -/
def W (n : ℕ) : Submodule F F[T;T⁻¹] :=
  LinearMap.range (((A u).val - 1) ^ n)

/- Lemma 4.1 -/
lemma W_even (hu : u ≠ 0) (k : ℕ) :
    W u (2 * k) = LinearMap.range (LinearMap.mulLeft F (expand2 (w u) ^ k)) := by
  sorry

lemma W_odd (hu : u ≠ 0) (k : ℕ) :
    W u (2 * k + 1)
      = LinearMap.range (LinearMap.mulLeft F (expand2 (w u) ^ k * (T 1 - C (c u)))) := by
  sorry

end Construction

/- Lemma 2.1 -/
lemma linearIndependent_of_filtration {V : Type*} [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hX : Antitone X) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1)) :
    LinearIndependent F e := by
  sorry

lemma filtration_eq_span {V : Type*} [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hX : Antitone X) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1))
    (hspan : Submodule.span F (Set.range e) = ⊤) (n : ℕ) :
    X n = Submodule.span F (e '' Set.Ici n) := by
  sorry

section Basis
variable (u : F)

/- Proposition 4.2 -/
lemma e_mem (hu : u ≠ 0) (n : ℕ) : e u n ∈ W u n := by
  sorry

lemma e_notMem (hu : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) : e u n ∉ W u (n + 1) := by
  sorry

lemma span_e (hu : u ≠ 0) (hu1 : u ≠ 1) : Submodule.span F (Set.range (e u)) = ⊤ := by
  sorry

lemma t_mul_e_even (hu : u ≠ 0) (k : ℕ) :
    T 1 * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) := by
  sorry

lemma t_mul_e_odd (hu : u ≠ 0) (k : ℕ) :
    T 1 * e u (2 * k + 1)
      = -(c u) • e u (2 * k + 1) + c u • e u (2 * k + 2) + e u (2 * k + 3) := by
  sorry

lemma e_add_four (n : ℕ) : e u (n + 4) = h u ^ 2 * e u n := by
  sorry

/-- `h²` lies in `Λ`, so `A` and `t` commute with multiplication by it. -/
lemma h_sq_mem (hu : u ≠ 0) : h u ^ 2 ∈ (expand2 (F := F)).range := by
  sorry

def basis (hu : u ≠ 0) (hu1 : u ≠ 1) : Module.Basis ℕ F F[T;T⁻¹] :=
  Module.Basis.mk
    (linearIndependent_of_filtration (W u)
      (antitone_nat_of_succ_le fun n => by
        rintro _ ⟨x, rfl⟩
        exact ⟨((A u).val - 1) x, by simp [pow_succ]⟩)
      (e u) (e_mem u hu) (e_notMem u hu hu1))
    (span_e u hu hu1).ge

/-- Passing to matrices in the basis `e`. -/
def toMat (hu : u ≠ 0) (hu1 : u ≠ 1) : Module.End F F[T;T⁻¹] ≃ₐ[F] CFEnd F :=
  (basis u hu hu1).repr.conjAlgEquiv F

lemma toMat_A_unitriangular (hu : u ≠ 0) (hu1 : u ≠ 1) :
    IsLowerUnitriangular (toMat u hu hu1 (A u).val) := by
  sorry

lemma toMat_t_lower (hu : u ≠ 0) (hu1 : u ≠ 1) :
    IsLowerTriangular (toMat u hu hu1 tU.val) := by
  sorry

/-- Any map commuting with multiplication by `h²` has a 4-periodic matrix. -/
lemma toMat_periodic (hu : u ≠ 0) (hu1 : u ≠ 1) (Y : Module.End F F[T;T⁻¹])
    (hY : Commute Y (LinearMap.mulLeft F (h u ^ 2))) :
    IsPeriodic 4 (toMat u hu hu1 Y) := by
  sorry

lemma A_commute_h_sq (hu : u ≠ 0) :
    Commute (A u).val (LinearMap.mulLeft F (h u ^ 2)) := by
  sorry

lemma t_commute_h_sq :
    Commute tU.val (LinearMap.mulLeft F (h u ^ 2)) := by
  sorry

/-! ## 5. Linearity of the conjugating maps (Section 5) -/

/-- The only non-formal step of Lemma 5.1: `D = Sz - zS` satisfies `Dz = (c² - z) D`,
and such a `D` vanishes. -/
lemma eq_zero_of_twisted_commute (a : F) (ha : a ≠ 0) (D : Module.End F F[T;T⁻¹])
    (hD : D * Z = op ((C a - T 1 : F[T;T⁻¹]) • 1) * D) : D = 0 := by
  sorry

/- Lemma 5.1 -/
lemma commute_Z_of_conj (hu : u ≠ 0) (hu1 : u ≠ 1) (S : Module.End F F[T;T⁻¹])
    (hS : S * (A u).val = (A u)⁻¹.val * S) : Commute S Z := by
  sorry

/-! ## 6. Matrices over `Λ` (Section 6) -/

/- Lemma 6.1 -/
lemma centraliser_Amat (hu : u ≠ 0) (hu' : u ≠ -1) (M : Mat2 F)
    (hM : M * Amat u = Amat u * M) :
    ∃ α β : F[T;T⁻¹], M = α • 1 + β • Amat u := by
  sorry

/-- Equation (6.1). -/
lemma det_pencil (α β : F[T;T⁻¹]) :
    (α • (1 : Mat2 F) + β • Amat u).det = α ^ 2 + q u * α * β + β ^ 2 := by
  sorry

/- Lemma 6.2 -/
lemma ord_norm_form (hu1 : u ≠ 1) (α β : F[T;T⁻¹]) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2)
      = min (ord (α + β) + ord (α + β)) (ord β + ord β + 1) := by
  sorry

/-- The descent at the heart of Prop. 6.3: no two-sided sequence of non-zero `β i`
with `β (i+1) + β (i-1) = q β i` has constant invariant `z⁰` or `z¹`. -/
lemma no_nonvanishing_orbit (hu : u ≠ 0) (hu1 : u ≠ 1) (β : ℤ → F[T;T⁻¹])
    (hrec : ∀ i, β (i + 1) + β (i - 1) = q u * β i)
    (a : F) (ha : a ≠ 0) (n : ℤ) (hn : n = 0 ∨ n = 1)
    (hinv : ∀ i, β i ^ 2 - β (i - 1) * β (i + 1) = C a * T n)
    (hord : ∀ i, 0 ≤ ord (β i)) (hne : ∀ i, β i ≠ 0) : False := by
  sorry

/- Proposition 6.3 -/
lemma unit_pencil_classification (hu : u ≠ 0) (hu1 : u ≠ 1) (α β : F[T;T⁻¹])
    (hdet : IsUnit (α • (1 : Mat2 F) + β • Amat u).det) :
    ∃ (a : F) (j i : ℤ), a ≠ 0 ∧
      α • (1 : Mat2 F) + β • Amat u
        = (C a * T j : F[T;T⁻¹]) • ((AmatU u ^ i : (Mat2 F)ˣ) : Mat2 F) := by
  sorry

/-! ## 7. Proof of the theorem (Section 7) -/

/- Proposition 7.1, first half: the classification of conjugators. -/
lemma conjugator_classification (hu : u ≠ 0) (hu1 : u ≠ 1) (hu' : u ≠ -1)
    (S : (Module.End F F[T;T⁻¹])ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (a : F) (j i : ℤ), a ≠ 0 ∧
      (S : Module.End F F[T;T⁻¹])
        = op ((C a * T j : F[T;T⁻¹]) • 1) * (A u ^ i).val * tU.val := by
  have h1 : S * A u = (A u)⁻¹ * S := by rw [← hS, inv_mul_cancel_right]
  have hZS : Commute (S : Module.End F F[T;T⁻¹]) Z :=
    commute_Z_of_conj u hu hu1 _ (by simpa only [Units.val_mul] using congrArg Units.val h1)
  -- `S t⁻¹` commutes with `A`
  have hcomm : Commute (S * tU⁻¹) (A u) := by
    have h2 : tU⁻¹ * A u * tU = (A u)⁻¹ := by
      have := congrArg (·⁻¹) (t_conj_A u)
      simp only [_root_.mul_inv_rev, inv_inv] at this
      rw [← mul_assoc] at this
      calc tU⁻¹ * A u * tU = tU⁻¹ * (tU * (A u)⁻¹ * tU⁻¹) * tU := by rw [this]
        _ = (A u)⁻¹ := by group
    have h3 : S * (A u)⁻¹ * S⁻¹ = A u := by
      have := congrArg (·⁻¹) hS
      simp only [_root_.mul_inv_rev, inv_inv] at this
      rwa [← mul_assoc] at this
    have h4 : (S * tU⁻¹) * A u * (S * tU⁻¹)⁻¹ = A u := by
      calc (S * tU⁻¹) * A u * (S * tU⁻¹)⁻¹ = S * (tU⁻¹ * A u * tU) * S⁻¹ := by group
        _ = A u := by rw [h2, h3]
    exact mul_inv_eq_iff_eq_mul.mp h4
  -- and with `z`, so it is given by a matrix `M`
  have htZ : Commute ((tU⁻¹ : (Module.End F F[T;T⁻¹])ˣ) : Module.End F F[T;T⁻¹]) Z := by
    refine Commute.units_inv_left ?_
    change Commute (LinearMap.mulLeft F (T 1)) Z
    rw [← op_Jmat]
    exact ((Commute.one_right (Jmat (F := F))).smul_right (T 1 : F[T;T⁻¹])).map op
  obtain ⟨M, hM⟩ := exists_matrix_of_commute_Z _ (hZS.mul_left htZ)
  have hMA : M * Amat u = Amat u * M := by
    apply op_injective
    rw [map_mul, map_mul, hM]
    exact congrArg Units.val hcomm.eq
  obtain ⟨α, β, hαβ⟩ := centraliser_Amat u hu hu' M hMA
  have hdet : IsUnit M.det :=
    isUnit_det_of_isUnit_op M (by rw [hM]; exact (S * tU⁻¹).isUnit)
  rw [hαβ] at hdet hM
  obtain ⟨a, j, i, ha, hcl⟩ := unit_pencil_classification u hu hu1 α β hdet
  refine ⟨a, j, i, ha, ?_⟩
  have hpow : op ((AmatU u ^ i : (Mat2 F)ˣ) : Mat2 F)
      = (A u ^ i).val := by
    rw [A, ← map_zpow]; rfl
  have hsm : (C a * T j : F[T;T⁻¹]) • ((AmatU u ^ i : (Mat2 F)ˣ) : Mat2 F)
      = ((C a * T j : F[T;T⁻¹]) • 1) * ((AmatU u ^ i : (Mat2 F)ˣ) : Mat2 F) := by
    rw [smul_mul_assoc, one_mul]
  rw [hcl, hsm, map_mul, hpow] at hM
  rw [hM, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

/- Proposition 7.1, second half. -/
lemma conjugator_sq (hu : u ≠ 0) (a : F) (j i : ℤ) (S : Module.End F F[T;T⁻¹])
    (hS : S = op ((C a * T j : F[T;T⁻¹]) • 1) * (A u ^ i).val * tU.val) :
    S ^ 2 = LinearMap.mulLeft F (C (a ^ 2) * T (4 * j + 2)) := by
  sorry

lemma mulLeft_monomial_ne_one (a : F) (n : ℤ) (hn : n ≠ 0) :
    LinearMap.mulLeft F (C a * T n : F[T;T⁻¹]) ≠ 1 := by
  sorry

lemma conjugator_sq_ne_one (hu : u ≠ 0) (hu1 : u ≠ 1) (hu' : u ≠ -1)
    (S : (Module.End F F[T;T⁻¹])ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) : S ^ 2 ≠ 1 := by
  obtain ⟨a, j, i, -, hcl⟩ := conjugator_classification u hu hu1 hu' S hS
  intro h2
  have := conjugator_sq u hu a j i S hcl
  rw [← Units.val_pow_eq_pow_val, h2, Units.val_one] at this
  exact mulLeft_monomial_ne_one (a ^ 2) (4 * j + 2) (by omega) this.symm

lemma A_not_product (hu : u ≠ 0) (hu1 : u ≠ 1) (hu' : u ≠ -1) :
    ¬ IsProductOfTwoInvolutions (A u) := by
  rintro ⟨S₁, S₂, h1, h2, h12⟩
  have i1 : S₁⁻¹ = S₁ := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have i2 : S₂⁻¹ = S₂ := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  refine conjugator_sq_ne_one u hu hu1 hu' S₁ ?_ h1
  rw [h12, _root_.mul_inv_rev, i1, i2, ← mul_assoc S₁, ← sq, h1, one_mul]

end Basis

/-- **Theorem 1.1.** -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ ENat.card F) :
    ∃ A P : GLcf F,
      IsLowerUnitriangular (A : CFEnd F) ∧
      IsLowerTriangular (P : CFEnd F) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProductOfTwoInvolutions A ∧
      IsPeriodic 4 (A : CFEnd F) ∧
      IsPeriodic 4 (P : CFEnd F) := by
  obtain ⟨u, hu, hu1, hu'⟩ := exists_u hF
  let Φ : (Module.End F F[T;T⁻¹])ˣ ≃* GLcf F :=
    Units.mapEquiv (toMat u hu hu1).toMulEquiv
  refine ⟨Φ (A u), Φ tU, toMat_A_unitriangular u hu hu1, toMat_t_lower u hu hu1, ?_, ?_,
    toMat_periodic u hu hu1 _ (A_commute_h_sq u hu),
    toMat_periodic u hu hu1 _ (t_commute_h_sq u)⟩
  · rw [← map_inv, ← map_mul, ← map_mul, t_conj_A, map_inv]
  · rintro ⟨a, b, ha, hb, hab⟩
    refine A_not_product u hu hu1 hu' ⟨Φ.symm a, Φ.symm b, ?_, ?_, ?_⟩
    · rw [← map_pow, ha, map_one]
    · rw [← map_pow, hb, map_one]
    · rw [← map_mul, ← hab, Φ.symm_apply_apply]

end Reversible

#print axioms Reversible.theorem_1_1
