/-
Skeleton for Theorem 1.1 of "A lower triangular matrix that is similar to its inverse
but is not a product of two involutions".

* Every definition is complete: no `sorry` occurs in any data.
* `sorry` marks the proof obligations of the plan.
* No `axiom` is declared.
* Indices are 0-based: Lean `e n` is the paper's e_{n+1}.
-/
import Mathlib

noncomputable section

open LaurentPolynomial Matrix

namespace ReversibleLT

/-! ## 0. The statement of Theorem 1.1, in pure matrix language (audit surface) -/

section Statement

variable {F : Type*} [Field F]

/-- Every column has finitely many non-zero entries. -/
def ColFinite (M : Matrix ℕ ℕ F) : Prop := ∀ j, {i | M i j ≠ 0}.Finite

/-- Product of infinite matrices. It is the true product when the right factor is
column-finite (`Matrix.mul` needs a `Fintype` index). -/
def cfMul (M N : Matrix ℕ ℕ F) : Matrix ℕ ℕ F := fun i j => ∑ᶠ k, M i k * N k j

def LowerTri (M : Matrix ℕ ℕ F) : Prop := ∀ i j, i < j → M i j = 0

def LowerUni (M : Matrix ℕ ℕ F) : Prop := LowerTri M ∧ ∀ i, M i i = 1

def Periodic4 (M : Matrix ℕ ℕ F) : Prop := ∀ i j, M (i + 4) (j + 4) = M i j

/-- `N` is a two-sided inverse of `M` in the column-finite algebra. -/
structure IsInvPair (M N : Matrix ℕ ℕ F) : Prop where
  left_cf : ColFinite M
  right_cf : ColFinite N
  mul_eq : cfMul M N = 1
  eq_mul : cfMul N M = 1

/-- `M` is a product of two involutions of GL_cf(F). -/
def IsProdTwoInvolutions (M : Matrix ℕ ℕ F) : Prop :=
  ∃ S₁ S₂ : Matrix ℕ ℕ F, IsInvPair S₁ S₁ ∧ IsInvPair S₂ S₂ ∧ M = cfMul S₁ S₂

/-- The conclusion of Theorem 1.1. -/
def Theorem11Statement (F : Type*) [Field F] : Prop :=
  ∃ A Ai P Pi : Matrix ℕ ℕ F,
    IsInvPair A Ai ∧ IsInvPair P Pi ∧ LowerUni A ∧ LowerTri P ∧
    Periodic4 A ∧ Periodic4 P ∧ cfMul (cfMul P A) Pi = Ai ∧ ¬ IsProdTwoInvolutions A

end Statement

/-! ## 1. The space V = F[t,t⁻¹] as a free module of rank 2 over Λ = F[z,z⁻¹], z = t² -/

variable (F : Type*) [Field F]

/-- V = F[t,t⁻¹]; here `T 1` is t. -/
abbrev V := LaurentPolynomial F

/-- Λ = F[z,z⁻¹]; here `T 1` is z. A separate copy of the Laurent ring, mapped into V by `ι`.
(Do not declare an `Algebra Λ V` instance: it would clash with `Algebra.id`.) -/
abbrev Lam := LaurentPolynomial F

variable {F}

/-- z ↦ t². -/
def ι : Lam F →+* V F := AddMonoidAlgebra.mapDomainRingHom F (AddMonoidHom.mulLeft (2 : ℤ))

lemma two_mul_inj : Function.Injective (fun n : ℤ => 2 * n) := fun a b h => by
  simp only at h; omega

lemma two_mul_add_one_inj : Function.Injective (fun n : ℤ => 2 * n + 1) := fun a b h => by
  simp only at h; omega

def evenPart (f : V F) : Lam F := AddMonoidAlgebra.comapDomain (fun n => 2 * n) two_mul_inj f

def oddPart (f : V F) : Lam F :=
  AddMonoidAlgebra.comapDomain (fun n => 2 * n + 1) two_mul_add_one_inj f

lemma coeff_ι_even (g : Lam F) (n : ℤ) : (ι g).coeff (2 * n) = g.coeff n := by
  change Finsupp.mapDomain (fun n : ℤ => 2 * n) g.coeff (2 * n) = _
  exact Finsupp.mapDomain_apply_of_injective two_mul_inj _ _

lemma coeff_ι_odd (g : Lam F) (n : ℤ) : (ι g).coeff (2 * n + 1) = 0 := by
  change Finsupp.mapDomain (fun n : ℤ => 2 * n) g.coeff (2 * n + 1) = _
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  simp only at hm; omega

lemma coeff_t_mul (f : V F) (n : ℤ) : (T 1 * f : V F).coeff n = f.coeff (n - 1) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

lemma ι_C (a : F) : ι (C a) = C a := by
  rw [← single_eq_C]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (0 : ℤ) a) = _
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

lemma ι_T (n : ℤ) : ι (T n : Lam F) = T (2 * n) := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n (1 : F)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

lemma ι_smul (a : F) (g : Lam F) : ι (a • g) = a • ι g := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, ι_C]

lemma parts (v₀ v₁ : Lam F) :
    evenPart (ι v₀ + T 1 * ι v₁) = v₀ ∧ oddPart (ι v₀ + T 1 * ι v₁) = v₁ := by
  constructor <;> ext n
  · change (ι v₀ + T 1 * ι v₁ : V F).coeff (2 * n) = _
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_t_mul, coeff_ι_even,
      show 2 * n - 1 = 2 * (n - 1) + 1 by ring, coeff_ι_odd, add_zero]
  · change (ι v₀ + T 1 * ι v₁ : V F).coeff (2 * n + 1) = _
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_t_mul, coeff_ι_odd, zero_add,
      add_sub_cancel_right, coeff_ι_even]

lemma recompose (f : V F) : ι (evenPart f) + T 1 * ι (oddPart f) = f := by
  ext n
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_t_mul]
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [coeff_ι_even, show 2 * m - 1 = 2 * (m - 1) + 1 by ring, coeff_ι_odd, add_zero]
    rfl
  · rw [coeff_ι_odd, zero_add, add_sub_cancel_right, coeff_ι_even]
    rfl

/-- The Λ-basis 1, t of V, as an F-linear equivalence. -/
def Φ : (Fin 2 → Lam F) ≃ₗ[F] V F where
  toFun v := ι (v 0) + T 1 * ι (v 1)
  invFun f := ![evenPart f, oddPart f]
  map_add' v w := by simp only [Pi.add_apply, map_add]; ring
  map_smul' a v := by
    simp only [Pi.smul_apply, ι_smul, RingHom.id_apply, smul_add, mul_smul_comm]
  left_inv v := by
    ext1 i
    fin_cases i
    · exact (parts (v 0) (v 1)).1
    · exact (parts (v 0) (v 1)).2
  right_inv f := recompose f

/-- A 2×2 matrix over Λ as an F-linear endomorphism of V. -/
def ρ : Matrix (Fin 2) (Fin 2) (Lam F) →+* Module.End F (V F) :=
  (Φ.conjRingEquiv.toRingHom).comp <|
    ({ toFun := fun f => f.restrictScalars F
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      Module.End (Lam F) (Fin 2 → Lam F) →+* Module.End F (Fin 2 → Lam F)).comp
    (Matrix.toLinAlgEquiv' (R := Lam F) (n := Fin 2)).toRingEquiv.toRingHom

/-- Multiplication by an element of V. -/
def mulV : V F →+* Module.End F (V F) := (Algebra.lmul F (V F)).toRingHom

/-- Multiplication by t, as a unit. -/
def tU : (Module.End F (V F))ˣ := Units.map (mulV (F := F)).toMonoidHom (isUnit_T 1).unit

/-! Basic API for ρ (milestone M1). -/

lemma ρ_injective : Function.Injective (ρ (F := F)) := by sorry
lemma ρ_scalar (γ : Lam F) : ρ (γ • 1) = mulV (ι γ) := by sorry
/-- J = [[0,z],[1,0]] is multiplication by t. -/
lemma ρ_J : ρ !![0, T 1; 1, 0] = mulV (T 1 : V F) := by sorry
lemma isUnit_det_of_isUnit_ρ (M : Matrix (Fin 2) (Fin 2) (Lam F)) (h : IsUnit (ρ M)) :
    IsUnit M.det := by sorry
/-- An F-linear map is Λ-linear iff it commutes with z = t². -/
lemma mem_range_ρ_iff (S : Module.End F (V F)) :
    S ∈ Set.range ρ ↔ Commute S (mulV (T 2)) := by sorry

/-! ## 2. Degree, order and units (milestone M2). Used for both Λ and V. -/

def deg (f : Lam F) : WithBot ℤ := f.coeff.support.max
def ord (f : Lam F) : WithTop ℤ := f.coeff.support.min

lemma deg_mul (f g : Lam F) : deg (f * g) = deg f + deg g := by sorry
lemma ord_mul (f g : Lam F) : ord (f * g) = ord f + ord g := by sorry
lemma ord_add_of_lt {f g : Lam F} (h : ord f < ord g) : ord (f + g) = ord f := by sorry
lemma deg_add_of_lt {f g : Lam F} (h : deg g < deg f) : deg (f + g) = deg f := by sorry
lemma isUnit_iff_monomial (f : Lam F) :
    IsUnit f ↔ ∃ a : F, a ≠ 0 ∧ ∃ n : ℤ, f = C a * T n := by sorry

/-! ## 3. The automorphism A -/

/-- The hypothesis on the parameter. -/
structure Good (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

lemma exists_good (hF : (4 : ℕ∞) ≤ ENat.card F) : ∃ u : F, Good u := by sorry

variable (u : F)

def m : F := u - 1
def p : Lam F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def r : Lam F := C (m u) + C (u ^ 2) * T 1
def s : Lam F := 1 - C (u ^ 2) * T 1
def w : Lam F := C (u ^ 2) * T 1 - C (m u ^ 2)
def q : Lam F := 2 - C (m u ^ 2) * T 1 + C (u ^ 2) * T 2

def Am : Matrix (Fin 2) (Fin 2) (Lam F) := !![p u, -(T 1 * r u); r u, s u]
def Ainv : Matrix (Fin 2) (Fin 2) (Lam F) := !![s u, T 1 * r u; -(r u), p u]

/-! Lemma 3.1. -/

lemma p_add_s : p u + s u = q u := by
  simp only [p, s, q, m, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring

lemma ps_add : p u * s u + T 1 * r u ^ 2 = 1 := by
  have h2 : (T 2 : Lam F) = T 1 ^ 2 := by rw [T_pow]; norm_num
  simp only [p, s, r, m, h2, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring

lemma Am_mul_Ainv : Am u * Ainv u = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Am, Ainv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination ps_add u

lemma Ainv_mul_Am : Ainv u * Am u = 1 := mul_eq_one_comm.mp (Am_mul_Ainv u)

def AmU : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ := ⟨Am u, Ainv u, Am_mul_Ainv u, Ainv_mul_Am u⟩

/-- The automorphism A of V. -/
def A : (Module.End F (V F))ˣ := Units.map (ρ (F := F)).toMonoidHom (AmU u)

lemma det_Am : (Am u).det = 1 := by
  rw [det_fin_two]; simp [Am]; linear_combination ps_add u

lemma Am_add_Ainv : Am u + Ainv u = q u • 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Am, Ainv, ← p_add_s] <;> ring

lemma Am_sub_one_sq (hu : Good u) : (Am u - 1) ^ 2 = (T 1 * w u) • Am u := by sorry

/-- Lemma 3.1(c): t A t⁻¹ = A⁻¹. -/
lemma t_conj_A : tU * A u * tU⁻¹ = (A u)⁻¹ := by sorry

/-! ## 4. The triangular basis -/

/-- **Lemma 2.1** (abstract filtration lemma). -/
lemma filtration_basis {M : Type*} [AddCommGroup M] [Module F M]
    (X : ℕ → Submodule F M) (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → M) (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := by
  sorry

def c : F := -(m u) / u
def h : V F := T 1 - C (c u ^ 2) * T (-1)

/-- (4.2), 0-based: `e (2k) = h^k`, `e (2k+1) = h^k (t - c)`. -/
def e (n : ℕ) : V F := h u ^ (n / 2) * (if Even n then 1 else T 1 - C (c u))

/-- W_n = (A - 1)^n V. -/
def W (n : ℕ) : Submodule F (V F) :=
  LinearMap.range (((A u : Module.End F (V F)) - 1) ^ n)

/-- The matrix of the map C in the proof of Lemma 4.1. -/
def Cm : Matrix (Fin 2) (Fin 2) (Lam F) := !![1 + C u * T 1, -(C u * T 1); 1, -1]

lemma det_Cm : (Cm u).det = -1 := by
  rw [det_fin_two]; simp [Cm]

/-- The key factorisation: A - 1 = t (u t + m) C. -/
lemma A_sub_one :
    (A u : Module.End F (V F)) - 1 = mulV (T 1 * (C u * T 1 + C (m u))) * ρ (Cm u) := by
  sorry

/-- **Lemma 4.1**. -/
lemma W_even (hu : Good u) (k : ℕ) :
    W u (2 * k) = LinearMap.range (mulV (ι (w u) ^ k)) := by sorry
lemma W_odd (hu : Good u) (k : ℕ) :
    W u (2 * k + 1) = LinearMap.range (mulV (ι (w u) ^ k * (T 1 - C (c u)))) := by sorry

lemma e_mem_W (hu : Good u) (n : ℕ) : e u n ∈ W u n := by sorry
lemma e_not_mem_W (hu : Good u) (n : ℕ) : e u n ∉ W u (n + 1) := by sorry
lemma e_span (hu : Good u) : Submodule.span F (Set.range (e u)) = ⊤ := by sorry

lemma W_antitone : Antitone (W u) := by sorry

lemma e_linearIndependent (hu : Good u) : LinearIndependent F (e u) :=
  (filtration_basis (W u) (W_antitone u) (by simp [W, Module.End.one_eq_id]) (e u)
    (e_mem_W u hu) (e_not_mem_W u hu)).1

/-- **Proposition 4.2**: the basis. -/
def eBasis (hu : Good u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (e_linearIndependent u hu) (e_span u hu).ge

/-- Matrix of `φ` in the basis `b`. -/
def toMat (b : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : Matrix ℕ ℕ F :=
  fun i j => b.repr (φ (b j)) i

/-- (4.3), first line. -/
lemma t_mul_e_even (hu : Good u) (k : ℕ) :
    T 1 * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) := by sorry
/-- (4.3), second line. -/
lemma t_mul_e_odd (hu : Good u) (k : ℕ) :
    T 1 * e u (2 * k + 1) =
      -(c u • e u (2 * k + 1)) + c u • e u (2 * k + 2) + e u (2 * k + 3) := by sorry
/-- h² lies in Λ; this gives the periodicity. -/
lemma h_sq : h u ^ 2 = ι (T (-1) * (T 1 - C (c u ^ 2)) ^ 2) := by sorry
lemma h_sq_mul_e (n : ℕ) : h u ^ 2 * e u n = e u (n + 4) := by sorry

lemma A_lowerUni (hu : Good u) : LowerUni (toMat (eBasis u hu) (A u)) := by sorry
lemma t_lowerTri (hu : Good u) :
    LowerTri (toMat (eBasis u hu) (tU : (Module.End F (V F))ˣ)) := by sorry
lemma A_periodic (hu : Good u) : Periodic4 (toMat (eBasis u hu) (A u)) := by sorry
lemma t_periodic (hu : Good u) :
    Periodic4 (toMat (eBasis u hu) (tU : (Module.End F (V F))ˣ)) := by sorry

/-! ## 5. Linearity of conjugating maps -/

/-- **Lemma 5.1**. -/
lemma commute_z_of_conj (hu : Good u) (S : Module.End F (V F))
    (hS : S * (A u : Module.End F (V F)) = ((A u)⁻¹ : (Module.End F (V F))ˣ) * S) :
    Commute S (mulV (T 2)) := by sorry

/-! ## 6. Matrices over Λ -/

/-- **Lemma 6.1**: the centraliser of A. -/
lemma centralizer_Am (hu : Good u) (M : Matrix (Fin 2) (Fin 2) (Lam F))
    (hM : M * Am u = Am u * M) : ∃ α β : Lam F, M = α • 1 + β • Am u := by sorry

/-- (6.1). -/
lemma det_pencil (α β : Lam F) :
    (α • 1 + β • Am u).det = α ^ 2 + q u * α * β + β ^ 2 := by
  rw [det_fin_two]; simp [Am, ← p_add_s]
  linear_combination β ^ 2 * ps_add u

/-- **Lemma 6.2**. -/
lemma ord_norm (hu : Good u) (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2)
      = min (ord (α + β) + ord (α + β)) (ord β + ord β + 1) := by sorry

/-- (6.2): coefficients of the orbit A^i M. -/
lemma exists_orbit (hu : Good u) (α β : Lam F) :
    ∃ b : ℤ → Lam F,
      (∀ i : ℤ, ((AmU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix _ _ _)
          * (α • 1 + β • Am u) = (-b (i - 1)) • 1 + b i • Am u) ∧
      (∀ i, b (i + 1) + b (i - 1) = q u * b i) := by sorry

/-- The descent in the proof of Proposition 6.3. -/
lemma no_orbit (hu : Good u) (b : ℤ → Lam F) (hb : ∀ i, b i ≠ 0)
    (hrec : ∀ i, b (i + 1) + b (i - 1) = q u * b i)
    (μ : F) (hμ : μ ≠ 0) (n : ℤ) (hn : n = 0 ∨ n = 1)
    (hdet : ∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = C μ * T n) : False := by sorry

/-- **Proposition 6.3**. -/
lemma unit_pencil (hu : Good u) (α β : Lam F) (hdet : IsUnit (α • 1 + β • Am u).det) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ, α • 1 + β • Am u =
      (C a * T j : Lam F) •
        ((AmU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix _ _ _) := by sorry

/-! ## 7. Proof of the theorem (assembly: proved from the lemmas above) -/

/-- **Proposition 7.1**, first half. -/
lemma conjugator_form (hu : Good u) (S : (Module.End F (V F))ˣ)
    (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ,
      (S : Module.End F (V F)) = mulV (ι (C a * T j)) * ((A u ^ i * tU : _ˣ) : Module.End F (V F)) := by
  have hSA : S * A u = (A u)⁻¹ * S := by rw [← hS]; group
  have hz : Commute (S : Module.End F (V F)) (mulV (T 2)) :=
    commute_z_of_conj u hu S (by simpa using congrArg Units.val hSA)
  -- T := S t⁻¹ is Λ-linear and commutes with A
  have htz : Commute ((tU⁻¹ : (Module.End F (V F))ˣ) : Module.End F (V F)) (mulV (T 2)) :=
    Commute.units_inv_left ((Commute.all (T 1 : V F) (T 2)).map mulV)
  obtain ⟨M, hM⟩ := (mem_range_ρ_iff _).2 (hz.mul_left htz)
  have hcomm : (S * tU⁻¹) * A u = A u * (S * tU⁻¹) := by
    have h1 : tU⁻¹ * A u = (A u)⁻¹ * tU⁻¹ := by
      have := congrArg (fun x => tU⁻¹ * x⁻¹) (t_conj_A u)
      simpa [mul_assoc] using this.symm
    have h2 : S * (A u)⁻¹ = A u * S := by
      calc S * (A u)⁻¹ = A u * ((A u)⁻¹ * S) * (A u)⁻¹ := by group
        _ = A u * (S * A u) * (A u)⁻¹ := by rw [hSA]
        _ = A u * S := by group
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
  have hMA : M * Am u = Am u * M := by
    apply ρ_injective
    rw [map_mul, map_mul, hM]
    exact congrArg Units.val hcomm
  obtain ⟨α, β, rfl⟩ := centralizer_Am u hu M hMA
  have hdet : IsUnit (α • 1 + β • Am u).det :=
    isUnit_det_of_isUnit_ρ _ (hM ▸ (S * tU⁻¹).isUnit)
  obtain ⟨a, ha, j, i, hT⟩ := unit_pencil u hu α β hdet
  refine ⟨a, ha, j, i, ?_⟩
  have hρ : ρ (α • 1 + β • Am u)
      = mulV (ι (C a * T j)) * ((A u ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) := by
    rw [hT, ← smul_one_mul, map_mul, ρ_scalar, A, ← map_zpow]
    rfl
  rw [Units.val_mul, ← mul_assoc, ← hρ, hM, mul_assoc, Units.inv_mul, mul_one]

/-- **Proposition 7.1**, second half: S² = λ² t^{4j+2}. -/
lemma conjugator_sq (hu : Good u) (S : (Module.End F (V F))ˣ)
    (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ a : F, a ≠ 0 ∧ ∃ j : ℤ, (S : Module.End F (V F)) ^ 2 = mulV (C (a ^ 2) * T (4 * j + 2)) := by
  obtain ⟨a, ha, j, i, hform⟩ := conjugator_form u hu S hS
  refine ⟨a, ha, j, ?_⟩
  set g : Module.End F (V F) := mulV (ι (C a * T j)) with hg
  -- t A^i t⁻¹ = A^{-i}, hence (A^i t)² = t²
  have hti : tU * A u ^ i * tU⁻¹ = (A u ^ i)⁻¹ := by
    rw [← conj_zpow, t_conj_A, _root_.inv_zpow]
  have hsq : (A u ^ i * tU) * (A u ^ i * tU) = tU * tU := by
    calc (A u ^ i * tU) * (A u ^ i * tU)
        = A u ^ i * (tU * A u ^ i * tU⁻¹) * (tU * tU) := by group
      _ = tU * tU := by rw [hti, mul_inv_cancel, one_mul]
  -- multiplication by an element of Λ commutes with A and t
  have hgA : Commute g ((A u ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) := by
    refine Commute.units_zpow_right ?_ i
    change Commute g (ρ (Am u))
    rw [hg, ← ρ_scalar]
    exact ((Commute.one_left (Am u)).smul_left _).map ρ
  have hgt : Commute g ((tU : (Module.End F (V F))ˣ) : Module.End F (V F)) :=
    (Commute.all (ι (C a * T j)) (T 1 : V F)).map mulV
  have hcomm : Commute g ((A u ^ i * tU : (Module.End F (V F))ˣ) : Module.End F (V F)) := by
    rw [Units.val_mul]; exact hgA.mul_right hgt
  have htt : ((tU * tU : (Module.End F (V F))ˣ) : Module.End F (V F)) = mulV (T 2) := by
    have h1 : ((tU : (Module.End F (V F))ˣ) : Module.End F (V F)) = mulV (T 1) := rfl
    rw [Units.val_mul, h1, ← map_mul, ← T_add]
    norm_num
  have hlam : (ι (C a * T j)) ^ 2 * T 2 = (C (a ^ 2) * T (4 * j + 2) : V F) := by
    rw [map_mul, ι_C, ι_T, mul_pow, ← map_pow, T_pow, mul_assoc, ← T_add]
    congr 2
    push_cast; ring
  rw [hform, hcomm.mul_pow, sq ((A u ^ i * tU : (Module.End F (V F))ˣ) : Module.End F (V F)),
    ← Units.val_mul, hsq, htt, hg, ← map_pow, ← map_mul, hlam]

lemma conjugator_not_involution (hu : Good u) (S : (Module.End F (V F))ˣ)
    (hS : S * A u * S⁻¹ = (A u)⁻¹) : S * S ≠ 1 := by
  intro h1
  obtain ⟨a, ha, j, hsq⟩ := conjugator_sq u hu S hS
  have h2 : (S : Module.End F (V F)) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, h1, Units.val_one]
  have h3 : (C (a ^ 2) * T (4 * j + 2) : V F) = 1 := by
    have := LinearMap.congr_fun (hsq.symm.trans h2) 1
    simpa [mulV] using this
  have h4 := congrArg (fun f : V F => f.coeff 0) h3
  rw [← single_eq_C_mul_T] at h4
  have h5 : (4 * j + 2) ≠ 0 := by omega
  rw [AddMonoidAlgebra.one_def] at h4
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h5.symm] at h4
  exact zero_ne_one h4

/-- The theorem in GL(V). -/
theorem not_prod_two_involutions (hu : Good u) :
    ¬ ∃ S₁ S₂ : (Module.End F (V F))ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ A u = S₁ * S₂ := by
  rintro ⟨S₁, S₂, h1, h2, hA⟩
  refine conjugator_not_involution u hu S₁ ?_ h1
  have i1 : S₁⁻¹ = S₁ := inv_eq_of_mul_eq_one_left h1
  have i2 : S₂⁻¹ = S₂ := inv_eq_of_mul_eq_one_left h2
  rw [hA, _root_.mul_inv_rev, i1, i2, ← mul_assoc, h1, one_mul]

/-! ## 8. Transfer to column-finite matrices: GL(V) ≅ GL_cf(F) -/

section Bridge

variable (b : Module.Basis ℕ F (V F))

lemma toMat_colFinite (φ : Module.End F (V F)) : ColFinite (toMat b φ) := by sorry
lemma toMat_mul (φ ψ : Module.End F (V F)) :
    toMat b (φ * ψ) = cfMul (toMat b φ) (toMat b ψ) := by sorry
lemma toMat_one : toMat b 1 = 1 := by sorry
lemma toMat_injective : Function.Injective (toMat b) := by sorry
lemma toMat_surjective (M : Matrix ℕ ℕ F) (hM : ColFinite M) : ∃ φ, toMat b φ = M := by sorry

lemma toMat_invPair (φ : (Module.End F (V F))ˣ) :
    IsInvPair (toMat b φ) (toMat b (φ⁻¹ : (Module.End F (V F))ˣ)) :=
  ⟨toMat_colFinite b _, toMat_colFinite b _,
    by rw [← toMat_mul, Units.mul_inv, toMat_one],
    by rw [← toMat_mul, Units.inv_mul, toMat_one]⟩

lemma lift_involution (S : Matrix ℕ ℕ F) (hS : IsInvPair S S) :
    ∃ φ : (Module.End F (V F))ˣ, φ * φ = 1 ∧ toMat b φ = S := by
  obtain ⟨f, rfl⟩ := toMat_surjective b S hS.left_cf
  have hf : f * f = 1 := toMat_injective b (by rw [toMat_mul, toMat_one]; exact hS.mul_eq)
  exact ⟨⟨f, f, hf, hf⟩, Units.ext hf, rfl⟩

end Bridge

/-- **Theorem 1.1**. -/
theorem theorem_1_1 (hF : (4 : ℕ∞) ≤ ENat.card F) : Theorem11Statement F := by
  obtain ⟨u, hu⟩ := exists_good hF
  let b := eBasis u hu
  refine ⟨toMat b (A u), toMat b ((A u)⁻¹ : (Module.End F (V F))ˣ),
    toMat b (tU : (Module.End F (V F))ˣ), toMat b (tU⁻¹ : (Module.End F (V F))ˣ),
    toMat_invPair b _, toMat_invPair b _, A_lowerUni u hu, t_lowerTri u hu,
    A_periodic u hu, t_periodic u hu, ?_, ?_⟩
  · rw [← toMat_mul, ← toMat_mul, ← Units.val_mul, ← Units.val_mul, t_conj_A]
  · rintro ⟨S₁, S₂, h1, h2, hA⟩
    obtain ⟨φ₁, hφ₁, rfl⟩ := lift_involution b S₁ h1
    obtain ⟨φ₂, hφ₂, rfl⟩ := lift_involution b S₂ h2
    refine not_prod_two_involutions u hu ⟨φ₁, φ₂, hφ₁, hφ₂, Units.ext ?_⟩
    exact toMat_injective b (by rw [Units.val_mul, toMat_mul]; exact hA)

end ReversibleLT
