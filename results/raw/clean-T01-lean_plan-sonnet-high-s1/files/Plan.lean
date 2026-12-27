import Mathlib

open LaurentPolynomial

noncomputable section
namespace TwoInv

/-! ## 0. Generic group theory -/
section Generic
variable {G : Type*} [Group G]

def IsInvolution (g : G) : Prop := g * g = 1
def IsProdTwoInvolutions (g : G) : Prop := ∃ a b : G, IsInvolution a ∧ IsInvolution b ∧ g = a * b

/-- Intro, first paragraph: a product of two involutions is inverted by an involution. -/
theorem exists_involution_conj_inv {g : G} (h : IsProdTwoInvolutions g) :
    ∃ s : G, IsInvolution s ∧ s * g * s⁻¹ = g⁻¹ := by
  sorry
end Generic

/-! ## 2. Column-finite matrices, filtrations -/
section Matrices
variable (F : Type*) [Field F]

abbrev GLcf := (Module.End F (ℕ →₀ F))ˣ
variable {F}

def entry (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

theorem entry_colFinite (φ : Module.End F (ℕ →₀ F)) (j : ℕ) : {i | entry φ i j ≠ 0}.Finite := by sorry
theorem entry_mul (φ ψ : Module.End F (ℕ →₀ F)) (i j : ℕ) :
    entry (φ * ψ) i j = ∑ᶠ k, entry φ i k * entry ψ k j := by sorry
theorem exists_of_colFinite (M : ℕ → ℕ → F) (h : ∀ j, {i | M i j ≠ 0}.Finite) :
    ∃! φ : Module.End F (ℕ →₀ F), ∀ i j, entry φ i j = M i j := by sorry

def IsLowerTriangular (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, i < j → entry φ i j = 0
def IsLowerUnitriangular (φ : Module.End F (ℕ →₀ F)) : Prop :=
  IsLowerTriangular φ ∧ ∀ i, entry φ i i = 1
def IsPeriod4 (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, entry φ (i+4) (j+4) = entry φ i j

def matOf {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ℕ F V)
    (φ : Module.End F V) : Module.End F (ℕ →₀ F) :=
  (b.repr.conjAlgEquiv (R := F)) φ

theorem entry_matOf {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ℕ F V)
    (φ : Module.End F V) (i j : ℕ) : entry (matOf b φ) i j = b.repr (φ (b j)) i := by sorry

theorem filtration_basis {V : Type*} [AddCommGroup V] [Module F V] (X : ℕ → Submodule F V)
    (h0 : X 0 = ⊤) (hanti : Antitone X) (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ →
        ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := by sorry
end Matrices

/-! ## 3. The space, the ring Λ, and A -/
section Setup
variable (F : Type*) [Field F]

abbrev V := LaurentPolynomial F
abbrev Lam := LaurentPolynomial F

variable {F}
def tUnit : (LaurentPolynomial F)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
def ι : Lam F →+* V F :=
  LaurentPolynomial.eval₂ (algebraMap F (V F)) (tUnit ^ 2)
theorem ι_T (n : ℤ) : ι (T n : Lam F) = (T (2*n) : V F) := by sorry
theorem ι_C (a : F) : ι (C a : Lam F) = C a := by sorry
theorem ι_injective : Function.Injective (ι : Lam F →+* V F) := by sorry

abbrev mulV (g : V F) : Module.End F (V F) := Algebra.lmul F (V F) g

def IsLamLinear (S : Module.End F (V F)) : Prop := S * mulV (T 2) = mulV (T 2) * S

def ofPair : (Lam F × Lam F) ≃ₗ[F] V F := by
  refine LinearEquiv.ofBijective
    { toFun := fun x => ι x.1 + T 1 * ι x.2, map_add' := ?_, map_smul' := ?_ } ?_
  all_goals sorry

def matAct : Matrix (Fin 2) (Fin 2) (Lam F) →* Module.End F (V F) := sorry

def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, T 1; 1, 0]
theorem matAct_J : matAct (Jmat : Matrix (Fin 2) (Fin 2) (Lam F)) = mulV (T 1) := by sorry
theorem matAct_scalar (γ : Lam F) : matAct (Matrix.scalar (Fin 2) γ) = mulV (ι γ) := by sorry
theorem matAct_injective : Function.Injective (matAct : Matrix (Fin 2) (Fin 2) (Lam F) → _) := by sorry
theorem isLamLinear_iff (S : Module.End F (V F)) :
    IsLamLinear S ↔ ∃ M, S = matAct M := by sorry
theorem matAct_isUnit_iff (M : Matrix (Fin 2) (Fin 2) (Lam F)) :
    IsUnit (matAct M) ↔ IsUnit M.det := by sorry

theorem isUnit_lam_iff (γ : Lam F) : IsUnit γ ↔ ∃ (a : F) (n : ℤ), a ≠ 0 ∧ γ = C a * T n := by sorry
theorem isUnit_V_iff (γ : V F) : IsUnit γ ↔ ∃ (a : F) (n : ℤ), a ≠ 0 ∧ γ = C a * T n := by sorry

variable (u : F)
def mm : F := u - 1
def zz : Lam F := T 1
def pp : Lam F := 1 + C (2*u-1) * zz + C (u^2) * zz^2
def rr : Lam F := C (mm u) + C (u^2) * zz
def ss : Lam F := 1 - C (u^2) * zz
def ww : Lam F := C (u^2) * zz - C ((mm u)^2)
def qq : Lam F := 2 + zz * ww u

def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![pp u, -(zz * rr u); rr u, ss u]
def Aop : Module.End F (V F) := matAct (Amat u)

variable {u}
theorem det_Amat : (Amat u).det = 1 := by sorry
theorem pp_add_ss : pp u + ss u = qq u := by sorry
def AGL (u : F) : Matrix.GeneralLinearGroup (Fin 2) (Lam F) :=
  Matrix.GeneralLinearGroup.mk'' (Amat u) (by rw [det_Amat]; exact isUnit_one)
def AUnit (u : F) : (Module.End F (V F))ˣ := Units.map matAct (AGL u)
def Ainv (u : F) : Module.End F (V F) := ((AUnit u)⁻¹ : (Module.End F (V F))ˣ).val
theorem AUnit_val : (AUnit u : Module.End F (V F)) = Aop u := rfl
theorem Aop_add_inv : (Aop u) + (Ainv u) = mulV (ι (qq u)) := by sorry
theorem Aop_sub_one_sq : (Aop u - 1)^2 = mulV (ι (zz * ww u)) * Aop u := by sorry
theorem t_conj_A : (mulV (T 1) : Module.End F (V F)) * Aop u = (Ainv u) * mulV (T 1) := by sorry

end Setup

/-! ## 4. A triangular basis -/
section Basis4
variable {F : Type*} [Field F] (u : F)

/-- `c = -m/u` -/
def cc : F := -(mm u) / u
/-- `h = t - c² t⁻¹` -/
def hh : V F := T 1 - C ((cc u)^2) * T (-1)
/-- `W n = (A - id)^n (V)` -/
def Wsub (n : ℕ) : Submodule F (V F) := LinearMap.range ((Aop u - 1)^n)
/-- `w` as an element of `V` -/
def wV : V F := ι (ww u)

variable {u}
/-- (4.1): `w = u² (t-c)(t+c)` and `w = u² t h` -/
theorem wV_factor (hu : u ≠ 0) :
    wV u = C (u^2) * (T 1 - C (cc u)) * (T 1 + C (cc u)) ∧ wV u = C (u^2) * T 1 * hh u := by sorry

/-- Lemma 4.1 -/
theorem Wsub_even (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (k : ℕ) :
    Wsub u (2*k) = LinearMap.range (mulV (wV u ^ k)) := by sorry
theorem Wsub_odd (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (k : ℕ) :
    Wsub u (2*k+1) = LinearMap.range (mulV (wV u ^ k * (T 1 - C (cc u)))) := by sorry

/-- (4.2), 0-indexed: `e (2k) = h^k`, `e (2k+1) = h^k (t-c)` -/
def eseq (u : F) : ℕ → V F := fun n =>
  if n % 2 = 0 then hh u ^ (n/2) else hh u ^ (n/2) * (T 1 - C (cc u))

theorem eseq_linearIndependent (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    LinearIndependent F (eseq u) := by sorry
theorem eseq_span (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    Submodule.span F (Set.range (eseq u)) = ⊤ := by sorry
theorem span_eseq_Ici (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (n : ℕ) :
    Wsub u n = Submodule.span F (eseq u '' Set.Ici n) := by sorry

def basisE (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (eseq_linearIndependent hu hu1 hu2) (eseq_span hu hu1 hu2).ge

/-- Proposition 4.2 -/
theorem prop_4_2 (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    IsLowerUnitriangular (matOf (basisE hu hu1 hu2) (Aop u)) ∧
    IsLowerTriangular (matOf (basisE hu hu1 hu2) (mulV (T 1))) ∧
    IsPeriod4 (matOf (basisE hu hu1 hu2) (Aop u)) ∧
    IsPeriod4 (matOf (basisE hu hu1 hu2) (mulV (T 1))) := by sorry
/-- (4.3) -/
theorem t_mul_eseq (hu : u ≠ 0) (hu1 : u ≠ 1) (k : ℕ) :
    T 1 * eseq u (2*k) = C (cc u) * eseq u (2*k) + eseq u (2*k+1) ∧
    T 1 * eseq u (2*k+1) =
      -C (cc u) * eseq u (2*k+1) + C (cc u) * eseq u (2*k+2) + eseq u (2*k+3) := by sorry
end Basis4

/-! ## 5. Linearity of conjugating maps -/
section Linearity
variable {F : Type*} [Field F] {u : F}
/-- Lemma 5.1 -/
theorem isLamLinear_of_conj (hu : u ≠ 0) (hu1 : u ≠ 1) (S : Module.End F (V F))
    (hS : S * Aop u = (Ainv u) * S) : IsLamLinear S := by sorry
end Linearity

/-! ## 6. Matrices over Λ -/
section Mat6
variable {F : Type*} [Field F] {u : F}

/-- `ord` (smallest exponent, `⊤` for `0`). `deg` is Mathlib's `LaurentPolynomial.degree`. -/
def ordL (f : Lam F) : WithTop ℤ := f.coeff.support.inf (fun n => (n : WithTop ℤ))
theorem ordL_mul (f g : Lam F) : ordL (f * g) = ordL f + ordL g := by sorry
theorem degree_mul' (f g : Lam F) : (f * g).degree = f.degree + g.degree := by sorry

/-- Lemma 6.1 -/
theorem commute_Amat (hu : u ≠ 0) (hu2 : u ≠ -1) (T' : Matrix (Fin 2) (Fin 2) (Lam F))
    (h : T' * Amat u = Amat u * T') :
    ∃ α β : Lam F, T' = Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u := by sorry

theorem det_scalar_add (α β : Lam F) :
    (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u).det = α^2 + qq u * α * β + β^2 := by sorry

/-- Lemma 6.2 -/
theorem ordL_quad (hu : u ≠ 0) (hu1 : u ≠ 1) (α β : Lam F) (hβ : β ≠ 0) :
    ordL (α^2 + qq u * α * β + β^2) = min (2 * ordL (α + β)) (2 * ordL β + 1) := by sorry

/-- Proposition 6.3 -/
theorem unit_of_commutant (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (α β : Lam F)
    (hdet : IsUnit (α^2 + qq u * α * β + β^2)) :
    ∃ (a : F) (i j : ℤ), a ≠ 0 ∧
      Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u =
        Matrix.scalar (Fin 2) (C a * T j) * ((AGL u ^ i : Matrix.GeneralLinearGroup (Fin 2) (Lam F)) : Matrix (Fin 2) (Fin 2) (Lam F)) := by sorry
end Mat6

/-! ## 7. Proof of the theorem -/
section Main
variable {F : Type*} [Field F] {u : F}

/-- Proposition 7.1 -/
theorem prop_7_1 (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (S : (Module.End F (V F))ˣ)
    (hS : S * AUnit u * S⁻¹ = (AUnit u)⁻¹) :
    ∃ (a : F) (i j : ℤ), a ≠ 0 ∧
      (S : Module.End F (V F)) = mulV (C a * T (2*j)) * (AUnit u ^ i).val * mulV (T 1) ∧
      S.val * S.val = mulV (C (a^2) * T (4*j+2)) := by sorry

theorem mulV_T_ne_one (a : F) (ha : a ≠ 0) (n : ℤ) (hn : n ≠ 0) : mulV (C a * T n) ≠ 1 := by sorry

theorem no_involution_conj (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (S : (Module.End F (V F))ˣ)
    (hS : S * AUnit u * S⁻¹ = (AUnit u)⁻¹) : ¬ IsInvolution S := by sorry

/-- `A` is not a product of two involutions in `GL(V)` -/
theorem not_prod_two_involutions (hu : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    ¬ IsProdTwoInvolutions (AUnit u) := by sorry

/-- transfer along a basis: `GL(V) ≃* GLcf F` preserving everything -/
def matOfUnit (b : Module.Basis ℕ F (V F)) : (Module.End F (V F))ˣ ≃* GLcf F :=
  Units.mapEquiv (b.repr.conjAlgEquiv (R := F)).toMulEquiv

theorem exists_u (hF : 4 ≤ Cardinal.mk F) : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by sorry

/-- **Theorem 1.1** -/
theorem theorem_1_1 (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : GLcf F, IsLowerUnitriangular (A : Module.End F (ℕ →₀ F)) ∧
      IsLowerTriangular (P : Module.End F (ℕ →₀ F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      IsPeriod4 (A : Module.End F (ℕ →₀ F)) ∧ IsPeriod4 (P : Module.End F (ℕ →₀ F)) ∧
      ¬ IsProdTwoInvolutions A := by sorry
end Main
end TwoInv
