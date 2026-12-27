import Mathlib
open LaurentPolynomial

namespace TwoInvolutions

/-! ## §2  Column-finite matrices -/

/-- Matrix of `φ ∈ End(ℕ →₀ F)` in the basis `single j 1`: `a i j = (φ e_j)_i`
(automatically column-finite). `End(ℕ →₀ F) ≃ column-finite matrices`. -/
noncomputable def matOf {F : Type*} [Field F] (φ : Module.End F (ℕ →₀ F)) : Matrix ℕ ℕ F :=
  fun i j => φ (Finsupp.single j 1) i

def IsLT {F : Type*} [Field F] (φ : Module.End F (ℕ →₀ F)) : Prop :=   -- LT(F)
  (∀ i j, i < j → matOf φ i j = 0) ∧ ∀ i, matOf φ i i = 1

def IsLowerTri {F : Type*} [Field F] (φ : Module.End F (ℕ →₀ F)) : Prop :=
  ∀ i j, i < j → matOf φ i j = 0

/-- `a_{i+4,j+4} = a_{ij}` (indices shifted to start at 0). -/
def IsPer4 {F : Type*} [Field F] (φ : Module.End F (ℕ →₀ F)) : Prop :=
  ∀ i j, matOf φ (i+4) (j+4) = matOf φ i j

/-- Lemma 2.1. -/
lemma filtration_basis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hX0 : X 0 = ⊤) (hX : Antitone X) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ →
        ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-- Transport along a basis: `End V ≃ End(ℕ →₀ F)`; multiplicative (`LinearEquiv.conj_comp`),
so "product of two involutions" and "conjugate to inverse" transfer. -/
noncomputable def transport {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis ℕ F V) : Module.End F V ≃ₗ[F] Module.End F (ℕ →₀ F) :=
  LinearEquiv.conj b.repr

/-- A basis `b` makes `φ` lower triangular iff `φ` preserves `span{b_j : j ≥ n}` for all `n`. -/
lemma lowerTri_iff_preserves {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis ℕ F V) (φ : Module.End F V) :
    IsLowerTri (transport b φ) ↔
      ∀ n, ∀ v ∈ Submodule.span F (b '' {j | n ≤ j}), φ v ∈ Submodule.span F (b '' {j | n ≤ j}) :=
  sorry

/-! ## §3  The automorphism -/

section Construction
variable (F : Type*) [Field F]

abbrev V := LaurentPolynomial F      -- F[t,t⁻¹]
abbrev Λ := LaurentPolynomial F      -- F[z,z⁻¹]

/-- `Λ ⊆ V`, `z ↦ t²`. -/
noncomputable def ι : Λ F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ))

variable {F}
noncomputable def t : V F := T 1
noncomputable def z : Λ F := T 1

/-- `(a,b) ↦ a + t b`: `V` is free over `Λ` on `1, t`. -/
noncomputable def ofPairFun : Λ F × Λ F →ₗ[F] V F :=
  (ι F).toLinearMap.comp (LinearMap.fst F _ _) +
  (LinearMap.mulLeft F (t (F := F))).comp ((ι F).toLinearMap.comp (LinearMap.snd F _ _))

lemma ofPair_bijective : Function.Bijective (ofPairFun (F := F)) := sorry

noncomputable def ofPair : (Λ F × Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective (ofPairFun (F := F)) ofPair_bijective

/-- The `F`-linear map of `Λ × Λ` given by a 2×2 matrix over `Λ` (columns = images of `1`, `t`). -/
noncomputable def matLin (M : Matrix (Fin 2) (Fin 2) (Λ F)) : Module.End F (Λ F × Λ F) :=
  LinearMap.prod
    (LinearMap.mulLeft F (M 0 0) ∘ₗ LinearMap.fst F _ _ + LinearMap.mulLeft F (M 0 1) ∘ₗ LinearMap.snd F _ _)
    (LinearMap.mulLeft F (M 1 0) ∘ₗ LinearMap.fst F _ _ + LinearMap.mulLeft F (M 1 1) ∘ₗ LinearMap.snd F _ _)

/-- Action of a 2×2 matrix over `Λ` as an `F`-endomorphism of `V`. -/
noncomputable def matAct (M : Matrix (Fin 2) (Fin 2) (Λ F)) : Module.End F (V F) :=
  (ofPair (F := F)).toLinearMap ∘ₗ matLin M ∘ₗ (ofPair (F := F)).symm.toLinearMap

lemma matAct_mul (M N : Matrix (Fin 2) (Fin 2) (Λ F)) : matAct (M * N) = matAct M * matAct N := sorry
lemma matAct_injective : Function.Injective (matAct (F := F)) := sorry
/-- `Λ`-linear ⇔ commutes with `z` (= multiplication by `t²`); then it is `matAct M`. -/
def IsΛLinear (S : Module.End F (V F)) : Prop := S * LinearMap.mulLeft F (ι F z) = LinearMap.mulLeft F (ι F z) * S
lemma isΛLinear_iff (S : Module.End F (V F)) : IsΛLinear S ↔ ∃ M, S = matAct M := sorry
lemma matAct_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Λ F)) :
    Function.Bijective (matAct M) ↔ IsUnit M.det := sorry   -- det ∈ Λ* (units of Laurent ring)
/-- units of `Λ`: `λ z^n`. -/
lemma isUnit_iff (f : Λ F) : IsUnit f ↔ ∃ (c : F) (n : ℤ), c ≠ 0 ∧ f = C c * T n := sorry
/-- units of `V` (domain with units `λ t^n`). -/
instance : IsDomain (V F) := inferInstance

/-- parameters -/
structure Params (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu1' : u ≠ -1

variable (P : Params F)
/-- `m = u - 1`. -/
def Params.m : F := P.u - 1
noncomputable def Params.p : Λ F := 1 + C (2*P.u - 1) * z + C (P.u^2) * z^2
noncomputable def Params.r : Λ F := C P.m + C (P.u^2) * z
noncomputable def Params.s : Λ F := 1 - C (P.u^2) * z
noncomputable def Params.w : Λ F := C (P.u^2) * z - C (P.m^2)
noncomputable def Params.q : Λ F := 2 + z * P.w

/-- Matrix (3.2). -/
noncomputable def Params.Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![P.p, -(z * P.r); P.r, P.s]
/-- `J`, matrix of multiplication by `t`. -/
noncomputable def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, z; 1, 0]
lemma matAct_J : matAct (Jmat (F := F)) = LinearMap.mulLeft F (t (F := F)) := sorry
lemma matAct_scalar (γ : Λ F) : matAct (Matrix.scalar (Fin 2) γ) = LinearMap.mulLeft F (ι F γ) := sorry

/-- the automorphism `A`. -/
noncomputable def Params.A : Module.End F (V F) := matAct P.Amat

lemma Params.det_A : P.Amat.det = 1 := sorry                                  -- 3.1(a)
lemma Params.p_add_s : P.p + P.s = P.q := sorry                                -- 3.1(a)
noncomputable def Params.Aunit : (Module.End F (V F))ˣ :=
  ⟨P.A, matAct (P.Amat⁻¹), sorry, sorry⟩                                      -- A ∈ GL(V)
lemma Params.A_add_inv : P.A + matAct (P.Amat⁻¹) = LinearMap.mulLeft F (ι F P.q) := sorry  -- 3.1(b)
lemma Params.A_sub_one_sq :
    (P.A - 1)^2 = LinearMap.mulLeft F (ι F (z * P.w)) * P.A := sorry           -- 3.1(b)
lemma Params.t_conj : LinearMap.mulLeft F (t (F := F)) * P.A = (P.Aunit⁻¹ : (Module.End F (V F))ˣ) * LinearMap.mulLeft F (t (F := F)) := sorry -- 3.1(c)

/-! ## §4  A triangular basis -/

/-- `c = -m/u`. -/
noncomputable def Params.c : F := -P.m / P.u
/-- `W_n = (A - id)^n V`. -/
noncomputable def Params.W (n : ℕ) : Submodule F (V F) := LinearMap.range ((P.A - 1)^n)
noncomputable def Params.h : V F := t - C (P.c^2) * T (-1)

/-- Lemma 4.1. -/
lemma Params.W_even (k : ℕ) :
    P.W (2*k) = LinearMap.range (LinearMap.mulLeft F (ι F P.w ^ k)) := sorry
lemma Params.W_odd (k : ℕ) :
    P.W (2*k+1) = LinearMap.range (LinearMap.mulLeft F (ι F P.w ^ k * (t - C P.c))) := sorry

/-- basis (4.2), 0-indexed: `e (2k) = h^k`, `e (2k+1) = h^k (t-c)`. -/
noncomputable def Params.e (n : ℕ) : V F :=
  if n % 2 = 0 then P.h ^ (n/2) else P.h ^ (n/2) * (t - C P.c)

/-- Proposition 4.2 -/
theorem Params.basis_exists : ∃ b : Module.Basis ℕ F (V F), (∀ n, b n = P.e n) := sorry
noncomputable def Params.basis : Module.Basis ℕ F (V F) := P.basis_exists.choose

theorem Params.W_span (n : ℕ) : P.W n = Submodule.span F (P.basis '' {j | n ≤ j}) := sorry
theorem Params.A_LT : IsLT (transport P.basis P.A) := sorry
theorem Params.t_lowerTri : IsLowerTri (transport P.basis (LinearMap.mulLeft F (t (F := F)))) := sorry
theorem Params.A_per : IsPer4 (transport P.basis P.A) := sorry
theorem Params.t_per : IsPer4 (transport P.basis (LinearMap.mulLeft F (t (F := F)))) := sorry
/-- (4.3) -/
theorem Params.t_e_even (k : ℕ) : t * P.e (2*k) = C P.c * P.e (2*k) + P.e (2*k+1) := sorry
theorem Params.t_e_odd (k : ℕ) :
    t * P.e (2*k+1) = -C P.c * P.e (2*k+1) + C P.c * P.e (2*k+2) + P.e (2*k+3) := sorry

/-! ## §5  Linearity of conjugating maps -/

/-- Lemma 5.1 -/
theorem Params.lambda_linear (S : Module.End F (V F)) (hS : S * P.A = (P.Aunit⁻¹ : (Module.End F (V F))ˣ) * S) :
    IsΛLinear S := sorry

/-! ## §6  Matrices over Λ -/

/-- Lemma 6.1 -/
theorem Params.commute_form (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * P.Amat = P.Amat * T') :
    ∃ α β : Λ F, T' = Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat := sorry

theorem Params.det_form (α β : Λ F) :
    (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat).det = α^2 + P.q*α*β + β^2 := sorry  -- (6.1)

/-- `ord γ` = smallest exponent (`⊤` for 0); `deg` largest. -/
noncomputable def ord (f : Λ F) : WithTop ℤ := (f.coeff).support.min
noncomputable def deg (f : Λ F) : WithBot ℤ := (f.coeff).support.max
lemma ord_mul (f g : Λ F) (hf : f ≠ 0) (hg : g ≠ 0) : ord (f*g) = ord f + ord g := sorry
lemma deg_mul (f g : Λ F) (hf : f ≠ 0) (hg : g ≠ 0) : deg (f*g) = deg f + deg g := sorry

/-- Lemma 6.2 -/
theorem Params.ord_det (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + P.q*α*β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry

/-- Proposition 6.3 -/
theorem Params.unit_form (α β : Λ F)
    (hdet : IsUnit (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat).det) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat =
        Matrix.scalar (Fin 2) (C l * T j) * P.Amat ^ i := sorry

/-! ## §7  Main results -/

/-- Proposition 7.1 -/
theorem Params.conj_form (S : (Module.End F (V F))ˣ) (hS : (S : Module.End F (V F)) * P.A * (S⁻¹ : (Module.End F (V F))ˣ) = (P.Aunit⁻¹ : (Module.End F (V F))ˣ)) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) =
        LinearMap.mulLeft F (ι F (C l * T j)) * ((P.Aunit ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) * LinearMap.mulLeft F t
      ∧ (S : Module.End F (V F))^2 = LinearMap.mulLeft F (C l ^ 2 * T (4*j+2)) := sorry

theorem Params.sq_ne_one (S : (Module.End F (V F))ˣ) (hS : (S : Module.End F (V F)) * P.A * (S⁻¹ : (Module.End F (V F))ˣ) = (P.Aunit⁻¹ : (Module.End F (V F))ˣ)) :
    (S : Module.End F (V F))^2 ≠ 1 := sorry

end Construction

/-- **Theorem 1.1.** (`4 ≤ |F|` ⇒ some `u ∉ {0,±1}`; finite-field case: `Fintype.card F ≥ 4`.) -/
theorem main (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : (Module.End F (ℕ →₀ F))ˣ,
      IsLT (A : Module.End F (ℕ →₀ F)) ∧ IsLowerTri (P : Module.End F (ℕ →₀ F)) ∧
      IsPer4 (A : Module.End F (ℕ →₀ F)) ∧ IsPer4 (P : Module.End F (ℕ →₀ F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : (Module.End F (ℕ →₀ F))ˣ, S₁^2 = 1 ∧ S₂^2 = 1 ∧ A = S₁ * S₂ := sorry

end TwoInvolutions
