import Mathlib
open LaurentPolynomial
noncomputable section
namespace Nhan
variable (F : Type*) [Field F]

abbrev V := LaurentPolynomial F
abbrev Λ := LaurentPolynomial F

/-- `z ↦ t²` -/
def ι : Λ F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ))

lemma ι_T (n : ℤ) : ι F (T n) = T (2*n) := by sorry

/-- evenodd decomposition V = Λ ⊕ tΛ -/
def decomp : (Λ F × Λ F) ≃ₗ[F] V F := sorry
lemma decomp_apply (a b : Λ F) : decomp F (a, b) = ι F a + T 1 * ι F b := sorry

/-- `S` is Λ-linear -/
def IsΛLin (S : V F →ₗ[F] V F) : Prop := ∀ f, S (T 2 * f) = T 2 * S f

structure Params where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu2 : u ≠ -1

namespace Params
variable {F} (P : Params F)
def m : F := P.u - 1
def c : F := -P.m / P.u
def p : Λ F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 2
def r : Λ F := C P.m + C (P.u^2) * T 1
def s : Λ F := 1 - C (P.u^2) * T 1
def w : Λ F := C (P.u^2) * T 1 - C (P.m^2)
def q : Λ F := 2 + T 1 * P.w

/-- Λ-matrix of A -/
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![P.p, -(T 1 * P.r); P.r, P.s]
/-- Matrix of multiplication by t -/
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- the F-linear action of a 2×2 Λ-matrix on V via `decomp` -/
def act (M : Matrix (Fin 2) (Fin 2) (Λ F)) : V F →ₗ[F] V F :=
  (decomp F).toLinearMap ∘ₗ
   { toFun := fun x => (M 0 0 * x.1 + M 0 1 * x.2, M 1 0 * x.1 + M 1 1 * x.2)
     map_add' := by intros; refine Prod.ext ?_ ?_ <;> simp [mul_add] <;> abel
     map_smul' := by intros; refine Prod.ext ?_ ?_ <;> simp [mul_smul_comm] } ∘ₗ (decomp F).symm.toLinearMap

def Aend : V F →ₗ[F] V F := act P.Amat

lemma Aend_one : P.Aend 1 = ι F P.p + T 1 * ι F P.r := sorry
lemma Aend_t : P.Aend (T 1) = -(T 2 * ι F P.r) + T 1 * ι F P.s := sorry

lemma det_A : P.Amat.det = 1 := sorry
lemma p_add_s : P.p + P.s = P.q := sorry
/-- inverse of A, given by the adjugate matrix -/
def Ainv : V F →ₗ[F] V F := act P.Amat.adjugate
lemma A_mul_Ainv : P.Aend * P.Ainv = 1 ∧ P.Ainv * P.Aend = 1 := sorry
/-- A as a unit of `End_F V` -/
def Aunit : (Module.End F (V F))ˣ := ⟨P.Aend, P.Ainv, P.A_mul_Ainv.1, P.A_mul_Ainv.2⟩
lemma A_add_Ainv : P.Aend + P.Ainv = LinearMap.mulLeft F (ι F P.q) := sorry
lemma A_sub_one_sq : (P.Aend - 1) ^ 2 = LinearMap.mulLeft F (T 2 * ι F P.w) * P.Aend := sorry
/-- Lemma 3.1(c) -/
lemma t_conj : (LinearMap.mulLeft F (T 1 : V F)) * P.Aend = P.Ainv * LinearMap.mulLeft F (T 1) := sorry

/-- W_n = (A-1)^n V -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((P.Aend - 1) ^ n)
def h : V F := T 1 - C (P.c^2) * T (-1)
lemma w_eq : ι F P.w = C (P.u^2) * T 1 * P.h := sorry
lemma W_even (k : ℕ) : P.W (2*k) = Submodule.span F {x | ∃ v, x = P.h^k * v} := sorry -- = h^k V (as ideal: `Ideal.span {h^k}` restricted)
lemma W_odd (k : ℕ) : P.W (2*k+1) = (Ideal.span {P.h^k * (T 1 - C P.c)} : Ideal (V F)).restrictScalars F := sorry

/-- e_n, n ≥ 1, indexed by ℕ (e 0 = e_1) -/
def e : ℕ → V F
  | n => if n % 2 = 0 then P.h^(n/2) else P.h^(n/2) * (T 1 - C P.c)

/-- Prop 4.2 -/
lemma e_basis : ∃ b : Module.Basis ℕ F (V F), ∀ n, b n = P.e n := sorry

/-- Prop 4.2: matrices w.r.t. the basis `eb` are lower unitriangular / lower triangular and 4-periodic -/
def eb : Module.Basis ℕ F (V F) := (P.e_basis).choose
def matOf (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F := fun i j => P.eb.repr (φ (P.eb j)) i
lemma A_lowerUnitri : ∀ i j, i < j → P.matOf P.Aend i j = 0 := sorry
lemma A_diag : ∀ i, P.matOf P.Aend i i = 1 := sorry
lemma t_lower : ∀ i j, i < j → P.matOf (LinearMap.mulLeft F (T 1)) i j = 0 := sorry
lemma A_periodic : ∀ i j, P.matOf P.Aend (i+4) (j+4) = P.matOf P.Aend i j := sorry
lemma t_periodic : ∀ i j, P.matOf (LinearMap.mulLeft F (T 1)) (i+4) (j+4) = P.matOf (LinearMap.mulLeft F (T 1)) i j := sorry
lemma t_formulas (k : ℕ) :
  T 1 * P.e (2*k) = C P.c * P.e (2*k) + P.e (2*k+1) ∧
  T 1 * P.e (2*k+1) = -C P.c * P.e (2*k+1) + C P.c * P.e (2*k+2) + P.e (2*k+3) := sorry

/-! ### Section 5 -/
lemma conj_isΛLin (S : V F →ₗ[F] V F) (hS : S * P.Aend = P.Ainv * S) : IsΛLin F S := sorry

/-! ### Section 6 : 2×2 matrices over Λ -/
lemma commute_form (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * P.Amat = P.Amat * T') :
    ∃ α β : Λ F, T' = Matrix.scalar _ α + β • P.Amat := sorry
lemma det_form (α β : Λ F) : (Matrix.scalar (Fin 2) α + β • P.Amat).det = α^2 + P.q*α*β + β^2 := sorry
/-- Lemma 6.2, with `ord` the lowest exponent (`Λ` elements as `LaurentPolynomial`) -/
def ord (f : Λ F) : WithTop ℤ := ⨅ (n : ℤ) (_ : f.coeff n ≠ 0), (n : WithTop ℤ)  -- ⊤ for f = 0
lemma ord_det (α β : Λ F) (hβ : β ≠ 0) :
  ord (α^2 + P.q*α*β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
/-- Prop 6.3 -/
lemma unit_det_form (α β : Λ F) (hdet : IsUnit (α^2 + P.q*α*β + β^2)) :
  ∃ (lam : F) (i j : ℤ), lam ≠ 0 ∧
    Matrix.scalar (Fin 2) α + β • P.Amat = C lam • (T j : Λ F) • (P.Amat ^ i) := sorry

/-! ### Section 7 -/
/-- Prop 7.1 -/
lemma conjugators (S : V F ≃ₗ[F] V F)
    (hS : (S : V F →ₗ[F] V F) * P.Aend = P.Ainv * S) :
    ∃ (lam : F) (i j : ℤ), lam ≠ 0 ∧
      (S : V F →ₗ[F] V F) = LinearMap.mulLeft F (C lam * T (2*j)) * ((P.Aunit ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) * LinearMap.mulLeft F (T 1)
            := sorry
lemma sq_ne_one (S : V F ≃ₗ[F] V F) (hS : (S : V F →ₗ[F] V F) * P.Aend = P.Ainv * S) :
    (S : V F →ₗ[F] V F) * S ≠ 1 := sorry

end Params

/-! ### Theorem 1.1 -/
def IsProdTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- GL_cf(F): invertible endomorphisms of the countable-dim space `ℕ →₀ F`
 (= invertible column-finite matrices w.r.t. the basis `Finsupp.basisSingleOne`). -/
abbrev GLcf := (Module.End F (ℕ →₀ F))ˣ
def mat (g : GLcf F) : Matrix ℕ ℕ F :=
  Matrix.of fun i j => (g : Module.End F (ℕ →₀ F)) (Finsupp.single j 1) i
def IsLT (g : GLcf F) : Prop := (∀ i j, i < j → mat F g i j = 0) ∧ ∀ i, mat F g i i = 1
def IsLowerTri (g : GLcf F) : Prop := ∀ i j, i < j → mat F g i j = 0
def IsPeriodic4 (g : GLcf F) : Prop := ∀ i j, mat F g (i+4) (j+4) = mat F g i j

theorem main (hF : 4 ≤ Nat.card F) :
  ∃ A P : GLcf F, IsLT F A ∧ IsLowerTri F P ∧ P * A * P⁻¹ = A⁻¹ ∧
    ¬ IsProdTwoInvolutions A ∧ IsPeriodic4 F A ∧ IsPeriodic4 F P := sorry
end Nhan
