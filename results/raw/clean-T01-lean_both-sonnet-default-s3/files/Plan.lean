import Mathlib
open LaurentPolynomial Matrix
noncomputable section
namespace TwoInv

/-! ## Section 2: column-finite matrices = End of a countable-dim space -/
section S2
variable (F : Type*) [Field F]
/-- GL_cf(F) := GL(F^(ℕ)); column-finite matrices ≃ End(ℕ →₀ F) -/
abbrev GLcf := (Module.End F (ℕ →₀ F))ˣ
/-- entry (i,j) (indices from 0 in Lean) of the matrix of φ -/
def entry (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i
/-- lower triangular with 1 on diagonal: φ e_j ∈ e_j + span{e_i : i>j} -/
def IsLT (φ : Module.End F (ℕ →₀ F)) : Prop :=
  (∀ i j, i < j → entry F φ i j = 0) ∧ ∀ j, entry F φ j j = 1
def IsLowerTri (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, i < j → entry F φ i j = 0
def IsProdTwoInvol (g : GLcf F) : Prop := ∃ a b : GLcf F, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- Lemma 2.1 -/
lemma filtration_basis {V : Type*} [AddCommGroup V] [Module F V] (X : ℕ → Submodule F V)
    (hX0 : X 0 = ⊤) (hmono : Antitone X) (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry
end S2

/-! ## Section 3 -/
variable (F : Type*) [Field F]
abbrev V := LaurentPolynomial F
abbrev Λ := LaurentPolynomial F      -- F[z,z⁻¹], z = T 1 ; embedded in V by z ↦ t²

def ι : Λ F →+* V F := sorry         -- T n ↦ T (2n) (e.g. via AddMonoidAlgebra.mapDomainRingHom)
lemma ι_T (n : ℤ) : ι F (T n) = (T (2*n) : V F) := sorry
instance : Module (Λ F) (V F) := Module.compHom (V F) (ι F)
/-- 1, t is a Λ-basis of V -/
def basisV : Module.Basis (Fin 2) (Λ F) (V F) := sorry
/-- matrix of a Λ-linear map in basis (1,t) (columns = images) -/
def toMat : Module.End (Λ F) (V F) ≃ₐ[Λ F] Matrix (Fin 2) (Fin 2) (Λ F) :=
  LinearMap.toMatrixAlgEquiv (basisV F)

structure Params (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hum : u ≠ -1

/-- existence of u whenever |F| ≥ 4 -/
lemma exists_params (h : 4 ≤ Nat.card F) (hF : Finite F) : Nonempty (Params F) := sorry

namespace Params
variable {F} (P : Params F)
def m : F := P.u - 1
def p : Λ F := 1 + C (2*P.u - 1) * T 1 + C (P.u^2) * T 2
def r : Λ F := C P.m + C (P.u^2) * T 1
def s : Λ F := 1 - C (P.u^2) * T 1
def w : Λ F := C (P.u^2) * T 1 - C (P.m^2)
def q : Λ F := 2 + T 1 * P.w
def c : F := - P.m / P.u
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![P.p, -(T 1 * P.r); P.r, P.s]
end Params
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- multiplication by t, as an F-linear automorphism of V -/
def tmul : (V F) ≃ₗ[F] (V F) :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft F (T 1 : V F)) (LinearMap.mulLeft F (T (-1) : V F))
    sorry sorry

namespace Params
variable {F} (P : Params F)
/-- The automorphism A: the Λ-linear map with matrix `Amat`, viewed as an F-linear automorphism -/
def Af : (V F) ≃ₗ[F] (V F) := (fun _ => sorry) P.Amat
lemma Af_mat : True := sorry  -- (A is Λ-linear and its matrix in basis (1,t) is Amat): A 1 = p + t r, A t = -z r + t s
lemma Af_one : P.Af 1 = ι F P.p + T 1 * ι F P.r := sorry
lemma Af_t : P.Af (T 1) = -(T 2 * ι F P.r) + T 1 * ι F P.s := sorry

lemma Amat_det : P.Amat.det = 1 := sorry                           -- 3.1(a)
lemma p_add_s : P.p + P.s = P.q := sorry
lemma Amat_inv_add : P.Amat⁻¹ + P.Amat = P.q • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) := sorry   -- 3.1(b) via Cayley–Hamilton
lemma Amat_sub_one_sq : (P.Amat - 1)^2 = (T 1 * P.w) • P.Amat := sorry
lemma J_conj : Jmat F * P.Amat = P.Amat⁻¹ * Jmat F := sorry
/-- 3.1(c): t A t⁻¹ = A⁻¹ in the group Aut_F(V) -/
lemma t_conj : tmul F * P.Af * (tmul F)⁻¹ = P.Af⁻¹ := sorry
lemma A_add_inv (x : V F) : P.Af x + P.Af⁻¹ x = ι F P.q * x := sorry
lemma A_sub_id_sq (x : V F) : ((P.Af - 1)^2 : Module.End F (V F)) x = ι F (T 1 * P.w) * P.Af x := sorry

/-! ## Section 4: triangular basis -/
/-- W_n = im (A - id)^n -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((P.Af : Module.End F (V F)) - 1)^n)
lemma W_even (k : ℕ) : (P.W (2*k) : Set (V F)) = {x | ∃ f, x = ι F (P.w^k) * f} := sorry          -- W_{2k} = w^k V
lemma W_odd (k : ℕ) : (P.W (2*k+1) : Set (V F)) = {x | ∃ f, x = ι F (P.w^k) * (T 1 - C P.c) * f} := sorry
/-- h = t - c² t⁻¹; 0-indexed: e (2k) = h^k, e (2k+1) = h^k (t-c)  -/
def h : V F := T 1 - C (P.c^2) * T (-1)
def e : ℕ → V F := fun n => if n % 2 = 0 then P.h^(n/2) else P.h^(n/2) * (T 1 - C P.c)

/-- Prop 4.2 (first part) -/
theorem e_basis : ∃ b : Module.Basis ℕ F (V F), ⇑b = P.e := sorry
def basisE : Module.Basis ℕ F (V F) := (P.e_basis).choose
/-- matrices (as endomorphisms of ℕ →₀ F) of A and t in the basis e -/
def Aφ : Module.End F (ℕ →₀ F) := (P.basisE.repr.toLinearMap ∘ₗ P.Af.toLinearMap ∘ₗ P.basisE.repr.symm.toLinearMap)
def Pφ : Module.End F (ℕ →₀ F) := (P.basisE.repr.toLinearMap ∘ₗ (tmul F).toLinearMap ∘ₗ P.basisE.repr.symm.toLinearMap)
theorem A_isLT : IsLT F P.Aφ := sorry
theorem P_lowerTri : IsLowerTri F P.Pφ := sorry
theorem t_rel (k : ℕ) :
    T 1 * P.e (2*k) = C P.c * P.e (2*k) + P.e (2*k+1) ∧
    T 1 * P.e (2*k+1) = -C P.c * P.e (2*k+1) + C P.c * P.e (2*k+2) + P.e (2*k+3) := sorry
theorem periodic (φ : Module.End F (ℕ →₀ F)) (hφ : φ = P.Aφ ∨ φ = P.Pφ) :
    ∀ i j, entry F φ (i+4) (j+4) = entry F φ i j := sorry

/-! ## Section 5 -/
theorem lambda_linear (S : (V F) ≃ₗ[F] (V F)) (hS : S * P.Af = P.Af⁻¹ * S) :
    ∀ x : V F, S (T 2 * x) = T 2 * S x := sorry

/-! ## Section 6 -/
def ordZ (f : Λ F) : WithTop ℤ := (AddMonoidAlgebra.coeff f).support.min
lemma commute_Amat (M : Matrix (Fin 2) (Fin 2) (Λ F)) (h : M * P.Amat = P.Amat * M) :
    ∃ α β : Λ F, M = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat := sorry       -- 6.1
lemma det_comb (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat).det = α^2 + P.q*α*β + β^2 := sorry
lemma ord_det (α β : Λ F) (hβ : β ≠ 0) :
    ordZ (α^2 + P.q*α*β + β^2) = min (2 * ordZ (α+β)) (2 * ordZ β + 1) := sorry              -- 6.2
theorem units_comb (α β : Λ F) (hdet : IsUnit (α^2 + P.q*α*β + β^2)) :
    ∃ (l : F) (j : ℤ) (i : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat = (C l * T j) • P.Amat ^ i := sorry -- 6.3

/-! ## Section 7 -/
/-- Prop 7.1 -/
theorem conj_classification (S : (V F) ≃ₗ[F] (V F)) (hS : S * P.Af = P.Af⁻¹ * S) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      ∀ x, S x = (C l * T (2*j)) * (P.Af ^ i * tmul F) x := sorry
theorem S_sq_ne_one (S : (V F) ≃ₗ[F] (V F)) (hS : S * P.Af = P.Af⁻¹ * S) : S * S ≠ 1 := sorry
end Params

/-- Theorem 1.1 (the paper writes P A P⁻¹ = A⁻¹; here P := matrix of t) -/
theorem main (F : Type*) [Field F] (h4 : 4 ≤ Nat.card F) (hfin : Finite F) :
    ∃ (A P : GLcf F), IsLT F A.1 ∧ IsLowerTri F P.1 ∧ P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProdTwoInvol F A ∧
      (∀ i j, entry F A.1 (i+4) (j+4) = entry F A.1 i j) ∧
      (∀ i j, entry F P.1 (i+4) (j+4) = entry F P.1 i j) := sorry
end TwoInv
