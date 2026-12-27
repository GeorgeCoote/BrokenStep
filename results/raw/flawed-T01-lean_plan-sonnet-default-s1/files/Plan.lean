import Mathlib
open LaurentPolynomial

namespace TwoInvolutions
variable {F : Type*} [Field F]

/-- V = F[t,t⁻¹] -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
noncomputable abbrev t : V F := T 1
noncomputable abbrev z : V F := T 2

/-- Standing hypotheses on the parameter u. -/
structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  hm1 : u ≠ -1

variable (π : Param F)
namespace Param
def m : F := π.u - 1
lemma m_ne : π.m ≠ 0 := sub_ne_zero.2 π.h1
/-- existence of u when |F| ≥ 4 -/
theorem exists_param (h : 4 ≤ Nat.card F) : Nonempty (Param F) := sorry

section Poly
variable {R : Type*} [CommRing R] [Algebra F R]
/-- the polynomials (3.1), (3.3) in an arbitrary variable x (x = z in V, x = T 1 in Λ) -/
def pp (x : R) : R := 1 + algebraMap F R (2*π.u-1) * x + algebraMap F R (π.u^2) * x^2
def rr (x : R) : R := algebraMap F R π.m + algebraMap F R (π.u^2) * x
def ss (x : R) : R := 1 - algebraMap F R (π.u^2) * x
def ww (x : R) : R := algebraMap F R (π.u^2) * x - algebraMap F R (π.m^2)
def qq (x : R) : R := 2 + x * π.ww x
end Poly
noncomputable abbrev p : V F := π.pp z
noncomputable abbrev r : V F := π.rr z
noncomputable abbrev s : V F := π.ss z
noncomputable abbrev w : V F := π.ww z
noncomputable abbrev q : V F := π.qq z
noncomputable def c : F := -π.m / π.u
/-- h = t - c² t⁻¹ -/
noncomputable def h : V F := t - C (π.c^2) * T (-1)

/-- Λ-linear endomorphisms: those commuting with z (Λ = F[z,z⁻¹] ⊆ V). -/
def LambdaLinear (S : V F →ₗ[F] V F) : Prop := ∀ v, S (z * v) = z * S v

/-- Existence (and uniqueness) of the Λ-linear map with the prescribed values on 1 and t
(V is Λ-free on 1, t).  A is then defined by choice. -/
lemma A_exists : ∃! A : Module.End F (V F), LambdaLinear A ∧
    A 1 = π.p + t * π.r ∧ A t = -(z * π.r) + t * π.s := sorry
noncomputable def A : Module.End F (V F) := (π.A_exists).choose

abbrev GLV (F : Type*) [Field F] := (Module.End F (V F))ˣ

/-- multiplication by g, as an F-linear endomorphism -/
noncomputable def mul (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

lemma A_one : π.A 1 = π.p + t * π.r := sorry
lemma A_t : π.A t = -(z * π.r) + t * π.s := sorry
lemma A_lambdaLinear : LambdaLinear π.A := sorry
/-- Lemma 3.1(a),(b): det = 1, so A² - qA + 1 = 0 (Cayley–Hamilton on the 2×2 matrix) -/
lemma A_sq : π.A * π.A - mul π.q * π.A + 1 = 0 := sorry
lemma A_sub_one_sq : (π.A - 1)^2 = mul (z * π.w) * π.A := sorry
/-- A as a unit, with inverse q - A. -/
noncomputable def Aunit : GLV F :=
  ⟨π.A, mul π.q - π.A, by sorry, by sorry⟩
noncomputable def tunit : GLV F :=
  ⟨mul t, mul (T (-1)), by sorry, by sorry⟩
/-- Lemma 3.1(c) -/
lemma t_conj : tunit * π.Aunit * tunit⁻¹ = π.Aunit⁻¹ := sorry

/-! ### Section 4: triangular basis -/
/-- W_n = (A - id)^n V -/
noncomputable def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((π.A - 1)^n)
lemma W_even (k : ℕ) : π.W (2*k) = Submodule.span F {x | ∃ y, x = π.w^k * y} := sorry
lemma W_odd (k : ℕ) : π.W (2*k+1) =
    Submodule.span F {x | ∃ y, x = π.w^k * (t - C π.c) * y} := sorry
/-- e_{2k+1}=h^k, e_{2k+2}=h^k(t-c) (0-indexed: e 2k = h^k, e (2k+1) = h^k (t-c)). -/
noncomputable def e (n : ℕ) : V F :=
  if n % 2 = 0 then π.h^(n/2) else π.h^(n/2) * (t - C π.c)
/-- Prop 4.2 : the e_n form a basis -/
theorem exists_basis : ∃ b : Module.Basis ℕ F (V F), ∀ n, b n = π.e n := sorry
/-- Lemma 2.1 (abstract filtration lemma) -/
lemma filtration_basis {X : ℕ → Submodule F (V F)} (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1))
    (hspan : Submodule.span F (Set.range e) = ⊤) :
    ∃ b : Module.Basis ℕ F (V F), (∀ n, b n = e n) ∧
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j}) := sorry

/-- matrix of an endomorphism in a ℕ-indexed basis (column j = coordinates of f (b j)) -/
noncomputable def mat (b : Module.Basis ℕ F (V F)) (f : Module.End F (V F)) : Matrix ℕ ℕ F :=
  fun i j => b.repr (f (b j)) i

/-- lower triangular / 4-periodic matrices indexed by ℕ -/
def LowerTri (M : Matrix ℕ ℕ F) : Prop := ∀ i j, i < j → M i j = 0
def UniTri (M : Matrix ℕ ℕ F) : Prop := LowerTri M ∧ ∀ i, M i i = 1
def Periodic4 (M : Matrix ℕ ℕ F) : Prop := ∀ i j, M (i+4) (j+4) = M i j

theorem matrix_A (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = π.e n) :
    UniTri (Param.mat b π.A) ∧ Periodic4 (Param.mat b π.A) := sorry
theorem matrix_t (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = π.e n) :
    LowerTri (Param.mat b (mul t)) ∧ Periodic4 (Param.mat b (mul t)) := sorry
/-- (4.3): t e_{2k+1} = c e_{2k+1} + e_{2k+2}, etc. -/
lemma t_mul_e_even (k : ℕ) : t * π.e (2*k) = C π.c * π.e (2*k) + π.e (2*k+1) := sorry
lemma t_mul_e_odd (k : ℕ) : t * π.e (2*k+1) =
    -C π.c * π.e (2*k+1) + C π.c * π.e (2*k+2) + π.e (2*k+3) := sorry

/-! ### Section 5 -/
theorem lambdaLinear_of_conj (S : Module.End F (V F)) (hS : S * π.A = (π.Aunit⁻¹ : GLV F) * S) :
    LambdaLinear S := sorry

/-! ### Section 6: 2×2 matrices over Λ.  Λ = LaurentPolynomial F in the variable z. -/
/-- Λ as an abstract ring -/
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F
/-- the matrix of A over Λ -/
noncomputable def Amat : Matrix (Fin 2) (Fin 2) (Λ F) :=
  !![π.pp (T 1), -(T 1 * π.rr (T 1)); π.rr (T 1), π.ss (T 1)]   -- here T 1 plays the role of z
lemma commute_Amat (Tm : Matrix (Fin 2) (Fin 2) (Λ F)) (h : Tm * π.Amat = π.Amat * Tm) :
    ∃ α β : Λ F, Tm = α • 1 + β • π.Amat := sorry
lemma det_comb (α β : Λ F) : (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat).det
    = α^2 + π.qq (T 1) * α * β + β^2 := sorry
/-- Lemma 6.2 uses this order -/
noncomputable def ord (f : Λ F) : WithTop ℤ := f.coeff.support.inf (fun n => (n : WithTop ℤ))
lemma ord_quadratic (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + π.qq (T 1) * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
/-- Prop 6.3 -/
theorem unit_comb (α β : Λ F)
    (hdet : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat).det) :
    ∃ (l : Fˣ) (j i : ℤ), α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat
      = (C (l : F) * T j) • (π.Amat ^ i) := sorry

/-! ### Section 7 -/
theorem conj_classification (S : GLV F) (hS : S * π.Aunit * S⁻¹ = π.Aunit⁻¹) :
    ∃ (l : Fˣ) (j i : ℤ), (S : Module.End F (V F)) =
      mul (C (l : F) * T (2*j)) * ((π.Aunit ^ i : GLV F) : Module.End F (V F)) * mul t := sorry
theorem sq_conj (S : GLV F) (hS : S * π.Aunit * S⁻¹ = π.Aunit⁻¹) :
    ∃ (l : Fˣ) (j : ℤ), (S : Module.End F (V F)) * (S : Module.End F (V F)) = mul (C ((l:F)^2) * T (4*j+2)) := sorry
theorem not_involution (S : GLV F) (hS : S * π.Aunit * S⁻¹ = π.Aunit⁻¹) : S * S ≠ 1 := sorry
theorem not_prod_two_involutions :
    ¬ ∃ S₁ S₂ : GLV F, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ S₁ * S₂ = π.Aunit := sorry

end Param

/-- Theorem 1.1 (matrix form: GL_cf(F) ≅ (Module.End F V)ˣ via `mat b`) -/
theorem main (F : Type*) [Field F] (hF : 4 ≤ Nat.card F) :
    ∃ (b : Module.Basis ℕ F (LaurentPolynomial F)) (A P : (Module.End F (LaurentPolynomial F))ˣ),
      Param.UniTri (Param.mat b (A : Module.End F _)) ∧
      Param.LowerTri (Param.mat b (P : Module.End F _)) ∧
      Param.Periodic4 (Param.mat b (A : Module.End F _)) ∧
      Param.Periodic4 (Param.mat b (P : Module.End F _)) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : (Module.End F (LaurentPolynomial F))ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ S₁ * S₂ = A := sorry

end TwoInvolutions
