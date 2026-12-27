import Mathlib
open LaurentPolynomial Finsupp

noncomputable section
namespace TwoInvolutions
variable {F : Type*} [Field F]

/-- V = F[t,t⁻¹] -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
/-- z = t² -/
def z : V F := T 2
/-- Λ = F[z,z⁻¹] ⊆ V -/
def Lam (F : Type*) [Field F] : Subalgebra F (V F) := Algebra.adjoin F {T 2, T (-2)}

/-- Parameters: u ∉ {0,1,-1}, m = u-1. -/
structure Params (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu2 : u ≠ -1
def Params.m (π : Params F) : F := π.u - 1
/-- (3.1) -/
def Params.p (π : Params F) : V F := 1 + C (2*π.u-1) * z + C (π.u^2) * z^2
def Params.r (π : Params F) : V F := C π.m + C (π.u^2) * z
def Params.s (π : Params F) : V F := 1 - C (π.u^2) * z
/-- (3.3) -/
def Params.w (π : Params F) : V F := C (π.u^2) * z - C (π.m^2)
def Params.q (π : Params F) : V F := 2 + z * π.w
/-- c = -m/u, h = t - c² t⁻¹ -/
def Params.c (π : Params F) : F := -π.m / π.u
def Params.h (π : Params F) : V F := T 1 - C (π.c^2) * T (-1)

/-- A on monomials: t^(2k) ↦ z^k (p + t r),  t^(2k+1) ↦ z^k(-z r + t s)  (this is the Λ-linear map (3.2)). -/
def Params.Amon (π : Params F) (n : ℤ) : V F :=
  T (2 * (n / 2)) * (if n % 2 = 0 then π.p + T 1 * π.r else -(z * π.r) + T 1 * π.s)
def Params.A (π : Params F) : V F →ₗ[F] V F :=
  (AddMonoidAlgebra.basis ℤ F).constr F π.Amon

/-- multiplication by g -/
def mulV (g : V F) : V F →ₗ[F] V F := LinearMap.mulLeft F g

variable (π : Params F)

lemma A_mul_Lam (γ : V F) (hγ : γ ∈ Lam F) (f : V F) : π.A (γ * f) = γ * π.A f := sorry
lemma A_one : π.A 1 = π.p + T 1 * π.r := sorry
lemma A_t : π.A (T 1) = -(z * π.r) + T 1 * π.s := sorry

/-- Lemma 3.1 -/
lemma A_det_one : π.p * π.s + z * π.r ^ 2 = 1 := sorry
lemma p_add_s : π.p + π.s = π.q := sorry
/-- A is invertible, with explicit inverse q - A -/
def Params.Ainv : V F →ₗ[F] V F := mulV π.q - π.A
lemma A_mul_Ainv : π.A * π.Ainv = 1 := sorry
lemma Ainv_mul_A : π.Ainv * π.A = 1 := sorry
def Params.Aeq : V F ≃ₗ[F] V F := LinearEquiv.ofLinearMap π.A π.Ainv (A_mul_Ainv π) (Ainv_mul_A π)
lemma A_sq_sub : (π.A - 1)^2 = mulV (z * π.w) * π.A := sorry
/-- t A t⁻¹ = A⁻¹ -/
lemma t_conj : mulV (T 1) * π.A = π.Ainv * mulV (T 1) := sorry

/-- W_n = (A - id)^n (V) -/
def Params.W (n : ℕ) : Submodule F (V F) := LinearMap.range ((π.A - 1)^n)
lemma W_even (k : ℕ) : π.W (2*k) = ((Ideal.span {π.w ^ k} : Ideal (V F)).restrictScalars F) := sorry
lemma W_odd (k : ℕ) : π.W (2*k+1) = ((Ideal.span {π.w ^ k * (T 1 - C π.c)} : Ideal (V F)).restrictScalars F) := sorry

/-- basis e_{2k+1}=hᵏ, e_{2k+2}=hᵏ(t-c)  (0-indexed here: e 2k = hᵏ, e (2k+1) = hᵏ(t-c)) -/
def Params.e (n : ℕ) : V F := π.h ^ (n/2) * (if n % 2 = 0 then 1 else T 1 - C π.c)
/-- Lemma 2.1 (generic filtration lemma) -/
lemma filtration_basis {ι V : Type*} [AddCommGroup V] [Module F V] (X : ℕ → Submodule F V)
    (hX : Antitone X) (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry
/-- Prop 4.2 -/
lemma e_basis : ∃ b : Module.Basis ℕ F (V F), ∀ n, b n = π.e n := sorry
lemma W_span (n : ℕ) : π.W n = Submodule.span F (π.e '' {j | n ≤ j}) := sorry
lemma t_e_even (k : ℕ) : T 1 * π.e (2*k) = C π.c * π.e (2*k) + π.e (2*k+1) := sorry
lemma t_e_odd (k : ℕ) : T 1 * π.e (2*k+1) = -C π.c * π.e (2*k+1) + C π.c * π.e (2*k+2) + π.e (2*k+3) := sorry
lemma h_sq_e (n : ℕ) : π.h ^ 2 * π.e n = π.e (n+4) := sorry

/-- Lemma 5.1 -/
lemma Lam_linear_of_conj (S : V F →ₗ[F] V F) (hS : S * π.A = π.Ainv * S) :
    S * mulV z = mulV z * S := sorry

/-- Section 6: 2×2 matrices over Λ.  We model Λ abstractly as `LaurentPolynomial F` in the variable z
 (`zΛ = T 1`); `emb : Λ →ₐ V`, `T n ↦ T (2n)` identifies it with `Lam F`. -/
abbrev ΛL (F : Type*) [Field F] := LaurentPolynomial F
def Params.pL (π : Params F) : ΛL F := 1 + C (2*π.u-1) * T 1 + C (π.u^2) * T 1 ^ 2
def Params.rL (π : Params F) : ΛL F := C π.m + C (π.u^2) * T 1
def Params.sL (π : Params F) : ΛL F := 1 - C (π.u^2) * T 1
def Params.wL (π : Params F) : ΛL F := C (π.u^2) * T 1 - C (π.m^2)
def Params.qL (π : Params F) : ΛL F := 2 + T 1 * π.wL
def Params.Amat (π : Params F) : Matrix (Fin 2) (Fin 2) (ΛL F) :=
  !![π.pL, -(T 1 * π.rL); π.rL, π.sL]
/-- the matrix of multiplication by t -/
def Jmat : Matrix (Fin 2) (Fin 2) (ΛL F) := !![0, T 1; 1, 0]
lemma Amat_det : π.Amat.det = 1 := sorry
lemma J_conj : Jmat * π.Amat = π.Amat⁻¹ * Jmat := sorry
/-- Lemma 6.1 -/
lemma comm_Amat (M : Matrix (Fin 2) (Fin 2) (ΛL F)) (h : M * π.Amat = π.Amat * M) :
    ∃ α β : ΛL F, M = Matrix.scalar (Fin 2) α + β • π.Amat := sorry
/-- (6.1) -/
lemma det_comb (α β : ΛL F) :
    (Matrix.scalar (Fin 2) α + β • π.Amat).det = α^2 + π.qL * α * β + β^2 := sorry
/-- order of a Laurent polynomial: smallest exponent in support (`⊤` for 0) -/
def ordL (f : ΛL F) : WithTop ℤ := ((AddMonoidAlgebra.coeffEquiv f).support.min : WithTop ℤ)
/-- Lemma 6.2 -/
lemma ord_det (α β : ΛL F) (hβ : β ≠ 0) :
    ordL (α^2 + π.qL * α * β + β^2) = min (2 * ordL (α + β)) (2 * ordL β + 1) := sorry
/-- Prop 6.3 -/
lemma unit_comb (α β : ΛL F) (hdet : IsUnit (α^2 + π.qL * α * β + β^2)) :
    ∃ (l : Fˣ) (j i : ℤ), Matrix.scalar (Fin 2) α + β • π.Amat =
      (C (l:F) * T j : ΛL F) • (π.Amat ^ i) := sorry

/-- Prop 7.1 -/
theorem conj_form (S : V F ≃ₗ[F] V F) (hS : S.toLinearMap * π.A = π.Ainv * S.toLinearMap) :
    ∃ (l : Fˣ) (j i : ℤ), (S : V F →ₗ[F] V F) =
      mulV (C (l:F) * T (2*j)) * ((π.Aeq ^ i : V F ≃ₗ[F] V F) : V F →ₗ[F] V F) * mulV (T 1) := sorry
theorem conj_sq_ne (S : V F ≃ₗ[F] V F) (hS : S.toLinearMap * π.A = π.Ainv * S.toLinearMap) :
    S * S ≠ 1 := sorry

/-! ### Theorem 1.1 -/
/-- matrix entry of an endomorphism of ℕ →₀ F (column-finite matrices) -/
def entry (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) (i j : ℕ) : F := φ (single j 1) i
def IsLowerUni (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) : Prop :=
  ∀ i j, (i < j → entry φ i j = 0) ∧ (i = j → entry φ i j = 1)
def IsLower (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) : Prop := ∀ i j, i < j → entry φ i j = 0
def Periodic4 (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) : Prop :=
  ∀ i j, entry φ (i+4) (j+4) = entry φ i j

theorem main (hF : 4 ≤ Nat.card F) :
    ∃ A P : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F),
      IsLowerUni A.toLinearMap ∧ IsLower P.toLinearMap ∧
      P * A * P⁻¹ = A⁻¹ ∧
      (¬ ∃ a b : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F), a * a = 1 ∧ b * b = 1 ∧ A = a * b) ∧
      Periodic4 A.toLinearMap ∧ Periodic4 P.toLinearMap := sorry
end TwoInvolutions
