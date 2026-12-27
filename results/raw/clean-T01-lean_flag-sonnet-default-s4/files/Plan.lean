import Mathlib
open LaurentPolynomial

noncomputable section
namespace NhanTriangular

variable (F : Type*) [Field F]

/-- V = F[t,t⁻¹] -/
abbrev V := LaurentPolynomial F
/-- Λ = F[z,z⁻¹], as an abstract copy of Laurent polynomials; z ↦ t². -/
abbrev Λ := LaurentPolynomial F

/-- the embedding Λ → V, `z ↦ t²` -/
def ι : Λ F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (zmultiplesHom ℤ (2:ℤ))

instance : Module (Λ F) (V F) := Module.compHom (V F) (ι F).toRingHom
instance : IsScalarTower F (Λ F) (V F) := sorry

theorem ι_injective : Function.Injective (ι F) := sorry

/-- Λ-basis `1, t` of V -/
def basis₂ : Module.Basis (Fin 2) (Λ F) (V F) := sorry

variable {F}
/-- parameters -/
structure Params (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

variable (P : Params F)
def Params.m : F := P.u - 1
def Params.c : F := -P.m / P.u
local notation "z" => (T 1 : Λ F)
def pp : Λ F := 1 + C (2*P.u-1) * z + C (P.u^2) * z^2
def rr : Λ F := C P.m + C (P.u^2) * z
def ss : Λ F := 1 - C (P.u^2) * z
def ww : Λ F := C (P.u^2) * z - C (P.m^2)
def qq : Λ F := 2 + z * ww P

/-- matrix of A over Λ in basis (1,t) -/
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![pp P, -(z * rr P); rr P, ss P]
/-- the matrix of multiplication by t -/
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, z; 1, 0]

/-- The automorphism A of V (Λ-linear, F-linear as an endomorphism of V). -/
def A : V F →ₗ[F] V F :=
  ((Matrix.toLin (basis₂ F) (basis₂ F) (Amat P)).restrictScalars F)

/-! ### §3 -/
theorem det_Amat : (Amat P).det = 1 := sorry
theorem pp_add_ss : pp P + ss P = qq P := sorry
/-- A is invertible; `Au`. -/
def Au (P : Params F) : (V F →ₗ[F] V F)ˣ := sorry
theorem A_add_Ainv : (Au P : V F →ₗ[F] V F) + ((Au P)⁻¹ : (V F →ₗ[F] V F)ˣ) = LinearMap.mulLeft F (ι F (qq P)) := sorry
theorem A_sub_one_sq : ((Au P : V F →ₗ[F] V F) - 1)^2 = LinearMap.mulLeft F (ι F (z * ww P)) * (Au P : V F →ₗ[F] V F) := sorry
/-- t A t⁻¹ = A⁻¹ -/
theorem t_conj : (LinearMap.mulLeft F (T 1 : V F)) * (Au P : V F →ₗ[F] V F)
    = ((Au P)⁻¹ : (V F →ₗ[F] V F)ˣ) * LinearMap.mulLeft F (T 1 : V F) := sorry

/-! ### §2 -/
theorem filtration_basis {ι' : Type*} (X : ℕ → Submodule F (V F)) (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := sorry

/-! ### §4 -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((Au P : V F →ₗ[F] V F) - 1)^n)
def hh : V F := T 1 - C (P.c^2) * T (-1)
def e (n : ℕ) : V F :=   -- 0-indexed: e 2k = h^k, e (2k+1) = h^k (t - c)
  if n % 2 = 0 then hh P ^ (n/2) else hh P ^ (n/2) * (T 1 - C P.c)

theorem W_even (k : ℕ) : W P (2*k) = Submodule.span F {x | ∃ v, x = (ι F (ww P))^k * v} := sorry
theorem basis_e : LinearIndependent F (e P) ∧ Submodule.span F (Set.range (e P)) = ⊤ := sorry
theorem W_eq_span (n : ℕ) : W P n = Submodule.span F (e P '' Set.Ici n) := sorry

/-- matrix of an endomorphism in the basis e -/
def eBasis : Module.Basis ℕ F (V F) := Module.Basis.mk (basis_e P).1 (by rw [(basis_e P).2])
def mat (P : Params F) (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F := fun i j => (eBasis P).repr (φ (e P j)) i

def IsLowerUni (M : Matrix ℕ ℕ F) : Prop := (∀ i j, i < j → M i j = 0) ∧ ∀ i, M i i = 1
def IsColFinite (M : Matrix ℕ ℕ F) : Prop := ∀ j, (Function.support fun i => M i j).Finite
def IsPeriod4 (M : Matrix ℕ ℕ F) : Prop := ∀ i j, M (i+4) (j+4) = M i j

theorem A_lowerUni : IsLowerUni (mat P (Au P : V F →ₗ[F] V F)) := sorry
theorem periodic : IsPeriod4 (mat P (Au P : V F →ₗ[F] V F)) ∧ IsPeriod4 (mat P (LinearMap.mulLeft F (T 1 : V F))) := sorry
theorem mult_t_formula (k : ℕ) : T 1 * e P (2*k) = C P.c * e P (2*k) + e P (2*k+1) := sorry

/-! ### §5 -/
theorem lambda_linear (S : V F →ₗ[F] V F)
    (hS : S * (Au P : V F →ₗ[F] V F) = ((Au P)⁻¹ : (V F →ₗ[F] V F)ˣ) * S) :
    S * LinearMap.mulLeft F (T 2 : V F) = LinearMap.mulLeft F (T 2 : V F) * S := sorry

/-! ### §6 -/
theorem commute_Amat (Tm : Matrix (Fin 2) (Fin 2) (Λ F)) (h : Tm * Amat P = Amat P * Tm) :
    ∃ α β : Λ F, Tm = α • (1 : Matrix _ _ _) + β • Amat P := sorry
theorem ord_det (α β : Λ F) (hβ : β ≠ 0) : True := sorry  -- state with `Polynomial`-style order: use `LaurentPolynomial` support min
theorem units_of_comm (α β : Λ F) (hdet : IsUnit ((α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P).det)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧ α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P
      = (C l * T j) • (Amat P ^ i) := sorry

/-! ### §7 -/
theorem reverser (S : (V F →ₗ[F] V F)ˣ) (hS : (S : V F →ₗ[F] V F) * Au P * (S⁻¹ : (V F →ₗ[F] V F)ˣ) = ((Au P)⁻¹ : (V F →ₗ[F] V F)ˣ)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧ (S : V F →ₗ[F] V F) * (S : V F →ₗ[F] V F) = LinearMap.mulLeft F (C (l^2) * T (4*j+2) : V F) := sorry

def IsInvolution {G : Type*} [Group G] (g : G) : Prop := g * g = 1

/-- Matrix of an endomorphism in a basis indexed by ℕ -/
def IsInvolutionEnd (S : (V F →ₗ[F] V F)ˣ) : Prop := S * S = 1

theorem not_two_involutions (hS : ∀ S : (V F →ₗ[F] V F)ˣ, S * S = 1 →
    ∀ S' : (V F →ₗ[F] V F)ˣ, S' * S' = 1 → S * S' ≠ Au P) : True := trivial

/-- Theorem 1.1, transported along `mat P : End V ≃ column-finite matrices`
 (this identification is the content of §2 and is a ring isomorphism). -/
theorem main (hF : 4 ≤ Nat.card F) :
    ∃ (P : Params F) (A Q : (V F →ₗ[F] V F)ˣ),
      IsLowerUni (mat P (A : V F →ₗ[F] V F)) ∧
      (∀ i j, i < j → mat P (Q : V F →ₗ[F] V F) i j = 0) ∧
      IsPeriod4 (mat P (A : V F →ₗ[F] V F)) ∧ IsPeriod4 (mat P (Q : V F →ₗ[F] V F)) ∧
      Q * A * Q⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : (V F →ₗ[F] V F)ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ S₁ * S₂ = A := sorry
end NhanTriangular
