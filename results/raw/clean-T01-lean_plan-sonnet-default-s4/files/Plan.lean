import Mathlib
open LaurentPolynomial
noncomputable section
namespace TwoInv

/-! ## §0 Setting -/
variable {F : Type*} [Field F]

/-- Column-finite invertible matrices ≃ GL(V), V of countable dimension (Section 2). -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F

/-- Λ = F[z,z⁻¹], z = t². -/
def z : V F := T 2
def Lam (F : Type*) [Field F] : Subalgebra F (V F) := Algebra.adjoin F {(T 2 : V F), T (-2)}

/-- Parameters: u ∉ {0,1,-1}, m = u-1. -/
structure Params (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu2 : u ≠ -1

namespace Params
variable (c : Params F)
include c
def m : F := c.u - 1
/-- p, r, s, w, q as elements of V (all lie in Λ). -/
def p : V F := 1 + C (2*c.u-1) * T 2 + C (c.u^2) * T 4
def r : V F := C c.m + C (c.u^2) * T 2
def s : V F := 1 - C (c.u^2) * T 2
def w : V F := C (c.u^2) * T 2 - C (c.m^2)
def q : V F := 2 + T 2 * c.w

/-- Existence of u: needs |F| ≥ 4. -/
lemma exists_params (h : 4 ≤ Nat.card F) : Nonempty (Params F) := sorry   -- (finite or infinite F)

/-- The Λ-linear map with matrix [[p, -z r],[r, s]] : A(z^k)=z^k(p+t r), A(t z^k)=z^k(-z r+t s). -/
def A : V F →ₗ[F] V F := (c.p • (LinearMap.id : V F →ₗ[F] V F)) * 0 + sorry
-- ^ to be constructed from the F-basis (T n)_{n∈ℤ}: A(T (2k)) = T(2k)·(p + t r), A(T(2k+1)) = T(2k)·(-z r + t s);
--   (use `Finsupp.lsum` / `Basis.constr`, after transporting along V F = ℤ →₀ F). Characterised by:
lemma A_one : c.A 1 = c.p + T 1 * c.r := sorry
lemma A_t : c.A (T 1) = -(T 2 * c.r) + T 1 * c.s := sorry
def tmul : V F →ₗ[F] V F := LinearMap.mulLeft F (T 1) + 0 • c.A

/-! ## §3 -/
lemma A_commutes_z : c.A ∘ₗ LinearMap.mulLeft F (T 2) = LinearMap.mulLeft F (T 2) ∘ₗ c.A := sorry
/-- A is invertible; det = 1, A + A⁻¹ = q, (A-1)^2 = z w A -/
def Aeq : V F ≃ₗ[F] V F := LinearEquiv.ofLinearMap (c.A) (c.A) sorry sorry  -- uses c
lemma A_add_Ainv : (c.Aeq : V F →ₗ[F] V F) + c.Aeq.symm = LinearMap.mulLeft F c.q := sorry
lemma A_sq : ((c.A - LinearMap.id)^2 : V F →ₗ[F] V F) = LinearMap.mulLeft F (T 2 * c.w) * c.A := sorry
/-- tAt⁻¹ = A⁻¹ -/
lemma t_conj : c.tmul * c.A = (c.Aeq.symm : V F →ₗ[F] V F) * c.tmul := sorry

/-! ## §4 Triangular basis -/
def cc : F := -c.m / c.u
def h : V F := T 1 - C (c.cc^2) * T (-1)
def e : ℕ → V F  -- indexed from 0: e 2k = h^k, e (2k+1) = h^k (t - c)
  | n => if n % 2 = 0 then c.h ^ (n/2) else c.h ^ (n/2) * (T 1 - C c.cc)

/-- W_n = im (A - 1)^n -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((c.A - LinearMap.id)^n)

lemma W_even (k : ℕ) : c.W (2*k) = Submodule.map (LinearMap.mulLeft F (c.w^k)) ⊤ := sorry
lemma W_odd (k : ℕ) : c.W (2*k+1) =
    Submodule.map (LinearMap.mulLeft F (c.w^k * (T 1 - C c.cc))) ⊤ := sorry

/-- Lemma 2.1 (general filtration lemma) -/
lemma filtration_basis {ι : Type*} (X : ℕ → Submodule F (V F)) (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-- Prop 4.2: (e n) is a basis, W n = span{e j | j ≥ n}, matrices of A and t lower unitriangular /
lower triangular and 4-periodic. -/
def basisE : Module.Basis ℕ F (V F) := Module.Basis.mk (v := c.e) sorry sorry
lemma basisE_coe : ⇑c.basisE = c.e := sorry
/-- matrix (0-indexed), lower triangular -/
def matOf (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F := fun i j => c.basisE.repr (φ (c.basisE j)) i
lemma A_lowerUnitri (i j : ℕ) : (i < j → c.matOf c.A i j = 0) ∧ (i = j → c.matOf c.A i j = 1) := sorry
lemma t_lower (i j : ℕ) (h : i < j) : c.matOf c.tmul i j = 0 := sorry
lemma A_periodic (i j : ℕ) : c.matOf c.A (i+4) (j+4) = c.matOf c.A i j := sorry
lemma t_periodic (i j : ℕ) : c.matOf c.tmul (i+4) (j+4) = c.matOf c.tmul i j := sorry
-- (proof: h² ∈ Λ, h² e_j = e_{j+4}, A and t commute with h²... note t commutes with h² as V commutative)

/-! ## §5 -/
lemma linear_of_conj (S : V F →ₗ[F] V F) (hS : S * c.A = (c.Aeq.symm : V F →ₗ[F] V F) * S) :
    S * LinearMap.mulLeft F (T 2) = LinearMap.mulLeft F (T 2) * S := sorry
-- steps: D = S z - z S; D z = (c² - z) D; D(V) ⊆ ⋂ (c²-z)^n V = 0 via t-span δ.

/-! ## §6  2×2 matrices over Λ -/
abbrev L (F : Type*) [Field F] := Lam F          -- Λ
/-- A as 2×2 matrix over Λ ≅ F[X, X⁻¹] -/
def Amat (c : Params F) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) := sorry  -- !![p, -X r; r, s] with z ↦ X
lemma comm_Amat (Tm : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) (h : Tm * c.Amat = c.Amat * Tm) :
    ∃ α β : LaurentPolynomial F, Tm = α • 1 + β • c.Amat := sorry   -- Lemma 6.1

/-- order of a Laurent polynomial: use `LaurentPolynomial.degree`/ `order` via
    `Polynomial.natTrailingDegree` after clearing denominators; define: -/
def ord (f : LaurentPolynomial F) : WithTop ℤ := sorry
def qX (c : Params F) : LaurentPolynomial F := sorry   -- q with z ↦ X
lemma ord_formula (α β : LaurentPolynomial F) (hβ : β ≠ 0) :
    ord (α^2 + c.qX * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry  -- Lemma 6.2
lemma units_comb (α β : LaurentPolynomial F)
    (hdet : IsUnit (α^2 + c.qX * α * β + β^2)) :
    ∃ (l : Fˣ) (i j : ℤ), (α • (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) + β • c.Amat) =
      ((algebraMap F (LaurentPolynomial F) l) * T j) • c.Amat ^ i := sorry          -- Prop 6.3

/-! ## §7 -/
local notation "𝓁" S:max => (S : V F →ₗ[F] V F)
lemma conj_form (S : V F ≃ₗ[F] V F) (hS : 𝓁S * c.A = 𝓁(c.Aeq.symm) * 𝓁S) :
    ∃ (l : Fˣ) (i j : ℤ), 𝓁S =
      LinearMap.mulLeft F (C (l : F) * T (2*j)) * 𝓁(c.Aeq ^ i : V F ≃ₗ[F] V F) * c.tmul := sorry   -- Prop 7.1, first half
lemma sq_conj (S : V F ≃ₗ[F] V F) (hS : 𝓁S * c.A = 𝓁(c.Aeq.symm) * 𝓁S) :
    ∃ (l : Fˣ) (j : ℤ), 𝓁S * 𝓁S = LinearMap.mulLeft F (C (l:F) ^ 2 * T (4*j+2)) := sorry
lemma not_invol (S : V F ≃ₗ[F] V F) (hS : 𝓁S * c.A = 𝓁(c.Aeq.symm) * 𝓁S) : S * S ≠ 1 := sorry
  -- mulLeft by C l^2 * T(4j+2) ≠ id since T k ≠ 1 for k ≠ 0 (LaurentPolynomial.T_ne_one? / degree argument)

end Params

/-! ## §2 and Theorem 1.1.  Model GLcf(F) as (Module.End F (ℕ →₀ F))ˣ; the matrix of φ is
  `fun i j => φ (single j 1) i`, automatically column-finite.  (Mathlib has no ring of infinite
  matrices; `Matrix ℕ ℕ F` lacks a Semiring instance.) -/
abbrev GLcf (F : Type*) [Field F] := (Module.End F (ℕ →₀ F))ˣ
def mat (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

def IsProdTwoInvol {G : Type*} [Group G] (g : G) : Prop := ∃ a b : G, a*a = 1 ∧ b*b = 1 ∧ g = a*b

/-- Reduction used in §7: A = S₁S₂ with S_i² = 1 gives S₁ A S₁⁻¹ = A⁻¹ (pure group theory) -/
lemma conj_of_prod {G : Type*} [Group G] {g a b : G} (ha : a*a=1) (hb : b*b=1) (h : g = a*b) :
    a * g * a⁻¹ = g⁻¹ := sorry

/-- transport: V F ≃ₗ ℕ →₀ F via the basis e_n (Prop 4.2); conjugation turns A, t into elements of GLcf -/
theorem main (F : Type*) [Field F] (hF : 4 ≤ Nat.card F ∨ Infinite F) :
    ∃ A P : GLcf F,
      (∀ i j, i < j → mat (A : Module.End F (ℕ →₀ F)) i j = 0) ∧ (∀ i, mat (A : Module.End F (ℕ →₀ F)) i i = 1) ∧
      (∀ i j, i < j → mat (P : Module.End F (ℕ →₀ F)) i j = 0) ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvol A ∧
      (∀ i j, mat (A : Module.End F (ℕ →₀ F)) (i+4) (j+4) = mat (A : Module.End F (ℕ →₀ F)) i j) ∧
      (∀ i j, mat (P : Module.End F (ℕ →₀ F)) (i+4) (j+4) = mat (P : Module.End F (ℕ →₀ F)) i j) := sorry
end TwoInv
