import Mathlib
open LaurentPolynomial Module

noncomputable section
namespace TwoInvol

/-! ## §2  Column-finite matrices -/
abbrev W (F : Type*) [Field F] := ℕ →₀ F            -- countable-dim space with basis e_n (n ≥ 0 ↔ paper's n+1)
abbrev CF (F : Type*) [Field F] := (Module.End F (W F))ˣ   -- GL_cf(F)

/-- matrix entry a_{ij}: coefficient of e_i in φ(e_j); column-finite is automatic (Finsupp). -/
def entry {F : Type*} [Field F] (φ : Module.End F (W F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

def IsLowerUni {F : Type*} [Field F] (φ : Module.End F (W F)) : Prop :=
  (∀ i j, i < j → entry φ i j = 0) ∧ ∀ i, entry φ i i = 1
def IsLowerTri {F : Type*} [Field F] (φ : Module.End F (W F)) : Prop :=
  ∀ i j, i < j → entry φ i j = 0
def Periodic4 {F : Type*} [Field F] (φ : Module.End F (W F)) : Prop :=
  ∀ i j, entry φ (i+4) (j+4) = entry φ i j   -- (paper: i,j ≥ 1; same with 0-indexing)

def IsInvolution {G : Type*} [Group G] (g : G) : Prop := g * g = 1
def ProdTwoInvol {G : Type*} [Group G] (g : G) : Prop := ∃ a b : G, a*a = 1 ∧ b*b = 1 ∧ g = a*b

/-- Lemma 2.1 (filtration lemma), phrased for a vector space `V`. -/
theorem filtration_basis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hX : Antitone X) (hX0 : X 0 = ⊤) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-! ## §3  The automorphism -/
variable {F : Type*} [Field F]

abbrev V (F : Type*) [Field F] := LaurentPolynomial F
abbrev t : V F := T 1
/-- multiplication by g as an element of End -/
abbrev mulE (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g
abbrev z : V F := T 2

/-- Parameters: u ∉ {0,1,-1}; m = u-1. -/
structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

namespace Param
variable (π : Param F)
def m : F := π.u - 1
def C' (a : F) : V F := C a
def p : V F := 1 + C (2*π.u-1) * z + C (π.u^2) * z^2
def r : V F := C π.m + C (π.u^2) * z
def s : V F := 1 - C (π.u^2) * z
def w : V F := C (π.u^2) * z - C (π.m^2)
def q : V F := 2 + z * π.w
def c : F := -π.m / π.u

/-- Λ = F[z,z⁻¹] ⊆ V as a subalgebra. -/
def Λ (F : Type*) [Field F] : Subalgebra F (V F) := Algebra.adjoin F {T 2, T (-2)}

/-- The F-linear map A: Λ-linear with A(1)=p+t r, A(t) = -z r + t s.
    Defined on the monomial basis: A(T^(2k)) = z^k (p + t r), A(T^(2k+1)) = z^k(-z r + t s). -/
def Agen (n : ℤ) : V F :=
  T (2 * (n / 2)) * (if n % 2 = 0 then π.p + t * π.r else - z * π.r + t * π.s)
def A : V F →ₗ[F] V F where
  toFun f := f.coeff.sum fun n a => a • π.Agen n
  map_add' f g := by
    sorry   -- plumbing: Finsupp.sum_add_index'
  map_smul' a f := by sorry

/-- Λ-linearity of an F-linear map ⇔ commuting with z. -/
def CommZ (S : V F →ₗ[F] V F) : Prop := ∀ f, S (z * f) = z * S f

theorem A_comm_z : CommZ π.A := sorry
theorem A_apply_one : π.A 1 = π.p + t * π.r := sorry
theorem A_apply_t : π.A t = - z * π.r + t * π.s := sorry

/-- A as an element of End. -/
-- Lemma 3.1
theorem p_add_s : π.p + π.s = π.q := sorry
theorem A_det : π.p * π.s + z * π.r ^ 2 = 1 := sorry       -- (a): det A = 1
/-- (b) A² - qA + 1 = 0, i.e. A + A⁻¹ = q (A invertible, shown below). -/
theorem A_sq : π.A * π.A = (LinearMap.mulLeft F π.q) * π.A - 1 := sorry
theorem A_sub_id_sq : (π.A - 1)^2 = (LinearMap.mulLeft F (z * π.w)) * π.A := sorry
/-- A is bijective, as a unit of End. -/
def Aunit (π : Param F) : (Module.End F (V F))ˣ := sorry   -- inverse is q - A, from A_sq
def tUnit (F : Type*) [Field F] : (Module.End F (V F))ˣ := sorry   -- multiplication by the unit t
theorem t_conj : tUnit F * π.Aunit * (tUnit F)⁻¹ = π.Aunit⁻¹ := sorry   -- (c)

/-! ## §4  Triangular basis -/
/-- W_n = (A - id)^n (V). -/
def Wn (n : ℕ) : Submodule F (V F) := LinearMap.range ((π.A - 1)^n)
theorem Wn_even (k : ℕ) : π.Wn (2*k) = Submodule.span F {f | ∃ g : V F, f = π.w^k * g} := sorry
  -- = w^k V = Ideal.span {w^k} as an ideal
theorem Wn_odd (k : ℕ) : π.Wn (2*k+1) =
    (Ideal.span {π.w^k * (t - C π.c)} : Ideal (V F)).restrictScalars F := sorry
/-- (4.1)  w = u² (z - c²) ; u² t h = w -/
def h : V F := t - C (π.c^2) * T (-1)
theorem w_eq : π.w = C (π.u^2) * t * π.h := sorry
/-- (4.2) the basis (0-indexed: e_0 = 1, e_1 = t - c, e_{2k}=h^k, e_{2k+1}=h^k (t-c)). -/
def e (n : ℕ) : V F := if n % 2 = 0 then π.h^(n/2) else π.h^(n/2) * (t - C π.c)
theorem e_basis : LinearIndependent F π.e ∧ Submodule.span F (Set.range π.e) = ⊤ := sorry
theorem Wn_eq_span (n : ℕ) : π.Wn n = Submodule.span F (π.e '' {j | n ≤ j}) := sorry
/-- coordinate iso V ≃ W F from the basis e -/
def coord (π : Param F) : V F ≃ₗ[F] W F := sorry   -- built from e_basis via Basis.mk
/-- (4.3) action of t. -/
theorem t_e_even (k : ℕ) : t * π.e (2*k) = C π.c * π.e (2*k) + π.e (2*k+1) := sorry
theorem t_e_odd (k : ℕ) : t * π.e (2*k+1) =
    - C π.c * π.e (2*k+1) + C π.c * π.e (2*k+2) + π.e (2*k+3) := sorry
theorem h_sq_e (j : ℕ) : π.h^2 * π.e j = π.e (j+4) := sorry
/-- matrices of A and t in the basis e. -/
def Amat : Module.End F (W F) := π.coord.toLinearMap ∘ₗ π.A ∘ₗ π.coord.symm.toLinearMap
def Pmat : Module.End F (W F) := π.coord.toLinearMap ∘ₗ (LinearMap.mulLeft F t) ∘ₗ π.coord.symm.toLinearMap
theorem Amat_lowerUni : IsLowerUni π.Amat := sorry
theorem Pmat_lowerTri : IsLowerTri π.Pmat := sorry
theorem Amat_periodic : Periodic4 π.Amat := sorry
theorem Pmat_periodic : Periodic4 π.Pmat := sorry

/-! ## §5  Linearity of conjugating maps -/
/-- Lemma 5.1: S A = A⁻¹ S ⟹ S commutes with z. (Stated with A⁻¹ = q - A.) -/
theorem lemma_5_1 (S : V F →ₗ[F] V F)
    (hS : S ∘ₗ π.A = (LinearMap.mulLeft F π.q - π.A) ∘ₗ S) : CommZ S := sorry
/-- key step: with D = Sz - zS and S commuting with q:  D z = (c² - z) D -/
theorem D_rel (S : V F →ₗ[F] V F) (hq : ∀ f, S (π.q * f) = π.q * S f) (f : V F) :
    (S (z * (z * f)) - z * S (z * f)) = (C (π.c^2) - z) * (S (z * f) - z * S f) := sorry
/-- width function δ and the intersection ⋂ (c²-z)^n V = 0 -/
theorem iInter_pow_eq_bot : ⨅ n : ℕ, (Ideal.span {(C (π.c^2) - z)^(n+1)} : Ideal (V F)) = ⊥ := sorry

/-! ## §6  2×2 matrices over Λ -/
/-- Work with Λ := Laurent polynomials in z, i.e. `LaurentPolynomial F` again. -/
abbrev Lam (F : Type*) [Field F] := LaurentPolynomial F
-- ord / deg of a Laurent polynomial in Lam:  use  `Finsupp` support min/max (ℤ):
open Classical in
def ord (f : Lam F) : WithTop ℤ := f.coeff.support.inf (fun n => (n : WithTop ℤ))
open Classical in
def degL (f : Lam F) : WithBot ℤ := f.coeff.support.sup (fun n => (n : WithBot ℤ))

/-- the matrix of A over Λ (zL is the variable of Lam). -/
def zL : Lam F := T 1
def pL : Lam F := 1 + C (2*π.u-1) * zL + C (π.u^2) * zL^2
def rL : Lam F := C π.m + C (π.u^2) * zL
def sL : Lam F := 1 - C (π.u^2) * zL
def wL : Lam F := C (π.u^2) * zL - C (π.m^2)
def qL : Lam F := 2 + zL * π.wL
def AM : Matrix (Fin 2) (Fin 2) (Lam F) := !![π.pL, -zL * π.rL; π.rL, π.sL]

theorem AM_det : π.AM.det = 1 := sorry
/-- Lemma 6.1: centraliser of A in M₂(Λ) is Λ[A]. -/
theorem lemma_6_1 (T : Matrix (Fin 2) (Fin 2) (Lam F)) (hT : T * π.AM = π.AM * T) :
    ∃ α β : Lam F, T = α • (1 : Matrix (Fin 2) (Fin 2) _) + β • π.AM := sorry
theorem det_alpha_beta (α β : Lam F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) _) + β • π.AM).det = α^2 + π.qL*α*β + β^2 := sorry
/-- Lemma 6.2 -/
theorem lemma_6_2 (α β : Lam F) (hβ : β ≠ 0) :
    ord (α^2 + π.qL*α*β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
/-- Proposition 6.3 -/
theorem prop_6_3 (α β : Lam F)
    (hdet : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) _) + β • π.AM).det) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) _) + β • π.AM =
        (C l * T j) • (π.AM ^ i) := sorry   -- zpow in GL₂ (det = 1 so AM is a unit)

/-! ## §7  Proof of the theorem -/
/-- Prop 7.1 -/
theorem prop_7_1 (S : (Module.End F (V F))ˣ)
    (hS : S * π.Aunit * S⁻¹ = π.Aunit⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) =
        mulE (C l * T (2*j)) * (((π.Aunit ^ i : (Module.End F (V F))ˣ)) : Module.End F (V F)) * mulE t
      ∧ (S : Module.End F (V F)) * (S : Module.End F (V F)) = mulE (C (l^2) * T (4*j+2)) := sorry
theorem S_sq_ne_one (S : (Module.End F (V F))ˣ) (hS : S * π.Aunit * S⁻¹ = π.Aunit⁻¹) :
    S * S ≠ 1 := sorry
end Param

/-- Theorem 1.1 -/
theorem main (F : Type*) [Field F] (hF : 4 ≤ Nat.card F ∨ Infinite F) :
    ∃ A P : CF F,
      IsLowerUni (A : Module.End F (W F)) ∧ IsLowerTri (P : Module.End F (W F)) ∧
      Periodic4 (A : Module.End F (W F)) ∧ Periodic4 (P : Module.End F (W F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ ProdTwoInvol A := sorry

/-- existence of u from ≥4 elements -/
theorem exists_param (F : Type*) [Field F] (hF : 4 ≤ Nat.card F ∨ Infinite F) : Nonempty (Param F) := sorry

end TwoInvol
