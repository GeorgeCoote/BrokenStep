import Mathlib
open LaurentPolynomial

namespace TwoInvolutions
universe uF
variable {F : Type uF} [Field F]

/-- V = F[t,t⁻¹] -/
abbrev V (F : Type uF) [Field F] := LaurentPolynomial F
/-- Λ = F[z,z⁻¹] as an F-subalgebra of V, z = t². -/
noncomputable def Λ (F : Type uF) [Field F] : Subalgebra F (V F) :=
  Algebra.adjoin F {(T 2 : V F), T (-2)}

noncomputable def t : V F := T 1
noncomputable def z : V F := T 2

/-- Standing hypothesis: u ∉ {0,1,-1}; m = u-1. -/
structure Param (F : Type uF) [Field F] where
  u : F
  u0 : u ≠ 0
  u1 : u ≠ 1
  um1 : u ≠ -1

/-- even / odd parts (projections onto span of T(2k) resp. T(2k+1)). -/
noncomputable def Param.ev : V F →ₗ[F] V F := sorry   -- keep the coefficients at even exponents
noncomputable def Param.od : V F →ₗ[F] V F := sorry   -- keep the coefficients at odd exponents

namespace Param
variable (π : Param F)
noncomputable def m : F := π.u - 1
noncomputable def c : F := -π.m / π.u
noncomputable def p : V F := 1 + C (2*π.u - 1) * z + C (π.u^2) * z^2
noncomputable def r : V F := C π.m + C (π.u^2) * z
noncomputable def s : V F := 1 - C (π.u^2) * z
noncomputable def w : V F := C (π.u^2) * z - C (π.m^2)
noncomputable def q : V F := 2 + z * π.w
noncomputable def qΛ : Λ F := by have _ := π; exact sorry -- q as an element of Λ

/-- A(a + t b) = a(p + t r) + b(-z r + t s) for a,b ∈ Λ, written via ev/od. -/
noncomputable def A : V F →ₗ[F] V F :=
  by have _ := π; exact sorry -- f ↦ (p + t r) * ev f + (t * s - z * r) * (t⁻¹ * od f)

/-- Section 3 -/
lemma A_zlinear (f : V F) : π.A (z * f) = z * π.A f := sorry
lemma A_one : π.A 1 = π.p + t * π.r := sorry
lemma A_t : π.A t = -z * π.r + t * π.s := sorry
lemma det_eq_one : π.p * π.s + z * π.r ^ 2 = 1 := sorry
lemma p_add_s : π.p + π.s = π.q := sorry
/-- A is an automorphism, with inverse q - A -/
noncomputable def Aeq : V F ≃ₗ[F] V F := by have _ := π; exact sorry
lemma A_add_Ainv (f : V F) : π.A f + π.Aeq.symm f = π.q * f := sorry
lemma A_sub_id_sq (f : V F) :
    ((π.A - LinearMap.id : V F →ₗ[F] V F) ((π.A - LinearMap.id : V F →ₗ[F] V F) f)) = z * π.w * π.A f := sorry
lemma t_conj : ∀ f, (LinearMap.mulLeft F (t : V F)) (π.A f) = π.Aeq.symm (t * f) := sorry

/-- Section 4. W n = range (A - id)^n -/
noncomputable def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((π.A - LinearMap.id) ^ n)
/-- Lemma 4.1 (ideals of V viewed as F-subspaces) -/
lemma W_even (k : ℕ) :
    π.W (2*k) = (Ideal.span {π.w ^ k} : Ideal (V F)).restrictScalars F := sorry
lemma W_odd (k : ℕ) :
    π.W (2*k+1) = (Ideal.span {π.w ^ k * (t - C π.c)} : Ideal (V F)).restrictScalars F := sorry

noncomputable def h : V F := t - C (π.c ^ 2) * T (-1)
/-- the basis (4.2), 0-indexed: e 2k = h^k, e (2k+1) = h^k (t-c) -/
noncomputable def e : ℕ → V F
  | n => if n % 2 = 0 then π.h ^ (n / 2) else π.h ^ (n / 2) * (t - C π.c)

/-- Lemma 2.1 (abstract filtration lemma) -/
lemma filtration_basis {V' : Type*} [AddCommGroup V'] [Module F V'] (X : ℕ → Submodule F V')
    (hX : Antitone X) (hX0 : X 0 = ⊤) (e : ℕ → V') (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-- Proposition 4.2 -/
lemma exists_basis : ∃ b : Module.Basis ℕ F (V F), ∀ n, b n = π.e n := sorry
lemma W_eq_span (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = π.e n) (n : ℕ) :
    π.W n = Submodule.span F (b '' {j | n ≤ j}) := sorry
/-- matrix coefficients of an endomorphism in a basis -/
noncomputable def coeff (b : Module.Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) (i j : ℕ) : F := b.repr (φ (b j)) i
lemma A_lower_unitriangular (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = π.e n) :
    ∀ i j, i < j → coeff b π.A i j = 0 := sorry
lemma A_diag (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = π.e n) (i : ℕ) :
    coeff b π.A i i = 1 := sorry
lemma t_matrix (k : ℕ) :
    t * π.e (2*k) = C π.c * π.e (2*k) + π.e (2*k+1) ∧
    t * π.e (2*k+1) = -C π.c * π.e (2*k+1) + C π.c * π.e (2*k+2) + π.e (2*k+3) := sorry
lemma h_sq_mem : π.h ^ 2 ∈ Λ F := sorry
/-- periodicity: both A and t commute with multiplication by h², which shifts e by 4 -/
lemma coeff_periodic (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = π.e n)
    (φ : V F →ₗ[F] V F) (hφ : ∀ f, φ (π.h^2 * f) = π.h^2 * φ f) (i j : ℕ) :
    coeff b φ (i+4) (j+4) = coeff b φ i j := sorry

/-- Section 5 -/
lemma linear_of_conj (S : V F →ₗ[F] V F) (hS : ∀ f, S (π.A f) = π.Aeq.symm (S f)) :
    ∀ f, S (z * f) = z * S f := sorry

/-- Section 6: 2×2 matrices over Λ (as `Matrix (Fin 2) (Fin 2) (Λ F)`) -/
noncomputable def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := by have _ := π; exact sorry -- !![p, -z*r; r, s]
lemma commutes_iff (T : Matrix (Fin 2) (Fin 2) (Λ F)) (hT : T * π.Amat = π.Amat * T) :
    ∃ α β : Λ F, T = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat := sorry   -- Lemma 6.1
lemma det_comb (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat).det
      = α^2 + π.qΛ * α * β + β^2 := sorry                                    -- (6.1)
/-- ord = smallest exponent: use `LaurentPolynomial` support / `Polynomial` order; here as
    `Finset.min'` of support, or equivalently via `ofFinsupp`. Lemma 6.2 -/
noncomputable def ordZ (g : V F) : WithTop ℤ := sorry   -- (g.support.min : WithTop ℤ)-style
lemma ord_quadratic (α β : V F) (hβ : β ≠ 0) :
    ordZ (α^2 + π.q * α * β + β^2) = min (2 * ordZ (α+β)) (2 * ordZ β + 1) := sorry
/-- Proposition 6.3 : unit determinant forces T = λ z^j A^i -/
lemma unit_det (α β : Λ F) (hdet : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat).det) :
    ∃ (l : Fˣ) (j i : ℤ), α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat
      = (⟨C (l:F) * T (2*j), sorry⟩ : Λ F) • π.Amat ^ i := sorry   -- needs Amat invertible (det = 1) for zpow

/-- Proposition 7.1 -/
lemma conj_classification (S : V F ≃ₗ[F] V F) (hS : ∀ f, S (π.A f) = π.Aeq.symm (S f)) :
    ∃ (l : Fˣ) (j i : ℤ), (∀ f, S f = C (l:F) * T (2*j) * (π.Aeq^i) (t * f)) ∧
      ∀ f, S (S f) = C ((l:F)^2) * T (4*j+2) * f := sorry
lemma not_involution (S : V F ≃ₗ[F] V F) (hS : ∀ f, S (π.A f) = π.Aeq.symm (S f)) :
    S * S ≠ 1 := sorry

end Param

/-! Theorem 1.1. Matrices are column-finite ↔ endomorphisms of `ℕ →₀ F` (0-indexed). -/
abbrev W' (F : Type uF) [Field F] := ℕ →₀ F
noncomputable def mat (φ : W' F →ₗ[F] W' F) (i j : ℕ) : F := φ (Finsupp.single j 1) i
noncomputable def IsLT (φ : W' F →ₗ[F] W' F) : Prop := (∀ i j, i < j → mat φ i j = 0)   -- lower triangular
noncomputable def IsUnitLT (φ : W' F →ₗ[F] W' F) : Prop := IsLT φ ∧ ∀ i, mat φ i i = 1
def IsProdTwoInvol {G : Type*} [Group G] (g : G) : Prop := ∃ a b : G, a*a = 1 ∧ b*b = 1 ∧ g = a*b

/-- Easy group-theory lemma (Introduction): product of two involutions ⇒ conjugating involution. -/
lemma conj_of_prod {G : Type*} [Group G] (a b : G) (ha : a*a=1) (hb : b*b=1) :
    a * (a*b) * a⁻¹ = (a*b)⁻¹ := sorry

theorem main (hF : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1) :
    ∃ (A P : W' F ≃ₗ[F] W' F), IsUnitLT (A : W' F →ₗ[F] W' F) ∧ IsLT (P : W' F →ₗ[F] W' F) ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvol A ∧
      (∀ i j, mat (A : W' F →ₗ[F] W' F) (i+4) (j+4) = mat (A : W' F →ₗ[F] W' F) i j) ∧
      (∀ i j, mat (P : W' F →ₗ[F] W' F) (i+4) (j+4) = mat (P : W' F →ₗ[F] W' F) i j) := sorry

end TwoInvolutions
