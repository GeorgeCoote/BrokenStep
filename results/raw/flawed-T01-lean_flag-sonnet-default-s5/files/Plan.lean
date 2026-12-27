import Mathlib
open LaurentPolynomial
noncomputable section
namespace NhanPlan
variable (F : Type*) [Field F]

abbrev V := LaurentPolynomial F      -- F[t,t⁻¹]
abbrev Λ := LaurentPolynomial F      -- F[z,z⁻¹] (separate copy, z ↦ t²)

/-- ι : Λ →ₐ V, z ↦ t². -/
def ι : Λ F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ))

/-- order of a Laurent polynomial (⊤ for 0) -/
def ord (f : Λ F) : WithTop ℤ := (AddMonoidAlgebra.coeffEquiv f).support.min
/-- degree of a nonzero Laurent polynomial -/
def deg (f : Λ F) : WithBot ℤ := (AddMonoidAlgebra.coeffEquiv f).support.max

/-! ### F-linear maps commuting with ι z -/
def tmul : Module.End F (V F) := LinearMap.mulLeft F (T 1)
def zmul : V F →ₗ[F] V F := LinearMap.mulLeft F (ι F (T 1))
def IsΛLinear (S : V F →ₗ[F] V F) : Prop := S ∘ₗ zmul F = zmul F ∘ₗ S

/-! ### Column-finite matrices (indexed from 0) -/
abbrev Vinf := ℕ →₀ F
abbrev GLcf := (Module.End F (Vinf F))ˣ
def mat (φ : Module.End F (Vinf F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLT (φ : Module.End F (Vinf F)) : Prop := ∀ i j, i < j → mat F φ i j = 0
def IsLUT (φ : Module.End F (Vinf F)) : Prop := IsLT F φ ∧ ∀ i, mat F φ i i = 1
def Per4 (φ : Module.End F (Vinf F)) : Prop := ∀ i j, mat F φ (i+4) (j+4) = mat F φ i j

/-- Lemma 2.1 (filtration criterion) -/
theorem filtration_basis {X : ℕ → Submodule F (V F)} (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-! ### The construction -/
structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

namespace Param
variable {F} (π : Param F)
def m : F := π.u - 1
def p : Λ F := 1 + C (2*π.u-1) * T 1 + C (π.u^2) * T 2
def r : Λ F := C π.m + C (π.u^2) * T 1
def s : Λ F := 1 - C (π.u^2) * T 1
def w : Λ F := C (π.u^2) * T 1 - C (π.m^2)
def q : Λ F := 2 + T 1 * π.w
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![π.p, -(T 1 * π.r); π.r, π.s]
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- Basis (1,t) of V over Λ, via `Module.Basis`/`Basis.mk`; coordinates V ≃ₗ[Λ] Fin 2 → Λ. -/
def basis (π : Param F) : Module.Basis (Fin 2) (Λ F) (V F) := sorry
/-- A as Λ-linear automorphism, defined with `Matrix.toLin basis basis Amat` and `det = 1`. -/
def Aend : Module.End F (V F) := (Matrix.toLin π.basis π.basis π.Amat).restrictScalars F

theorem det_A : π.Amat.det = 1 := sorry                                     -- Lemma 3.1(a)
theorem p_add_s : π.p + π.s = π.q := sorry
theorem Aend_isUnit : IsUnit π.Aend := sorry
theorem A_add_inv : π.Aend + (↑(π.Aend_isUnit.unit⁻¹) : Module.End F (V F))
    = LinearMap.mulLeft F (ι F π.q) := sorry                                -- 3.1(b)
theorem sq_eq : (π.Aend - 1)^2 = LinearMap.mulLeft F (ι F (T 1 * π.w)) * π.Aend := sorry
theorem t_conj : tmul (F := F) * π.Aend = (↑(π.Aend_isUnit.unit⁻¹) : Module.End F (V F)) * tmul (F := F) := sorry  -- 3.1(c)

/-! ### triangular basis -/
def c : F := -π.m / π.u
theorem w_factor : ι F π.w = C π.u ^ 2 * (T 1 - C π.c) * (T 1 + C π.c) := sorry   -- (4.1) (in V)
def h : V F := T 1 - C (π.c^2) * T (-1)
/-- e_{2k}=h^k , e_{2k+1}=h^k (t-c)  (0-indexed version of (4.2)) -/
def e (n : ℕ) : V F := if n % 2 = 0 then π.h ^ (n/2) else π.h ^ (n/2) * (T 1 - C π.c)
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((π.Aend - 1)^n)

theorem W_even (k : ℕ) : π.W (2*k) = (Ideal.span {(ι F π.w)^k}).restrictScalars F := sorry   -- 4.1
theorem W_odd (k : ℕ) : π.W (2*k+1) = (Ideal.span {(ι F π.w)^k * (T 1 - C π.c)}).restrictScalars F := sorry

theorem e_basis_span : Submodule.span F (Set.range π.e) = ⊤ := sorry
theorem W_eq_span (n : ℕ) : π.W n = Submodule.span F (π.e '' {j | n ≤ j}) := sorry
/-- the F-linear iso V ≃ Vinf sending e_n ↦ single n 1 -/
def eqv (π : Param F) : V F ≃ₗ[F] Vinf F := sorry
/-- conjugate an endomorphism of V to Vinf -/
def toInf (π : Param F) (φ : Module.End F (V F)) : Module.End F (Vinf F) := π.eqv.conj φ

theorem t_on_e (k : ℕ) :
    T 1 * π.e (2*k) = C π.c * π.e (2*k) + π.e (2*k+1) ∧
    T 1 * π.e (2*k+1) = -C π.c * π.e (2*k+1) + C π.c * π.e (2*k+2) + π.e (2*k+3) := sorry   -- (4.3)
theorem h_sq_shift (j : ℕ) : π.h^2 * π.e j = π.e (j+4) := sorry

theorem A_lower_unitriangular : IsLUT F (π.toInf π.Aend) := sorry
theorem t_lower_triangular : IsLT F (π.toInf (tmul (F := F))) := sorry
theorem A_periodic : Per4 F (π.toInf π.Aend) := sorry
theorem t_periodic : Per4 F (π.toInf (tmul (F := F))) := sorry

/-! ### Linearity -/
/-- Lemma 5.1.  The paper's proof is flawed (see report); corrected proof: with D = [S,z],
 [S,q]=0 ⇒ D z = (c²-z) D, hence D V ⊆ w^n V for all n, hence D = 0. -/
theorem commutes_q_isΛLinear (S : Module.End F (V F))
    (hS : S * LinearMap.mulLeft F (ι F π.q) = LinearMap.mulLeft F (ι F π.q) * S) : IsΛLinear F S := sorry
theorem lemma_5_1 (S : Module.End F (V F)) (hS : S * π.Aend = (↑(π.Aend_isUnit.unit⁻¹) : Module.End F (V F)) * S) :
    IsΛLinear F S := sorry

/-! ### 2×2 matrices over Λ -/
theorem lemma_6_1 (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * π.Amat = π.Amat * T') :
    ∃ α β : Λ F, T' = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat := sorry
theorem det_form (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat).det = α^2 + π.q*α*β + β^2 := sorry
theorem lemma_6_2 (α β : Λ F) (hβ : β ≠ 0) :
    ord F (α^2 + π.q*α*β + β^2) = min (2 • ord F (α+β)) (2 • ord F β + 1) := sorry
theorem prop_6_3 (α β : Λ F) (hd : IsUnit (α^2 + π.q*α*β + β^2)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • π.Amat
        = (C l * T j) • (π.Amat ^ i) := sorry   -- zpow in Matrix needs `Invertible`/`Matrix.GeneralLinearGroup`; use units of M₂(Λ)

/-! ### Main proposition -/
theorem prop_7_1 (S : (V F) ≃ₗ[F] V F)
    (hS : (S : Module.End F (V F)) * π.Aend * (S.symm : Module.End F (V F)) = ↑(π.Aend_isUnit.unit⁻¹)) :
    ∃ (l : F) (j : ℤ), l ≠ 0 ∧ ∀ v, S (S v) = C (l^2) * T (4*j+2) * v := sorry
end Param

/-! ### Standard result from the literature (not needed for Thm 1.1; only for Remark 8.4) -/
-- axiom wonenburger_djokovic_hoffman_paige : finite-dim, similar to inverse ⇒ product of 2 involutions

theorem theorem_1_1 (F : Type*) [Field F] (hF : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1) :
    ∃ A P : GLcf F, IsLUT F (A : Module.End F (Vinf F)) ∧ IsLT F (P : Module.End F (Vinf F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧ Per4 F (A : Module.End F (Vinf F)) ∧ Per4 F (P : Module.End F (Vinf F)) ∧
      ¬ ∃ a b : GLcf F, a * a = 1 ∧ b * b = 1 ∧ a * b = A := sorry
end NhanPlan
