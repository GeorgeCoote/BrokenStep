import Mathlib
open LaurentPolynomial

namespace TriInv
variable {F : Type*} [Field F]

/-! ## §3  Setting -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
/-- Λ = F[z,z⁻¹] (abstractly the same ring as V). -/
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F

/-- Embedding Λ ↪ V, z ↦ t². -/
noncomputable def ι (F : Type*) [Field F] : Λ F →ₐ[F] V F :=
  (AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ)))

theorem ι_injective : Function.Injective (ι F) := sorry
theorem ι_T (n : ℤ) : ι F (T n) = T (2*n) := sorry

/-- (a,b) ↦ a + t b : the Λ-basis (1,t) of V. -/
noncomputable def ψ0 : (Λ F × Λ F) →ₗ[F] V F :=
  (ι F).toLinearMap.comp (LinearMap.fst F _ _) +
  (LinearMap.mulLeft F (T 1 : V F)).comp ((ι F).toLinearMap.comp (LinearMap.snd F _ _))
theorem ψ0_bijective : Function.Bijective (ψ0 (F := F)) := sorry
noncomputable def ψ : (Λ F × Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective ψ0 ψ0_bijective

/-- action of a 2×2 matrix on Λ × Λ -/
noncomputable def matAct (M : Matrix (Fin 2) (Fin 2) (Λ F)) : (Λ F × Λ F) →ₗ[F] (Λ F × Λ F) :=
  ((LinearMap.mulLeft F (M 0 0)) ∘ₗ LinearMap.fst F (Λ F) (Λ F) +
    (LinearMap.mulLeft F (M 0 1)) ∘ₗ LinearMap.snd F (Λ F) (Λ F)).prod
  ((LinearMap.mulLeft F (M 1 0)) ∘ₗ LinearMap.fst F (Λ F) (Λ F) +
    (LinearMap.mulLeft F (M 1 1)) ∘ₗ LinearMap.snd F (Λ F) (Λ F))

/-- The endomorphism of V given by a 2×2 matrix over Λ in the basis (1,t)
(columns = images of 1 and t). -/
noncomputable def opOfMatrix (M : Matrix (Fin 2) (Fin 2) (Λ F)) : V F →ₗ[F] V F :=
  ψ.toLinearMap ∘ₗ matAct M ∘ₗ ψ.symm.toLinearMap

/-- Λ-linear: commutes with multiplication by z = t². -/
def IsΛLinear (S : V F →ₗ[F] V F) : Prop := S ∘ₗ LinearMap.mulLeft F (T 2 : V F) =
  LinearMap.mulLeft F (T 2 : V F) ∘ₗ S

theorem opOfMatrix_isΛLinear (M) : IsΛLinear (opOfMatrix (F := F) M) := sorry
/-- every Λ-linear map is opOfMatrix of a unique matrix -/
theorem exists_matrix {S : V F →ₗ[F] V F} (hS : IsΛLinear S) :
    ∃! M, opOfMatrix (F := F) M = S := sorry
theorem opOfMatrix_mul (M N : Matrix (Fin 2) (Fin 2) (Λ F)) :
    opOfMatrix (M * N) = opOfMatrix M ∘ₗ opOfMatrix N := sorry
theorem opOfMatrix_scalar (γ : Λ F) : opOfMatrix (γ • (1 : Matrix (Fin 2) (Fin 2) (Λ F)))
  = LinearMap.mulLeft F (ι F γ) := sorry
/-- J = [[0,z],[1,0]] represents multiplication by t -/
theorem opOfMatrix_J : opOfMatrix !![0, T 1; 1, 0] = LinearMap.mulLeft F (T 1 : V F) := sorry
/-- invertible iff det ∈ Λˣ -/
theorem opOfMatrix_bijective_iff (M) :
    Function.Bijective (opOfMatrix (F := F) M) ↔ IsUnit M.det := sorry

/-- Parameters. -/
structure Param (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu2 : u ≠ -1

variable (P : Param F)
namespace Param
noncomputable def m := P.u - 1
noncomputable def z : Λ F := T 1
noncomputable def p : Λ F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 2
noncomputable def r : Λ F := C P.m + C (P.u^2) * T 1
noncomputable def s : Λ F := 1 - C (P.u^2) * T 1
noncomputable def w : Λ F := C (P.u^2) * T 1 - C (P.m^2)
noncomputable def q : Λ F := 2 + T 1 * P.w

noncomputable def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![P.p, -(T 1 * P.r); P.r, P.s]
noncomputable def A : V F →ₗ[F] V F := opOfMatrix P.Amat
/-- c = -m/u -/
noncomputable def c : F := -P.m / P.u
/-- h = t - c² t⁻¹ -/
noncomputable def h : V F := T 1 - C (P.c^2) * T (-1)

/-- Lemma 3.1 -/
theorem det_Amat : P.Amat.det = 1 := sorry
theorem p_add_s : P.p + P.s = P.q := sorry
theorem A_bijective : Function.Bijective P.A := sorry
noncomputable def Aeq : V F ≃ₗ[F] V F := LinearEquiv.ofBijective P.A P.A_bijective
theorem A_add_Ainv : P.A + P.Aeq.symm.toLinearMap = LinearMap.mulLeft F (ι F P.q) := sorry
theorem A_sub_id_sq :
    (P.A - LinearMap.id) ^ 2 = LinearMap.mulLeft F (ι F (T 1 * P.w)) ∘ₗ P.A := sorry
/-- t A t⁻¹ = A⁻¹ -/
theorem t_conj : (LinearMap.mulLeft F (T 1 : V F)) ∘ₗ P.A =
    P.Aeq.symm.toLinearMap ∘ₗ LinearMap.mulLeft F (T 1 : V F) := sorry

/-! ## §4  Triangular basis -/
/-- Wₙ = (A - id)ⁿ (V) -/
noncomputable def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((P.A - LinearMap.id) ^ n)
/-- Lemma 4.1 -/
theorem W_even (k : ℕ) : P.W (2*k) = LinearMap.range (LinearMap.mulLeft F (ι F P.w ^ k)) := sorry
theorem W_odd (k : ℕ) :
    P.W (2*k+1) = LinearMap.range (LinearMap.mulLeft F (ι F P.w ^ k * (T 1 - C P.c))) := sorry
/-- w = u² (t-c)(t+c) = u² t h  -/
theorem w_eq : ι F P.w = C (P.u^2) * T 1 * P.h := sorry

/-- e₁,e₂,… (indexed from 0): e (2k) = hᵏ, e (2k+1) = hᵏ (t-c) -/
noncomputable def e : ℕ → V F
  | n => if n % 2 = 0 then P.h ^ (n/2) else P.h ^ (n/2) * (T 1 - C P.c)

/-- Prop 4.2: basis of V -/
theorem e_basis : ∃ b : Module.Basis ℕ F (V F), ∀ n, b n = P.e n := sorry
/-- the basis and the filtration: W n = span {e j | j ≥ n} -/
theorem W_eq_span (n : ℕ) : P.W n = Submodule.span F (P.e '' {j | n ≤ j}) := sorry
/-- (4.3) -/
theorem t_e_even (k : ℕ) : T 1 * P.e (2*k) = C P.c * P.e (2*k) + P.e (2*k+1) := sorry
theorem t_e_odd (k : ℕ) : T 1 * P.e (2*k+1) =
    -C P.c * P.e (2*k+1) + C P.c * P.e (2*k+2) + P.e (2*k+3) := sorry
/-- h² ∈ Λ and h² e_j = e_{j+4} -/
theorem h_sq_e (j : ℕ) : P.h^2 * P.e j = P.e (j+4) := sorry

/-! ## §5 -/
/-- Lemma 5.1 -/
theorem lambdaLinear_of_conj (S : V F →ₗ[F] V F) (hS : S ∘ₗ P.A = P.Aeq.symm.toLinearMap ∘ₗ S) :
    IsΛLinear S := sorry

/-! ## §6 -/
/-- Lemma 6.1 -/
theorem commute_Amat (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * P.Amat = P.Amat * T') :
    ∃ α β : Λ F, T' = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat := sorry
theorem det_comb (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat).det = α^2 + P.q*α*β + β^2 := sorry
/-- ord = lowest exponent; use `Polynomial`-free def via support -/
noncomputable def ord (f : Λ F) : WithTop ℤ := ⨅ (n : ℤ) (_ : f.coeff n ≠ 0), (n : WithTop ℤ)  -- lowest exponent of z
/-- Lemma 6.2 -/
theorem ord_quad (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + P.q*α*β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
/-- Prop 6.3 -/
theorem unit_comb (α β : Λ F) (hT : IsUnit (α^2 + P.q*α*β + β^2)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      opOfMatrix (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat) =
        LinearMap.mulLeft F (ι F (C l * T j)) ∘ₗ (P.Aeq ^ i).toLinearMap := sorry

/-! ## §7 -/
/-- Prop 7.1 -/
theorem conj_classification (S : V F ≃ₗ[F] V F)
    (hS : S.toLinearMap ∘ₗ P.A = P.Aeq.symm.toLinearMap ∘ₗ S.toLinearMap) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧ S.toLinearMap =
      LinearMap.mulLeft F (C l * T (2*j) : V F) ∘ₗ (P.Aeq ^ i).toLinearMap
        ∘ₗ LinearMap.mulLeft F (T 1 : V F) := sorry
    -- consequence: S∘S = mulLeft (C l ^2 * T (4j+2))
theorem sq_ne_one (S : V F ≃ₗ[F] V F)
    (hS : S.toLinearMap ∘ₗ P.A = P.Aeq.symm.toLinearMap ∘ₗ S.toLinearMap) :
    S.toLinearMap ∘ₗ S.toLinearMap ≠ LinearMap.id := sorry
end Param

/-! ## §2/§7  Final statement in matrix language -/
/-- entry (i,j) of an endomorphism of ℕ →₀ F (= column-finite matrix) -/
noncomputable def ent (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

theorem main (h : 3 < Cardinal.mk F) :
    ∃ A P : (Module.End F (ℕ →₀ F))ˣ,
      (∀ i j, i < j → ent (A : Module.End F _) i j = 0) ∧ (∀ i, ent (A : Module.End F _) i i = 1) ∧
      (∀ i j, i < j → ent (P : Module.End F _) i j = 0) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      (∀ i j, ent (A : Module.End F _) (i+4) (j+4) = ent (A : Module.End F _) i j) ∧
      (∀ i j, ent (P : Module.End F _) (i+4) (j+4) = ent (P : Module.End F _) i j) ∧
      ¬ ∃ S₁ S₂ : (Module.End F (ℕ →₀ F))ˣ, S₁^2 = 1 ∧ S₂^2 = 1 ∧ S₁ * S₂ = A := sorry

theorem exists_param (h : 3 < Cardinal.mk F) : Nonempty (Param F) := sorry
end TriInv
