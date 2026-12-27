import Mathlib
open LaurentPolynomial Module

noncomputable section
namespace NhanTriangular

variable {F : Type*} [Field F]

/-! ## §3 Setup -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F      -- F[t,t⁻¹]
abbrev Lam (F : Type*) [Field F] := LaurentPolynomial F    -- Λ = F[z,z⁻¹], z abstract variable

def t : V F := T 1

/-- Λ ↪ V, z ↦ t². -/
def ι : Lam F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (zmultiplesHom ℤ (2:ℤ) : ℤ →+ ℤ)

structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  hm1 : u ≠ -1

variable (π : Param F)
def Param.m : F := π.u - 1
def z : Lam F := T 1
def p : Lam F := 1 + C (2*π.u - 1) * z + C (π.u^2) * z^2
def r : Lam F := C π.m + C (π.u^2) * z
def s : Lam F := 1 - C (π.u^2) * z
def w : Lam F := C (π.u^2) * z - C (π.m^2)
def q : Lam F := 2 + z * w π

/-- Multiplication by g on V. -/
def mulV (g : V F) : V F →ₗ[F] V F := LinearMap.mulLeft F g

/-- S is Λ-linear iff it commutes with z = t². -/
def LamLinear (S : V F →ₗ[F] V F) : Prop :=
  S ∘ₗ mulV (ι (z : Lam F)) = mulV (ι z) ∘ₗ S

/-- The monomial basis (tⁿ)ₙ∈ℤ of V. -/
def Tbasis : Basis ℤ F (V F) :=
  (Finsupp.basisSingleOne (R := F) (ι := ℤ)).map (AddMonoidAlgebra.coeffLinearEquiv F).symm

/-- A(t^{2k}) = z^k (p+tr), A(t^{2k+1}) = z^k(-zr+ts). -/
def Aend : V F →ₗ[F] V F :=
  (Tbasis (F := F)).constr F fun n =>
    ι (T (n / 2) : Lam F) * (if n % 2 = 0 then ι (p π) + t * ι (r π)
                              else - ι (z * r π) + t * ι (s π))

/-! Lemma 3.1 -/
lemma A_spec0 : Aend π 1 = ι (p π) + t * ι (r π) := sorry
lemma A_spec1 : Aend π t = - ι (z * r π) + t * ι (s π) := sorry
lemma A_lamLinear : LamLinear (Aend π) := sorry
lemma p_add_s : p π + s π = q π := sorry
def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![p π, -(z * r π); r π, s π]
lemma det_Amat : (Amat π).det = 1 := sorry

/-- Λ-free basis (1,t): V ≃ Λ², dictionary between Λ-linear maps and 2×2 matrices. -/
def lamEquiv : (Lam F × Lam F) ≃ₗ[F] V F := sorry
def matOfLam (S : V F →ₗ[F] V F) (hS : LamLinear S) : Matrix (Fin 2) (Fin 2) (Lam F) := sorry
lemma matOfLam_mul (S S' : V F →ₗ[F] V F) (hS : LamLinear S) (hS' : LamLinear S') :
    matOfLam (S * S') sorry = matOfLam S hS * matOfLam S' hS' := sorry
lemma lamLinear_bijective_iff (S : V F →ₗ[F] V F) (hS : LamLinear S) :
    Function.Bijective S ↔ IsUnit (matOfLam S hS).det := sorry
lemma matOfLam_A : matOfLam (Aend π) (A_lamLinear π) = Amat π := sorry
lemma matOfLam_t : matOfLam (mulV (t : V F)) sorry = !![0, z; 1, 0] := sorry

lemma Aend_bijective : Function.Bijective (Aend π) := sorry
def Aunit (π : Param F) : (V F →ₗ[F] V F)ˣ := Units.mk (Aend π) (Aend π) sorry sorry  -- needs inverse = q - A
lemma A_add_Ainv : (Aunit π).val + (Aunit π)⁻¹.val = mulV (ι (q π)) := sorry
lemma A_sub_id_sq :
    ((Aunit π).val - 1)^2 = mulV (ι (z * w π)) * (Aunit π).val := sorry
/-- (c) t A t⁻¹ = A⁻¹ -/
lemma t_conj : mulV t * (Aunit π).val = (Aunit π)⁻¹.val * mulV t := sorry

/-! ## §4 Triangular basis -/
def c : F := -π.m / π.u
lemma w_factor : ι (w π) = C (π.u^2) * (t - C (c π)) * (t + C (c π)) := sorry
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((Aunit π).val - 1)^n)
lemma W_even (k : ℕ) : W π (2*k) = LinearMap.range (mulV (ι (w π) ^ k)) := sorry
lemma W_odd (k : ℕ) :
    W π (2*k+1) = LinearMap.range (mulV (ι (w π) ^ k * (t - C (c π)))) := sorry
def h : V F := t - C (c π ^2) * T (-1)
/-- e (2k) = h^k, e (2k+1) = h^k (t-c)   (paper's e_{2k+1}, e_{2k+2}, shifted to ℕ from 0). -/
def e (n : ℕ) : V F := h π ^ (n/2) * (if n % 2 = 0 then 1 else t - C (c π))

/-- Lemma 2.1 -/
lemma filtration_basis {M : Type*} [AddCommGroup M] [Module F M] (X : ℕ → Submodule F M)
    (hX : Antitone X) (hX0 : X 0 = ⊤) (e : ℕ → M) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧
    (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := sorry

def eBasis (π : Param F) : Basis ℕ F (V F) := sorry
lemma eBasis_apply (n : ℕ) : eBasis π n = e π n := sorry
/-- matrix entries (i,j) of φ in basis b; column-finite automatically. -/
def matOf (b : Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) (i j : ℕ) : F := b.repr (φ (b j)) i
def IsLowerUni (M : ℕ → ℕ → F) : Prop := (∀ i j, i < j → M i j = 0) ∧ ∀ i, M i i = 1
def IsLower (M : ℕ → ℕ → F) : Prop := ∀ i j, i < j → M i j = 0
def Periodic4 (M : ℕ → ℕ → F) : Prop := ∀ i j, M (i+4) (j+4) = M i j
lemma W_eq_span (n : ℕ) : W π n = Submodule.span F ((e π) '' Set.Ici n) := sorry
lemma t_on_e (k : ℕ) :
    t * e π (2*k) = C (c π) * e π (2*k) + e π (2*k+1) ∧
    t * e π (2*k+1) = -C (c π) * e π (2*k+1) + C (c π) * e π (2*k+2) + e π (2*k+3) := sorry
lemma h_sq_shift (j : ℕ) : (h π)^2 * e π j = e π (j+4) := sorry
theorem prop_4_2 :
    IsLowerUni (matOf (eBasis π) (Aunit π).val) ∧ Periodic4 (matOf (eBasis π) (Aunit π).val) ∧
    IsLower (matOf (eBasis π) (mulV t)) ∧ Periodic4 (matOf (eBasis π) (mulV t)) := sorry

/-! ## §5 -/
lemma lamLinear_of_conj (S : V F →ₗ[F] V F)
    (hS : S * (Aunit π).val = (Aunit π)⁻¹.val * S) : LamLinear S := sorry

/-! ## §6 matrices over Λ -/
lemma commute_Amat (T : Matrix (Fin 2) (Fin 2) (Lam F)) (hT : T * Amat π = Amat π * T) :
    ∃ α β : Lam F, T = α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat π := sorry
lemma det_alpha_beta (α β : Lam F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat π).det
      = α^2 + q π * α * β + β^2 := sorry
def ord (γ : Lam F) : WithTop ℤ := sorry   -- smallest exponent; ord 0 = ⊤
def deg (γ : Lam F) : WithBot ℤ := sorry   -- largest exponent
lemma ord_mul (a b : Lam F) : ord (a*b) = ord a + ord b := sorry
lemma deg_mul (a b : Lam F) : deg (a*b) = deg a + deg b := sorry
lemma ord_w : ord (w π) = 0 := sorry
lemma ord_det (α β : Lam F) (hβ : β ≠ 0) :
    ord (α^2 + q π * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
/-- Proposition 6.3 -/
lemma unit_comb (α β : Lam F) (hd : IsUnit (α^2 + q π * α * β + β^2)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat π
        = C l • ((T j : Lam F) • ((Amat π)^i)) := sorry   -- zpow valid: Amat is a unit (det = 1)

/-! ## §7 -/
theorem prop_7_1 (S : (V F →ₗ[F] V F)ˣ) (hS : S * Aunit π * S⁻¹ = (Aunit π)⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      S.val = mulV (C l * ι (T j : Lam F)) * ((Aunit π ^ i).val) * mulV t ∧
      S.val^2 = mulV (C (l^2) * T (4*j+2)) := sorry
lemma sq_ne_one (S : (V F →ₗ[F] V F)ˣ) (hS : S * Aunit π * S⁻¹ = (Aunit π)⁻¹) :
    S^2 ≠ 1 := sorry

/-- Theorem 1.1, in coordinates relative to a basis of V = F[t,t⁻¹]
(End_F V ≅ column-finite matrices, §2). -/
theorem theorem_1_1 (hF : 4 ≤ Cardinal.mk F) :
    ∃ (b : Basis ℕ F (V F)) (A P : (V F →ₗ[F] V F)ˣ),
      IsLowerUni (matOf b A.val) ∧ IsLower (matOf b P.val) ∧
      Periodic4 (matOf b A.val) ∧ Periodic4 (matOf b P.val) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : (V F →ₗ[F] V F)ˣ, S₁^2 = 1 ∧ S₂^2 = 1 ∧ A = S₁ * S₂ := sorry

end NhanTriangular
