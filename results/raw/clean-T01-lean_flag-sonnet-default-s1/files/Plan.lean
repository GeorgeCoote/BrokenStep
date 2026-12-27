import Mathlib
open LaurentPolynomial

noncomputable section
namespace TwoInv

abbrev V (F : Type*) [Field F] := LaurentPolynomial F   -- F[t,t⁻¹]
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F   -- F[z,z⁻¹]

variable {F : Type*} [Field F]

/-- z ↦ t² (ring hom Λ → V). -/
def ι : Λ F →+* V F :=
  (AddMonoidAlgebra.mapDomainRingHom F (AddMonoidHom.mulLeft (2:ℤ)))

/-- V = Λ ⊕ tΛ : the splitting f = a(t²) + t·b(t²). -/
def split : V F ≃ₗ[F] Λ F × Λ F := sorry
theorem split_spec (a b : Λ F) : (split).symm (a, b) = ι a + T 1 * ι b := sorry

structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

variable (P : Param F)
def m : F := P.u - 1
def c : F := -(m P) / P.u
def pΛ : Λ F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 2
def rΛ : Λ F := C (m P) + C (P.u^2) * T 1
def sΛ : Λ F := 1 - C (P.u^2) * T 1
def wΛ : Λ F := C (P.u^2) * T 1 - C (m P ^2)
def qΛ : Λ F := 2 + T 1 * wΛ P


/-- A(1)=p+t r, A(t) = -z r + t s, extended Λ-linearly:  A(a+tb) = a·A(1) + b·A(t). -/
def Aop : V F →ₗ[F] V F where
  toFun f := ι (split f).1 * (ι (pΛ P) + T 1 * ι (rΛ P))
           + ι (split f).2 * (-(ι (T 1 * rΛ P)) + T 1 * ι (sΛ P))
  map_add' := sorry
  map_smul' := sorry

def Aunit (P : Param F) : (V F →ₗ[F] V F)ˣ := sorry
def Tmul : V F →ₗ[F] V F := LinearMap.mulLeft F (T 1)

/-- Λ-linearity of an F-linear map. -/
def IsΛLinear (S : V F →ₗ[F] V F) : Prop := ∀ (a : Λ F) f, S (ι a * f) = ι a * S f

/-! ### Section 3 -/
theorem A_bijective : Function.Bijective (Aop P) := sorry
theorem det_one : (pΛ P * sΛ P + T 1 * rΛ P ^ 2 : Λ F) = 1 := sorry
theorem p_add_s : pΛ P + sΛ P = qΛ P := sorry
theorem A_sq : Aop P ∘ₗ Aop P - (LinearMap.mulLeft F (ι (qΛ P))) ∘ₗ Aop P + 1 = 0 := sorry
theorem sub_id_sq : (Aop P - 1) ∘ₗ (Aop P - 1) = LinearMap.mulLeft F (ι (T 1 * wΛ P)) ∘ₗ Aop P := sorry
/-- t A t⁻¹ = A⁻¹, stated as  t∘A = A⁻¹∘t, i.e. (A + A⁻¹ = q) gives A⁻¹ = q - A -/
theorem t_comm : Tmul ∘ₗ Aop P = (LinearMap.mulLeft F (ι (qΛ P)) - Aop P) ∘ₗ Tmul := sorry

/-! ### Section 4: triangular basis -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((Aop P - 1) ^ n)
theorem W_even (k : ℕ) : W P (2*k) = Submodule.map (LinearMap.mulLeft F (wΛ P ^ k |> ι)) ⊤ := sorry
theorem W_odd (k : ℕ) : W P (2*k+1) =
   Submodule.map (LinearMap.mulLeft F (ι (wΛ P ^ k) * (T 1 - C (c P)))) ⊤ := sorry

def h : V F := T 1 - C (c P ^ 2) * T (-1)
/-- e_1,e_2,… (0-indexed: e (2k) = h^k, e (2k+1) = h^k (t-c)) -/
def e (n : ℕ) : V F := if n % 2 = 0 then h P ^ (n/2) else h P ^ (n/2) * (T 1 - C (c P))

/-- Lemma 2.1 -/
theorem filtration_basis {X : ℕ → Submodule F (V F)} (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

theorem e_basis : ∃ b : Module.Basis ℕ F (V F), ⇑b = e P := sorry
theorem W_eq_span (n : ℕ) : W P n = Submodule.span F (e P '' {j | n ≤ j}) := sorry
theorem t_on_e (k : ℕ) :
    T 1 * e P (2*k) = C (c P) * e P (2*k) + e P (2*k+1) ∧
    T 1 * e P (2*k+1) = -C (c P) * e P (2*k+1) + C (c P) * e P (2*k+2) + e P (2*k+3) := sorry

/-- matrix of an endomorphism in the basis e (column j = coordinates of φ(e_j)). -/
def mat (b : Module.Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F := fun i j => b.repr (φ (b j)) i
def IsColFin (M : Matrix ℕ ℕ F) : Prop := ∀ j, {i | M i j ≠ 0}.Finite
def IsLowerUni (M : Matrix ℕ ℕ F) : Prop := (∀ i j, i < j → M i j = 0) ∧ ∀ i, M i i = 1
def IsLower (M : Matrix ℕ ℕ F) : Prop := ∀ i j, i < j → M i j = 0
def Periodic4 (M : Matrix ℕ ℕ F) : Prop := ∀ i j, M (i+4) (j+4) = M i j

theorem A_lower_unitri (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e P) : IsLowerUni (mat b (Aop P)) := sorry
theorem t_lower (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e P) : IsLower (mat b (Tmul (F:=F))) := sorry
theorem periodic (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e P) :
    Periodic4 (mat b (Aop P)) ∧ Periodic4 (mat b (Tmul (F:=F))) := sorry
-- proof: h² ∈ Λ, h² e_j = e_{j+4}, A, t commute with h².

/-! ### Section 5 -/
theorem lin_of_conj (S : V F →ₗ[F] V F) (hS : S ∘ₗ Aop P = (LinearMap.mulLeft F (ι (qΛ P)) - Aop P) ∘ₗ S) :
    IsΛLinear S := sorry
-- key steps: D := S z - z S satisfies D z = (c² - z) D ; D(V) ⊆ ⋂ (c²-z)^n V = 0 via t-span δ.

/-! ### Section 6 : 2×2 matrices over Λ -/
open Matrix in
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![pΛ P, -(T 1 * rΛ P); rΛ P, sΛ P]

theorem comm_form (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * Amat P = Amat P * T') :
    ∃ α β : Λ F, T' = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P := sorry

/-- ord γ = lowest exponent of a nonzero Laurent polynomial. -/
def ord (γ : Λ F) : WithTop ℤ := sorry  -- ⊤ if γ = 0, else the least n with coeff n ≠ 0 (support.min')

theorem ord_det (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + qΛ P * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry

theorem units_form (α β : Λ F) (hd : IsUnit (α^2 + qΛ P * α * β + β^2)) :
    ∃ (l : Fˣ) (i j : ℤ), (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P)
        = (C (l : F) * T j) • (Amat P ^ i) := sorry

/-! ### Section 7 -/
/-- every S ∈ GL(V) with S A S⁻¹ = A⁻¹ has S² = λ² t^{4j+2}; in particular S² ≠ 1. -/
theorem prop_7_1 (S : (V F →ₗ[F] V F)ˣ) (hS : (S : V F →ₗ[F] V F) ∘ₗ Aop P
      = (LinearMap.mulLeft F (ι (qΛ P)) - Aop P) ∘ₗ S) :
    ∃ (l : Fˣ) (j : ℤ), (S : V F →ₗ[F] V F) ∘ₗ S = LinearMap.mulLeft F (C (l:F)^2 * T (4*j+2)) := sorry

theorem S_sq_ne_one (S : (V F →ₗ[F] V F)ˣ) (hS : S * (Aunit P) * S⁻¹ = (Aunit P)⁻¹) : S * S ≠ 1 := sorry

/-! ### Theorem 1.1 -/
/-- matrix of φ ∈ End(ℕ →₀ F): column j = φ(e_j); column-finite automatically. -/
def cfMat (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

theorem main (hF : 4 ≤ Cardinal.mk F) :
    ∃ A Pm : (Module.End F (ℕ →₀ F))ˣ,
      IsLowerUni (cfMat (A : Module.End F (ℕ →₀ F))) ∧ IsLower (cfMat (Pm : Module.End F (ℕ →₀ F))) ∧
      Periodic4 (cfMat (A : Module.End F (ℕ →₀ F))) ∧ Periodic4 (cfMat (Pm : Module.End F (ℕ →₀ F))) ∧
      Pm * A * Pm⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : (Module.End F (ℕ →₀ F))ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ A = S₁ * S₂ := sorry
end TwoInv
