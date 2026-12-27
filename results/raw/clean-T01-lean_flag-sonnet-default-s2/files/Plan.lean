import Mathlib
open LaurentPolynomial

namespace TwoInv
noncomputable section

variable (F : Type*) [Field F]

abbrev V := LaurentPolynomial F
/-- Λ = F[z,z⁻¹], an abstract copy; acts on V through z ↦ t². -/
abbrev Λ := LaurentPolynomial F

def ι : Λ F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ))

instance : Module (Λ F) (V F) := Module.compHom (V F) (ι F).toRingHom

lemma ι_T (n : ℤ) : ι F (T n) = T (2*n) := sorry
lemma ι_injective : Function.Injective (ι F) := sorry
/-- (1, t) is a Λ-basis of V -/
def basis12 : Module.Basis (Fin 2) (Λ F) (V F) := sorry
/-- an F-linear map is Λ-linear iff it commutes with multiplication by z = t² -/
lemma lambda_linear_iff (S : V F →ₗ[F] V F) :
    (∃ S' : V F →ₗ[Λ F] V F, S'.restrictScalars F = S) ↔ S ∘ₗ LinearMap.mulLeft F (T 2) = LinearMap.mulLeft F (T 2) ∘ₗ S := sorry

variable {F}
structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

lemma exists_param (h : 4 ≤ Cardinal.mk F) : Nonempty (Param F) := sorry

variable (P : Param F)
def Param.m : F := P.u - 1
def p : Λ F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 2
def r : Λ F := C P.m + C (P.u^2) * T 1
def s : Λ F := 1 - C (P.u^2) * T 1
def w : Λ F := C (P.u^2) * T 1 - C (P.m^2)
def q : Λ F := 2 + T 1 * w P

def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![p P, -(T 1 * r P); r P, s P]
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- A : V → V, F-linear (indeed Λ-linear) -/
def A : V F →ₗ[F] V F :=
  (Matrix.toLin (basis12 F) (basis12 F) (Amat P)).restrictScalars F
lemma A_bij : Function.Bijective (A P) := sorry
def Aunit : (V F →ₗ[F] V F)ˣ := (Module.End.isUnit_iff _ |>.2 (A_bij P)).unit
/-- multiplication by t -/
def tm : V F →ₗ[F] V F := LinearMap.mulLeft F (T 1)

/-- Lemma 3.1 -/
lemma det_Amat : (Amat P).det = 1 := sorry
lemma p_add_s : p P + s P = q P := sorry
lemma A_sq : A P ∘ₗ A P - LinearMap.mulLeft F (ι F (q P)) ∘ₗ A P + LinearMap.id = 0 := sorry
/-- tA = A⁻¹t, i.e. t A t⁻¹ = A⁻¹ -/
lemma t_conj : ∃ Ainv : V F →ₗ[F] V F, A P ∘ₗ Ainv = LinearMap.id ∧ Ainv ∘ₗ A P = LinearMap.id
    ∧ tm ∘ₗ A P = Ainv ∘ₗ tm := sorry

/-! ### Section 4 -/
def c : F := -(P.m)/P.u
lemma c_ne : c P ≠ 0 := sorry
lemma w_eq : w P = C (P.u^2) * (T 2 - C (c P ^ 2)) := sorry
def hh : V F := T 1 - C (c P ^ 2) * T (-1)
/-- e_{2k+1}=h^k, e_{2k+2}=h^k(t-c); 0-indexed: e n for n = 2k, 2k+1 -/
def e (n : ℕ) : V F := hh P ^ (n/2) * (if n % 2 = 0 then 1 else T 1 - C (c P))

/-- W n = (A - id)^n V -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((A P - LinearMap.id)^n)
lemma W_even (k : ℕ) :
  W P (2*k) = ((Ideal.span {ι F (w P) ^ k} : Ideal (V F)).restrictScalars F) := sorry  -- w ↦ ι (w P)
lemma W_odd (k : ℕ) :
  W P (2*k+1) = ((Ideal.span {ι F (w P) ^ k * (T 1 - C (c P))} : Ideal (V F)).restrictScalars F) := sorry

/-- Lemma 2.1, abstractly -/
lemma filtration_basis {V' : Type*} [AddCommGroup V'] [Module F V'] (X : ℕ → Submodule F V')
    (hX : Antitone X) (hX0 : X 0 = ⊤) (e : ℕ → V') (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1))
    (hspan : Submodule.span F (Set.range e) = ⊤) :
    LinearIndependent F e ∧ ∀ n, X n = Submodule.span F (e '' {j | n ≤ j}) := sorry

lemma e_linIndep : LinearIndependent F (e P) := sorry
lemma e_span : Submodule.span F (Set.range (e P)) = ⊤ := sorry
def eBasis : Module.Basis ℕ F (V F) := Module.Basis.mk (e_linIndep P) (e_span P).ge

/-- matrix entry (i,j) of φ in the basis e -/
def ent (φ : V F →ₗ[F] V F) (i j : ℕ) : F := (eBasis P).repr (φ (e P j)) i
def LowerTri (φ : V F →ₗ[F] V F) : Prop := ∀ i j, i < j → ent P φ i j = 0
def LowerUniTri (φ : V F →ₗ[F] V F) : Prop := LowerTri P φ ∧ ∀ j, ent P φ j j = 1
def Per4 (φ : V F →ₗ[F] V F) : Prop := ∀ i j, ent P φ (i+4) (j+4) = ent P φ i j

lemma A_lowerUniTri : LowerUniTri P (A P) := sorry
lemma t_lowerTri : LowerTri P (tm) := sorry
/-- (4.3) -/
lemma t_e_even (k : ℕ) : tm (e P (2*k)) = C (c P) * e P (2*k) + e P (2*k+1) := sorry
lemma t_e_odd (k : ℕ) : tm (e P (2*k+1)) =
    -C (c P) * e P (2*k+1) + C (c P) * e P (2*k+2) + e P (2*k+3) := sorry
lemma A_per4 : Per4 P (A P) := sorry
lemma t_per4 : Per4 P tm := sorry

/-! ### Section 5 -/
lemma lambda_linear_of_conj (S : V F →ₗ[F] V F) (hS : S ∘ₗ A P = (Classical.choose (t_conj P)) ∘ₗ S) :
    S ∘ₗ LinearMap.mulLeft F (T 2) = LinearMap.mulLeft F (T 2) ∘ₗ S := sorry

/-! ### Section 6: commutant of A in M₂(Λ) -/
lemma commutant (Tm : Matrix (Fin 2) (Fin 2) (Λ F)) (h : Tm * Amat P = Amat P * Tm) :
    ∃ α β : Λ F, Tm = α • (1 : Matrix _ _ _) + β • Amat P := sorry
lemma det_comb (α β : Λ F) : (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P).det
    = α^2 + q P * α * β + β^2 := sorry
/-- order of a Laurent polynomial: lowest exponent, ⊤ for 0 -/
def ord (f : Λ F) : WithTop ℤ := sorry   -- e.g. via f.support.min
lemma ord_det (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + q P * α * β + β^2) = min (2 • ord (α+β)) (2 • ord β + 1) := sorry
lemma units_of_comb (α β : Λ F) (hU : IsUnit (α^2 + q P * α * β + β^2)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧ α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P
       = (C l * T j : Λ F) • (Amat P ^ i) := sorry   -- Prop 6.3 (zpow of the matrix, det A = 1)

/-! ### Section 7 -/
lemma conj_form (S : V F →ₗ[F] V F) (hS : Function.Bijective S) (hc : S ∘ₗ A P = (Classical.choose (t_conj P)) ∘ₗ S) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧ S = (l • (LinearMap.mulLeft F (T (2*j)))) ∘ₗ (((Aunit P)^i).val ∘ₗ tm) := sorry
lemma S_sq (S : V F →ₗ[F] V F) (hS : Function.Bijective S) (hc : S ∘ₗ A P = (Classical.choose (t_conj P)) ∘ₗ S) :
    ∃ (l : F) (j : ℤ), l ≠ 0 ∧ S ∘ₗ S = l • LinearMap.mulLeft F (T (4*j+2)) := sorry
lemma S_sq_ne_id (S : V F →ₗ[F] V F) (hS : Function.Bijective S) (hc : S ∘ₗ A P = (Classical.choose (t_conj P)) ∘ₗ S) :
    S ∘ₗ S ≠ LinearMap.id := sorry

/-- Theorem 1.1, in GL(V) for the basis e; GL_cf(F) is identified with GL(V) via `ent`. -/
theorem main (hF : 4 ≤ Cardinal.mk F) :
    ∃ (P : Param F) (A' P' : (V F →ₗ[F] V F)ˣ),
      LowerUniTri P A'.val ∧ LowerTri P P'.val ∧ Per4 P A'.val ∧ Per4 P P'.val ∧
      P' * A' * P'⁻¹ = A'⁻¹ ∧
      ¬ ∃ S₁ S₂ : (V F →ₗ[F] V F)ˣ, S₁^2 = 1 ∧ S₂^2 = 1 ∧ A' = S₁ * S₂ := sorry
end
end TwoInv
