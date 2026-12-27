import Mathlib
open LaurentPolynomial
noncomputable section
namespace NhanLT

variable {F : Type*} [Field F]

/-- V = F[t,t⁻¹] and Λ = F[z,z⁻¹] (z = t²), with Λ ↪ V, z ↦ t². -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F

def t : V F := T 1
def zL : Λ F := T 1
/-- the embedding Λ → V, z ↦ t². -/
def ι : Λ F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ))  -- n ↦ 2n

/-- V as Λ-module (restriction of scalars along ι). -/
instance moduleΛV : Module (Λ F) (V F) := Module.compHom (V F) (ι (F := F)).toRingHom

/-- Fact: V is free over Λ on 1, t (Section 3). -/
def basisV : Module.Basis (Fin 2) (Λ F) (V F) := sorry

-- Parameters (3.1), (3.3): u ∉ {0,1,-1}, m = u-1.
section params
variable (u : F)
def m : F := u - 1
def p : Λ F := 1 + LaurentPolynomial.C (2*u-1) * zL + LaurentPolynomial.C (u^2) * zL^2
def r : Λ F := LaurentPolynomial.C (m u) + LaurentPolynomial.C (u^2) * zL
def s : Λ F := 1 - LaurentPolynomial.C (u^2) * zL
def w : Λ F := LaurentPolynomial.C (u^2) * zL - LaurentPolynomial.C (m u ^ 2)
def q : Λ F := 2 + zL * w u

/-- matrix (3.2) of A in basis (1,t) -/
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![p u, -(zL * r u); r u, s u]
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, zL; 1, 0]

/-- The F-linear map A on V (Λ-linear with matrix `Amat`). -/
def A : V F →ₗ[F] V F := LinearMap.restrictScalars F (Matrix.toLin basisV basisV (Amat u))

variable (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1)
include hu0 hu1 hu2

/-- Lemma 3.1 -/
lemma det_Amat : (Amat u).det = 1 := sorry
lemma p_add_s : p u + s u = q u := sorry
/-- A is an automorphism -/
def Aunit (u : F) (_ : u ≠ 0) (_ : u ≠ 1) (_ : u ≠ -1) : (Module.End F (V F))ˣ := sorry
lemma A_add_Ainv : (A u) + ((Aunit u hu0 hu1 hu2).inv) = LinearMap.mulLeft F (ι (q u)) := sorry
lemma A_sub_id_sq : (A u - 1)^2 = LinearMap.mulLeft F (ι (zL * w u)) * A u := sorry
lemma t_A_t_inv : LinearMap.mulLeft F (t (F:=F)) * A u
    = (Aunit u hu0 hu1 hu2).inv * LinearMap.mulLeft F (t (F:=F)) := sorry

/-! ### Section 4: triangular basis -/
def c : F := -(m u)/u
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((A u - 1)^n)

lemma W_even (k : ℕ) : W u (2*k) = (Ideal.span {ι (w u)} ^ k).restrictScalars F |> id := sorry -- = wᵏ V
lemma W_odd (k : ℕ) : W u (2*k+1) = Submodule.span F {x | ∃ y, x = ι (w u)^k * (t - LaurentPolynomial.C (c u)) * y} := sorry

/-- h = t - c² t⁻¹ -/
def h : V F := t - LaurentPolynomial.C (c u ^ 2) * T (-1)
/-- the sequence (4.2), 0-indexed: e (2k) = hᵏ, e (2k+1) = hᵏ (t-c). -/
def e : ℕ → V F
  | n => if n % 2 = 0 then h u ^ (n/2) else h u ^ (n/2) * (t - LaurentPolynomial.C (c u))
/-- Prop 4.2 : (e n) is a basis -/
def eBasis (u : F) (_ : u ≠ 0) (_ : u ≠ 1) (_ : u ≠ -1) : Module.Basis ℕ F (V F) := sorry
lemma eBasis_apply (n : ℕ) : eBasis u hu0 hu1 hu2 n = e u n := sorry

end params

/-! ### The group GL_cf(F) and the statement -/
abbrev Vc (F : Type*) [Field F] := ℕ →₀ F
/-- entries of the column-finite matrix of φ -/
def entry (φ : Module.End F (Vc F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLowerUnitri (φ : Module.End F (Vc F)) : Prop :=
  (∀ i j, i < j → entry φ i j = 0) ∧ ∀ i, entry φ i i = 1
def IsLowerTri (φ : Module.End F (Vc F)) : Prop := ∀ i j, i < j → entry φ i j = 0
def Periodic4 (φ : Module.End F (Vc F)) : Prop := ∀ i j, entry φ (i+4) (j+4) = entry φ i j
def IsInvolution {G : Type*} [Group G] (g : G) : Prop := g * g = 1
def ProdTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, IsInvolution a ∧ IsInvolution b ∧ g = a * b

section
variable (u : F) (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1)
include hu0 hu1 hu2

/-- Prop 4.2 (matrix form): A ∈ LT, t lower triangular, 4-periodic, and (4.3). -/
lemma prop42_A : IsLowerUnitri ((eBasis u hu0 hu1 hu2).repr.toLinearMap.comp
    ((A u).comp (eBasis u hu0 hu1 hu2).repr.symm.toLinearMap)) := sorry
lemma prop42_A_periodic : Periodic4 ((eBasis u hu0 hu1 hu2).repr.toLinearMap.comp
    ((A u).comp (eBasis u hu0 hu1 hu2).repr.symm.toLinearMap)) := sorry
lemma prop42_t_tri : IsLowerTri ((eBasis u hu0 hu1 hu2).repr.toLinearMap.comp
    ((LinearMap.mulLeft F (t (F:=F))).comp (eBasis u hu0 hu1 hu2).repr.symm.toLinearMap)) := sorry
lemma prop42_t_periodic : Periodic4 ((eBasis u hu0 hu1 hu2).repr.toLinearMap.comp
    ((LinearMap.mulLeft F (t (F:=F))).comp (eBasis u hu0 hu1 hu2).repr.symm.toLinearMap)) := sorry
lemma t_mul_e_odd (k : ℕ) : t * e u (2*k) = LaurentPolynomial.C (c u) * e u (2*k) + e u (2*k+1) := sorry
lemma t_mul_e_even (k : ℕ) : t * e u (2*k+1)
    = -LaurentPolynomial.C (c u) * e u (2*k+1) + LaurentPolynomial.C (c u) * e u (2*k+2) + e u (2*k+3) := sorry
/- NB: with 0-indexing the paper's (4.3) reads: t e_{2k}=c e_{2k}+e_{2k+1};
   t e_{2k+1} = -c e_{2k+1} + c e_{2k+2} + e_{2k+3}. -/

/-! ### Section 5 -/
lemma lambda_linear (S : V F →ₗ[F] V F)
    (hS : S * A u = (Aunit u hu0 hu1 hu2).inv * S) :
    S * LinearMap.mulLeft F (ι zL) = LinearMap.mulLeft F (ι zL) * S := sorry

/-! ### Section 6 : 2×2 matrices over Λ -/
lemma commute_Amat (T : Matrix (Fin 2) (Fin 2) (Λ F)) (hT : T * Amat u = Amat u * T) :
    ∃ α β : Λ F, T = Matrix.scalar _ α + β • Amat u := sorry
lemma det_alpha_beta (α β : Λ F) :
    (Matrix.scalar (Fin 2) α + β • Amat u).det = α^2 + q u * α * β + β^2 := sorry
/-- ord on Λ = F[z,z⁻¹] -/
def ord (γ : Λ F) : WithTop ℤ := (AddMonoidAlgebra.coeffEquiv γ).support.inf (fun n => (n : WithTop ℤ))
lemma ord_quadratic (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + q u * α * β + β^2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry
lemma unit_form (α β : Λ F) (hdet : IsUnit (α^2 + q u * α * β + β^2)) :
    ∃ (l : Fˣ) (i j : ℤ), Matrix.scalar (Fin 2) α + β • Amat u
      = (LaurentPolynomial.C (l:F) * T j : Λ F) • (Amat u ^ i) := sorry   -- Prop 6.3 (zpow in GL₂ via det=1)

/-! ### Section 7 -/
lemma prop71 (S : (Module.End F (V F))ˣ)
    (hS : S * Aunit u hu0 hu1 hu2 * S⁻¹ = (Aunit u hu0 hu1 hu2)⁻¹) :
    ∃ (l : Fˣ) (i j : ℤ), (S : Module.End F (V F)) =
      LinearMap.mulLeft F (LaurentPolynomial.C (l:F) * T (2*j) : V F) * ((Aunit u hu0 hu1 hu2 ^ i : (Module.End F (V F))ˣ) : Module.End F (V F))
        * LinearMap.mulLeft F (t (F:=F)) := sorry
lemma prop71_sq (S : (Module.End F (V F))ˣ)
    (hS : S * Aunit u hu0 hu1 hu2 * S⁻¹ = (Aunit u hu0 hu1 hu2)⁻¹) : S * S ≠ 1 := sorry

end

/-- Theorem 1.1 -/
theorem main (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : (Module.End F (Vc F))ˣ,
      IsLowerUnitri (A : Module.End F (Vc F)) ∧ IsLowerTri (P : Module.End F (Vc F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧ Periodic4 (A : Module.End F (Vc F)) ∧ Periodic4 (P : Module.End F (Vc F)) ∧
      ¬ ProdTwoInvolutions A := sorry

end NhanLT
