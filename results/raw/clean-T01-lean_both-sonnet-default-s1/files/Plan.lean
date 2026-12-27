import Mathlib
open LaurentPolynomial

noncomputable section
namespace TwoInv
variable {F : Type*} [Field F]

/-! ## §3 Setup: V = F[t,t⁻¹], Λ = F[z,z⁻¹] with z = t² -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
def tt : V F := T 1
def zz : V F := T 2
/-- Λ as an abstract Laurent ring, embedded into V by z ↦ t². -/
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F
def ι : Λ F →+* V F := sorry   -- e.g. `AddMonoidAlgebra.lift` / `LaurentPolynomial.eval₂`-style; T n ↦ T (2n)
lemma ι_T (n : ℤ) : ι (T n : Λ F) = (T (2*n) : V F) := sorry

/-- admissible parameter -/
structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1
def Param.m (P : Param F) : F := P.u - 1
def Param.c (P : Param F) : F := -(P.m)/P.u

def p (P : Param F) : Λ F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 2   -- coefficients in (3.1)
def r (P : Param F) : Λ F := C P.m + C (P.u^2) * T 1
def s (P : Param F) : Λ F := 1 - C (P.u^2) * T 1
def w (P : Param F) : Λ F := C (P.u^2) * T 1 - C (P.m^2)
def q (P : Param F) : Λ F := 2 + T 1 * w P
/-- Λ-linear map of V with matrix (3.2): A 1 = p + t r, A t = -z r + t s. -/
def Amap (P : Param F) : V F →ₗ[F] V F := sorry  -- defined by  f + t g ↦ ... on the Λ-basis (1,t)
lemma Amap_one (P : Param F) : Amap P 1 = ι (p P) + tt * ι (r P) := sorry
lemma Amap_t (P : Param F) : Amap P tt = - zz * ι (r P) + tt * ι (s P) := sorry
def Aunit (P : Param F) : (Module.End F (V F))ˣ := sorry -- from det = 1
abbrev Ainv (P : Param F) : Module.End F (V F) := ((Aunit P)⁻¹ : (Module.End F (V F))ˣ)

/-- Lemma 3.1 -/
lemma det_A (P : Param F) : p P * s P + T 1 * (r P)^2 = 1 := sorry                      -- (a)
lemma p_add_s (P : Param F) : p P + s P = q P := sorry
lemma A_add_Ainv (P : Param F) : (Aunit P : Module.End F (V F)) + (Ainv P) = LinearMap.mulLeft F (ι (q P)) := sorry -- (b)
lemma A_sub_one_sq (P : Param F) : ((Aunit P : Module.End F (V F)) - 1)^2
    = LinearMap.mulLeft F (zz * ι (w P)) * (Aunit P : Module.End F (V F)) := sorry
lemma t_conj (P : Param F) : (LinearMap.mulLeft F tt) * (Aunit P : Module.End F (V F)) = (Ainv P) * LinearMap.mulLeft F tt := sorry -- (c)

/-! ## §4 Triangular basis -/
/-- W n = range (A - 1)^n -/
def W (P : Param F) (n : ℕ) : Submodule F (V F) := LinearMap.range (((Aunit P : Module.End F (V F)) - 1)^n)
def h (P : Param F) : V F := tt - C (P.c^2) * T (-1)
lemma W_even (P : Param F) (k : ℕ) : W P (2*k) = LinearMap.range (LinearMap.mulLeft F ((ι (w P))^k)) := sorry -- w^k V
lemma W_odd (P : Param F) (k : ℕ) : W P (2*k+1) = LinearMap.range (LinearMap.mulLeft F ((ι (w P))^k * (tt - C P.c))) := sorry -- stated as w^k (t-c) V; use ideal-span in final file
/-- (4.2), indexed from 0 -/
def e (P : Param F) : ℕ → V F
  | n => if n % 2 = 0 then (h P)^(n/2) else (h P)^(n/2) * (tt - C P.c)
/-- Prop 4.2: basis -/
def eBasis (P : Param F) : Module.Basis ℕ F (V F) := sorry
lemma eBasis_apply (P : Param F) (n : ℕ) : eBasis P n = e P n := sorry
lemma W_eq_span (P : Param F) (n : ℕ) : W P n = Submodule.span F (e P '' {j | n ≤ j}) := sorry
/-- matrix of an endomorphism in basis e (column-finite by construction) -/
def mat (P : Param F) (φ : Module.End F (V F)) (i j : ℕ) : F := (eBasis P).repr (φ (e P j)) i
lemma A_lower_unitri (P : Param F) (i j : ℕ) (hij : i < j) : mat P (Aunit P : Module.End F (V F)) i j = 0 := sorry
lemma A_diag (P : Param F) (i : ℕ) : mat P (Aunit P : Module.End F (V F)) i i = 1 := sorry
lemma t_lower (P : Param F) (i j : ℕ) (hij : i < j) : mat P (LinearMap.mulLeft F tt) i j = 0 := sorry
lemma t_rel_odd (P : Param F) (k : ℕ) : tt * e P (2*k) = C P.c * e P (2*k) + e P (2*k+1) := sorry
lemma t_rel_even (P : Param F) (k : ℕ) :
  tt * e P (2*k+1) = -C P.c * e P (2*k+1) + C P.c * e P (2*k+2) + e P (2*k+3) := sorry
lemma h_sq_shift (P : Param F) (j : ℕ) : (h P)^2 * e P j = e P (j+4) := sorry
lemma mat_periodic (P : Param F) (φ : Module.End F (V F))
    (hφ : φ * LinearMap.mulLeft F ((h P)^2) = LinearMap.mulLeft F ((h P)^2) * φ) (i j : ℕ) :
    mat P φ (i+4) (j+4) = mat P φ i j := sorry

/-! ## §5 Linearity -/
lemma lambda_linear (P : Param F) (S : Module.End F (V F)) (hS : S * Aunit P = (Ainv P) * S) :
    S * LinearMap.mulLeft F zz = LinearMap.mulLeft F zz * S := sorry

/-! ## §6 2×2 matrices over Λ -/
abbrev M2 (F : Type*) [Field F] := Matrix (Fin 2) (Fin 2) (Λ F)
def Amat (P : Param F) : M2 F := !![p P, -(T 1 * r P); r P, s P]
lemma comm_Amat (P : Param F) (Tm : M2 F) (h : Tm * Amat P = Amat P * Tm) :
    ∃ α β : Λ F, Tm = α • (1 : M2 F) + β • Amat P := sorry          -- Lemma 6.1
lemma det_comb (P : Param F) (α β : Λ F) : (α • (1 : M2 F) + β • Amat P).det = α^2 + q P * α * β + β^2 := sorry
/-- order = lowest exponent; use `LaurentPolynomial` support min, or `AddMonoidAlgebra.supp`. -/
def ord (f : Λ F) : WithTop ℤ := ⨅ n ∈ {n : ℤ | f.coeff n ≠ 0}, (n : WithTop ℤ)
lemma ord_det (P : Param F) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + q P * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry   -- Lemma 6.2
/-- Prop 6.3 -/
lemma unit_det_form (P : Param F) (α β : Λ F) (hd : IsUnit (α^2 + q P * α * β + β^2)) :
    ∃ (l : Fˣ) (j i : ℤ), α • (1 : M2 F) + β • Amat P
      = (C (l : F) * T j) • (Amat P)^i := sorry    -- zpow via Matrix inverse (det = 1)

/-! ## §7 -/
lemma conj_form (P : Param F) (S : (Module.End F (V F))ˣ)
    (hS : (S : Module.End F (V F)) * Aunit P * ↑S⁻¹ = (Ainv P)) :
    ∃ (l : Fˣ) (j i : ℤ), (S : Module.End F (V F)) =
      LinearMap.mulLeft F (C (l:F) * T (2*j)) * (((Aunit P)^i : (Module.End F (V F))ˣ) : Module.End F (V F))
        * LinearMap.mulLeft F tt := sorry    -- Prop 7.1, first part (zpow in units)
lemma conj_sq (P : Param F) (S : (Module.End F (V F))ˣ)
    (hS : (S : Module.End F (V F)) * Aunit P * ↑S⁻¹ = (Ainv P)) :
    (S : Module.End F (V F))^2 ≠ 1 := sorry

/-- not a product of two involutions -/
def IsInvolution {G : Type*} [Group G] (g : G) : Prop := g * g = 1
lemma not_prod_two_invol (P : Param F) (a b : (Module.End F (V F))ˣ) (ha : IsInvolution a) (hb : IsInvolution b) :
    a * b ≠ Aunit P := sorry

/-! ## Theorem 1.1 in matrix language (indices from 0) -/
/-- matrix of φ ∈ End(ℕ →₀ F): entry (i,j) = coordinate i of φ(e_j). -/
def matrixOf {F : Type*} [Field F] (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i
theorem main (hF : 4 ≤ Nat.card F ∨ Infinite F) :   -- i.e. ∃ u ∉ {0,1,-1}
    ∃ A B : (Module.End F (ℕ →₀ F))ˣ,
      (∀ i j, i < j → matrixOf (A : Module.End F (ℕ →₀ F)) i j = 0) ∧ (∀ i, matrixOf (A : Module.End F (ℕ →₀ F)) i i = 1) ∧   -- A ∈ LT(F)
      (∀ i j, i < j → matrixOf (B : Module.End F (ℕ →₀ F)) i j = 0) ∧                              -- P lower triangular
      B * A * B⁻¹ = A⁻¹ ∧
      (¬ ∃ S₁ S₂ : (Module.End F (ℕ →₀ F))ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ A = S₁ * S₂) ∧
      (∀ i j, matrixOf (A : Module.End F (ℕ →₀ F)) (i+4) (j+4) = matrixOf (A : Module.End F (ℕ →₀ F)) i j) ∧
      (∀ i j, matrixOf (B : Module.End F (ℕ →₀ F)) (i+4) (j+4) = matrixOf (B : Module.End F (ℕ →₀ F)) i j) := sorry
end TwoInv
