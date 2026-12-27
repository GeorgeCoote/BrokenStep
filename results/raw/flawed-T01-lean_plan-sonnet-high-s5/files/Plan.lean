import Mathlib

open LaurentPolynomial

noncomputable section
namespace TriInv

/-! ## §0  Parameters -/

/-- The choice of `u ∈ F \ {0,1,-1}` (§3). -/
structure Param (F : Type*) [Field F] where
  u : F
  u_ne_zero : u ≠ 0
  u_ne_one : u ≠ 1
  u_ne_neg_one : u ≠ -1

variable {F : Type*} [Field F]

/-- A field with ≥ 4 elements has an admissible `u`. -/
theorem exists_param (h : 4 ≤ Cardinal.mk F) : Nonempty (Param F) := sorry

/-! ## §3  Λ = F[z,z⁻¹] ⊆ V = F[t,t⁻¹] -/

abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F
abbrev V (F : Type*) [Field F] := LaurentPolynomial F

/-- `t ∈ V`. -/
def t : V F := T 1
/-- `z ∈ Λ`. -/
def z : Λ F := T 1

/-- the inclusion `Λ ↪ V`, `z ↦ t²`. -/
def ι : Λ F →ₐ[F] V F := sorry
-- (e.g. `AddMonoidAlgebra.lift F ℤ (V F)` applied to the monoid hom `Multiplicative ℤ →* V F`,
--  `n ↦ T (2 * n.toAdd)`.)
theorem ι_T (n : ℤ) : ι (T n : Λ F) = (T (2 * n) : V F) := sorry
theorem ι_z : ι (z : Λ F) = t ^ 2 := sorry
theorem ι_injective : Function.Injective (ι : Λ F →ₐ[F] V F) := sorry

/-- `V` as a `Λ`-algebra (used locally). -/
@[instance_reducible] def ΛAlg : Algebra (Λ F) (V F) := (ι : Λ F →ₐ[F] V F).toRingHom.toAlgebra

/-- `V` is free over `Λ` with basis `1, t`. -/
def evenOddBasis : @Module.Basis (Fin 2) (Λ F) (V F) _ _ ΛAlg.toModule := sorry
theorem evenOddBasis_zero : (evenOddBasis (F := F)) 0 = 1 := sorry
theorem evenOddBasis_one : (evenOddBasis (F := F)) 1 = t := sorry

section
variable (P : Param F)

/-- scalar constants -/
def Param.m : F := P.u - 1
theorem Param.m_ne_zero : P.m ≠ 0 := sorry

/-- (3.1) and (3.3), elements of Λ -/
def pΛ : Λ F := 1 + C (2 * P.u - 1) * z + C (P.u ^ 2) * z ^ 2
def rΛ : Λ F := C P.m + C (P.u ^ 2) * z
def sΛ : Λ F := 1 - C (P.u ^ 2) * z
def wΛ : Λ F := C (P.u ^ 2) * z - C (P.m ^ 2)
def qΛ : Λ F := 2 + z * wΛ P

/-- (3.2): the matrix of `A` over `Λ` in the basis `1, t`. -/
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![pΛ P, -(z * rΛ P); rΛ P, sΛ P]

/-- `A`, as a `Λ`-linear endomorphism of `V`, then regarded as `F`-linear. -/
def Aend (P : Param F) : Module.End F (V F) :=
  letI := (ΛAlg (F := F)); sorry -- (Matrix.toLin evenOddBasis evenOddBasis (Amat P)).restrictScalars F

/-- multiplication by `g ∈ V` as an `F`-endomorphism -/
def mulV (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

/-- Lemma 3.1(a),(b): `A + A⁻¹ = q`, `det A = 1` -/
theorem det_Amat : (Amat P).det = 1 := sorry
theorem Amat_add_inv : (Amat P)⁻¹ = (qΛ P) • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) - Amat P := sorry

/-- `A` as an element of `GL(V)` (inverse `q - A`). -/
def Aunit (P : Param F) : (Module.End F (V F))ˣ := sorry

theorem Aunit_add_inv : (Aunit P : Module.End F (V F)) + ((Aunit P)⁻¹ : (Module.End F (V F))ˣ)
    = mulV (ι (qΛ P)) := sorry
theorem Aunit_sub_one_sq : ((Aunit P : Module.End F (V F)) - 1) ^ 2
    = mulV (ι (z * wΛ P)) * (Aunit P : Module.End F (V F)) := sorry
/-- Lemma 3.1(c): `t A t⁻¹ = A⁻¹` -/
theorem t_conj : (mulV (t : V F)) * (Aunit P : Module.End F (V F))
    = (((Aunit P)⁻¹ : (Module.End F (V F))ˣ) : Module.End F (V F)) * mulV t := sorry

/-! ## §4  Triangular basis -/

/-- `c = -m/u` -/
def Param.c : F := -P.m / P.u
theorem Param.c_ne_zero : P.c ≠ 0 := sorry
/-- (4.1) `w = u² (t-c)(t+c)` in `V` -/
theorem w_factor : ι (wΛ P) = C (P.u ^ 2) * (t - C P.c) * (t + C P.c) := sorry

/-- `W n = (A - id)^n (V)` -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((Aunit P : Module.End F (V F)) - 1) ^ n)

/-- Lemma 4.1 -/
theorem W_even (k : ℕ) : W P (2 * k) = (Ideal.span {ι (wΛ P) ^ k} : Ideal (V F)).restrictScalars F := sorry
theorem W_odd (k : ℕ) :
    W P (2 * k + 1) = (Ideal.span {ι (wΛ P) ^ k * (t - C P.c)} : Ideal (V F)).restrictScalars F := sorry

/-- `h = t - c² t⁻¹` -/
def hV : V F := t - C (P.c ^ 2) * T (-1)

/-- (4.2), 0-indexed: `e (2k) = h^k`, `e (2k+1) = h^k (t-c)`. -/
def e (n : ℕ) : V F := hV P ^ (n / 2) * (if n % 2 = 0 then 1 else t - C P.c)

/-- Lemma 2.1 (abstract filtration lemma) -/
theorem filtration_basis {M : Type*} [AddCommGroup M] [Module F M] (X : ℕ → Submodule F M)
    (hX : Antitone X) (hX0 : X 0 = ⊤) (v : ℕ → M) (hv : ∀ n, v n ∈ X n ∧ v n ∉ X (n+1))
    (hspan : Submodule.span F (Set.range v) = ⊤) :
    LinearIndependent F v ∧ ∀ n, X n = Submodule.span F (v '' Set.Ici n) := sorry

/-- Proposition 4.2 (basis part) -/
def eBasis (P : Param F) : Module.Basis ℕ F (V F) := sorry
theorem eBasis_apply (n : ℕ) : eBasis P n = e P n := sorry

/-- matrix of an endomorphism w.r.t. a basis indexed by `ℕ` -/
def matOf (b : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : ℕ → ℕ → F :=
  fun i j => b.repr (φ (b j)) i

/-- Proposition 4.2: lower unitriangular, A-part -/
theorem A_lowerUni (i j : ℕ) :
    (i < j → matOf (eBasis P) (Aunit P) i j = 0) ∧
    (i = j → matOf (eBasis P) (Aunit P) i j = 1) := sorry
theorem t_lowerTri (i j : ℕ) (h : i < j) : matOf (eBasis P) (mulV t) i j = 0 := sorry
/-- (4.3) -/
theorem t_e_even (k : ℕ) : mulV t (e P (2*k)) = C P.c * e P (2*k) + e P (2*k+1) := sorry
theorem t_e_odd (k : ℕ) :
    mulV t (e P (2*k+1)) = -C P.c * e P (2*k+1) + C P.c * e P (2*k+2) + e P (2*k+3) := sorry
/-- periodicity: `h² ∈ Λ` and `h² e_j = e_{j+4}`; consequence for matrices. -/
theorem e_shift (j : ℕ) : hV P ^ 2 * e P j = e P (j + 4) := sorry
theorem A_periodic (i j : ℕ) :
    matOf (eBasis P) (Aunit P) (i+4) (j+4) = matOf (eBasis P) (Aunit P) i j := sorry
theorem t_periodic (i j : ℕ) :
    matOf (eBasis P) (mulV t) (i+4) (j+4) = matOf (eBasis P) (mulV t) i j := sorry

/-! ## §5  Conjugating maps are Λ-linear -/

/-- Lemma 5.1 -/
theorem lambda_linear (S : Module.End F (V F))
    (hS : S * (Aunit P : Module.End F (V F)) = (((Aunit P)⁻¹ : (Module.End F (V F))ˣ) : Module.End F (V F)) * S) :
    S * mulV (ι z) = mulV (ι z) * S := sorry
-- Proof ingredients: `D g := S * mulV (ι g) - mulV (ι g) * S` is a derivation Λ → End F V
-- (`Derivation` or hand-proved by `LaurentPolynomial.induction_on`), `D g = derivative g • D z`.
-- Mathlib has no Laurent derivative: prove `D (T n) = n • T (n-1) * D z` by induction on `n : ℤ`,
-- then extend linearly.  Then `(2u²z - m²) ≠ 0` and `V` a domain (`IsDomain (LaurentPolynomial F)`:
-- check instance; otherwise via `AddMonoidAlgebra` over a torsion-free group).

/-! ## §6  2×2 matrices over Λ -/

/-- `ord`, the smallest exponent in the support (`⊤` for 0). -/
def ord (f : Λ F) : WithTop ℤ := f.coeff.support.inf (fun n => (n : WithTop ℤ))
/-- `deg` from Mathlib: `LaurentPolynomial.degree`. -/

theorem ord_mul {f g : Λ F} (hf : f ≠ 0) (hg : g ≠ 0) : ord (f * g) = ord f + ord g := sorry
theorem deg_mul {f g : Λ F} (hf : f ≠ 0) (hg : g ≠ 0) : degree (f * g) = degree f + degree g := sorry
theorem units_Λ (f : Λ F) : IsUnit f ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ f = C l * T n := sorry

/-- Lemma 6.1 -/
theorem commute_Amat (T : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T * Amat P = Amat P * T) :
    ∃ α β : Λ F, T = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P := sorry

theorem det_comb (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P).det = α ^ 2 + qΛ P * α * β + β ^ 2 := sorry

/-- Lemma 6.2 -/
theorem ord_det (α β : Λ F) (hβ : β ≠ 0) :
    ord (α ^ 2 + qΛ P * α * β + β ^ 2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry

/-- Proposition 6.3 -/
theorem unit_comb (α β : Λ F)
    (h : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P).det) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat P = (C l * T j) • (Amat P) ^ i := sorry

/-! ## §7  Main results -/

/-- Proposition 7.1 -/
theorem conj_inv_form (S : (Module.End F (V F))ˣ)
    (hS : S * Aunit P * S⁻¹ = (Aunit P)⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) = mulV (C l * T (2 * j)) * (((Aunit P) ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) * mulV t ∧
      (S : Module.End F (V F)) ^ 2 = mulV (C (l ^ 2) * T (4 * j + 2)) := sorry

theorem not_involution (S : (Module.End F (V F))ˣ)
    (hS : S * Aunit P * S⁻¹ = (Aunit P)⁻¹) : S ^ 2 ≠ 1 := sorry

/-- No product of two involutions -/
theorem not_prod_two_involutions :
    ¬ ∃ S₁ S₂ : (Module.End F (V F))ˣ, S₁ ^ 2 = 1 ∧ S₂ ^ 2 = 1 ∧ Aunit P = S₁ * S₂ := sorry

end

/-! ## §2 and Theorem 1.1 in matrix form -/

/-- `GLcf(F)` = automorphisms of `ℕ →₀ F` ≅ invertible column-finite matrices. -/
abbrev GLcf (F : Type*) [Field F] := (Module.End F (ℕ →₀ F))ˣ

/-- matrix (a_{ij}) of an endomorphism of `ℕ →₀ F`, 0-indexed; column-finite by construction -/
def mat (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

/-- Theorem 1.1 -/
theorem theorem_1_1 (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : GLcf F,
      (∀ i j, i < j → mat (A : Module.End F (ℕ →₀ F)) i j = 0) ∧       -- A ∈ LT(F)
      (∀ i, mat (A : Module.End F (ℕ →₀ F)) i i = 1) ∧
      (∀ i j, i < j → mat (P : Module.End F (ℕ →₀ F)) i j = 0) ∧       -- P lower triangular
      P * A * P⁻¹ = A⁻¹ ∧
      (¬ ∃ S₁ S₂ : GLcf F, S₁ ^ 2 = 1 ∧ S₂ ^ 2 = 1 ∧ A = S₁ * S₂) ∧
      (∀ i j, mat (A : Module.End F (ℕ →₀ F)) (i+4) (j+4) = mat (A : Module.End F (ℕ →₀ F)) i j) ∧
      (∀ i j, mat (P : Module.End F (ℕ →₀ F)) (i+4) (j+4) = mat (P : Module.End F (ℕ →₀ F)) i j) := sorry

end TriInv
