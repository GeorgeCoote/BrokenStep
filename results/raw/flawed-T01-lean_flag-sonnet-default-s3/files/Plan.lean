import Mathlib
open LaurentPolynomial
noncomputable section
namespace TwoInv
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
variable {F : Type*} [Field F]

/-- `z ↦ t²`: embeds Λ = F[z,z⁻¹] (modelled as `LaurentPolynomial F`) into V. -/
def ι (F : Type*) [Field F] : LaurentPolynomial F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (zmultiplesHom ℤ (2:ℤ))
lemma ι_T (n : ℤ) : ι F (T n) = T (2 * n) := sorry
lemma ι_injective : Function.Injective (ι F) := sorry

/-- V = Λ ⊕ Λ·t as F-spaces (even / odd exponents). -/
def split (F : Type*) [Field F] : V F ≃ₗ[F] (LaurentPolynomial F × LaurentPolynomial F) := sorry
lemma split_symm (a b : LaurentPolynomial F) : (split F).symm (a, b) = ι F a + T 1 * ι F b := sorry

/-- F-linear map of V given by a 2×2 matrix over Λ (columns = images of 1, t). -/
def matLin (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) : Module.End F (V F) :=
  ((split F).symm : _ →ₗ[F] _) ∘ₗ
    (LinearMap.prod
      (((LinearMap.mulLeft F (M 0 0)) ∘ₗ LinearMap.fst F _ _) +
        (LinearMap.mulLeft F (M 0 1)) ∘ₗ LinearMap.snd F _ _)
      (((LinearMap.mulLeft F (M 1 0)) ∘ₗ LinearMap.fst F _ _) +
        (LinearMap.mulLeft F (M 1 1)) ∘ₗ LinearMap.snd F _ _)) ∘ₗ ((split F) : _ →ₗ[F] _)

section
variable (u : F)
/-- coefficients (3.1), (3.3) as Laurent polynomials in `z = T 1` -/
def p : LaurentPolynomial F := 1 + C (2*u-1) * T 1 + C (u^2) * T 2
def r : LaurentPolynomial F := C (u-1) + C (u^2) * T 1
def s : LaurentPolynomial F := 1 - C (u^2) * T 1
def w : LaurentPolynomial F := C (u^2) * T 1 - C ((u-1)^2)
def q : LaurentPolynomial F := 2 + T 1 * w u
def Amat : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) := !![p u, -(T 1 * r u); r u, s u]

def A : Module.End F (V F) := matLin (Amat u)
def tMul : Module.End F (V F) := LinearMap.mulLeft F (T 1)
def zMul : Module.End F (V F) := LinearMap.mulLeft F (T 2)

variable (hu : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1)
include hu

/-- Lemma 3.1 -/
lemma det_Amat : (Amat u).det = 1 := sorry
lemma A_inv : ∃ Ai : Module.End F (V F), A u * Ai = 1 ∧ Ai * A u = 1 ∧
    A u + Ai = LinearMap.mulLeft F (ι F (q u)) := sorry
lemma t_conj {Ai : Module.End F (V F)} (h : A u * Ai = 1 ∧ Ai * A u = 1) :
    tMul * A u = Ai * tMul := sorry
lemma A_sub_one_sq : (A u - 1)^2 = LinearMap.mulLeft F (ι F (T 1 * w u)) * A u := sorry

/-- §4 -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((A u - 1)^n)
def c : F := -(u-1)/u
lemma W_even (k : ℕ) : W u (2*k) = (Ideal.span {ι F (w u) ^ k} : Ideal (V F)).restrictScalars F := sorry
lemma W_odd (k : ℕ) : W u (2*k+1) =
    (Ideal.span {ι F (w u) ^ k * (T 1 - C (c u))} : Ideal (V F)).restrictScalars F := sorry
omit hu in
def h : V F := T 1 - C (c u ^ 2) * T (-1)
omit hu in
/-- (4.2), 0-indexed: e 2k = h^k, e (2k+1) = h^k (t-c) -/
def e (n : ℕ) : V F := if n % 2 = 0 then h u ^ (n/2) else h u ^ (n/2) * (T 1 - C (c u))
omit hu in
def eBasis (hu : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1) : Module.Basis ℕ F (V F) := sorry      -- Prop 4.2, via Lemma 2.1
lemma eBasis_apply (n) : eBasis u hu n = e u n := sorry
omit hu in
/-- matrix of an endomorphism in a basis indexed by ℕ -/
def mat (b : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : Matrix ℕ ℕ F :=
  fun i j => b.repr (φ (b j)) i
lemma A_lowerUnitri (i j : ℕ) (hij : i < j) :
    mat (eBasis u hu) (A u) i j = 0 ∧ mat (eBasis u hu) (A u) j j = 1 := sorry
lemma t_lower (i j : ℕ) (hij : i < j) : mat (eBasis u hu) tMul i j = 0 := sorry
lemma A_periodic (i j) : mat (eBasis u hu) (A u) (i+4) (j+4) = mat (eBasis u hu) (A u) i j := sorry
lemma t_periodic (i j) : mat (eBasis u hu) tMul (i+4) (j+4) = mat (eBasis u hu) tMul i j := sorry

/-- §5: Lemma 5.1 AS STATED IN THE PAPER (its proof is flawed, see report) -/
lemma lambda_linear (S : Module.End F (V F)) {Ai} (hAi : A u * Ai = 1 ∧ Ai * A u = 1)
    (hS : S * A u = Ai * S) : S * zMul = zMul * S := sorry

/-- §6 -/
lemma centralizer_Amat (T' : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F))
    (h : T' * Amat u = Amat u * T') :
    ∃ α β : LaurentPolynomial F, T' = α • (1 : Matrix (Fin 2) (Fin 2) _) + β • Amat u := sorry
omit hu in
/-- `ord γ` = least exponent of z (⊤ for 0). -/
def ord (γ : LaurentPolynomial F) : WithTop ℤ := ⨅ n : {n : ℤ // (AddMonoidAlgebra.coeffEquiv γ) n ≠ 0}, ((n : ℤ) : WithTop ℤ)
/-- Lemma 6.2 -/
lemma ord_det {α β : LaurentPolynomial F} (hβ : β ≠ 0) :
    ord (α^2 + q u * α * β + β^2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry
lemma unit_det_cases {α β : LaurentPolynomial F} (hd : IsUnit (α^2 + q u * α * β + β^2)) :
    ∃ (l : F) (_ : l ≠ 0) (j i : ℤ),
      α • (1 : Matrix (Fin 2) (Fin 2) _) + β • Amat u = (C l * T j) • (Amat u)^i := sorry

/-- §7 -/
lemma reversing_sq (S : (Module.End F (V F))ˣ) {Ai} (hAi : A u * Ai = 1 ∧ Ai * A u = 1)
    (hS : (S : Module.End F (V F)) * A u * (S⁻¹ : (Module.End F (V F))ˣ) = Ai) :
    ∃ (l : F) (_ : l ≠ 0) (j : ℤ),
      (S : Module.End F (V F))^2 = LinearMap.mulLeft F (C (l^2) * T (4*j+2)) := sorry
end

/-- Theorem 1.1, in terms of `Module.End F (ℕ →₀ F)` = column-finite matrices
 (entry (i,j) of φ is `φ (single j 1) i`; indices 0-based, period 4). -/
def entry (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

theorem main (F : Type*) [Field F] (h4 : 4 ≤ Cardinal.mk F) :
  ∃ A P : (Module.End F (ℕ →₀ F))ˣ,
    (∀ i j, i < j → entry (A : Module.End F (ℕ →₀ F)) i j = 0) ∧
    (∀ i, entry (A : Module.End F (ℕ →₀ F)) i i = 1) ∧
    (∀ i j, i < j → entry (P : Module.End F (ℕ →₀ F)) i j = 0) ∧
    (∀ i j, entry (A : Module.End F (ℕ →₀ F)) (i+4) (j+4) = entry A i j) ∧
    (∀ i j, entry (P : Module.End F (ℕ →₀ F)) (i+4) (j+4) = entry P i j) ∧
    P * A * P⁻¹ = A⁻¹ ∧
    ¬ ∃ a b : (Module.End F (ℕ →₀ F))ˣ, a^2 = 1 ∧ b^2 = 1 ∧ A = a * b := sorry
end TwoInv
