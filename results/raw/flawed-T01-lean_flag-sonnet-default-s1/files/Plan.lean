import Mathlib
open LaurentPolynomial Module

noncomputable section
namespace NhanExample

abbrev V (F : Type*) [Field F] := LaurentPolynomial F
/-- `Λ = F[z,z⁻¹]`, another copy of the Laurent ring (variable `z`). -/
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F

variable {F : Type*} [Field F]

/-- inclusion `Λ ⊆ V`, `z ↦ t²` -/
def ι (F : Type*) [Field F] : Λ F →+* V F :=
  AddMonoidAlgebra.mapDomainRingHom F (2 • AddMonoidHom.id ℤ : ℤ →+ ℤ)

structure Params (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu2 : u ≠ -1

variable (P : Params F)

def Params.m : F := P.u - 1
def Params.c : F := -P.m / P.u

def pΛ : Λ F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 2
def rΛ : Λ F := C P.m + C (P.u^2) * T 1
def sΛ : Λ F := 1 - C (P.u^2) * T 1
def wΛ : Λ F := C (P.u^2) * T 1 - C (P.m^2)
def qΛ : Λ F := 2 + T 1 * wΛ P

/-- matrix (3.2) of `A` in the `Λ`-basis `1, t` -/
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![pΛ P, -(T 1 * rΛ P); rΛ P, sΛ P]
/-- matrix of multiplication by `t` -/
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- `A : V → V`, the `Λ`-linear map with `A 1 = p + t r`, `A t = -z r + t s`;
defined on the `F`-basis `tⁿ`. -/
def Aimg : ℤ → V F := fun n =>
  ι F (T (n / 2)) * (if Even n then ι F (pΛ P) + T 1 * ι F (rΛ P)
                      else -(ι F (T 1 * rΛ P)) + T 1 * ι F (sΛ P))
def A : V F →ₗ[F] V F where
  toFun f := Finsupp.sum f.coeff (fun n a => a • Aimg P n)
  map_add' := sorry   -- Finsupp.sum_add_index'
  map_smul' := sorry

/-- `S` is `Λ`-linear -/
def LamLinear (S : V F →ₗ[F] V F) : Prop :=
  ∀ v, S (T 2 * v) = T 2 * S v

/-- the triangular basis (4.2): `h = t - c² t⁻¹`, `e₍₂ₖ₊₁₎ = hᵏ`, `e₍₂ₖ₊₂₎ = hᵏ (t-c)`
(0-indexed here). -/
def hh : V F := T 1 - C (P.c^2) * T (-1)
def e (n : ℕ) : V F :=
  hh P ^ (n / 2) * (if Even n then 1 else T 1 - C P.c)

/-- `Wₙ = (A - id)ⁿ V` -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((A P - LinearMap.id) ^ n)

/-- `LT(F)`: lower unitriangular, column-finite, invertible. Using `Matrix (ℕ) (ℕ)` with
column-finiteness as an explicit predicate. -/
def ColFin (M : Matrix ℕ ℕ F) : Prop := ∀ j, {i | M i j ≠ 0}.Finite

/-- matrix of an endomorphism w.r.t. a family -/
def toCF (b : Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F := fun i j => b.repr (φ (b j)) i


/-! ### Section 3 -/
theorem det_Amat : (Amat P).det = 1 := sorry
theorem trace_Amat : (Amat P).trace = qΛ P := sorry
theorem Jmat_conj : Jmat * Amat P = (Amat P)⁻¹ * Jmat := sorry
/-- `A` is the `Λ`-linear map with matrix `Amat`: commutes with `z`, right values on `1`,`t`. -/
theorem A_lamLinear : LamLinear (A P) := sorry
theorem A_one : A P 1 = ι F (pΛ P) + T 1 * ι F (rΛ P) := sorry
theorem A_t : A P (T 1) = -(ι F (T 1 * rΛ P)) + T 1 * ι F (sΛ P) := sorry
/-- Lemma 3.1(a),(b): `A` is invertible, `A + A⁻¹ = q`, `(A-1)² = z w A`. -/
theorem A_bijective : Function.Bijective (A P) := sorry
theorem A_add_inv (Ainv : V F →ₗ[F] V F) (h : A P * Ainv = 1) :
    A P + Ainv = LinearMap.mulLeft F (ι F (qΛ P)) := sorry
theorem A_sub_one_sq :
    (A P - 1) ^ 2 = LinearMap.mulLeft F (ι F (T 1 * wΛ P)) * A P := sorry
/-- Lemma 3.1(c): `t A t⁻¹ = A⁻¹` -/
theorem t_conj (Ainv : V F →ₗ[F] V F) (h : A P * Ainv = 1) :
    LinearMap.mulLeft F (T 1 : V F) * A P = Ainv * LinearMap.mulLeft F (T 1 : V F) := sorry

/-! ### Section 2/4: triangular basis -/
/-- Lemma 2.1 (abstract filtration lemma) -/
theorem filtration_basis {W : Type*} [AddCommGroup W] [Module F W]
    (X : ℕ → Submodule F W) (hX0 : X 0 = ⊤) (hanti : Antitone X) (e : ℕ → W)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-- Lemma 4.1 -/
theorem W_even (k : ℕ) : W P (2*k) = Submodule.map (LinearMap.mulLeft F ((ι F (wΛ P))^k)) ⊤ := sorry
theorem W_odd (k : ℕ) : W P (2*k+1) =
    Submodule.map (LinearMap.mulLeft F ((ι F (wΛ P))^k * (T 1 - C P.c))) ⊤ := sorry

/-- Proposition 4.2 -/
theorem e_basis : LinearIndependent F (e P) ∧ Submodule.span F (Set.range (e P)) = ⊤ := sorry
def eBasis : Basis ℕ F (V F) := Basis.mk (e_basis P).1 (by rw [(e_basis P).2])
theorem W_eq_span (n : ℕ) : W P n = Submodule.span F (e P '' {j | n ≤ j}) := sorry
/-- `A` is lower unitriangular in the basis `e` (0-indexed: entry `(i,j)`, `i<j` is `0`, diagonal 1) -/
theorem A_lowerUni :
    (∀ i j, i < j → (eBasis P).repr (A P (e P j)) i = 0) ∧
    (∀ j, (eBasis P).repr (A P (e P j)) j = 1) := sorry
theorem t_lower :
    ∀ i j, i < j → (eBasis P).repr (T 1 * e P j) i = 0 := sorry
theorem t_rel_odd (k : ℕ) : T 1 * e P (2*k) = C P.c * e P (2*k) + e P (2*k+1) := sorry
theorem t_rel_even (k : ℕ) : T 1 * e P (2*k+1) =
    -C P.c * e P (2*k+1) + C P.c * e P (2*k+2) + e P (2*k+3) := sorry
/-- periodicity: `h² e_j = e_{j+4}` with `h² ∈ Λ`, hence entries are 4-periodic -/
theorem periodic (φ : V F →ₗ[F] V F) (hφ : ∀ v, φ (hh P ^ 2 * v) = hh P ^ 2 * φ v) :
    ∀ i j, (eBasis P).repr (φ (e P (j+4))) (i+4) = (eBasis P).repr (φ (e P j)) i := sorry

/-! ### Section 5 -/
/-- Lemma 5.1 (NB: the paper's proof has a gap, see report; the statement is true) -/
theorem lamLinear_of_conj (S Ainv : V F →ₗ[F] V F) (hA : A P * Ainv = 1) (h : S * A P = Ainv * S) :
    LamLinear S := sorry

/-! ### Section 6: 2×2 matrices over `R = Λ` -/
abbrev R (F : Type*) [Field F] := LaurentPolynomial F
def ordR (f : R F) : WithTop ℤ := f.coeff.support.min
theorem commute_Amat (Tm : Matrix (Fin 2) (Fin 2) (R F)) (h : Tm * Amat P = Amat P * Tm) :
    ∃ α β : R F, Tm = Matrix.scalar _ α + β • Amat P := sorry
theorem det_comb (α β : R F) :
    (Matrix.scalar (Fin 2) α + β • Amat P).det = α^2 + qΛ P * α * β + β^2 := sorry
theorem ord_det (α β : R F) (hβ : β ≠ 0) :
    ordR (α^2 + qΛ P * α * β + β^2) = min (2 * ordR (α + β)) (2 * ordR β + 1) := sorry
/-- Proposition 6.3 -/
theorem unit_comb (α β : R F) (hT : IsUnit (α^2 + qΛ P * α * β + β^2)) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      Matrix.scalar (Fin 2) α + β • Amat P = (C l * T j) • (Amat P) ^ i := sorry
  -- here `i : ℤ`; use `Matrix.GeneralLinearGroup`/`Matrix.zpow` (Amat has det 1)

/-! ### Section 7 -/
/-- `Au` : `A` as a unit of `End_F(V)` (exists by `A_bijective`) -/
def Au (P : Params F) : (Module.End F (V F))ˣ := sorry
theorem Au_coe : (Au P : Module.End F (V F)) = A P := sorry
/-- Proposition 7.1 -/
theorem conj_inv_form (S : V F ≃ₗ[F] V F) (Ainv : V F →ₗ[F] V F) (hA : A P * Ainv = 1)
    (h : (S : V F →ₗ[F] V F) * A P = Ainv * S) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧ (S : V F →ₗ[F] V F) =
      LinearMap.mulLeft F (C l * T (2*j)) * ((Au P ^ i : (Module.End F (V F))ˣ) : Module.End F (V F))
        * LinearMap.mulLeft F (T 1) := sorry
theorem sq_ne_one (S : V F ≃ₗ[F] V F) (Ainv : V F →ₗ[F] V F) (hA : A P * Ainv = 1)
    (h : (S : V F →ₗ[F] V F) * A P = Ainv * S) : S * S ≠ 1 := sorry  -- via S² = λ² t^{4j+2}

/-! ### Theorem 1.1 (0-indexed; `ℕ →₀ F` = column-finite matrices) -/
open Cardinal in
theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ #F) :
    ∃ (A P : (Module.End F (ℕ →₀ F))ˣ),
      (∀ i j, i < j → (A.1 (Finsupp.single j 1)) i = 0) ∧
      (∀ j, (A.1 (Finsupp.single j 1)) j = 1) ∧
      (∀ i j, i < j → (P.1 (Finsupp.single j 1)) i = 0) ∧
      (∀ i j, (A.1 (Finsupp.single (j+4) 1)) (i+4) = (A.1 (Finsupp.single j 1)) i) ∧
      (∀ i j, (P.1 (Finsupp.single (j+4) 1)) (i+4) = (P.1 (Finsupp.single j 1)) i) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ ∃ S₁ S₂ : (Module.End F (ℕ →₀ F))ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ A = S₁ * S₂ := sorry
end NhanExample
