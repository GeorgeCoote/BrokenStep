import Mathlib
open LaurentPolynomial Matrix

namespace NhanTheorem
variable {F : Type*} [Field F]

abbrev V (F : Type*) [Field F] := LaurentPolynomial F
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F   -- copy of F[z,z⁻¹]

/-- ι : Λ → V, z ↦ t². -/
noncomputable def ι (F : Type*) [Field F] : Λ F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (zmultiplesHom ℤ (2:ℤ))

/-- Φ : Λ² ≃ V, (a,b) ↦ a + t b  (V is Λ-free on 1, t). -/
noncomputable def Φ (F : Type*) [Field F] : (Fin 2 → Λ F) ≃ₗ[F] V F := sorry
-- (a,b) ↦ ι a + T 1 * ι b ; F-linear equiv; Λ-semilinear w.r.t. ι.

/-- Parameters. -/
structure Params (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

variable (P : Params F)

def Params.m (P : Params F) : F := P.u - 1
noncomputable def Params.p (P : Params F) : Λ F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 2
noncomputable def Params.r (P : Params F) : Λ F := C P.m + C (P.u^2) * T 1
noncomputable def Params.s (P : Params F) : Λ F := 1 - C (P.u^2) * T 1
noncomputable def Params.w (P : Params F) : Λ F := C (P.u^2) * T 1 - C (P.m^2)
noncomputable def Params.q (P : Params F) : Λ F := 2 + T 1 * P.w

/-- The matrix 𝔸 over Λ. -/
noncomputable def Params.Amat (P : Params F) : Matrix (Fin 2) (Fin 2) (Λ F) :=
  !![P.p, -(T 1 * P.r); P.r, P.s]
/-- multiplication by t has matrix J. -/
noncomputable def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- A as an F-linear automorphism of V (Λ-linear with matrix Amat). -/
noncomputable def Params.A (P : Params F) : V F ≃ₗ[F] V F := sorry
-- construct from Φ and Amat (det = 1 gives inverse Amat⁻¹ = adjugate)

noncomputable def tmul : V F ≃ₗ[F] V F := sorry  -- multiplication by T 1 (unit)

/-! ### Section 3 -/
lemma det_Amat : P.Amat.det = 1 := sorry
lemma p_add_s : P.p + P.s = P.q := sorry
lemma A_add_Ainv : ∀ f : V F, P.A f + P.A.symm f = ι F P.q * f := sorry
lemma A_sub_id_sq : ∀ f : V F, P.A (P.A f - f) - (P.A f - f) = ι F (T 1 * P.w) * P.A f := sorry
theorem t_conj : ∀ f, T 1 * P.A.symm f = P.A (T 1 * f) := sorry   -- tAt⁻¹ = A⁻¹ ; i.e. tA = A⁻¹t

/-! ### Section 4: filtration and triangular basis -/
/-- W_n = (A - id)^n (V). -/
noncomputable def Params.W (P : Params F) (n : ℕ) : Submodule F (V F) :=
  LinearMap.range ((P.A.toLinearMap - LinearMap.id) ^ n)

/-- c = -m/u -/
noncomputable def Params.c (P : Params F) : F := -P.m / P.u
lemma w_factor : ι F P.w = C (P.u^2) * (T 1 - C P.c) * (T 1 + C P.c) := sorry
lemma W_even (k : ℕ) : P.W (2*k) = Submodule.span F {f | ∃ g, f = (ι F P.w)^k * g} := sorry -- = w^k V (as ideal)
lemma W_odd (k : ℕ) : P.W (2*k+1) =
    (Ideal.span {(ι F P.w)^k * (T 1 - C P.c)} : Ideal (V F)).restrictScalars F := sorry

/-- Lemma 2.1 (abstract filtration lemma) -/
lemma filtration_basis {ι' : Type*} (X : ℕ → Submodule F (V F)) (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) (hspan : Submodule.span F (Set.range e) = ⊤) :
    LinearIndependent F e ∧ ∀ n, X n = Submodule.span F (e '' {j | n ≤ j}) := sorry

/-- h = t - c² t⁻¹ and the basis e₁, e₂, …  (0-indexed: e 2k = h^k, e (2k+1) = h^k (t-c)). -/
noncomputable def Params.h (P : Params F) : V F := T 1 - C (P.c^2) * T (-1)
noncomputable def Params.e (P : Params F) : ℕ → V F
  | n => if n % 2 = 0 then P.h ^ (n/2) else P.h ^ (n/2) * (T 1 - C P.c)

noncomputable def Params.eBasis (P : Params F) : Module.Basis ℕ F (V F) := sorry
lemma eBasis_apply (n) : P.eBasis n = P.e n := sorry

/-- Matrix of an endomorphism in the e-basis, indexed by ℕ (column-finite). -/
noncomputable def toColFin (P : Params F) (φ : V F →ₗ[F] V F) : ℕ → ℕ →₀ F :=
  fun j => P.eBasis.repr (φ (P.e j))

def IsLowerTri (M : ℕ → ℕ →₀ F) : Prop := ∀ j i, M j i ≠ 0 → j ≤ i   -- col j supported on rows ≥ j
def IsUnitriDiag (M : ℕ → ℕ →₀ F) : Prop := ∀ j, M j j = 1
def Periodic4 (M : ℕ → ℕ →₀ F) : Prop := ∀ i j, M (j+4) (i+4) = M j i

theorem t_matrix (k : ℕ) :
    T 1 * P.e (2*k) = C P.c * P.e (2*k) + P.e (2*k+1) ∧
    T 1 * P.e (2*k+1) = -C P.c * P.e (2*k+1) + C P.c * P.e (2*k+2) + P.e (2*k+3) := sorry
theorem A_lower_unitri : IsLowerTri (toColFin P P.A) ∧ IsUnitriDiag (toColFin P P.A) := sorry
theorem t_lower_tri : IsLowerTri (toColFin P (tmul.toLinearMap)) := sorry
theorem periodic : Periodic4 (toColFin P P.A) ∧ Periodic4 (toColFin P tmul.toLinearMap) := sorry
-- proof: h² ∈ Λ, h² • e j = e (j+4), commutes with A and t.

/-! ### Section 5 -/
theorem conj_is_Lambda_linear (S : V F →ₗ[F] V F) (hS : S ∘ₗ P.A = P.A.symm ∘ₗ S) :
    ∀ (a : Λ F) f, S (ι F a * f) = ι F a * S f := sorry
-- uses: δ (degree spread) lemma:
lemma spread_bound (n : ℕ) (f : V F) (hf : f ≠ 0) (hfn : ∃ g, f = (T 2 - C (P.c^2)) ^ n * g) :
    ∃ a b : ℤ, f.coeff a ≠ 0 ∧ f.coeff b ≠ 0 ∧ 2*(n:ℤ) ≤ b - a := sorry

/-! ### Section 6: 2×2 matrices over Λ -/
lemma commute_Amat (M : Matrix (Fin 2) (Fin 2) (Λ F)) (h : M * P.Amat = P.Amat * M) :
    ∃ α β : Λ F, M = α • (1 : Matrix _ _ _) + β • P.Amat := sorry
lemma det_comb (α β : Λ F) : (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat).det = α^2 + P.q*α*β + β^2 := sorry
/-- order = lowest exponent (`Λ F` → `WithTop ℤ`), say via `LaurentPolynomial` support min. -/
noncomputable def ord (f : Λ F) : WithTop ℤ := sorry
lemma ord_formula (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + P.q*α*β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
theorem units_of_commutant (α β : Λ F) (h : IsUnit (α^2 + P.q*α*β + β^2)) :
    ∃ (l : Fˣ) (i j : ℤ), (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • P.Amat) =
      (C (l:F) * T j) • (P.Amat ^ i) := sorry   -- zpow on the unit matrix (det = 1)

/-! ### Section 7 -/
theorem conjugators (S : V F ≃ₗ[F] V F) (hS : S.toLinearMap ∘ₗ P.A.toLinearMap = P.A.symm.toLinearMap ∘ₗ S.toLinearMap) :
    ∃ (l : Fˣ) (i j : ℤ), ∀ f, S.toLinearMap (S.toLinearMap f) = (C (l:F)^2 * T (4*j+2)) * f := sorry
-- (more precisely S = λ z^j A^i t; then S² = λ² t^{4j+2})

/-! ### Theorem 1.1 -/
/-- Column-finite matrix of φ ∈ End(ℕ →₀ F): entry (i,j) = coefficient of e_i in φ(e_j). -/
noncomputable def mat (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

theorem main (hF : 4 ≤ Nat.card F) :
    ∃ (A P : (Module.End F (ℕ →₀ F))ˣ),
      (∀ i j, i < j → mat (A : Module.End F _) i j = 0) ∧ (∀ i, mat (A : Module.End F _) i i = 1) ∧
      (∀ i j, i < j → mat (P : Module.End F _) i j = 0) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      (∀ i j, mat (A : Module.End F _) (i+4) (j+4) = mat (A : Module.End F _) i j) ∧
      (∀ i j, mat (P : Module.End F _) (i+4) (j+4) = mat (P : Module.End F _) i j) ∧
      ¬ ∃ a b : (Module.End F (ℕ →₀ F))ˣ, a^2 = 1 ∧ b^2 = 1 ∧ A = a * b := sorry
end NhanTheorem
