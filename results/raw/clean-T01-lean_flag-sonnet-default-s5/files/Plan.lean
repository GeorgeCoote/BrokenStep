import Mathlib
open LaurentPolynomial

namespace TwoInv
variable {F : Type*} [Field F]

/-- `V = F[t,t⁻¹]` and `Λ = F[z,z⁻¹]` (a second copy of the Laurent ring). -/
abbrev V (F : Type*) [Field F] := F[T;T⁻¹]
abbrev Λ (F : Type*) [Field F] := F[T;T⁻¹]

/-- the ring map `Λ → V`, `z ↦ t²` -/
noncomputable def zHom (F : Type*) [Field F] : Λ F →+* V F :=
  AddMonoidAlgebra.mapDomainRingHom F (2 • AddMonoidHom.id ℤ)

noncomputable instance : Algebra (Λ F) (V F) := (zHom F).toAlgebra

/-- `z = t²` as an element of `V`; `1, t` is a `Λ`-basis of `V` (Section 3). -/
noncomputable def basis12 (F : Type*) [Field F] : Module.Basis (Fin 2) (Λ F) (V F) := sorry

/-- parameters -/
structure Params (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu2 : u ≠ -1

variable (π : Params F)

def Params.m : F := π.u - 1
def Params.c : F := -π.m / π.u

/-- the elements p, r, s, w, q of Λ  (3.1), (3.3) -/
noncomputable def pΛ : Λ F := 1 + LaurentPolynomial.C (2*π.u-1) * T 1 + LaurentPolynomial.C (π.u^2) * T 2
noncomputable def rΛ : Λ F := LaurentPolynomial.C π.m + LaurentPolynomial.C (π.u^2) * T 1
noncomputable def sΛ : Λ F := 1 - LaurentPolynomial.C (π.u^2) * T 1
noncomputable def wΛ : Λ F := LaurentPolynomial.C (π.u^2) * T 1 - LaurentPolynomial.C (π.m^2)
noncomputable def qΛ : Λ F := 2 + T 1 * wΛ π

/-- the 2×2 matrix of A over Λ (3.2) -/
noncomputable def Amat : Matrix (Fin 2) (Fin 2) (Λ F) :=
  !![pΛ π, -(T 1 * rΛ π); rΛ π, sΛ π]

/-- the matrix of multiplication by t -/
noncomputable def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- the automorphism A, as a Λ-linear endomorphism of V -/
noncomputable def Aend : Module.End (Λ F) (V F) :=
  Matrix.toLin (basis12 F) (basis12 F) (Amat π)

/-- A as an F-linear automorphism of V -/
noncomputable def A (π : Params F) : V F ≃ₗ[F] V F := sorry  -- from Aend, using det = 1

/-- multiplication by t as an F-linear automorphism -/
noncomputable def tAut (F : Type*) [Field F] : V F ≃ₗ[F] V F := sorry

theorem det_Amat : (Amat π).det = 1 := by sorry
theorem Amat_add_inv : (Amat π) + (Amat π)⁻¹ = (qΛ π) • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) := sorry
theorem Amat_sub_sq : ((Amat π) - 1)^2 = (T 1 * wΛ π) • Amat π := sorry
theorem t_conj : tAut F * A π * (tAut F)⁻¹ = (A π)⁻¹ := sorry   -- Lemma 3.1(c)


/-! ### Section 2 -/
theorem filtration_basis {M : Type*} [AddCommGroup M] [Module F M] (X : ℕ → Submodule F M)
    (hX0 : X 0 = ⊤) (hanti : Antitone X) (e : ℕ → M) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := sorry

/-! ### Section 4 : the triangular basis (0-indexed: e 0, e 1, ... = e₁, e₂, ...) -/
variable (F) in
noncomputable def Aend' (π : Params F) : Module.End F (V F) := (A π).toLinearMap

noncomputable def W (π : Params F) (n : ℕ) : Submodule F (V F) :=
  LinearMap.range (((A π).toLinearMap - LinearMap.id)^n)

noncomputable def wV (π : Params F) : V F := zHom F (wΛ π)

theorem W_even (π : Params F) (k : ℕ) :
    W π (2*k) = Submodule.span F {f | ∃ g : V F, f = wV π ^ k * g} := sorry
theorem W_odd (π : Params F) (k : ℕ) :
    W π (2*k+1) = Submodule.span F {f | ∃ g : V F, f = wV π ^ k * (T 1 - LaurentPolynomial.C π.c) * g} := sorry

/-- h = t - c² t⁻¹ -/
noncomputable def hh (π : Params F) : V F := T 1 - LaurentPolynomial.C (π.c^2) * T (-1)
/-- the basis (4.2), 0-indexed -/
noncomputable def e (π : Params F) : ℕ → V F
  | n => if n % 2 = 0 then hh π ^ (n/2) else hh π ^ (n/2) * (T 1 - LaurentPolynomial.C π.c)

theorem e_span (π : Params F) : Submodule.span F (Set.range (e π)) = ⊤ := sorry
theorem e_lin_indep (π : Params F) : LinearIndependent F (e π) := sorry
noncomputable def eBasis (π : Params F) : Module.Basis ℕ F (V F) := Module.Basis.mk (e_lin_indep π) (e_span π).ge

/-- matrix entries of an endomorphism in the basis `e` -/
noncomputable def mat (π : Params F) (φ : Module.End F (V F)) (i j : ℕ) : F :=
  (eBasis π).repr (φ (e π j)) i

theorem A_lower_unitriangular (π : Params F) (i j : ℕ) :
    (i < j → mat π (A π).toLinearMap i j = 0) ∧ (i = j → mat π (A π).toLinearMap i j = 1) := sorry
theorem t_lower_triangular (π : Params F) (i j : ℕ) (h : i < j) :
    mat π (tAut F).toLinearMap i j = 0 := sorry
theorem t_diag_ne_zero (π : Params F) (i : ℕ) : mat π (tAut F).toLinearMap i i ≠ 0 := sorry
theorem t_action (π : Params F) (k : ℕ) :
    (tAut F) (e π (2*k)) = LaurentPolynomial.C π.c • e π (2*k) + e π (2*k+1) ∧
    (tAut F) (e π (2*k+1)) = -LaurentPolynomial.C π.c • e π (2*k+1) + LaurentPolynomial.C π.c • e π (2*k+2) + e π (2*k+3) := sorry
theorem periodic (π : Params F) (Y : Module.End F (V F))
    (hY : ∀ f, Y (hh π ^ 2 * f) = hh π ^ 2 * Y f) -- Y commutes with multiplication by h²
    (i j : ℕ) : mat π Y (i+4) (j+4) = mat π Y i j := sorry

/-! ### Section 5 -/
theorem conj_is_Lambda_linear (π : Params F) (S : V F →ₗ[F] V F)
    (h : S ∘ₗ (A π).toLinearMap = (A π)⁻¹.toLinearMap ∘ₗ S) :
    ∀ γ : Λ F, ∀ f, S (zHom F γ * f) = zHom F γ * S f := sorry

/-! ### Section 6 -/
/-- lowest exponent (`ord`); `⊤` for 0 -/
noncomputable def ordL (f : Λ F) : WithTop ℤ := by
  classical exact if f = 0 then ⊤ else ((sInf {n : ℤ | (AddMonoidAlgebra.coeff f) n ≠ 0} : ℤ) : WithTop ℤ)
/-- multiplication by `g` as an F-linear endomorphism of V -/
noncomputable def mulLin (g : V F) : V F →ₗ[F] V F := LinearMap.mulLeft F g

theorem commutes_with_A (π : Params F) (Tm : Matrix (Fin 2) (Fin 2) (Λ F))
    (h : Tm * Amat π = Amat π * Tm) : ∃ α β : Λ F, Tm = α • 1 + β • Amat π := sorry
theorem ord_det (π : Params F) (α β : Λ F) (hβ : β ≠ 0) :
    -- ord = `Polynomial`-style lowest exponent; for Laurent polynomials use
    -- `(α^2 + qΛ π * α * β + β^2).support.min'` ; stated with `order` helper
    ordL (α^2 + qΛ π * α * β + β^2) = min (2 * ordL (α+β)) (2 * ordL β + 1) := sorry
theorem unit_det_form (π : Params F) (α β : Λ F)
    (h : IsUnit ((α • 1 + β • Amat π : Matrix (Fin 2) (Fin 2) (Λ F)).det)) :
    ∃ (l : Fˣ) (i j : ℤ), (α • 1 + β • Amat π : Matrix (Fin 2) (Fin 2) (Λ F)) =
      (LaurentPolynomial.C (l : F) * T j) • (Amat π ^ i) := sorry

/-! ### Section 7 -/
theorem reversers_form (π : Params F) (S : V F ≃ₗ[F] V F) (h : S * A π * S⁻¹ = (A π)⁻¹) :
    ∃ (l : Fˣ) (i j : ℤ), (∀ f, S f = LaurentPolynomial.C (l:F) * T (2*j) * ((A π ^ i) (tAut F f))) ∧
      (∀ f, S (S f) = LaurentPolynomial.C ((l:F)^2) * T (4*j+2) * f) := sorry
theorem not_involution (π : Params F) (S : V F ≃ₗ[F] V F) (h : S * A π * S⁻¹ = (A π)⁻¹) :
    S * S ≠ 1 := sorry

/-! ### Theorem 1.1 -/
/-- matrix entry of an automorphism of ℕ →₀ F (column-finite matrices ≃ End) -/
noncomputable def entry (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

theorem main (hF : 4 ≤ Nat.card F ∨ Infinite F) :
    ∃ A P : (Module.End F (ℕ →₀ F))ˣ,
      (∀ i j, i < j → entry (A : Module.End F _) i j = 0) ∧
      (∀ i, entry (A : Module.End F _) i i = 1) ∧
      (∀ i j, i < j → entry (P : Module.End F _) i j = 0) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      (∀ i j, entry (A : Module.End F _) (i+4) (j+4) = entry (A : Module.End F _) i j) ∧
      (∀ i j, entry (P : Module.End F _) (i+4) (j+4) = entry (P : Module.End F _) i j) ∧
      ¬ ∃ S₁ S₂ : (Module.End F (ℕ →₀ F))ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ A = S₁ * S₂ := sorry
end TwoInv
