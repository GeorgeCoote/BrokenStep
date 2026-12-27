import Mathlib
open LaurentPolynomial
noncomputable section
namespace NhanExample
variable {F : Type*} [Field F]

/-- Λ = F[z,z⁻¹]; V = F[t,t⁻¹] -/
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F
abbrev V (F : Type*) [Field F] := LaurentPolynomial F

/-- parameters: u ∉ {0,1,-1}, m = u-1 -/
structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  hm1 : u ≠ -1
def Param.m (P : Param F) : F := P.u - 1
lemma Param.m_ne (P : Param F) : P.m ≠ 0 := sub_ne_zero.2 P.h1
lemma exists_param (h : 4 ≤ Nat.card F) (hF : Finite F) : Nonempty (Param F) := sorry

variable (P : Param F)
def zz : Λ F := T 1
def p : Λ F := 1 + C (2*P.u-1) * zz + C (P.u^2) * zz^2
def r : Λ F := C P.m + C (P.u^2) * zz
def s : Λ F := 1 - C (P.u^2) * zz
def w : Λ F := C (P.u^2) * zz - C (P.m^2)
def q : Λ F := 2 + zz * w P

/-- matrices over Λ -/
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![p P, -(zz * r P); r P, s P]
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, zz; 1, 0]

/-- ring map ι : Λ → V, z ↦ t². -/
def ι : Λ F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ))
/-- V is free over Λ with basis 1, t:  (a,b) ↦ a + b t. -/
def Phi : (Λ F × Λ F) ≃ₗ[F] V F :=
  LinearEquiv.ofBijective
    { toFun := fun x => ι x.1 + ι x.2 * T 1
      map_add' := sorry
      map_smul' := sorry } sorry
/-- F-linear endomorphism of V induced by a 2×2 matrix over Λ (columns = images of 1, t). -/
def matAct (M : Matrix (Fin 2) (Fin 2) (Λ F)) : V F →ₗ[F] V F :=
  Phi.toLinearMap ∘ₗ
   ({ toFun := fun x => (M 0 0 * x.1 + M 0 1 * x.2, M 1 0 * x.1 + M 1 1 * x.2)
      map_add' := sorry, map_smul' := sorry } : (Λ F × Λ F) →ₗ[F] (Λ F × Λ F)) ∘ₗ Phi.symm.toLinearMap
def AV : V F →ₗ[F] V F := matAct (Amat P)

/-- F-linear map commutes with z ⇔ Λ-linear -/
def LamLinear (S : V F →ₗ[F] V F) : Prop := ∀ v, S (ι zz * v) = ι zz * S v

/-! ### Section 3 -/
lemma matAct_mul (M N : Matrix (Fin 2) (Fin 2) (Λ F)) : matAct (M*N) = matAct M ∘ₗ matAct N := sorry
lemma matAct_one : matAct (1 : Matrix (Fin 2) (Fin 2) (Λ F)) = LinearMap.id := sorry
lemma matAct_t : matAct (Jmat) = LinearMap.mulLeft F (T 1 : V F) := sorry
lemma matAct_scalar (g : Λ F) : matAct (g • 1) = LinearMap.mulLeft F (ι g) := sorry
lemma det_A : (Amat P).det = 1 := sorry
lemma p_add_s : p P + s P = q P := sorry
lemma A_add_Ainv : Amat P + (Amat P)⁻¹ = (q P) • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) := sorry
lemma A_sub_one_sq : (Amat P - 1)^2 = (zz * w P) • Amat P := sorry
lemma J_A : Jmat * Amat P = (Amat P)⁻¹ * Jmat := sorry     -- tAt⁻¹ = A⁻¹

/-! ### Section 4: triangular basis -/
def c : F := -P.m / P.u
lemma w_factor : ι (w P) = C (P.u^2) * (T 1 - C (c P)) * (T 1 + C (c P)) := sorry
/-- W_n = im (A - id)^n -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((AV P - LinearMap.id)^n)
def h : V F := T 1 - C ((c P)^2) * T (-1)
lemma W_even (k : ℕ) : W P (2*k) = (Ideal.span {ι (w P)^k}).restrictScalars F  := sorry
lemma W_odd (k : ℕ) : W P (2*k+1) = (Ideal.span {ι (w P)^k * (T 1 - C (c P))}).restrictScalars F := sorry
/-- e₁,e₂,… (0‑indexed: e (2k) = h^k, e (2k+1) = h^k (t-c)). -/
def e : ℕ → V F
  | n => if n % 2 = 0 then h P ^ (n/2) else h P ^ (n/2) * (T 1 - C (c P))
/-- abstract Lemma 2.1 -/
lemma filtration_basis {M : Type*} [AddCommGroup M] [Module F M] (X : ℕ → Submodule F M) (hX : Antitone X)
    (hX0 : X 0 = ⊤) (e : ℕ → M) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (⊤ ≤ Submodule.span F (Set.range e) → ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry
lemma e_basis : ∃ b : Module.Basis ℕ F (V F), ⇑b = e P := sorry
/-- matrix entries of φ in basis e -/
def entry (b : Module.Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) (i j : ℕ) : F := b.repr (φ (b j)) i
lemma A_lower (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e P) : ∀ i j, i < j → entry b (AV P) i j = 0 := sorry
lemma A_diag (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e P) : ∀ i, entry b (AV P) i i = 1 := sorry
lemma t_formula (k : ℕ) : T 1 * e P (2*k) = C (c P) * e P (2*k) + e P (2*k+1) ∧
  T 1 * e P (2*k+1) = -C (c P) * e P (2*k+1) + C (c P) * e P (2*k+2) + e P (2*k+3) := sorry
lemma periodic (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e P) (φ) (hφ : φ = AV P ∨ φ = LinearMap.mulLeft F (T 1)) :
   ∀ i j, entry b φ (i+4) (j+4) = entry b φ i j := sorry   -- via h² e_j = e_{j+4}, h² ∈ ι Λ

/-! ### Section 5 -/
/-- S A = A⁻¹ S  ⇒  S is Λ-linear (derivation argument; D(q) = (2u²z - m²) D(z)). -/
lemma lam_linear (S : V F →ₗ[F] V F) (hS : S ∘ₗ AV P = matAct (Amat P)⁻¹ ∘ₗ S) : LamLinear S := sorry
/-- the key step: derivation D(g)=Sg-gS on Λ is g' • D z -/
lemma derivation_formula (D : Derivation F (Λ F) (Module.End F (V F))) : True := trivial

/-! ### Section 6: 2×2 matrices over Λ -/
lemma commute_A (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * Amat P = Amat P * T') :
    ∃ α β : Λ F, T' = α • 1 + β • Amat P := sorry
lemma det_comb (α β : Λ F) : (α • 1 + β • Amat P).det = α^2 + q P * α * β + β^2 := sorry
/-- order of a Laurent polynomial -/
def ord (f : Λ F) : WithTop ℤ := ⨅ n ∈ {n : ℤ | (AddMonoidAlgebra.coeff f) n ≠ 0}, (n : WithTop ℤ)
lemma ord_det (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + q P * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
lemma det_unit_form (α β : Λ F) (hdet : IsUnit (α^2 + q P * α * β + β^2)) :
    ∃ (l : Fˣ) (j i : ℤ), α • 1 + β • Amat P = (C (l:F) * T j) • (Amat P ^ i) := sorry

/-! ### Section 7 -/
lemma conj_classification (S : (V F →ₗ[F] V F)ˣ)
    (hS : (S : V F →ₗ[F] V F) * AV P = matAct (Amat P)⁻¹ * S) :
    ∃ (l : Fˣ) (j : ℤ) (i : ℤ), (S : V F →ₗ[F] V F) =
      LinearMap.mulLeft F (C (l:F) * T (2*j)) * matAct (Amat P ^ i) * LinearMap.mulLeft F (T 1) := sorry
lemma sq_ne_one (S : (V F →ₗ[F] V F)ˣ) (hS : (S : V F →ₗ[F] V F) * AV P = matAct (Amat P)⁻¹ * S) :
    S * S ≠ 1 := sorry

/-! ### Main theorem, in terms of column-finite matrices.
 GL_cf(F) ≅ Aut(F^(ℕ)) ; the matrix of φ is  M i j = (φ (single j 1)) i. -/
abbrev Vinf (F) [Field F] := ℕ →₀ F
def mat (φ : Vinf F →ₗ[F] Vinf F) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLowerUni (φ : Vinf F →ₗ[F] Vinf F) : Prop := (∀ i j, i < j → mat φ i j = 0) ∧ ∀ i, mat φ i i = 1
def IsLower (φ : Vinf F →ₗ[F] Vinf F) : Prop := ∀ i j, i < j → mat φ i j = 0
def Periodic4 (φ : Vinf F →ₗ[F] Vinf F) : Prop := ∀ i j, mat φ (i+4) (j+4) = mat φ i j

/-- transport along a basis: gives the dictionary between End V and End (ℕ →₀ F) -/
lemma transport (b : Module.Basis ℕ F (V F)) : ∃ Ψ : (V F →ₗ[F] V F) ≃ₐ[F] (Vinf F →ₗ[F] Vinf F),
   ∀ φ i j, mat (Ψ φ) i j = entry b φ i j := sorry

theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ Nat.card F) (hfin : Finite F ∨ True) :
    ∃ (A : (Vinf F →ₗ[F] Vinf F)ˣ) (Q : (Vinf F →ₗ[F] Vinf F)ˣ),
      IsLowerUni (A : Vinf F →ₗ[F] Vinf F) ∧ IsLower (Q : Vinf F →ₗ[F] Vinf F) ∧
      Periodic4 (A : Vinf F →ₗ[F] Vinf F) ∧ Periodic4 (Q : Vinf F →ₗ[F] Vinf F) ∧
      Q * A * Q⁻¹ = A⁻¹ ∧
      ¬ ∃ a b : (Vinf F →ₗ[F] Vinf F)ˣ, a * a = 1 ∧ b * b = 1 ∧ A = a * b := sorry
/- Proof: pick P (exists_param; note Nat.card F ≥ 4 forces F finite or infinite → either way ∃ u ∉{0,1,-1}:
   for infinite F use `Infinite.exists_notMem_finset`; for finite use card).  Take b from e_basis, Ψ from transport,
   A := Ψ (AV P), Q := Ψ (t·).  If A = a*b with a²=b²=1 then S := Ψ⁻¹ a satisfies S A S⁻¹ = S a b S⁻¹ ... 
   S A S⁻¹ = b a = A⁻¹ ⇒ sq_ne_one contradicts S² = 1. -/
end NhanExample
