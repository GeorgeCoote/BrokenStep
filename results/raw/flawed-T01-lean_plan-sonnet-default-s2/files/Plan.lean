import Mathlib
open LaurentPolynomial

namespace TwoInv
variable {F : Type*} [Field F]

abbrev V (F : Type*) [Field F] := LaurentPolynomial F
noncomputable abbrev t : V F := T 1
noncomputable abbrev z : V F := T 2

/-- Λ = F[z,z⁻¹] as a subalgebra of V. -/
noncomputable def Λ (F : Type*) [Field F] : Subalgebra F (V F) := Algebra.adjoin F {z, T (-2)}

section params
variable (u : F)
noncomputable def m : F := u - 1
noncomputable def pp : V F := 1 + C (2*u-1) * z + C (u^2) * z^2
noncomputable def rr : V F := C (m u) + C (u^2) * z
noncomputable def ss : V F := 1 - C (u^2) * z
noncomputable def ww : V F := C (u^2) * z - C (m u ^2)
noncomputable def qq : V F := 2 + z * ww u

/-- The monomial basis (Tⁿ)_{n∈ℤ} of V (proof: Mathlib's `Finsupp`/`AddMonoidAlgebra` basis transported). -/
noncomputable def Tbasis (F : Type*) [Field F] : Module.Basis ℤ F (V F) :=
  Module.Basis.mk (v := fun n : ℤ => (T n : V F)) (by sorry) (by sorry)

/-- A on the Λ-basis {1,t}: A 1 = p + t r, A t = -z r + t s; extended Λ-linearly via monomials
  (T n = z^(n/2) * t^(n%2)). -/
noncomputable def A (u : F) : V F →ₗ[F] V F :=
  (Tbasis F).constr F (fun n : ℤ => T (2*(n/2)) *
    (if n % 2 = 0 then pp u + t * rr u else -(z * rr u) + t * ss u))
end params

section hyp
/-- c = -m/u -/
noncomputable def c (u : F) : F := -(m u) / u
noncomputable def h (u : F) : V F := t - C (c u ^ 2) * T (-1)
/-- e₀,e₁,… (0-indexed): e_{2k}=h^k, e_{2k+1}=h^k (t-c). -/
noncomputable def e (u : F) (n : ℕ) : V F :=
  h u ^ (n/2) * (if n % 2 = 0 then 1 else t - C (c u))
variable {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1)
include hu0 hu1 hu2

/-- Λ-linearity: commuting with multiplication by z. -/
def IsΛLinear (S : V F →ₗ[F] V F) : Prop := ∀ x, S (z * x) = z * S x

-- §3
lemma A_apply_mul_Λ (a : V F) (ha : a ∈ Λ F) (x : V F) : A u (a * x) = a * A u x := by sorry
lemma det_A : pp u * ss u + z * rr u ^ 2 = 1 := by sorry
lemma p_add_s : pp u + ss u = qq u := by sorry
lemma A_add_inv : ∃ B : V F →ₗ[F] V F, A u ∘ₗ B = .id ∧ B ∘ₗ A u = .id ∧
    ∀ x, A u x + B x = qq u * x := by sorry
lemma A_sub_id_sq (x : V F) :
    (A u - .id) ((A u - .id) x) = z * ww u * A u x := by sorry
/-- t A t⁻¹ = A⁻¹, i.e. t(A x) = B (t x). -/
lemma t_conj {B} (hB : A u ∘ₗ B = .id ∧ B ∘ₗ A u = .id) (x : V F) :
    t * A u x = B (t * x) := by sorry

-- §4
/-- W_n = im (A-id)^n -/
noncomputable def W (u : F) (n : ℕ) : Submodule F (V F) := LinearMap.range ((A u - .id) ^ n)
lemma W_even (k : ℕ) : W u (2*k) = Submodule.map (LinearMap.mulLeft F (ww u ^ k)) ⊤ := by sorry
lemma W_odd (k : ℕ) : W u (2*k+1) =
    Submodule.map (LinearMap.mulLeft F (ww u ^ k * (t - C (c u)))) ⊤ := by sorry

/-- Lemma 2.1 -/
lemma filtration_basis (X : ℕ → Submodule F (V F)) (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := by sorry

lemma e_basis : ∃ b : Module.Basis ℕ F (V F), ∀ n, b n = e u n := by sorry
/-- (4.3) -/
lemma t_e_even (k : ℕ) : t * e u (2*k) = C (c u) * e u (2*k) + e u (2*k+1) := by sorry
lemma t_e_odd (k : ℕ) : t * e u (2*k+1) =
    -C (c u) * e u (2*k+1) + C (c u) * e u (2*k+2) + e u (2*k+3) := by sorry

/-- matrix of φ in basis (e n) -/
noncomputable def mat (b : Module.Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F :=
  fun i j => b.repr (φ (b j)) i
def IsLowerUnitri (M : Matrix ℕ ℕ F) : Prop := (∀ i j, i < j → M i j = 0) ∧ ∀ i, M i i = 1
def IsLower (M : Matrix ℕ ℕ F) : Prop := ∀ i j, i < j → M i j = 0
def Periodic4 (M : Matrix ℕ ℕ F) : Prop := ∀ i j, M (i+4) (j+4) = M i j

lemma A_lower_unitri (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = e u n) :
  IsLowerUnitri (mat b (A u)) := by sorry
lemma t_lower (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = e u n) :
  IsLower (mat b (LinearMap.mulLeft F t)) := by sorry
lemma periodic (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = e u n) :
  Periodic4 (mat b (A u)) ∧ Periodic4 (mat b (LinearMap.mulLeft F t)) := by sorry

-- §5
lemma conj_is_Λlinear (S : V F →ₗ[F] V F) (B : V F →ₗ[F] V F)
    (hB : A u ∘ₗ B = .id ∧ B ∘ₗ A u = .id) (hS : S ∘ₗ A u = B ∘ₗ S) : IsΛLinear S := by sorry

-- §6  2×2 matrices over Λ  (use Matrix (Fin 2) (Fin 2) (Λ F))
noncomputable def Am (u : F) : Matrix (Fin 2) (Fin 2) (Λ F) := sorry -- !![p, -z r; r, s] (entries need Λ-membership proofs)
lemma commutes_imp (T : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T * Am u = Am u * T) :
    ∃ α β : Λ F, T = α • 1 + β • Am u := by sorry
/-- ord on Λ ≅ F[z,z⁻¹]; best to use `LaurentPolynomial F` itself via z ↦ T 1,
    with `order`/`degree` from Mathlib (`LaurentPolynomial.degree`, or ord := natTrailingDegree of a shift). -/
lemma ord_det (α β : Λ F) (hβ : β ≠ 0) : True := by sorry -- ord(α²+qαβ+β²)=min(2ord(α+β),2ord β+1)
lemma units_of_det (α β : Λ F) (hdet : IsUnit (α^2 + qq u * α * β + β^2)) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧ True := by sorry -- α•1+β•Am = l z^j Am^i

-- §7
lemma conj_form (S : V F ≃ₗ[F] V F) (B : V F →ₗ[F] V F)
    (hB : A u ∘ₗ B = .id ∧ B ∘ₗ A u = .id) (hS : S.toLinearMap ∘ₗ A u = B ∘ₗ S.toLinearMap) :
    ∃ (l : F) (j : ℤ) (i : ℤ), l ≠ 0 ∧ True := by sorry -- S = l z^j A^i t
lemma sq_conj (S : V F ≃ₗ[F] V F) (B) (hB : A u ∘ₗ B = .id ∧ B ∘ₗ A u = .id)
    (hS : S.toLinearMap ∘ₗ A u = B ∘ₗ S.toLinearMap) :
    ∃ (l : F) (j : ℤ), l ≠ 0 ∧ ∀ x, S (S x) = C (l^2) * T (4*j+2) * x := by sorry
lemma not_involution (S : V F ≃ₗ[F] V F) (B) (hB : A u ∘ₗ B = .id ∧ B ∘ₗ A u = .id)
    (hS : S.toLinearMap ∘ₗ A u = B ∘ₗ S.toLinearMap) : ∃ x, S (S x) ≠ x := by sorry

end hyp

-- Main theorem (matrix form)
/-- product of column-finite matrices (finite sum since right factor is column-finite) -/
noncomputable def mmul (M N : Matrix ℕ ℕ F) : Matrix ℕ ℕ F := fun i j => ∑ᶠ k, M i k * N k j
local infixl:70 " ⬝ " => mmul
def idm : Matrix ℕ ℕ F := fun i j => if i = j then 1 else 0
def ColFin' (M : Matrix ℕ ℕ F) : Prop := ∀ j, {i | M i j ≠ 0}.Finite
def IsGLcf (M : Matrix ℕ ℕ F) : Prop := ColFin' M ∧ ∃ N : Matrix ℕ ℕ F, ColFin' N ∧ M ⬝ N = idm ∧ N ⬝ M = idm

theorem main (hF : 4 ≤ Nat.card F) :
    ∃ A P : Matrix ℕ ℕ F, IsLowerUnitri A ∧ ColFin' A ∧ IsGLcf A ∧ IsLower P ∧ IsGLcf P ∧
      (∃ Ainv, A ⬝ Ainv = idm ∧ Ainv ⬝ A = idm ∧ ∃ Pinv, P ⬝ Pinv = idm ∧ Pinv ⬝ P = idm ∧ (P ⬝ A) ⬝ Pinv = Ainv) ∧
      Periodic4 A ∧ Periodic4 P ∧
      ¬ ∃ S₁ S₂ : Matrix ℕ ℕ F, IsGLcf S₁ ∧ IsGLcf S₂ ∧ S₁ ⬝ S₁ = idm ∧ S₂ ⬝ S₂ = idm ∧ A = S₁ ⬝ S₂ := by
  sorry
end TwoInv
