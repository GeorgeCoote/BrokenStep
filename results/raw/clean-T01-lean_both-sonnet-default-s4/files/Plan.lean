import Mathlib
open LaurentPolynomial Module

noncomputable section
namespace Nhan
variable {F : Type*} [Field F]

abbrev V (F : Type*) [Field F] := LaurentPolynomial F
/-- `Λ = F[z,z⁻¹]`, abstractly; it embeds in `V` by `z ↦ t²`. -/
abbrev Lam (F : Type*) [Field F] := LaurentPolynomial F

def t : V F := T 1
def zEmb (F : Type*) [Field F] : Lam F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2:ℤ))

/-- The `Λ`-linear endomorphism with 2×2 matrix `M` in the `Λ`-basis `1, t` (columns = images
of `1`, `t`); defined on the `F`-basis `t^(2k+ε)` by `t^(2k+ε) ↦ z^k (M₀ε + M₁ε t)`. -/
def matAct (M : Matrix (Fin 2) (Fin 2) (Lam F)) : V F →ₗ[F] V F :=
  Finsupp.linearCombination F (M := V F) (fun n : ℤ =>
    zEmb F (T (n / 2)) *
      (zEmb F (M 0 (if n % 2 = 0 then 0 else 1)) +
       zEmb F (M 1 (if n % 2 = 0 then 0 else 1)) * t)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv F : V F ≃ₗ[F] (ℤ →₀ F)).toLinearMap

theorem matAct_mul (M N : Matrix (Fin 2) (Fin 2) (Lam F)) :
    matAct (M * N) = matAct M ∘ₗ matAct N := sorry
theorem matAct_one : matAct (1 : Matrix (Fin 2) (Fin 2) (Lam F)) = LinearMap.id := sorry
theorem matAct_injective : Function.Injective (matAct (F := F)) := sorry
/-- `Λ`-linear ⇔ commutes with `z`; every such map is some `matAct M`. -/
theorem exists_matAct (S : V F →ₗ[F] V F) (hS : ∀ v, S (zEmb F (T 1) * v) = zEmb F (T 1) * S v) :
    ∃ M, matAct M = S := sorry
theorem matAct_comm_z (M : Matrix (Fin 2) (Fin 2) (Lam F)) (v : V F) :
    matAct M (zEmb F (T 1) * v) = zEmb F (T 1) * matAct M v := sorry
/-- `matAct M` is bijective iff `det M ∈ Λˣ` -/
theorem matAct_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Lam F)) :
    Function.Bijective (matAct M) ↔ IsUnit M.det := sorry

section params
variable (u : F)
def m : F := u - 1
def c : F := -(u - 1) / u
def p : Lam F := 1 + C (2*u-1) * T 1 + C (u^2) * T 2
def r : Lam F := C (u-1) + C (u^2) * T 1
def s : Lam F := 1 - C (u^2) * T 1
def w : Lam F := C (u^2) * T 1 - C ((u-1)^2)
def q : Lam F := 2 + T 1 * w u
def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![p u, -(T 1 * r u); r u, s u]
def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, T 1; 1, 0]

section
variable (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum : u ≠ -1)
include hu0 hu1 hum

theorem matAct_J (v : V F) : matAct (Jmat : Matrix (Fin 2) (Fin 2) (Lam F)) v = t * v := sorry
/-- Lemma 3.1 -/
theorem det_A : (Amat u).det = 1 := sorry
theorem p_add_s : p u + s u = q u := sorry
theorem A_add_inv : Amat u + (Amat u)⁻¹ = q u • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) := sorry
theorem A_sub_one_sq : (Amat u - 1)^2 = (T 1 * w u) • Amat u := sorry
theorem J_A : Jmat * Amat u = (Amat u)⁻¹ * Jmat := sorry
end
end params

/-- `A ∈ GL(V)` (exists since `det = 1`) -/
def Aunit (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) : (V F →ₗ[F] V F)ˣ := sorry
theorem Aunit_coe (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) :
    (Aunit u h0 h1 h2 : V F →ₗ[F] V F) = matAct (Amat u) := sorry
/-- multiplication by `t` -/
def tUnit : (V F →ₗ[F] V F)ˣ := sorry
theorem tUnit_apply (v : V F) : ((tUnit : (V F →ₗ[F] V F)ˣ) : V F →ₗ[F] V F) v = t * v := sorry
theorem t_conj (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) :
    tUnit * Aunit u h0 h1 h2 * tUnit⁻¹ = (Aunit u h0 h1 h2)⁻¹ := sorry

/-! ### Section 2 -/
theorem filtration_lemma {ι : Type*} [LinearOrder ι] {M : Type*} [AddCommGroup M] [Module F M]
    (X : ℕ → Submodule F M) (hX : Antitone X) (hX0 : X 0 = ⊤) (e : ℕ → M)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-! ### Section 4 -/
section sec4
variable (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1)
/-- `W n = (A - id)^n V` -/
def W (n : ℕ) : Submodule F (V F) :=
  LinearMap.range (((Aunit u h0 h1 h2 : (V F →ₗ[F] V F)) - LinearMap.id)^n)
def zpow2 : V F := T 2
theorem W_even (k : ℕ) : (W u h0 h1 h2 (2*k) : Set (V F)) = Set.range fun v => (zEmb F (w u))^k * v := sorry
theorem W_odd (k : ℕ) : (W u h0 h1 h2 (2*k+1) : Set (V F)) =
    Set.range fun v => (zEmb F (w u))^k * (t - C (c u)) * v := sorry
/-- `h = t - c² t⁻¹` -/
def hh : V F := t - C (c u ^ 2) * T (-1)
/-- (4.2), 0-indexed -/
def e (n : ℕ) : V F := hh u ^ (n/2) * (if n % 2 = 0 then 1 else t - C (c u))
theorem e_basis : ∃ b : Basis ℕ F (V F), ∀ n, b n = e u n := sorry
/-- `matrix of φ` w.r.t. `b` as a matrix indexed by ℕ -/
def matOf (b : Basis ℕ F (V F)) (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F := fun i j => b.repr (φ (b j)) i
theorem A_lower_unitriangular (b : Basis ℕ F (V F)) (hb : ∀ n, b n = e u n) :
    (∀ i j, i < j → matOf b (Aunit u h0 h1 h2) i j = 0) ∧ ∀ i, matOf b (Aunit u h0 h1 h2) i i = 1 := sorry
theorem t_matrix (k : ℕ) :   -- (4.3)
    t * e u (2*k) = C (c u) * e u (2*k) + e u (2*k+1) ∧
    t * e u (2*k+1) = -C (c u) * e u (2*k+1) + C (c u) * e u (2*k+2) + e u (2*k+3) := sorry
theorem periodic (b : Basis ℕ F (V F)) (hb : ∀ n, b n = e u n) (φ : V F →ₗ[F] V F)
    (hφ : ∀ v, φ (hh u ^ 2 * v) = hh u ^ 2 * φ v) (i j : ℕ) :
    matOf b φ (i+4) (j+4) = matOf b φ i j := sorry
end sec4

/-! ### Section 5 -/
theorem S_linear (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) (S : V F →ₗ[F] V F)
    (hS : S ∘ₗ (Aunit u h0 h1 h2 : V F →ₗ[F] V F) = ((Aunit u h0 h1 h2)⁻¹ : (V F →ₗ[F] V F)ˣ) ∘ₗ S) :
    ∀ v, S (zEmb F (T 1) * v) = zEmb F (T 1) * S v := sorry

/-! ### Section 6 -/
theorem commutes_with_A (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1)
    (Tm : Matrix (Fin 2) (Fin 2) (Lam F)) (h : Tm * Amat u = Amat u * Tm) :
    ∃ α β : Lam F, Tm = α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u := sorry
theorem det_alpha_beta (u : F) (α β : Lam F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u).det = α^2 + q u * α * β + β^2 := sorry
/-- `ord` = `Laurent` order; use `LaurentPolynomial` lowest exponent -/
def ordZ (f : Lam F) : WithTop ℤ := ⨅ n ∈ {n : ℤ | f.coeff n ≠ 0}, (n : WithTop ℤ)
theorem ord_det (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) (α β : Lam F) (hβ : β ≠ 0) :
    ordZ (α^2 + q u * α * β + β^2) = min (2 * ordZ (α+β)) (2 * ordZ β + 1) := sorry
theorem units_of_commutant (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) (α β : Lam F)
    (hdet : IsUnit (α^2 + q u * α * β + β^2)) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u = (C l * T j) • (Amat u ^ i) := sorry

/-! ### Section 7 -/
theorem S_sq (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) (S : (V F →ₗ[F] V F)ˣ)
    (hS : S * Aunit u h0 h1 h2 * S⁻¹ = (Aunit u h0 h1 h2)⁻¹) :
    ∃ (l : F) (j : ℤ), l ≠ 0 ∧ ∀ v, ((S * S : (V F →ₗ[F] V F)ˣ) : V F →ₗ[F] V F) v = C (l^2) * T (4*j+2) * v := sorry
theorem S_sq_ne_one (u : F) (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ -1) (S : (V F →ₗ[F] V F)ˣ)
    (hS : S * Aunit u h0 h1 h2 * S⁻¹ = (Aunit u h0 h1 h2)⁻¹) : S ^ 2 ≠ 1 := sorry

/-- existence of `u` when `|F| ≥ 4` -/
theorem exists_u (hF : 4 ≤ Cardinal.mk F) : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := sorry

/-- column-finite matrices ↔ `End (ℕ →₀ F)`; `matOf'` is the matrix. -/
def matOf' (φ : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) : Matrix ℕ ℕ F := fun i j => φ (Finsupp.single j 1) i

theorem main (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : ((ℕ →₀ F) →ₗ[F] (ℕ →₀ F))ˣ,
      (∀ i j, i < j → matOf' (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) i j = 0) ∧
      (∀ i, matOf' (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) i i = 1) ∧
      (∀ i j, i < j → matOf' (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) i j = 0) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      (∀ i j, matOf' (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) (i+4) (j+4) = matOf' (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) i j) ∧
      (∀ i j, matOf' (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) (i+4) (j+4) = matOf' (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F)) i j) ∧
      ¬ ∃ S₁ S₂ : ((ℕ →₀ F) →ₗ[F] (ℕ →₀ F))ˣ, S₁ ^ 2 = 1 ∧ S₂ ^ 2 = 1 ∧ A = S₁ * S₂ := sorry
end Nhan
