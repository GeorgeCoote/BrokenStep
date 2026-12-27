import Mathlib
open LaurentPolynomial Matrix

noncomputable section
namespace NhanTheorem
variable {F : Type*} [Field F]

/-- V = F[t,t⁻¹]; Λ = F[z,z⁻¹] is modelled by a second copy of Laurent polynomials. -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F

/-- Embedding Λ → V, z ↦ t². -/
def ι (F : Type*) [Field F] : Λ F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

lemma ι_T (n : ℤ) : ι F (T n) = T (2 * n) := by sorry
lemma ι_injective : Function.Injective (ι F) := by sorry

/-- Λ-linearity of an F-linear map of V: commutation with multiplication by z = t². -/
def IsΛLinear (S : V F →ₗ[F] V F) : Prop := ∀ f, S (T 2 * f) = T 2 * S f

/-- Parameter u ∉ {0,1,-1}, and m = u - 1, c = -m/u. -/
structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  hm1 : u ≠ -1

variable (P : Param F)
def Param.m : F := P.u - 1
def Param.c : F := -P.m / P.u

/-- Entries (3.1), (3.3) as elements of Λ (variable z). -/
def pΛ : Λ F := 1 + C (2*P.u - 1) * T 1 + C (P.u^2) * T 2
def rΛ : Λ F := C P.m + C (P.u^2) * T 1
def sΛ : Λ F := 1 - C (P.u^2) * T 1
def wΛ : Λ F := C (P.u^2) * T 1 - C (P.m^2)
def qΛ : Λ F := 2 + T 1 * wΛ P

/-- The matrix (3.2) over Λ. -/
def AΛ : Matrix (Fin 2) (Fin 2) (Λ F) := !![pΛ P, -(T 1 * rΛ P); rΛ P, sΛ P]
/-- Matrix of multiplication by t. -/
def JΛ : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, T 1; 1, 0]

/-- Bridge: the F-linear map of V = Λ ⊕ tΛ with a given 2×2 matrix over Λ
(f = ι a + t ι b ↦ columns). Defined via the Λ-basis (1,t), e.g. on monomials by parity. -/
def matMap (M : Matrix (Fin 2) (Fin 2) (Λ F)) : V F →ₗ[F] V F := sorry

lemma matMap_mul (M N) : matMap (F := F) (M * N) = matMap M ∘ₗ matMap N := sorry
lemma matMap_one : matMap (1 : Matrix (Fin 2) (Fin 2) (Λ F)) = LinearMap.id := sorry
lemma matMap_J : matMap (JΛ (F := F)) = LinearMap.mulLeft F (T 1) := sorry
lemma matMap_scalar (γ : Λ F) : matMap (γ • (1 : Matrix (Fin 2) (Fin 2) (Λ F)))
    = LinearMap.mulLeft F (ι F γ) := sorry
lemma matMap_injective : Function.Injective (matMap (F := F)) := sorry
/-- every Λ-linear F-endomorphism comes from a matrix -/
lemma exists_matMap {S : V F →ₗ[F] V F} (h : IsΛLinear S) : ∃ M, matMap M = S := sorry
lemma matMap_isΛLinear (M : Matrix (Fin 2) (Fin 2) (Λ F)) : IsΛLinear (matMap M) := sorry
/-- bijective iff det is a unit of Λ -/
lemma matMap_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Λ F)) :
    Function.Bijective (matMap M) ↔ IsUnit M.det := sorry

/-- The automorphism A of V. -/
def Aop : V F →ₗ[F] V F := matMap (AΛ P)

/-! ### Section 3 -/
lemma det_A : (AΛ P).det = 1 := sorry
lemma p_add_s : pΛ P + sΛ P = qΛ P := sorry
lemma A_add_inv : AΛ P + (AΛ P)⁻¹ = qΛ P • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) := sorry
lemma A_sub_one_sq : (AΛ P - 1)^2 = (T 1 * wΛ P) • AΛ P := sorry
lemma J_mul_A : JΛ * AΛ P = (AΛ P)⁻¹ * JΛ := sorry
/-- Lemma 3.1(c): t A t⁻¹ = A⁻¹ -/
lemma t_conj_A : LinearMap.mulLeft F (T 1 : V F) ∘ₗ Aop P =
    (matMap (AΛ P)⁻¹) ∘ₗ LinearMap.mulLeft F (T 1) := sorry

/-! ### Section 4: triangular basis -/
/-- W_n = (A - id)^n (V) -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((Aop P - LinearMap.id) ^ n)
def hh : V F := T 1 - C (P.c ^ 2) * T (-1)
lemma W_even (k : ℕ) : W P (2*k) = Submodule.map (LinearMap.mulLeft F (hh P ^ k)) ⊤ := sorry  -- w^k V = h^k V
lemma W_odd (k : ℕ) : W P (2*k+1) =
  Submodule.map (LinearMap.mulLeft F (hh P ^ k * (T 1 - C P.c))) ⊤ := sorry

/-- e_{2k+1} = h^k, e_{2k+2} = h^k (t-c)  (0-indexed: e 0, e 1, ...) -/
def e (n : ℕ) : V F := hh P ^ (n/2) * (if n % 2 = 0 then 1 else T 1 - C P.c)

/-- Lemma 2.1 -/
lemma filtration_basis (X : ℕ → Submodule F (V F)) (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := sorry

lemma e_span : Submodule.span F (Set.range (e P)) = ⊤ := sorry
lemma e_basis : LinearIndependent F (e P) := sorry
def eBasis : Module.Basis ℕ F (V F) := Module.Basis.mk (e_basis P) (e_span P).ge

/-- matrix of an endomorphism in basis e: column j = coordinates of φ(e_j). -/
def mat (φ : V F →ₗ[F] V F) : Matrix ℕ ℕ F := fun i j => (eBasis P).repr (φ (eBasis P j)) i

def ColFinite (M : Matrix ℕ ℕ F) : Prop := ∀ j, {i | M i j ≠ 0}.Finite
/-- product of column-finite matrices (finite sums, so `finsum` is the honest sum) -/
def cfMul (M N : Matrix ℕ ℕ F) : Matrix ℕ ℕ F := fun i j => ∑ᶠ k, M i k * N k j
def IsLowerTri (M : Matrix ℕ ℕ F) : Prop := ∀ i j, i < j → M i j = 0
def IsUnitriLower (M : Matrix ℕ ℕ F) : Prop := IsLowerTri M ∧ ∀ i, M i i = 1
def Periodic4 (M : Matrix ℕ ℕ F) : Prop := ∀ i j, M (i+4) (j+4) = M i j

/-- `mat` is a ring isomorphism End(V) ≃ column-finite matrices (Section 2). -/
lemma mat_colFinite (φ : V F →ₗ[F] V F) : ColFinite (mat P φ) := sorry
lemma mat_comp (φ ψ : V F →ₗ[F] V F) : mat P (φ ∘ₗ ψ) = cfMul (mat P φ) (mat P ψ) := sorry
lemma mat_surj (M : Matrix ℕ ℕ F) (h : ColFinite M) : ∃ φ, mat P φ = M := sorry
lemma mat_injective : Function.Injective (mat P (F := F)) := sorry
lemma mat_lowerTri_iff (φ : V F →ₗ[F] V F) : IsLowerTri (mat P φ) ↔
    ∀ n, φ '' (Submodule.span F (eBasis P '' Set.Ici n)) ⊆ Submodule.span F (eBasis P '' Set.Ici n) := sorry

lemma mat_A_unitriLower : IsUnitriLower (mat P (Aop P)) := sorry
lemma mat_t_lowerTri : IsLowerTri (mat P (LinearMap.mulLeft F (T 1))) := sorry
lemma t_relations (k : ℕ) :
    T 1 * e P (2*k) = C P.c * e P (2*k) + e P (2*k+1) ∧
    T 1 * e P (2*k+1) = -C P.c * e P (2*k+1) + C P.c * e P (2*k+2) + e P (2*k+3) := sorry
/-- h² ∈ Λ, h² e_j = e_{j+4}; A and t commute with h² -/
lemma periodic_A : Periodic4 (mat P (Aop P)) := sorry
lemma periodic_t : Periodic4 (mat P (LinearMap.mulLeft F (T 1))) := sorry

/-! ### Section 5 -/
/-- Lemma 5.1: S A = A⁻¹ S ⇒ S Λ-linear. Uses `D := S z - z S`, `D z = (c² - z) D`, and the
degree/"t-width" argument δ. -/
lemma isΛLinear_of_conj (S : V F →ₗ[F] V F)
    (h : S ∘ₗ Aop P = matMap (AΛ P)⁻¹ ∘ₗ S) : IsΛLinear S := sorry

/-! ### Section 6 -/
lemma commute_AΛ (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * AΛ P = AΛ P * T') :
    ∃ α β : Λ F, T' = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • AΛ P := sorry
lemma det_comb (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • AΛ P).det = α^2 + qΛ P * α * β + β^2 := sorry
/-- Lemma 6.2, with `Λ.order` = smallest exponent of z (e.g. `Polynomial`-free: `LaurentPolynomial`
has no `order`; define via `Finset.min'` of `support`, or use `ℕ∞`-valued `ord`). -/
def ord (f : Λ F) : WithTop ℤ := (AddMonoidAlgebra.coeffEquiv f).support.inf (fun n => (n : WithTop ℤ))
def deg (f : Λ F) : WithBot ℤ := (AddMonoidAlgebra.coeffEquiv f).support.sup (fun n => (n : WithBot ℤ))
lemma ord_mul {f g : Λ F} (hf : f ≠ 0) (hg : g ≠ 0) : ord (f*g) = ord f + ord g := sorry
lemma deg_mul {f g : Λ F} (hf : f ≠ 0) (hg : g ≠ 0) : deg (f*g) = deg f + deg g := sorry
lemma ord_quadratic {α β : Λ F} (hβ : β ≠ 0) :
    ord (α^2 + qΛ P * α * β + β^2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry
/-- Proposition 6.3 -/
lemma unit_comb {α β : Λ F}
    (h : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • AΛ P).det) :
    ∃ (l : Fˣ) (i j : ℤ), α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • AΛ P
      = (C (l : F) * T j) • (AΛ P ^ i) := sorry

/-! ### Section 7 -/
/-- Proposition 7.1 -/
theorem conj_classification (S : V F →ₗ[F] V F) (hS : Function.Bijective S)
    (h : S ∘ₗ Aop P = matMap (AΛ P)⁻¹ ∘ₗ S) :
    ∃ (l : Fˣ) (i j : ℤ), S = (LinearMap.mulLeft F (C (l:F) * T (2*j))) ∘ₗ matMap (AΛ P ^ i)
        ∘ₗ LinearMap.mulLeft F (T 1) := sorry
theorem sq_of_conj (S : V F →ₗ[F] V F) (hS : Function.Bijective S)
    (h : S ∘ₗ Aop P = matMap (AΛ P)⁻¹ ∘ₗ S) : S ∘ₗ S ≠ LinearMap.id := sorry

/-- Group-theoretic reduction (general group): g = ab with involutions ⇒ a g a⁻¹ = g⁻¹. -/
lemma conj_inv_of_prod_invol {G : Type*} [Group G] {g a b : G} (ha : a*a = 1) (hb : b*b = 1)
    (hg : g = a*b) : a * g * a⁻¹ = g⁻¹ := sorry

/-- Theorem 1.1. Matrices are taken w.r.t. the basis `eBasis P`; invertibility in GL_cf is
invertibility of the endomorphism (Section 2: `mat` is a ring iso End V ≃ column-finite matrices,
so "product of two involutions in GL_cf" ⇔ "in GL(V)"). -/
theorem main (hF : 4 ≤ Nat.card F) :
    ∃ (P : Param F) (φ ψ : V F ≃ₗ[F] V F),
      IsUnitriLower (mat P (φ : V F →ₗ[F] V F)) ∧
      IsLowerTri (mat P (ψ : V F →ₗ[F] V F)) ∧
      (ψ : V F →ₗ[F] V F) ∘ₗ φ = (φ.symm : V F →ₗ[F] V F) ∘ₗ (ψ : V F →ₗ[F] V F) ∧       -- P A P⁻¹ = A⁻¹
      Periodic4 (mat P (φ : V F →ₗ[F] V F)) ∧ Periodic4 (mat P (ψ : V F →ₗ[F] V F)) ∧
      ¬ ∃ S₁ S₂ : V F →ₗ[F] V F, S₁ ∘ₗ S₁ = LinearMap.id ∧ S₂ ∘ₗ S₂ = LinearMap.id ∧
          S₁ ∘ₗ S₂ = (φ : V F →ₗ[F] V F) := sorry

end NhanTheorem
