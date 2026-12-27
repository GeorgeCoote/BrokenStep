import Mathlib
open LaurentPolynomial
noncomputable section
namespace TwoInv
variable {F : Type*} [Field F]

abbrev V (F : Type*) [Field F] := LaurentPolynomial F      -- F[t,t⁻¹]
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F      -- F[z,z⁻¹], abstract copy
def t : V F := T 1
/-- ι : Λ → V, z ↦ t² -/
def ι : Λ F →ₐ[F] V F := sorry
lemma ι_T (n : ℤ) : ι (T n : Λ F) = (T (2*n) : V F) := sorry
instance : Algebra (Λ F) (V F) := ι.toRingHom.toAlgebra
def ord (g : Λ F) : WithTop ℤ := sorry  -- ⊤ if g = 0, else the least n with coeff n ≠ 0 (e.g. via Finsupp.support.min')
def deg (g : Λ F) : WithBot ℤ := g.degree

/-! Section 2 -/
abbrev End' (F : Type*) [Field F] := V F →ₗ[F] V F
def ColFinite (M : Matrix ℕ ℕ F) : Prop := ∀ j, {i | M i j ≠ 0}.Finite
def matOf (e : Module.Basis ℕ F (V F)) (φ : End' F) : Matrix ℕ ℕ F := fun i j => e.repr (φ (e j)) i
def IsLowerUnitri (M : Matrix ℕ ℕ F) : Prop := (∀ i j, i < j → M i j = 0) ∧ ∀ i, M i i = 1
def ProdTwoInv {G : Type*} [Group G] (g : G) : Prop := ∃ a b : G, a*a = 1 ∧ b*b = 1 ∧ g = a*b

lemma filtration_basis (X : ℕ → Submodule F (V F)) (hX : Antitone X) (e : ℕ → V F)
    (h0 : X 0 = ⊤) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧
    (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := sorry

/-! Section 3 -/
def mm (u : F) : F := u - 1
def z : Λ F := T 1
def p (u : F) : Λ F := 1 + C (2*u-1) * z + C (u^2) * z^2
def r (u : F) : Λ F := C (mm u) + C (u^2) * z
def s (u : F) : Λ F := 1 - C (u^2) * z
def w (u : F) : Λ F := C (u^2) * z - C (mm u ^2)
def q (u : F) : Λ F := 2 + z * w u
structure Good (u : F) : Prop where (ne0 : u ≠ 0) (ne1 : u ≠ 1) (neg1 : u ≠ -1)

def mulT : End' F := LinearMap.mulLeft F t
def mulΛ (g : Λ F) : End' F := LinearMap.mulLeft F (ι g)
def A (u : F) : End' F := sorry   -- Λ-linear, A 1 = p + t r, A t = -z r + t s
lemma A_one (u : F) : A u 1 = ι (p u) + t * ι (r u) := sorry
lemma A_t (u : F) : A u t = -ι (z * r u) + t * ι (s u) := sorry
lemma A_comm (u : F) (g : Λ F) : A u * mulΛ g = mulΛ g * A u := sorry

def basis12 : Module.Basis (Fin 2) (Λ F) (V F) := sorry   -- (1,t)
def toMat : Module.End (Λ F) (V F) ≃ₐ[Λ F] Matrix (Fin 2) (Fin 2) (Λ F) := LinearMap.toMatrixAlgEquiv basis12
def Amat (u : F) : Matrix (Fin 2) (Fin 2) (Λ F) := !![p u, -(z * r u); r u, s u]
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, z; 1, 0]

lemma lemma31a (u : F) : (Amat u).det = 1 ∧ p u + s u = q u := sorry
lemma lemma31b (u : F) : (Amat u)^2 - (q u) • (Amat u) + 1 = 0 ∧
   ((Amat u - 1)^2 = (z * w u) • Amat u) := sorry
lemma lemma31c (u : F) : Jmat * Amat u = (Amat u)⁻¹ * Jmat := sorry
lemma A_unit (u : F) : ∃ B : End' F, A u * B = 1 ∧ B * A u = 1 := sorry
lemma lemma31c' (u : F) (B : End' F) (hB : A u * B = 1) : mulT * A u = B * mulT := sorry

/-! Section 4 -/
def c (u : F) : F := -(mm u)/u
def W (u : F) (n : ℕ) : Submodule F (V F) := LinearMap.range ((A u - 1)^n)
def hh (u : F) : V F := t - C (c u ^2) * T (-1)
lemma lemma41 {u : F} (hu : Good u) (k : ℕ) :
    W u (2*k) = LinearMap.range (LinearMap.mulLeft F (ι (w u))^k) ∧
    W u (2*k+1) = LinearMap.range (LinearMap.mulLeft F (ι (w u)^k * (t - C (c u)))) := sorry
def e (u : F) : ℕ → V F := fun n => if n % 2 = 0 then hh u ^ (n/2) else hh u ^ (n/2) * (t - C (c u))  -- 0-indexed
lemma prop42_basis {u : F} (hu : Good u) :
    ∃ b : Module.Basis ℕ F (V F), ⇑b = e u ∧ ∀ n, Submodule.span F (e u '' Set.Ici n) = W u n := sorry
lemma prop42_tri {u : F} (hu : Good u) (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e u) :
    IsLowerUnitri (matOf b (A u)) ∧ (∀ i j, i < j → matOf b mulT i j = 0) ∧
    (∀ i j, matOf b (A u) (i+4) (j+4) = matOf b (A u) i j) ∧
    (∀ i j, matOf b mulT (i+4) (j+4) = matOf b mulT i j) ∧
    -- (4.3)
    (∀ k, mulT (e u (2*k)) = C (c u) • e u (2*k) + e u (2*k+1)) ∧
    (∀ k, mulT (e u (2*k+1)) = -C (c u) • e u (2*k+1) + C (c u) • e u (2*k+2) + e u (2*k+3)) := sorry

/-! Section 5 -/
lemma lemma51' {u : F} (hu : Good u) (S B : End' F) (hB : A u * B = 1 ∧ B * A u = 1)
    (hS : S * A u = B * S) : S * mulΛ z = mulΛ z * S := sorry

/-! Section 6 -/
lemma lemma61 {u : F} (hu : Good u) (T : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T * Amat u = Amat u * T) :
    ∃ α β : Λ F, T = α • (1 : Matrix _ _ _) + β • Amat u := sorry
lemma det_aff (u : F) (α β : Λ F) : (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat u).det = α^2 + q u * α * β + β^2 := sorry
lemma lemma62 {u : F} (hu : Good u) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + q u * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry
lemma prop63 {u : F} (hu : Good u) (α β : Λ F) (hd : IsUnit (α^2 + q u * α * β + β^2)) :
    ∃ (l : Fˣ) (j i : ℤ), α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat u
       = (C (l:F) * T j) • (Amat u)^i := sorry   -- zpow in the matrix ring (invertible since det = 1)

/-! Section 7 -/
/-- A as an element of GL(V) -/
def Aunit (u : F) : (End' F)ˣ := sorry
def tunit : (End' F)ˣ := sorry
lemma lemma31c_unit (u : F) : tunit * Aunit u * tunit⁻¹ = (Aunit u)⁻¹ := sorry
lemma prop71 {u : F} (hu : Good u) (S : (End' F)ˣ) (hS : S * Aunit u * S⁻¹ = (Aunit u)⁻¹) :
    ∃ (l : Fˣ) (j i : ℤ), (S : End' F) = mulΛ (C (l:F) * T j) * (((Aunit u ^ i : (End' F)ˣ)) : End' F) * mulT ∧
      (S : End' F) * (S : End' F) = LinearMap.mulLeft F (C (l:F)^2 * T (4*j+2)) ∧ (S : End' F) * (S : End' F) ≠ 1 := sorry

/-- Theorem 1.1, abstract form -/
theorem main (hF : 4 ≤ Nat.card F) : ∃ u : F, Good u := sorry
theorem theorem11 {u : F} (hu : Good u) (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e u) :
    ∃ (Am : Matrix ℕ ℕ F) (Pm : Matrix ℕ ℕ F),
      Am = matOf b (A u) ∧ Pm = matOf b mulT ∧ IsLowerUnitri Am ∧ (∀ i j, i < j → Pm i j = 0) ∧
      ¬ ProdTwoInv (Aunit u) ∧ tunit * Aunit u * tunit⁻¹ = (Aunit u)⁻¹ := sorry
end TwoInv
