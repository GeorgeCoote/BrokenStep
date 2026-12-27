import Mathlib
open LaurentPolynomial Finsupp
noncomputable section
namespace TwoInv

/-! No axioms needed: the proof of Thm 1.1 is self-contained (Wonenburger/Djokovic/Hoffman–Paige
only occur in Remark 8.4). -/

/-! ### §2  Column-finite matrices as endomorphisms -/
section Sec2
variable (F : Type*) [Field F]

/-- Matrix of `φ` w.r.t. basis `b`: `φ(e_j) = ∑ a i j e_i` (column-finite automatically). -/
def matOf {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ℕ F V) (φ : V →ₗ[F] V) :
    Matrix ℕ ℕ F := fun i j => b.repr (φ (b j)) i

/-- `GL_cf(F)` = `GL(ℕ →₀ F)`; `matOf` with the standard basis gives the column-finite matrices. -/
abbrev GLcf := (Module.End F (ℕ →₀ F))ˣ

/-- Lemma 2.1 -/
lemma filtration_basis {V : Type*} [AddCommGroup V] [Module F V] (X : ℕ → Submodule F V)
    (hX0 : X 0 = ⊤) (hX : Antitone X) (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := by sorry

/-- change of basis: `GL(V)` for `V` with basis `b` ≃ `GLcf F`. -/
def conjGL {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ℕ F V) :
    (V →ₗ[F] V)ˣ ≃* GLcf F := sorry
lemma matOf_conjGL {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ℕ F V)
    (φ : (V →ₗ[F] V)ˣ) :
    matOf F Finsupp.basisSingleOne ((conjGL F b φ : GLcf F) : Module.End F (ℕ →₀ F))
      = matOf F b (φ : V →ₗ[F] V) := sorry
end Sec2

/-! ### §3  The automorphism -/
section Sec3
variable {F : Type*} [Field F]

abbrev V (F : Type*) [Field F] := LaurentPolynomial F   -- F[t,t⁻¹]
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F   -- F[z,z⁻¹] (separate copy, variable z)

def t : V F := T 1
def z : Λ F := T 1
/-- embedding `Λ → V`, `z ↦ t²`. -/
def ι : Λ F →ₐ[F] V F := sorry
lemma ι_z : ι (z : Λ F) = t ^ 2 := sorry
lemma ι_injective : Function.Injective (ι : Λ F →ₐ[F] V F) := sorry

/-- order: smallest exponent of z (⊤ for 0); degree: largest exponent. -/
def supp {F : Type*} [Field F] (g : LaurentPolynomial F) : Finset ℤ := g.coeff.support
def ord (g : Λ F) : WithTop ℤ := if h : (supp g).Nonempty then ((supp g).min' h : ℤ) else ⊤
def deg (g : Λ F) : WithBot ℤ := if h : (supp g).Nonempty then ((supp g).max' h : ℤ) else ⊥

structure Param (u : F) : Prop where
  ne0 : u ≠ 0
  ne1 : u ≠ 1
  neg1 : u ≠ -1
lemma exists_param (hF : 4 ≤ Cardinal.mk F) : ∃ u : F, Param u := sorry

def m (u : F) : F := u - 1
def p (u : F) : Λ F := 1 + C (2*u-1) * z + C (u^2) * z^2
def r (u : F) : Λ F := C (m u) + C (u^2) * z
def s (u : F) : Λ F := 1 - C (u^2) * z
def w (u : F) : Λ F := C (u^2) * z - C (m u ^2)
def q (u : F) : Λ F := 2 + z * w u
/-- matrix of `A` over Λ in basis `1, t` (columns = images of `1`, `t`). -/
def Amat (u : F) : Matrix (Fin 2) (Fin 2) (Λ F) := !![p u, -(z * r u); r u, s u]
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, z; 1, 0]

/-- Λ-linear endomorphism of `V` with matrix `M` w.r.t. the Λ-basis `1,t`. -/
def ofMat (M : Matrix (Fin 2) (Fin 2) (Λ F)) : V F →ₗ[F] V F := sorry
lemma ofMat_spec (M : Matrix (Fin 2) (Fin 2) (Λ F)) (a b : Λ F) :
    ofMat M (ι a + ι b * t) = ι (M 0 0 * a + M 0 1 * b) + ι (M 1 0 * a + M 1 1 * b) * t := sorry
lemma ofMat_mul (M N : Matrix (Fin 2) (Fin 2) (Λ F)) : ofMat (M * N) = ofMat M ∘ₗ ofMat N := sorry
lemma ofMat_one : ofMat (1 : Matrix (Fin 2) (Fin 2) (Λ F)) = LinearMap.id := sorry
lemma ofMat_J : ofMat (Jmat (F := F)) = LinearMap.mulLeft F t := sorry
lemma ofMat_scalar (γ : Λ F) : ofMat (Matrix.scalar (Fin 2) γ) = LinearMap.mulLeft F (ι γ) := sorry
/-- `S` is Λ-linear iff `S z = z S`; these are exactly the `ofMat M`. -/
lemma exists_ofMat_of_commute (S : V F →ₗ[F] V F)
    (h : S ∘ₗ LinearMap.mulLeft F (t^2) = LinearMap.mulLeft F (t^2) ∘ₗ S) :
    ∃! M, S = ofMat M := sorry
lemma ofMat_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Λ F)) :
    Function.Bijective (ofMat M) ↔ IsUnit M.det := sorry

variable {u : F}
/-- Lemma 3.1 (a) -/
lemma det_Amat (hu : Param u) : (Amat u).det = 1 ∧ p u + s u = q u := sorry
/-- Lemma 3.1 (b) -/
lemma Amat_add_inv (hu : Param u) : Amat u + (Amat u)⁻¹ = Matrix.scalar (Fin 2) (q u)
  ∧ (Amat u - 1)^2 = Matrix.scalar (Fin 2) (z * w u) * Amat u := sorry
/-- Lemma 3.1 (c): `J A = A⁻¹ J` -/
lemma J_conj (hu : Param u) : Jmat * Amat u = (Amat u)⁻¹ * Jmat := sorry

/-- `A` as an element of `GL(V)` -/
def Aunit (hu : Param u) : (V F →ₗ[F] V F)ˣ := sorry
lemma Aunit_coe (hu : Param u) : (Aunit hu : V F →ₗ[F] V F) = ofMat (Amat u) := sorry
/-- multiplication by `t` as an element of `GL(V)` -/
def tUnit : (V F →ₗ[F] V F)ˣ := sorry
lemma tUnit_coe : ((tUnit (F := F)) : V F →ₗ[F] V F) = LinearMap.mulLeft F t := sorry
/-- Lemma 3.1 (c) in `GL(V)`: `t A t⁻¹ = A⁻¹`. -/
lemma t_conj (hu : Param u) : tUnit * Aunit hu * tUnit⁻¹ = (Aunit hu)⁻¹ := sorry

/-! ### §4  A triangular basis -/
def c (u : F) : F := -(m u) / u
lemma c_ne0 (hu : Param u) : c u ≠ 0 := sorry
lemma w_factor (hu : Param u) :
    ι (w u) = C (u^2) * (t - C (c u)) * (t + C (c u)) := sorry   -- (4.1)

/-- `W n = (A - id)^n (V)` -/
def W (hu : Param u) (n : ℕ) : Submodule F (V F) :=
  LinearMap.range (((Aunit hu : V F →ₗ[F] V F) - LinearMap.id)^n)

/-- Lemma 4.1 (as sets of the principal ideals of `V`) -/
lemma W_even (hu : Param u) (k : ℕ) :
  (W hu (2*k) : Set (V F)) = {f | f ∈ Ideal.span {ι (w u)^k}} := sorry
lemma W_odd (hu : Param u) (k : ℕ) :
  (W hu (2*k+1) : Set (V F)) = {f | f ∈ Ideal.span {ι (w u)^k * (t - C (c u))}} := sorry

/-- `h = t - c² t⁻¹`; basis (4.2), indexed from 0 (`e 0 = e₁`, `e 1 = e₂`, …). -/
def h (u : F) : V F := t - C (c u ^ 2) * T (-1)
def e (u : F) (n : ℕ) : V F :=
  if n % 2 = 0 then h u ^ (n / 2) else h u ^ (n / 2) * (t - C (c u))

/-- Proposition 4.2: basis, and `W n` is the span of `e j`, `j ≥ n`. -/
theorem e_basis (hu : Param u) :
    LinearIndependent F (e u) ∧ Submodule.span F (Set.range (e u)) = ⊤ := sorry
theorem W_span (hu : Param u) (n : ℕ) : W hu n = Submodule.span F (e u '' {j | n ≤ j}) := sorry
/-- (4.3) -/
theorem t_on_e (hu : Param u) (k : ℕ) :
    t * e u (2*k) = C (c u) * e u (2*k) + e u (2*k+1) ∧
    t * e u (2*k+1) = - C (c u) * e u (2*k+1) + C (c u) * e u (2*k+2) + e u (2*k+3) := sorry
theorem h_sq_shift (hu : Param u) (n : ℕ) : h u ^ 2 * e u n = e u (n+4) := sorry
/-- the basis as a `Module.Basis` -/
def eBasis (hu : Param u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (e_basis hu).1 (by rw [(e_basis hu).2])
/-- conclusions of Prop. 4.2 about matrices -/
theorem A_t_matrices (hu : Param u) :
    let b := eBasis hu
    (∀ i j, i < j → matOf F b (Aunit hu : V F →ₗ[F] V F) i j = 0) ∧
    (∀ i, matOf F b (Aunit hu : V F →ₗ[F] V F) i i = 1) ∧
    (∀ i j, i < j → matOf F b (LinearMap.mulLeft F t) i j = 0) ∧
    (∀ i j, matOf F b (Aunit hu : V F →ₗ[F] V F) (i+4) (j+4) = matOf F b (Aunit hu : V F →ₗ[F] V F) i j) ∧
    (∀ i j, matOf F b (LinearMap.mulLeft F t) (i+4) (j+4) = matOf F b (LinearMap.mulLeft F t) i j) := sorry

/-! ### §5  Linearity of conjugating maps -/
/-- Lemma 5.1 -/
theorem conj_linear (hu : Param u) (S : V F →ₗ[F] V F)
    (hS : S ∘ₗ (Aunit hu : V F →ₗ[F] V F) = ((Aunit hu)⁻¹ : (V F →ₗ[F] V F)ˣ) ∘ₗ S) :
    S ∘ₗ LinearMap.mulLeft F (t^2) = LinearMap.mulLeft F (t^2) ∘ₗ S := sorry
/-- `δ(f)` = largest minus smallest exponent of `t`; additive on products. -/
def delta (f : V F) : ℤ := if h : (supp f).Nonempty then (supp f).max' h - (supp f).min' h else 0
lemma delta_mul {f g : V F} (hf : f ≠ 0) (hg : g ≠ 0) : delta (f*g) = delta f + delta g := sorry
lemma iInter_ideal_pow (c' : F) (hc : c' ≠ 0) (f : V F)
    (hf : ∀ n : ℕ, f ∈ Ideal.span {(C c' - ι z) ^ n}) : f = 0 := sorry  -- ∩ (c²-z)^n V = 0

/-! ### §6  2×2 matrices over Λ -/
/-- Lemma 6.1 -/
theorem commute_Amat (hu : Param u) (Tm : Matrix (Fin 2) (Fin 2) (Λ F)) (h : Tm * Amat u = Amat u * Tm) :
    ∃ α β : Λ F, Tm = Matrix.scalar _ α + Matrix.scalar _ β * Amat u := sorry
/-- (6.1) -/
lemma det_comb (hu : Param u) (α β : Λ F) :
    (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u).det = α^2 + q u * α * β + β^2 := sorry
/-- Lemma 6.2 -/
theorem ord_det (hu : Param u) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α^2 + q u * α * β + β^2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry
/-- Proposition 6.3 (`Amat u ^ i` for `i : ℤ` is `zpow` in the matrix ring with det = 1 so invertible) -/
theorem unit_comb (hu : Param u) (α β : Λ F)
    (hdet : IsUnit (α^2 + q u * α * β + β^2)) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u
        = Matrix.scalar (Fin 2) (C l * T j) * (Amat u) ^ i := sorry
-- proof structure: recursion `β_{i+1}+β_{i-1}=qβ_i`, invariant `β_i²-β_{i-1}β_{i+1}=μ z^n` (6.3).

/-! ### §7  Proof of the theorem -/
/-- Proposition 7.1: `S = λ z^j A^i t`. -/
theorem conj_form (hu : Param u) (S : (V F →ₗ[F] V F)ˣ)
    (hS : S * Aunit hu * S⁻¹ = (Aunit hu)⁻¹) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧ (S : V F →ₗ[F] V F) =
      LinearMap.mulLeft F (C l * T (2*j)) ∘ₗ ((Aunit hu ^ i : (V F →ₗ[F] V F)ˣ) : V F →ₗ[F] V F)
        ∘ₗ LinearMap.mulLeft F t := sorry
/-- consequence: `S² = mult. by λ² t^(4j+2) ≠ id` -/
theorem sq_ne_one (hu : Param u) (S : (V F →ₗ[F] V F)ˣ) (hS : S * Aunit hu * S⁻¹ = (Aunit hu)⁻¹) :
    S ^ 2 ≠ 1 := sorry

def IsProdTwoInv {G : Type*} [Group G] (g : G) : Prop := ∃ a b : G, a^2 = 1 ∧ b^2 = 1 ∧ g = a * b
lemma prodTwoInv_conj {G : Type*} [Group G] (g : G) (h : IsProdTwoInv g) :
    ∃ s : G, s^2 = 1 ∧ s * g * s⁻¹ = g⁻¹ := sorry   -- intro, first paragraph

/-- Theorem 1.1 -/
theorem main (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ (Aa Pa : GLcf F),
      let A := matOf F Finsupp.basisSingleOne (Aa : Module.End F (ℕ →₀ F))
      let P := matOf F Finsupp.basisSingleOne (Pa : Module.End F (ℕ →₀ F))
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = 1) ∧
      (∀ i j, i < j → P i j = 0) ∧
      Pa * Aa * Pa⁻¹ = Aa⁻¹ ∧
      ¬ IsProdTwoInv Aa ∧
      (∀ i j, A (i+4) (j+4) = A i j) ∧ (∀ i j, P (i+4) (j+4) = P i j) := sorry
end Sec3
end TwoInv
