import Mathlib

open LaurentPolynomial Module

noncomputable section
open Classical

namespace NhanCounterexample

/-! ## 0. Ground objects -/

section Setup
variable (F : Type*) [Field F]

/-- `V = F[t,t⁻¹]`. -/
abbrev V := LaurentPolynomial F

/-- `Λ = F[z,z⁻¹]`, a *separate* type (a synonym) so that the `Λ`-module structure on `V`
(`z ↦ t²`) does not clash with `Algebra.id`. -/
def Lam := LaurentPolynomial F
instance : CommRing (Lam F) := inferInstanceAs (CommRing (LaurentPolynomial F))
instance : Algebra F (Lam F) := inferInstanceAs (Algebra F (LaurentPolynomial F))

/-- The variable `z` of `Λ`. -/
noncomputable def Lam.Z (n : ℤ) : Lam F := (LaurentPolynomial.T n : LaurentPolynomial F)
noncomputable abbrev Lam.z : Lam F := Lam.Z F 1

/-- Embedding `Λ → V`, `z ↦ t²`. -/
noncomputable def zHom : Lam F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

noncomputable instance : Algebra (Lam F) (V F) := (zHom F).toRingHom.toAlgebra
instance : IsScalarTower F (Lam F) (V F) := sorry   -- routine

lemma zHom_injective : Function.Injective (zHom F) := sorry
lemma zHom_z : zHom F (Lam.z F) = (T 2 : V F) := sorry

/-- `deg` and `ord` of an element of `Λ` (exponents of `z`). -/
noncomputable def Lam.deg (f : Lam F) : WithBot ℤ := LaurentPolynomial.degree (f : LaurentPolynomial F)
noncomputable def Lam.ord (f : Lam F) : WithTop ℤ :=
  (f : LaurentPolynomial F).coeff.support.inf ((↑) : ℤ → WithTop ℤ)
/-- width of a Laurent polynomial in `V` (largest minus smallest exponent of `t`), used in Lemma 5.1 -/
noncomputable def width (f : V F) : ℤ := sorry  -- for f ≠ 0: max exponent - min exponent

/-! Elementary facts on Laurent polynomials which are *not* in Mathlib (to be proved from
`AddMonoidAlgebra`/`Finsupp.support`, e.g. via `AddMonoidAlgebra.supDegree_mul`). -/
lemma Lam.deg_mul {f g : Lam F} (hf : f ≠ 0) (hg : g ≠ 0) : (f*g).deg = f.deg + g.deg := sorry
lemma Lam.ord_mul (f g : Lam F) : (f*g).ord = f.ord + g.ord := sorry
lemma Lam.ord_add_ge (f g : Lam F) : min f.ord g.ord ≤ (f+g).ord := sorry
lemma Lam.ord_add_of_ne {f g : Lam F} (h : f.ord ≠ g.ord) : (f+g).ord = min f.ord g.ord := sorry
lemma Lam.isUnit_iff (f : Lam F) : IsUnit f ↔ ∃ (l : F) (_ : l ≠ 0) (n : ℤ),
    f = algebraMap F (Lam F) l * Lam.Z F n := sorry
lemma V.isUnit_iff (f : V F) : IsUnit f ↔ ∃ (l : F) (_ : l ≠ 0) (n : ℤ), f = C l * T n := sorry
lemma width_mul {f g : V F} (hf : f ≠ 0) (hg : g ≠ 0) : width F (f*g) = width F f + width F g := sorry

/-- `V` is free of rank two over `Λ` with basis `1, t`. -/
noncomputable def Vbasis : Basis (Fin 2) (Lam F) (V F) :=
  Basis.mk (v := ![1, T 1]) sorry sorry
lemma Vbasis_apply_zero : Vbasis F 0 = 1 := sorry
lemma Vbasis_apply_one : Vbasis F 1 = T 1 := sorry

/-- The group `GL(V)` of the paper -/
abbrev GLV (M : Type*) [AddCommGroup M] [Module F M] := LinearMap.GeneralLinearGroup F M

/-- multiplication by `g ∈ V` as an `F`-linear endomorphism -/
noncomputable abbrev mulV (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

/-- `t` as an element of `GL(V)` (this is the matrix `P`) -/
noncomputable def tGL : GLV F (V F) :=
  Units.map (Algebra.lmul F (V F)).toMonoidHom ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

end Setup

/-! ## 0'. Products of two involutions -/
section Inv
variable {G : Type*} [Group G]
def IsProdTwoInvolutions (g : G) : Prop := ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- Intro, first paragraph: a product of two involutions is inverted by an involution. -/
lemma IsProdTwoInvolutions.exists_inverting {g : G} (h : IsProdTwoInvolutions g) :
    ∃ s : G, s * s = 1 ∧ s * g * s⁻¹ = g⁻¹ := sorry
lemma isProdTwoInvolutions_of_inverting {g s : G} (hs : s * s = 1) (h : s * g * s⁻¹ = g⁻¹) :
    IsProdTwoInvolutions g := sorry
lemma IsProdTwoInvolutions.map {H : Type*} [Group H] (e : G ≃* H) {g : G} :
    IsProdTwoInvolutions (e g) ↔ IsProdTwoInvolutions g := sorry
end Inv

/-! ## 2. Filtrations -/
section Filtration
variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Lemma 2.1 (indices shifted to start at 0). -/
lemma filtration_basis (X : ℕ → Submodule F V) (hX0 : X 0 = ⊤) (hX : Antitone X)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := sorry

/-- matrix of an endomorphism w.r.t. a basis indexed by `ℕ`: `φ (b j) = ∑ i, mat b φ i j • b i`. -/
noncomputable def mat (b : Basis ℕ F V) (φ : Module.End F V) (i j : ℕ) : F := b.repr (φ (b j)) i

lemma mat_finite_column (b : Basis ℕ F V) (φ : Module.End F V) (j : ℕ) :
    {i | mat b φ i j ≠ 0}.Finite := sorry   -- "column-finite"

/-- Basis-change: the isomorphism `GL(V) ≅ GL_cf(F)` of §2, with matrices `mat` preserved. -/
noncomputable def toGLcf (b : Basis ℕ F V) :
    LinearMap.GeneralLinearGroup F V ≃* LinearMap.GeneralLinearGroup F (ℕ →₀ F) :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv b.repr)

lemma mat_toGLcf (b : Basis ℕ F V) (g : LinearMap.GeneralLinearGroup F V) (i j : ℕ) :
    mat (Finsupp.basisSingleOne) ((toGLcf b g : LinearMap.GeneralLinearGroup F _) : Module.End F _) i j
      = mat b (g : Module.End F V) i j := sorry
end Filtration

/-! ## 3. The automorphism -/
section Construction
variable {F : Type*} [Field F] (u : F)

/-- hypothesis on `u`: exists as soon as `#F ≥ 4`. -/
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

lemma exists_admissible (h : (4 : Cardinal) ≤ Cardinal.mk F) : ∃ u : F, Admissible u := sorry

local notation "z" => Lam.z F
local notation "Cc" => algebraMap F (Lam F)

/-- `m = u - 1` -/
def mm : F := u - 1
noncomputable def pL : Lam F := 1 + Cc (2*u-1) * z + Cc (u^2) * z^2
noncomputable def rL : Lam F := Cc (mm u) + Cc (u^2) * z
noncomputable def sL : Lam F := 1 - Cc (u^2) * z
noncomputable def wL : Lam F := Cc (u^2) * z - Cc (mm u ^ 2)
noncomputable def qL : Lam F := 2 + z * wL u

/-- the matrix of `A` in the basis `1, t` over `Λ` (columns = images of `1`, `t`) -/
noncomputable def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![pL u, -(z * rL u); rL u, sL u]
/-- matrix of multiplication by `t`  -/
noncomputable def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, z; 1, 0]

/-- `A` as a `Λ`-linear map, and as `F`-linear map. -/
noncomputable def ALam : V F →ₗ[Lam F] V F := Matrix.toLin (Vbasis F) (Vbasis F) (Amat u)
noncomputable def AEnd : Module.End F (V F) := (ALam u).restrictScalars F

/-- §3 -/
lemma AEnd_one : AEnd u 1 = zHom F (pL u) + T 1 * zHom F (rL u) := sorry
lemma AEnd_t : AEnd u (T 1) = - zHom F (Lam.z F * rL u) + T 1 * zHom F (sL u) := sorry

lemma Amat_det (hu : Admissible u) : (Amat u).det = 1 := sorry
lemma pL_add_sL : pL u + sL u = qL u := sorry

/-- `A ∈ GL(V)`. -/
noncomputable def AGL (hu : Admissible u) : GLV F (V F) :=
  ⟨AEnd u, (Matrix.toLin (Vbasis F) (Vbasis F) (Amat u)⁻¹).restrictScalars F, sorry, sorry⟩

variable {u} (hu : Admissible u)
include hu

/-- Lemma 3.1 (b) -/
lemma lem31b_add : (AGL u hu : Module.End F (V F)) + ((AGL u hu)⁻¹ : GLV F (V F)) = mulV F (zHom F (qL u)) := sorry
lemma lem31b_sq : (AEnd u - 1)^2 = mulV F (zHom F (Lam.z F * wL u)) * AEnd u := sorry
/-- Lemma 3.1 (c): `t A t⁻¹ = A⁻¹` -/
lemma lem31c : tGL F * AGL u hu * (tGL F)⁻¹ = (AGL u hu)⁻¹ := sorry
end Construction

/-! ## 4. A triangular basis -/
section Triangular
variable {F : Type*} [Field F] {u : F} (hu : Admissible u)
local notation "z" => Lam.z F

/-- `c = -m/u` -/
noncomputable def cc (u : F) : F := -(mm u) / u
/-- `h = t - c² t⁻¹` -/
noncomputable def hh (u : F) : V F := T 1 - C (cc u ^ 2) * T (-1)
/-- the elements `e_n` of (4.2), `0`-indexed: `e (2k) = h^k`, `e (2k+1) = h^k (t-c)` -/
noncomputable def ee (u : F) : ℕ → V F
  | n => if n % 2 = 0 then hh u ^ (n/2) else hh u ^ (n/2) * (T 1 - C (cc u))

/-- `W_n = (A - id)^n (V)` -/
noncomputable def W (u : F) (n : ℕ) : Submodule F (V F) := LinearMap.range ((AEnd u - 1)^n)

include hu
lemma cc_ne_zero : cc u ≠ 0 := sorry
lemma wV_eq : zHom F (wL u) = C (u^2) * (T 1 - C (cc u)) * (T 1 + C (cc u)) := sorry   -- (4.1)
/-- `A - id = u t (t-c) C` where `C` is the `Λ`-linear map with `C 1 = 1 + t + u z`, `C t = -t - u z` -/
def CLam (u : F) : V F →ₗ[Lam F] V F := Basis.constr (Vbasis F) (Lam F) ![1 + T 1 + C u * T 2, - T 1 - C u * T 2]
lemma AEnd_sub_one_eq : AEnd u - 1 = mulV F (C u * T 1 * (T 1 - C (cc u))) * (CLam u).restrictScalars F := sorry
lemma CLam_det : (Basis.toMatrix (Vbasis F) ![1 + T 1 + C u * T 2, - T 1 - C u * T 2]).det = -1 := sorry
omit hu

/-- Lemma 4.1 -/
lemma W_even (hu : Admissible u) (k : ℕ) :
    W u (2*k) = LinearMap.range (mulV F (zHom F (wL u) ^ k)) := sorry
lemma W_odd (hu : Admissible u) (k : ℕ) :
    W u (2*k+1) = LinearMap.range (mulV F (zHom F (wL u) ^ k * (T 1 - C (cc u)))) := sorry

/-- Proposition 4.2, basis part -/
noncomputable def eBasis (hu : Admissible u) : Basis ℕ F (V F) :=
  Basis.mk (v := ee u) sorry sorry
lemma eBasis_apply (hu : Admissible u) (n : ℕ) : eBasis hu n = ee u n := sorry
lemma W_eq_span (hu : Admissible u) (n : ℕ) :
    W u n = Submodule.span F (ee u '' Set.Ici n) := sorry

/-- Prop 4.2: A is lower unitriangular -/
lemma mat_A_lower (hu : Admissible u) (i j : ℕ) (h : i < j) : mat (eBasis hu) (AEnd u) i j = 0 := sorry
lemma mat_A_diag (hu : Admissible u) (i : ℕ) : mat (eBasis hu) (AEnd u) i i = 1 := sorry
/-- (4.3) -/
lemma t_mul_e_even (hu : Admissible u) (k : ℕ) :
    T 1 * ee u (2*k) = C (cc u) * ee u (2*k) + ee u (2*k+1) := sorry
lemma t_mul_e_odd (hu : Admissible u) (k : ℕ) :
    T 1 * ee u (2*k+1) = - C (cc u) * ee u (2*k+1) + C (cc u) * ee u (2*k+2) + ee u (2*k+3) := sorry
lemma mat_t_lower (hu : Admissible u) (i j : ℕ) (h : i < j) : mat (eBasis hu) (mulV F (T 1)) i j = 0 := sorry
/-- periodicity (both for `A` and for `t`) -/
lemma mat_A_periodic (hu : Admissible u) (i j : ℕ) :
    mat (eBasis hu) (AEnd u) (i+4) (j+4) = mat (eBasis hu) (AEnd u) i j := sorry
lemma mat_t_periodic (hu : Admissible u) (i j : ℕ) :
    mat (eBasis hu) (mulV F (T 1)) (i+4) (j+4) = mat (eBasis hu) (mulV F (T 1)) i j := sorry
end Triangular

/-! ## 5. Linearity of conjugating maps -/
section Linearity
variable {F : Type*} [Field F] {u : F} (hu : Admissible u)

/-- `∩ (c² - z)ⁿ V = 0` (uses `width`) -/
lemma iInter_c2_sub_z (c : F) (hc : c ≠ 0) (f : V F)
    (hf : ∀ n : ℕ, f ∈ LinearMap.range (mulV F ((C (c^2) - T 2) ^ (n+1)))) : f = 0 := sorry

/-- Lemma 5.1 -/
lemma lem51 (S : Module.End F (V F)) (hS : S * AEnd u = ((AGL u hu)⁻¹ : GLV F (V F)) * S) :
    S * mulV F (T 2) = mulV F (T 2) * S := sorry

/-- ... hence `S` is `Λ`-linear -/
lemma lem51' (S : Module.End F (V F)) (hS : S * AEnd u = ((AGL u hu)⁻¹ : GLV F (V F)) * S) :
    ∃ S' : V F →ₗ[Lam F] V F, S'.restrictScalars F = S := sorry
end Linearity

/-! ## 6. Matrices over Λ -/
section Matrices
variable {F : Type*} [Field F] {u : F} (hu : Admissible u)
local notation "z" => Lam.z F
local notation "Mat" => Matrix (Fin 2) (Fin 2) (Lam F)

/-- Lemma 6.1 -/
lemma lem61 (T : Mat) (h : T * Amat u = Amat u * T) :
    ∃ α β : Lam F, T = Matrix.scalar (Fin 2) α + β • Amat u := sorry

lemma det_alpha_beta (α β : Lam F) :
    (Matrix.scalar (Fin 2) α + β • Amat u).det = α^2 + qL u * α * β + β^2 := sorry

/-- Lemma 6.2 -/
lemma lem62 (α β : Lam F) (hβ : β ≠ 0) :
    (α^2 + qL u * α * β + β^2).ord = min (2 * (α + β).ord) (2 * β.ord + 1) := sorry

/-- `A` as an element of `GL₂(Λ)` -/
noncomputable def AmatGL (hu : Admissible u) : Matrix.GeneralLinearGroup (Fin 2) (Lam F) :=
  Matrix.GeneralLinearGroup.mk'' (Amat u) (by simp [Amat_det u hu])

/-- Proposition 6.3 -/
lemma prop63 (α β : Lam F) (hT : IsUnit (α^2 + qL u * α * β + β^2)) :
    ∃ (l : F) (_ : l ≠ 0) (i j : ℤ),
      Matrix.scalar (Fin 2) α + β • Amat u =
        Matrix.scalar (Fin 2) (algebraMap F (Lam F) l * Lam.Z F j) *
          ((AmatGL hu ^ i : Matrix.GeneralLinearGroup (Fin 2) (Lam F)) : Mat) := sorry
end Matrices

/-! ## 7. Proof of the theorem -/
section Main
variable {F : Type*} [Field F] {u : F} (hu : Admissible u)

/-- Proposition 7.1 -/
theorem prop71 (S : GLV F (V F)) (hS : S * AGL u hu * S⁻¹ = (AGL u hu)⁻¹) :
    ∃ (l : F) (_ : l ≠ 0) (i j : ℤ),
      (S : Module.End F (V F)) =
        mulV F (C l * T (2*j)) * ((AGL u hu ^ i : GLV F (V F)) : Module.End F (V F)) * mulV F (T 1)
      ∧ (S : Module.End F (V F)) * S = mulV F (C (l^2) * T (4*j+2)) := sorry

lemma sq_ne_one (S : GLV F (V F)) (hS : S * AGL u hu * S⁻¹ = (AGL u hu)⁻¹) : S * S ≠ 1 := sorry

/-- A is not a product of two involutions in `GL(V)`. -/
theorem not_prodTwoInvolutions : ¬ IsProdTwoInvolutions (AGL u hu) := sorry

/-- Theorem 1.1, in terms of column-finite matrices (= endomorphisms of `ℕ →₀ F`, with
`mat` the matrix with respect to the standard basis; indexing from `0` instead of `1`). -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : (4 : Cardinal) ≤ Cardinal.mk F) :
    ∃ A P : GLV F (ℕ →₀ F),
      (∀ i j, i < j → mat Finsupp.basisSingleOne (A : Module.End F _) i j = 0) ∧
      (∀ i, mat Finsupp.basisSingleOne (A : Module.End F _) i i = 1) ∧
      (∀ i j, i < j → mat Finsupp.basisSingleOne (P : Module.End F _) i j = 0) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProdTwoInvolutions A ∧
      (∀ i j, mat Finsupp.basisSingleOne (A : Module.End F _) (i+4) (j+4) = mat Finsupp.basisSingleOne (A : Module.End F _) i j) ∧
      (∀ i j, mat Finsupp.basisSingleOne (P : Module.End F _) (i+4) (j+4) = mat Finsupp.basisSingleOne (P : Module.End F _) i j) := sorry
end Main

end NhanCounterexample
