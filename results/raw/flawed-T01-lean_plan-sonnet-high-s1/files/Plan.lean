import Mathlib

open LaurentPolynomial

noncomputable section
namespace TwoInvolutions

/-! ## §1  Generic group theory: products of two involutions -/

section Generic
variable {G : Type*} [Group G]

/-- `g` is a product of two involutions. -/
def IsProdTwoInvolutions (g : G) : Prop := ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ a * b = g

/-- (Intro) a product of two involutions is inverted by an involution. -/
theorem IsProdTwoInvolutions.exists_inverting {g : G} (h : IsProdTwoInvolutions g) :
    ∃ s : G, s * s = 1 ∧ s * g * s⁻¹ = g⁻¹ := by
  sorry

end Generic

/-! ## §2  Column-finite matrices, realised as `End F (ℕ →₀ F)`
Indices are shifted to start at `0`; the shift `i ↦ i + 4` is unchanged. -/

section Matrices
variable (F : Type*) [Field F]

/-- The column-finite group `GL_cf(F)`: automorphisms of a countable-dimensional space.
(`φ ↦ (i,j) ↦ φ(e_j)_i` identifies `End F (ℕ →₀ F)` with column-finite matrices.) -/
abbrev GLcf := LinearMap.GeneralLinearGroup F (ℕ →₀ F)

variable {F}

/-- The matrix of an endomorphism: column `j` is `φ (e_j)`. -/
def toMat (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

/-- Every column of `toMat φ` has finite support (column-finiteness). -/
theorem toMat_columnFinite (φ : Module.End F (ℕ →₀ F)) (j : ℕ) :
    {i | toMat φ i j ≠ 0}.Finite := by sorry

def IsLowerTri (g : GLcf F) : Prop := ∀ i j, i < j → toMat g.val i j = 0
def IsLowerUnitri (g : GLcf F) : Prop := IsLowerTri g ∧ ∀ j, toMat g.val j j = 1
def Periodic4 (g : GLcf F) : Prop := ∀ i j, toMat g.val (i + 4) (j + 4) = toMat g.val i j

end Matrices

/-! ## §3  The automorphism `A` of `V = F[t,t⁻¹]` -/

section Construction
variable {F : Type*} [Field F]

/-- `V = F[t, t⁻¹]`. -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
/-- `Λ = F[z, z⁻¹]` as an abstract ring (variable `z`); it is embedded in `V` by `z ↦ t²`. -/
abbrev Λ (F : Type*) [Field F] := LaurentPolynomial F

/-- The embedding `Λ → V`, `z ↦ t²`. -/
def ι : Λ F →+* V F := LaurentPolynomial.eval₂ LaurentPolynomial.C (unitOfInvertible (T 2))

theorem ι_z : ι (T 1 : Λ F) = T 2 := by sorry
theorem ι_injective : Function.Injective (ι (F := F)) := by sorry

/-- `Λ`-module structure on `V` : `V` is free with basis `1, t`. -/
def join : (Fin 2 → Λ F) →ₗ[F] V F where
  toFun x := ι (x 0) + T 1 * ι (x 1)
  map_add' := by sorry
  map_smul' := by sorry

theorem join_bijective : Function.Bijective (join (F := F)) := by sorry

def joinEquiv : (Fin 2 → Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective join join_bijective

/-- The `F`-linear endomorphism of `V` given by a `2×2` matrix over `Λ` acting on the
coordinates w.r.t. the `Λ`-basis `(1, t)` (columns = images of `1`, `t`). -/
def actM : Matrix (Fin 2) (Fin 2) (Λ F) →* Module.End F (V F) where
  toFun M := joinEquiv.toLinearMap ∘ₗ (Matrix.mulVecLin M).restrictScalars F ∘ₗ
    joinEquiv.symm.toLinearMap
  map_one' := by sorry
  map_mul' := by sorry

/-- multiplication by `g ∈ V` -/
def mulV (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

theorem actM_injective : Function.Injective (actM (F := F)) := by sorry
theorem actM_scalar (γ : Λ F) : actM (Matrix.scalar (Fin 2) γ) = mulV (ι γ) := by sorry
/-- `J = !![0, z; 1, 0]` is multiplication by `t`. -/
theorem actM_J : actM !![0, (T 1 : Λ F); 1, 0] = mulV (T 1) := by sorry
/-- `F`-linear maps commuting with `z = t²` are exactly the `actM M`. -/
theorem commute_z_iff (S : Module.End F (V F)) :
    Commute S (mulV (T 2)) ↔ ∃ M, actM M = S := by sorry
/-- `Λ`-linear maps are bijective iff `det M` is a unit. -/
theorem actM_isUnit_iff (M : Matrix (Fin 2) (Fin 2) (Λ F)) :
    IsUnit (actM M) ↔ IsUnit M.det := by sorry

/-- Parameters: `u ∉ {0,1,-1}`. -/
structure Params (F : Type*) [Field F] where
  u : F
  hu0 : u ≠ 0
  hu1 : u ≠ 1
  hu2 : u ≠ -1

variable (P : Params F)

/-- `m = u - 1`. -/
def Params.m : F := P.u - 1
/-- `z = T 1 ∈ Λ`. -/
abbrev z : Λ F := T 1
def Params.p : Λ F := 1 + C (2 * P.u - 1) * z + C (P.u ^ 2) * z ^ 2
def Params.r : Λ F := C P.m + C (P.u ^ 2) * z
def Params.s : Λ F := 1 - C (P.u ^ 2) * z
def Params.w : Λ F := C (P.u ^ 2) * z - C (P.m ^ 2)
def Params.q : Λ F := 2 + z * P.w

/-- The matrix `!![p, -z r; r, s]` of `A` over `Λ`. -/
def Params.Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![P.p, -(z * P.r); P.r, P.s]

/-- The automorphism `A` of `V`, as a unit of `End_F V`. -/
def Params.A : (Module.End F (V F))ˣ where
  val := actM P.Amat
  inv := actM P.Amat.adjugate     -- inverse, since `det = 1` (Lemma 3.1 (a))
  val_inv := by sorry
  inv_val := by sorry

/-- Lemma 3.1 (a) -/
theorem Params.det_Amat : P.Amat.det = 1 := by sorry
theorem Params.trace_Amat : P.p + P.s = P.q := by sorry
/-- Lemma 3.1 (b) -/
theorem Params.A_add_Ainv : P.A.val + P.A⁻¹.val = mulV (ι P.q) := by sorry
theorem Params.A_sub_one_sq : (P.A.val - 1) ^ 2 = mulV (ι (z * P.w)) * P.A.val := by sorry
/-- the unit "multiplication by `t`" of `End_F V` -/
def tUnit : (Module.End F (V F))ˣ where
  val := mulV (T 1)
  inv := mulV (T (-1))
  val_inv := by sorry
  inv_val := by sorry

/-- Lemma 3.1 (c): `t A t⁻¹ = A⁻¹`. -/
theorem Params.tUnit_conj_A : tUnit * P.A * tUnit⁻¹ = P.A⁻¹ := by sorry

/-! ## §4  A triangular basis -/

/-- `c = -m/u`. -/
def Params.c : F := -P.m / P.u
/-- `h = t - c² t⁻¹`. -/
def Params.h : V F := T 1 - C (P.c ^ 2) * T (-1)

/-- Lemma 4.1: with `W n = range ((A-1)^n)`, `W (2k) = w^k V` and `W(2k+1) = w^k (t-c) V`.
(`w` is viewed in `V` through `ι`.) -/
def Params.W (n : ℕ) : Submodule F (V F) := LinearMap.range ((P.A.val - 1) ^ n)
theorem Params.W_even (k : ℕ) :
    P.W (2 * k) = (Ideal.span {ι P.w ^ k} : Ideal (V F)).restrictScalars F := by sorry
theorem Params.W_odd (k : ℕ) :
    P.W (2 * k + 1) = (Ideal.span {ι P.w ^ k * (T 1 - C P.c)} : Ideal (V F)).restrictScalars F := by
  sorry

/-- The basis vectors (0-indexed): `e (2k) = h^k`, `e (2k+1) = h^k (t-c)`. -/
def Params.e : ℕ → V F
  | n => if n % 2 = 0 then P.h ^ (n / 2) else P.h ^ (n / 2) * (T 1 - C P.c)

/-- Lemma 2.1 (abstract filtration lemma). -/
theorem filtration_basis {X : ℕ → Submodule F (V F)} (hX0 : X 0 = ⊤) (hanti : Antitone X)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) (hspan : Submodule.span F (Set.range e) = ⊤) :
    LinearIndependent F e ∧ ∀ n, X n = Submodule.span F (e '' Set.Ici n) := by sorry

/-- Proposition 4.2, basis part. -/
theorem Params.e_basis : ∃ b : Module.Basis ℕ F (V F), ⇑b = P.e := by sorry

def Params.basis : Module.Basis ℕ F (V F) := (P.e_basis).choose

/-- Prop 4.2: `A - 1` is strictly lower triangular in this basis, i.e. `(A-1) e_j ∈ span{e_i | i>j}`.-/
theorem Params.A_lower_unitri (j : ℕ) :
    P.A.val (P.basis j) - P.basis j ∈ Submodule.span F (P.basis '' Set.Ioi j) := by sorry
/-- `t` is lower triangular -/
theorem Params.t_lower_tri (j : ℕ) :
    T 1 * P.basis j ∈ Submodule.span F (P.basis '' Set.Ici j) := by sorry
/-- formulas (4.3) -/
theorem Params.t_e_even (k : ℕ) :
    T 1 * P.e (2 * k) = C P.c * P.e (2 * k) + P.e (2 * k + 1) := by sorry
theorem Params.t_e_odd (k : ℕ) :
    T 1 * P.e (2 * k + 1) =
      -C P.c * P.e (2 * k + 1) + C P.c * P.e (2 * k + 2) + P.e (2 * k + 3) := by sorry
/-- periodicity: `e (j+4) = h² e j`, and `h² ∈ ι Λ` commutes with `A`, `t`. -/
theorem Params.e_add_four (j : ℕ) : P.e (j + 4) = P.h ^ 2 * P.e j := by sorry
theorem Params.h_sq_mem : ∃ γ : Λ F, ι γ = P.h ^ 2 := by sorry

/-! ## §5  Linearity of conjugating maps -/

/-- the (formal) derivative `d/dz` on `Λ = F[z,z⁻¹]`. -/
def Λderiv : Derivation F (Λ F) (Λ F) := sorry

/-- Lemma 5.1 (key step): commutator with `S` is a derivation, `D g = g' · D z`. -/
theorem commutator_eq_deriv (S : Module.End F (V F)) (g : Λ F) :
    S * mulV (ι g) - mulV (ι g) * S = mulV (ι (Λderiv g)) * (S * mulV (T 2) - mulV (T 2) * S) := by
  sorry

/-- Lemma 5.1 -/
theorem Params.lin_of_conj (S : Module.End F (V F)) (hS : S * P.A.val = P.A⁻¹.val * S) :
    Commute S (mulV (T 2)) := by sorry

/-! ## §6  Matrices over `Λ` -/

/-- `ord γ` : smallest exponent of `z` (`⊤` for `0`). -/
def ord (γ : Λ F) : WithTop ℤ := γ.coeff.support.min
/-- `deg γ` : largest exponent of `z` (`⊥` for `0`). -/
def deg' (γ : Λ F) : WithBot ℤ := γ.coeff.support.max

theorem ord_mul {a b : Λ F} : ord (a * b) = ord a + ord b := by sorry   -- domain
theorem deg_mul {a b : Λ F} : deg' (a * b) = deg' a + deg' b := by sorry
theorem ord_add_of_ne {a b : Λ F} (h : ord a ≠ ord b) : ord (a + b) = min (ord a) (ord b) := by sorry
theorem units_eq (γ : Λ F) : IsUnit γ ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ γ = C l * T n := by sorry

/-- Lemma 6.1: the commutant of `A` in `M₂(Λ)` is `Λ[A]`. -/
theorem Params.commute_Amat {T : Matrix (Fin 2) (Fin 2) (Λ F)} (hT : T * P.Amat = P.Amat * T) :
    ∃ α β : Λ F, T = Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat := by sorry

/-- (6.1) -/
theorem Params.det_alpha_beta (α β : Λ F) :
    (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat).det = α ^ 2 + P.q * α * β + β ^ 2 := by
  sorry

/-- Lemma 6.2 -/
theorem Params.ord_norm (α β : Λ F) (hβ : β ≠ 0) :
    ord (α ^ 2 + P.q * α * β + β ^ 2) = min (2 * ord (α + β)) (2 * ord β + 1) := by sorry

/-- Prop 6.3: units of `Λ[A]` are `λ z^j A^i`. -/
theorem Params.units_Amat {α β : Λ F}
    (h : IsUnit (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat).det) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * P.Amat =
        Matrix.scalar (Fin 2) (C l * T j) * (P.Amat ^ i) := by sorry
  -- needs `P.Amat` invertible: use `Matrix.detInvertible`/ `zpow` in `GL (Fin 2) Λ`.
  -- proof: sequence β_i with β_{i+1}+β_{i-1} = qβ_i, (6.3) `β_i² - β_{i-1}β_{i+1} = μ z^n`,
  -- minimal-degree argument.

/-! ## §7  Main results -/

/-- Prop 7.1 -/
theorem Params.conj_classification (S : (Module.End F (V F))ˣ) (hS : S * P.A * S⁻¹ = P.A⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      S.val = mulV (C l * T (2 * j)) * (P.A ^ i).val * mulV (T 1) := by sorry

theorem Params.sq_of_conj (S : (Module.End F (V F))ˣ) (hS : S * P.A * S⁻¹ = P.A⁻¹) :
    ∃ (l : F) (j : ℤ), l ≠ 0 ∧ S.val * S.val = mulV (C (l ^ 2) * T (4 * j + 2)) := by sorry

theorem Params.not_prod_two_involutions :
    ¬ IsProdTwoInvolutions P.A := by sorry   -- from `sq_of_conj`, `exists_inverting`, and `T n ≠ C c` (n ≠ 0)

/-- Transport along a basis `b : Basis ℕ F V` to `GLcf F`. -/
def transport (b : Module.Basis ℕ F (V F)) : (Module.End F (V F))ˣ ≃* GLcf F := sorry
  -- `Units.mapEquiv (LinearEquiv.algConj (b.equiv (Finsupp.basisSingleOne) (Equiv.refl ℕ)))`
theorem toMat_transport (b : Module.Basis ℕ F (V F)) (g : (Module.End F (V F))ˣ) (i j : ℕ) :
    toMat (transport b g).val i j = b.repr (g.val (b j)) i := by sorry

/-- **Theorem 1.1.** -/
theorem main (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ A Pm : GLcf F, IsLowerUnitri A ∧ IsLowerTri Pm ∧ Periodic4 A ∧ Periodic4 Pm ∧
      Pm * A * Pm⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvolutions A := by
  sorry
  -- 1. pick `u ∉ {0,1,-1}` from `hF` (finite set of size ≤ 3 ≠ univ);
  -- 2. `A := transport P.basis P.A`, `Pm := transport P.basis tUnit`;
  -- 3. triangularity/periodicity from `A_lower_unitri`, `t_lower_tri`, `e_add_four`, `h_sq_mem`;
  -- 4. `IsProdTwoInvolutions` is invariant under the group isomorphism `transport`.

end Construction
end TwoInvolutions
