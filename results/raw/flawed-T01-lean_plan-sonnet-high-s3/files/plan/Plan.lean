import Mathlib

open LaurentPolynomial Module

noncomputable section
namespace NhanTriangular

/-! ## §0  Product of two involutions, and transport along isomorphisms -/

section Involutions
variable {G H : Type*} [Group G] [Group H]

/-- `g` is a product of two involutions. -/
def IsProdTwoInvolutions (g : G) : Prop := ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- Intro. paragraph: if `g = a b` then `a g a⁻¹ = g⁻¹`. -/
lemma conj_inv_of_isProdTwoInvolutions {g : G} (h : IsProdTwoInvolutions g) :
    ∃ s : G, s * s = 1 ∧ s * g * s⁻¹ = g⁻¹ := by
  sorry

lemma isProdTwoInvolutions_map (e : G ≃* H) (g : G) :
    IsProdTwoInvolutions (e g) ↔ IsProdTwoInvolutions g := by
  sorry
end Involutions

/-! ## §2  Column-finite matrices, filtrations -/

section Matrices
variable (F : Type*) [Field F]

/-- `GLcf(F)`: invertible column-finite matrices, realised as `GL(ℕ →₀ F)`.
(Indices are `0,1,2,…` instead of `1,2,3,…`; this does not affect periodicity.) -/
abbrev GLcf := (Module.End F (ℕ →₀ F))ˣ

variable {F}
/-- The `(i,j)` entry of an endomorphism of `ℕ →₀ F`: `φ(e_j) = ∑ᵢ aᵢⱼ eᵢ`. -/
def entry (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

/-- Justifies the identification with column-finite matrices (the paper's §2). -/
lemma entry_column_finite (φ : Module.End F (ℕ →₀ F)) (j : ℕ) :
    {i | entry φ i j ≠ 0}.Finite := by sorry

lemma entry_injective : Function.Injective (entry (F := F)) := by sorry   -- uses `Finsupp.lhom_ext`

lemma entry_mul (φ ψ : Module.End F (ℕ →₀ F)) (i j : ℕ) :
    entry (φ * ψ) i j = ∑ᶠ k, entry φ i k * entry ψ k j := by sorry

/-- every column-finite matrix comes from an endomorphism -/
lemma exists_of_column_finite (M : ℕ → ℕ → F) (hM : ∀ j, {i | M i j ≠ 0}.Finite) :
    ∃ φ : Module.End F (ℕ →₀ F), ∀ i j, entry φ i j = M i j := by sorry

def IsLowerTri (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, i < j → entry φ i j = 0
def IsLowerUnitri (φ : Module.End F (ℕ →₀ F)) : Prop := IsLowerTri φ ∧ ∀ i, entry φ i i = 1
/-- periodic along the diagonal: `a_{i+4,j+4} = a_{ij}` -/
def IsPeriod4 (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, entry φ (i + 4) (j + 4) = entry φ i j

/-- Conjugating the endomorphism ring by a linear equivalence. -/
def conjAlg {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) : Module.End F V ≃ₐ[F] Module.End F W := by sorry
-- (φ ↦ e ∘ φ ∘ e⁻¹; all axioms by `ext; simp`)

/-- Lemma 2.1 (index set `ℕ`, `X 0 = ⊤`). -/
lemma filtration_linearIndependent {V : Type*} [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hanti : Antitone X) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) : LinearIndependent F e := by sorry

lemma filtration_eq_span {V : Type*} [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hanti : Antitone X) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) (hspan : Submodule.span F (Set.range e) = ⊤)
    (h0 : X 0 = ⊤) (n : ℕ) : X n = Submodule.span F (e '' Set.Ici n) := by sorry

/-- For a basis `b` indexed by `ℕ`, `entry (conj b φ) i j = b.repr (φ (b j)) i`, hence
`conj b φ` is lower triangular iff `φ` preserves `span {b j | j ≥ n}` for every `n`. -/
lemma isLowerTri_iff {V' : Type*} [AddCommGroup V'] [Module F V'] (b : Basis ℕ F V') (φ : Module.End F V') :
    IsLowerTri (conjAlg b.repr φ) ↔
      ∀ n, ∀ v ∈ Submodule.span F (b '' Set.Ici n), φ v ∈ Submodule.span F (b '' Set.Ici n) := by
  sorry
end Matrices

/-! ## §3  The automorphism `A` of `V = F[t,t⁻¹]` -/

/-- The admissible parameter `u ∉ {0,1,-1}`; it exists iff `F` has at least 4 elements. -/
structure Param (F : Type*) [Field F] where
  u : F
  u_ne_zero : u ≠ 0
  u_ne_one : u ≠ 1
  u_ne_neg_one : u ≠ -1

lemma exists_param {F : Type*} [Field F] (h : (4 : ℕ∞) ≤ ENat.card F) : Nonempty (Param F) := by
  sorry   -- {0,1,-1} has ≤ 3 elements

section Construction
variable (F : Type*) [Field F]

/-- `V = F[t,t⁻¹]`. -/
abbrev V := LaurentPolynomial F
/-- `Λ = F[z,z⁻¹]`, kept as an *abstract* Laurent polynomial ring (variable `Z := T 1`);
it is embedded in `V` by `z ↦ t²`.  (Same type as `V`, but plays a different role.) -/
abbrev Lam := LaurentPolynomial F

variable {F}
def t : V F := T 1
def z : V F := T 2

/-- The embedding `Λ → V`, `Z ↦ t²`. -/
def ι : Lam F →ₐ[F] V F :=
  { eval₂ C (isUnit_T (R := F) 2).unit with commutes' := by sorry }

lemma ι_T (n : ℤ) : ι (T n : Lam F) = (T (2 * n) : V F) := by sorry
lemma ι_injective : Function.Injective (ι (F := F)) := by sorry
lemma ι_range : Set.range (ι (F := F)) = {v : V F | ∀ n ∈ v.coeff.support, Even n} := by sorry

/-- multiplication by `g` on `V` as an `F`-linear endomorphism -/
def mulV (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

/-- `(a,b) ↦ a + t b`: the coordinates of the Λ-basis `1, t`. -/
def toV : (Fin 2 → Lam F) →ₗ[F] V F where
  toFun f := ι (f 0) + t * ι (f 1)
  map_add' := by sorry
  map_smul' := by sorry

/-- `V` is free over `Λ` with basis `1, t`. -/
lemma toV_bijective : Function.Bijective (toV (F := F)) := by sorry

/-- The `F`-algebra map sending a `2×2` matrix over `Λ` to the corresponding
`Λ`-linear endomorphism of `V` (matrix w.r.t. `1,t`, images in columns). -/
def matAct : Matrix (Fin 2) (Fin 2) (Lam F) →ₐ[F] Module.End F (V F) := by sorry
-- = fun M ↦ toV ∘ (M.mulVec) ∘ toV⁻¹ ; proofs by the structure of `toV`.

lemma matAct_apply (M : Matrix (Fin 2) (Fin 2) (Lam F)) (f : Fin 2 → Lam F) :
    matAct M (toV f) = toV (M.mulVec f) := by sorry
lemma matAct_injective : Function.Injective (matAct (F := F)) := by sorry
lemma matAct_scalar (γ : Lam F) : matAct (Matrix.scalar (Fin 2) γ) = mulV (ι γ) := by sorry
lemma matAct_J : matAct !![0, T 1; 1, 0] = mulV (t : V F) := by sorry   -- `J`
/-- `Λ`-linear ⇔ commutes with `z`; then it is `matAct M` for a (unique) `M`. -/
lemma exists_matAct (S : Module.End F (V F)) (hS : Commute S (mulV z)) :
    ∃ M, matAct M = S := by sorry
lemma commute_z_matAct (M : Matrix (Fin 2) (Fin 2) (Lam F)) : Commute (matAct M) (mulV z) := by sorry
/-- bijective ⇔ det is a unit of `Λ` -/
lemma matAct_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Lam F)) :
    Function.Bijective (matAct M) ↔ IsUnit M.det := by sorry
-- (⇐: `Matrix.isUnit_iff_isUnit_det`, `matAct` is a ring hom;  ⇒: the inverse is `Λ`-linear
--  by `exists_matAct`, giving an inverse matrix by `matAct_injective`.)

variable (ρ : Param F)

/-- Notation: `u`, `m = u-1` as elements of `Λ` (via `C`). -/
def uL : Lam F := C ρ.u
def mL : Lam F := C (ρ.u - 1)
def Z : Lam F := T 1

/-- (3.1) -/
def pL : Lam F := 1 + C (2 * ρ.u - 1) * Z + C (ρ.u ^ 2) * Z ^ 2
def rL : Lam F := mL ρ + C (ρ.u ^ 2) * Z
def sL : Lam F := 1 - C (ρ.u ^ 2) * Z
/-- (3.3) -/
def wL : Lam F := C (ρ.u ^ 2) * Z - C ((ρ.u - 1) ^ 2)
def qL : Lam F := 2 + Z * wL ρ

/-- (3.2): the matrix of `A`. -/
def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![pL ρ, -(Z * rL ρ); rL ρ, sL ρ]

/-- The automorphism `A` of `V` (as an endomorphism). -/
def A : Module.End F (V F) := matAct (Amat ρ)

/-- Lemma 3.1 (a) -/
lemma det_Amat : (Amat ρ).det = 1 := by sorry          -- `ring`-style computation in `Λ`
lemma pL_add_sL : pL ρ + sL ρ = qL ρ := by sorry
/-- Lemma 3.1 (b) -/
lemma Amat_add_inv : Amat ρ + (Amat ρ)⁻¹ = Matrix.scalar (Fin 2) (qL ρ) := by sorry
lemma A_sub_one_sq : (A ρ - 1) ^ 2 = mulV (z * ι (wL ρ)) * A ρ := by sorry
/-- `A` is invertible; we use the unit. -/
def Aunit : (Module.End F (V F))ˣ :=
  ⟨A ρ, matAct (Amat ρ)⁻¹, by sorry, by sorry⟩   -- from `det_Amat`, inverse `matAct (Amat⁻¹)`
lemma coe_Aunit : (Aunit ρ : Module.End F (V F)) = A ρ := by sorry

def tUnit : (Module.End F (V F))ˣ := by sorry       -- multiplication by the unit `t`
lemma coe_tUnit : (tUnit (F := F) : Module.End F (V F)) = mulV t := by sorry
/-- Lemma 3.1 (c): `t A t⁻¹ = A⁻¹` -/
lemma tUnit_conj : tUnit * Aunit ρ * tUnit⁻¹ = (Aunit ρ)⁻¹ := by sorry

/-! ## §4  A triangular basis -/

/-- `c = -m/u`. -/
def c : F := -(ρ.u - 1) / ρ.u
lemma c_ne_zero : c ρ ≠ 0 := by sorry
lemma wL_eq : ι (wL ρ) = C (ρ.u ^ 2) * (T 2 - C (c ρ ^ 2)) := by sorry                 -- (4.1)
lemma wL_eq' : ι (wL ρ) = C (ρ.u ^ 2) * (t - C (c ρ)) * (t + C (c ρ)) := by sorry

/-- `W n = (A - 1)^n V`. -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((A ρ - 1) ^ n)

/-- the endomorphism `C` of the proof of Lemma 4.1 -/
def Cmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![1 + C ρ.u * Z, -(C ρ.u * Z); 1, -1]
lemma A_sub_one_eq : A ρ - 1 = mulV (C ρ.u * t * (t - C (c ρ))) * matAct (Cmat ρ) := by sorry
lemma det_Cmat : (Cmat ρ).det = -1 := by sorry

/-- Lemma 4.1 -/
lemma W_even (k : ℕ) : W ρ (2 * k) = LinearMap.range (mulV (ι (wL ρ) ^ k)) := by sorry
lemma W_odd (k : ℕ) :
    W ρ (2 * k + 1) = LinearMap.range (mulV (ι (wL ρ) ^ k * (t - C (c ρ)))) := by sorry

/-- `h = t - c² t⁻¹`, and the vectors `e₀, e₁, …` of (4.2) (0-indexed:
`e (2k) = hᵏ`, `e (2k+1) = hᵏ (t - c)`). -/
def hh : V F := t - C (c ρ ^ 2) * T (-1)
def e : ℕ → V F
  | n => if n % 2 = 0 then hh ρ ^ (n / 2) else hh ρ ^ (n / 2) * (t - C (c ρ))

lemma ι_h_sq : ∃ g : Lam F, ι g = hh ρ ^ 2 := by sorry      -- `h² = z⁻¹ (z - c²)²`
lemma hh_sq_mul_e (j : ℕ) : hh ρ ^ 2 * e ρ j = e ρ (j + 4) := by sorry   -- hmm: `e (j+4) = h² e j`
-- NB: with 0-indexing `e (j+2)·` is `h·e j`, so the shift by 4 *indices* is `h²`.

/-- Proposition 4.2, part 1: the `e n` form a basis, with `W n = span {e j | j ≥ n}`. -/
lemma e_linearIndependent : LinearIndependent F (e ρ) := by sorry         -- Lemma 2.1
lemma e_span : Submodule.span F (Set.range (e ρ)) = ⊤ := by sorry         -- `M = F[h] + F[h] t` stable under `t^{±1}`
def eBasis : Basis ℕ F (V F) := Basis.mk (e_linearIndependent ρ) (e_span ρ).ge
lemma W_eq_span (n : ℕ) : W ρ n = Submodule.span F (eBasis ρ '' Set.Ici n) := by sorry
lemma A_lowerUnitri : IsLowerUnitri (conjAlg (eBasis ρ).repr (A ρ)) := by sorry
/-- (4.3) -/
lemma t_e_even (k : ℕ) : t * e ρ (2 * k) = C (c ρ) * e ρ (2 * k) + e ρ (2 * k + 1) := by sorry
lemma t_e_odd (k : ℕ) :
    t * e ρ (2 * k + 1) = -(C (c ρ) * e ρ (2 * k + 1)) + C (c ρ) * e ρ (2 * k + 2) + e ρ (2 * k + 3) := by
  sorry
lemma mulV_t_lowerTri : IsLowerTri (conjAlg (eBasis ρ).repr (mulV t)) := by sorry
/-- periodicity for anything commuting with multiplication by `h²`, e.g. `A`, `t`. -/
lemma period4_of_commute (Y : Module.End F (V F)) (hY : Commute Y (mulV (hh ρ ^ 2))) :
    IsPeriod4 (conjAlg (eBasis ρ).repr Y) := by sorry
lemma commute_hh_sq_A : Commute (A ρ) (mulV (hh ρ ^ 2)) := by sorry      -- `h² ∈ ι Λ`, `commute_z_matAct`
lemma commute_hh_sq_t : Commute (mulV (t : V F)) (mulV (hh ρ ^ 2)) := by sorry

/-! ## §5  Linearity of conjugators.

**Warning.**  The proof of Lemma 5.1 in the paper does not go through as written: `D(g) = S g - g S`
satisfies `D(gh) = D(g) h + g D(h)` but takes values in the *bimodule* `End_F V`, so `D(z²) = D(z) z + z D(z)`,
which is `2 z D(z)` only if `D(z)` commutes with `z`.  Hence `D(g) = g' D(z)` and `0 = (2u²z-m²) D(z)` are not justified.
Replacement: all `F`-endomorphisms commuting with `A` commute with each other (abstract lemma below),
and `S⁻¹`-twisted: `t⁻¹ S` commutes with `A`.  This only needs
(i) `X = A - 1` injective, (ii) `V = F·1 + X V`, (iii) `⋂ₙ Xⁿ V = 0`. -/

section Abstract
variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- Key step: an endomorphism commuting with an injective `X` with `M = K e₀ + X M`
is `τ + X T₁` with `T₁` again commuting with `X`. -/
lemma exists_scalar_add_mul (X : Module.End K M) (hX : Function.Injective X) (e₀ : M)
    (he₀ : LinearMap.range X ⊔ Submodule.span K {e₀} = ⊤) (T : Module.End K M) (hT : Commute T X) :
    ∃ (τ : K) (T₁ : Module.End K M), Commute T₁ X ∧ T = algebraMap K _ τ + X * T₁ := by sorry

lemma range_commutator_le (X : Module.End K M) (hX : Function.Injective X) (e₀ : M)
    (he₀ : LinearMap.range X ⊔ Submodule.span K {e₀} = ⊤) (n : ℕ) :
    ∀ T T' : Module.End K M, Commute T X → Commute T' X →
      LinearMap.range (T * T' - T' * T) ≤ LinearMap.range (X ^ (2 * n)) := by sorry   -- induction on `n`, `[T,T'] = X²[T₁,T₁']`

/-- Any two endomorphisms commuting with `X` commute. -/
lemma commute_of_commute (X : Module.End K M) (hX : Function.Injective X) (e₀ : M)
    (he₀ : LinearMap.range X ⊔ Submodule.span K {e₀} = ⊤)
    (hsep : ⨅ n, LinearMap.range (X ^ n) = ⊥) (T T' : Module.End K M)
    (hT : Commute T X) (hT' : Commute T' X) : Commute T T' := by sorry
end Abstract

lemma A_sub_one_injective : Function.Injective ⇑(A ρ - 1) := by sorry      -- `(A-1)² = zwA` injective
lemma one_add_range : LinearMap.range (A ρ - 1) ⊔ Submodule.span F {(1 : V F)} = ⊤ := by sorry
  -- `W 1 = (t-c)V` is the kernel of evaluation at `c`
lemma iInf_W : ⨅ n, W ρ n = ⊥ := by sorry          -- Krull: `Ideal.iInf_pow_eq_bot_of_isDomain`, `V` Noetherian domain
                                                    -- (localisation of `F[X]`), `w` a nonunit.

/-- Lemma 5.1 (corrected). -/
lemma commute_z_of_conj (S : Module.End F (V F)) (hS : S * A ρ = (Aunit ρ)⁻¹.val * S) :
    Commute S (mulV z) := by sorry
-- proof: `T := t⁻¹ S` commutes with `A` (by `tUnit_conj`), so does `z`; apply `commute_of_commute`.

/-! ## §6  Matrices over `Λ` -/

/-- Lemma 6.1 -/
lemma commute_Amat (T : Matrix (Fin 2) (Fin 2) (Lam F)) (h : T * Amat ρ = Amat ρ * T) :
    ∃ α β : Lam F, T = Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat ρ := by sorry

lemma det_comb (α β : Lam F) :
    (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat ρ).det = α ^ 2 + qL ρ * α * β + β ^ 2 := by
  sorry

/-- `ord` and `deg` on `Λ` (`deg` is Mathlib's `LaurentPolynomial.degree`). -/
def ord (f : Lam F) : WithTop ℤ := f.coeff.support.min
lemma degree_mul (f g : Lam F) : (f * g).degree = f.degree + g.degree := by sorry  -- `AddMonoidAlgebra.supDegree_mul`
lemma ord_mul (f g : Lam F) : ord (f * g) = ord f + ord g := by sorry
lemma ord_add_of_ne {f g : Lam F} (h : ord f ≠ ord g) : ord (f + g) = min (ord f) (ord g) := by sorry
lemma ord_le_of_degree {f : Lam F} {n : ℤ} (h : f.degree = n) : ord f ≤ n := by sorry
/-- units of `Λ` are `λ zⁿ` -/
lemma isUnit_iff_monomial (f : Lam F) :
    IsUnit f ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ f = C l * T n := by sorry

/-- Lemma 6.2 -/
lemma ord_quadratic (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + qL ρ * α * β + β ^ 2) = min (ord (α + β) + ord (α + β)) (ord β + ord β + 1) := by sorry

/-- Proposition 6.3 -/
lemma prop_6_3 (α β : Lam F)
    (hdet : IsUnit (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat ρ).det) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat ρ
        = Matrix.scalar (Fin 2) (C l * T j) * (Amat ρ) ^ i := by sorry
-- needs `Amat` invertible (det = 1) for `zpow`; proof: recursion (6.2), descent on `deg β_i` as in the paper.

/-! ## §7  Proof of the theorem -/

/-- Proposition 7.1 -/
theorem conjugator_form (S : (Module.End F (V F))ˣ) (hS : S * Aunit ρ * S⁻¹ = (Aunit ρ)⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) = mulV (C l * T (2 * j)) * ((Aunit ρ ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) * mulV t := by
  sorry
theorem conjugator_sq (S : (Module.End F (V F))ˣ) (hS : S * Aunit ρ * S⁻¹ = (Aunit ρ)⁻¹) :
    S * S ≠ 1 := by sorry                -- `S² = mulV (C l ^ 2 * T (4 j + 2))`

theorem not_prod_two_involutions : ¬ IsProdTwoInvolutions (Aunit ρ) := by sorry
-- `A = S₁S₂` gives `S₁ A S₁⁻¹ = S₂ S₁ = A⁻¹`, so `S₁² ≠ 1` by `conjugator_sq`.

end Construction

/-- Theorem 1.1 -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : (4 : ℕ∞) ≤ ENat.card F) :
    ∃ A P : GLcf F,
      IsLowerUnitri (A : Module.End F (ℕ →₀ F)) ∧ IsLowerTri (P : Module.End F (ℕ →₀ F)) ∧
      IsPeriod4 (A : Module.End F (ℕ →₀ F)) ∧ IsPeriod4 (P : Module.End F (ℕ →₀ F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvolutions A := by
  sorry
-- proof: `ρ ← exists_param`, `b := eBasis ρ`, `Φ := (conjAlg b.repr).toRingEquiv` on units,
-- `A := Φ (Aunit ρ)`, `P := Φ (tUnit)`, then §4 + `isProdTwoInvolutions_map` + `not_prod_two_involutions`.

end NhanTriangular
