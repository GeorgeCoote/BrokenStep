import Mathlib

open LaurentPolynomial

noncomputable section
namespace NonRev

/-! ## 0. Reversibility -/

/-- `g` is a product of two involutions -/
def IsProdTwoInv {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

/-- a product of two involutions is inverted by an involution (and conversely) -/
theorem isProdTwoInv_iff {G : Type*} [Group G] (g : G) :
    IsProdTwoInv g ↔ ∃ s : G, s ^ 2 = 1 ∧ s * g * s⁻¹ = g⁻¹ := by
  sorry

theorem IsProdTwoInv.map_iff {G H : Type*} [Group G] [Group H] (f : G ≃* H) (g : G) :
    IsProdTwoInv (f g) ↔ IsProdTwoInv g := by
  sorry

/-! ## 1. Column-finite matrices as endomorphisms of `ℕ →₀ F` -/

section ColFin
variable (F : Type*) [Field F]

/-- `GLcf(F)`: invertible column-finite matrices ≅ `GL(ℕ →₀ F)`; the matrix of `g` has
`j`-th column `g (e_j)` (finitely supported, hence column-finite). Indices are 0-based. -/
abbrev GLcf := (Module.End F (ℕ →₀ F))ˣ

def Mat {M : Type*} [AddCommGroup M] [Module F M] (b : Module.Basis ℕ F M) (φ : Module.End F M) :
    ℕ → ℕ → F := fun i j => b.repr (φ (b j)) i

/-- the matrix of an endomorphism of `ℕ →₀ F` in the standard basis -/
def stdMat (φ : Module.End F (ℕ →₀ F)) : ℕ → ℕ → F := Mat F (Finsupp.basisSingleOne) φ

theorem stdMat_colFin (φ : Module.End F (ℕ →₀ F)) (j : ℕ) : {i | stdMat F φ i j ≠ 0}.Finite := by
  sorry
/-- sanity check: `stdMat` is injective, multiplicative, onto column-finite matrices -/
theorem stdMat_injective : Function.Injective (stdMat F) := sorry
theorem stdMat_mul (φ ψ : Module.End F (ℕ →₀ F)) (i j : ℕ) :
    stdMat F (φ * ψ) i j = ∑ᶠ k, stdMat F φ i k * stdMat F ψ k j := sorry
theorem stdMat_surj (a : ℕ → ℕ → F) (h : ∀ j, {i | a i j ≠ 0}.Finite) :
    ∃ φ, stdMat F φ = a := sorry

/-- transport of `GL` along a basis -/
def GLequiv {M : Type*} [AddCommGroup M] [Module F M] (b : Module.Basis ℕ F M) :
    (Module.End F M)ˣ ≃* GLcf F :=
  Units.mapEquiv ((b.repr.conjAlgEquiv F).toMulEquiv)

theorem stdMat_GLequiv {M : Type*} [AddCommGroup M] [Module F M] (b : Module.Basis ℕ F M)
    (g : (Module.End F M)ˣ) : stdMat F (GLequiv F b g : Module.End F (ℕ →₀ F)) = Mat F b g := sorry
end ColFin

/-! ## 2. Filtrations (Lemma 2.1) -/

theorem lemma_2_1 {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := by
  sorry

/-! ## 3. The automorphism -/

section Setup
variable (F : Type*) [Field F]

/-- `Λ = F[z,z⁻¹]` -/
abbrev Λ := LaurentPolynomial F

/-- `V = F[t,t⁻¹]` (a type synonym, so that it can carry the `Λ`-module structure `z • v = t²v`) -/
def V : Type _ := LaurentPolynomial F
instance : CommRing (V F) := inferInstanceAs (CommRing (LaurentPolynomial F))
instance : Algebra F (V F) := inferInstanceAs (Algebra F (LaurentPolynomial F))
instance : IsDomain (V F) := inferInstanceAs (IsDomain (LaurentPolynomial F))

def t : V F := (T 1 : LaurentPolynomial F)
def tUnit : (V F)ˣ := ⟨t F, (T (-1) : LaurentPolynomial F), sorry, sorry⟩

/-- `z ↦ t²` -/
def sigma : Λ F →+* V F := LaurentPolynomial.eval₂ (algebraMap F (V F)) (tUnit F ^ 2)

instance : Module (Λ F) (V F) := Module.compHom (V F) (sigma F)
instance : IsScalarTower F (Λ F) (V F) := sorry

/-- `Λ`-basis `1, t` of `V` -/
def basisV : Module.Basis (Fin 2) (Λ F) (V F) := sorry
theorem basisV_zero : basisV F 0 = 1 := sorry
theorem basisV_one : basisV F 1 = t F := sorry

/-- multiplication by `g ∈ V` as an `F`-linear endomorphism -/
def mulV (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

/-- `S` is `Λ`-linear iff it commutes with `z = t²` -/
def IsLam (S : Module.End F (V F)) : Prop := S * mulV F (t F ^ 2) = mulV F (t F ^ 2) * S

/-- `Λ`-linear maps correspond to `2×2` matrices over `Λ` (matrix of `1, t`); bijective iff
det is a unit -/
theorem isLam_iff (S : Module.End F (V F)) :
    IsLam F S ↔ ∃ M : Matrix (Fin 2) (Fin 2) (Λ F),
      S = (Matrix.toLin (basisV F) (basisV F) M).restrictScalars F := sorry
theorem toLin_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Λ F)) :
    Function.Bijective (Matrix.toLin (basisV F) (basisV F) M) ↔ IsUnit M.det := sorry

variable {F}
/-- Hypothesis on the parameter `u` (exists iff `|F| ≥ 4`) -/
structure Adm (u : F) : Prop where
  ne0 : u ≠ 0
  ne1 : u ≠ 1
  neNeg1 : u ≠ -1

theorem exists_adm (hF : 4 ≤ Cardinal.mk F) : ∃ u : F, Adm u := sorry

variable (F)
def z : Λ F := T 1
variable {F}
def m (u : F) : F := u - 1

def p (u : F) : Λ F := 1 + C (2 * u - 1) * z F + C (u ^ 2) * z F ^ 2
def r (u : F) : Λ F := C (m u) + C (u ^ 2) * z F
def s (u : F) : Λ F := 1 - C (u ^ 2) * z F
def w (u : F) : Λ F := C (u ^ 2) * z F - C (m u ^ 2)
def q (u : F) : Λ F := 2 + z F * w u

/-- the matrix (3.2) -/
def Amat (u : F) : Matrix (Fin 2) (Fin 2) (Λ F) := !![p u, -(z F * r u); r u, s u]
/-- the matrix of multiplication by `t` -/
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, z F; 1, 0]

/-- the automorphism `A` of `V` -/
def A (u : F) : Module.End F (V F) :=
  (Matrix.toLin (basisV F) (basisV F) (Amat u)).restrictScalars F

theorem toLin_Jmat : (Matrix.toLin (basisV F) (basisV F) (Jmat (F := F))).restrictScalars F
    = mulV F (t F) := sorry

theorem det_Amat (u : F) : (Amat u).det = 1 := sorry
theorem p_add_s (u : F) : p u + s u = q u := sorry
theorem isUnit_A (u : F) : IsUnit (A u) := sorry
/-- `A` as an element of `GL(V)` -/
def Aun (u : F) : (Module.End F (V F))ˣ := (isUnit_A u).unit

/-- Lemma 3.1 (b) -/
theorem A_add_Ainv (u : F) : A u + ↑(Aun u)⁻¹ = mulV F (sigma F (q u)) := sorry
theorem A_sub_one_sq (u : F) :
    (A u - 1) ^ 2 = mulV F (sigma F (z F * w u)) * A u := sorry
/-- Lemma 3.1 (c): `t A t⁻¹ = A⁻¹` -/
theorem t_conj_A (u : F) : mulV F (t F) * A u = ↑(Aun u)⁻¹ * mulV F (t F) := sorry

/-! ## 4. A triangular basis -/

variable {u : F}

def cc (u : F) : F := -(m u) / u
def hh (u : F) : V F := t F - algebraMap F (V F) (cc u ^ 2) * ↑(tUnit F)⁻¹

theorem w_factor (hu : Adm u) :
    sigma F (w u) = algebraMap F _ (u ^ 2) * t F * hh u := sorry

/-- `W_n = (A - id)^n V` -/
def W (u : F) (n : ℕ) : Submodule F (V F) := LinearMap.range ((A u - 1) ^ n)

/-- Lemma 4.1 -/
theorem W_even (hu : Adm u) (k : ℕ) :
    W u (2 * k) = (Ideal.span {sigma F (w u) ^ k}).restrictScalars F := sorry  -- `= wᵏ V`
theorem W_odd (hu : Adm u) (k : ℕ) :
    W u (2 * k + 1) =
      (Ideal.span {sigma F (w u) ^ k * (t F - algebraMap F _ (cc u))}).restrictScalars F := sorry

/-- the vectors (4.2), 0-indexed: `e (2k) = hᵏ`, `e (2k+1) = hᵏ (t - c)` -/
def eV (u : F) (n : ℕ) : V F :=
  hh u ^ (n / 2) * (if n % 2 = 0 then 1 else t F - algebraMap F _ (cc u))

/-- Proposition 4.2 -/
theorem exists_basisE (hu : Adm u) : ∃ b : Module.Basis ℕ F (V F), (∀ n, b n = eV u n) ∧
    (∀ n, W u n = Submodule.span F (b '' Set.Ici n)) := sorry

def basisE (hu : Adm u) : Module.Basis ℕ F (V F) := (exists_basisE hu).choose

theorem A_lowerUni (hu : Adm u) :
    (∀ i j, i < j → Mat F (basisE hu) (A u) i j = 0) ∧ ∀ i, Mat F (basisE hu) (A u) i i = 1 := sorry
theorem t_lower (hu : Adm u) : ∀ i j, i < j → Mat F (basisE hu) (mulV F (t F)) i j = 0 := sorry
theorem t_matrix (hu : Adm u) (k : ℕ) :
    mulV F (t F) (eV u (2*k)) = algebraMap F _ (cc u) * eV u (2*k) + eV u (2*k+1) ∧
    mulV F (t F) (eV u (2*k+1)) = - algebraMap F _ (cc u) * eV u (2*k+1)
      + algebraMap F _ (cc u) * eV u (2*k+2) + eV u (2*k+3) := sorry
theorem hh_sq_mul (hu : Adm u) (n : ℕ) : hh u ^ 2 * eV u n = eV u (n + 4) := sorry
theorem hh_sq_mem (hu : Adm u) : hh u ^ 2 ∈ (sigma F).range := sorry
theorem periodic (hu : Adm u) (Y : Module.End F (V F))
    (hY : Y * mulV F (hh u ^ 2) = mulV F (hh u ^ 2) * Y) (i j : ℕ) :
    Mat F (basisE hu) Y (i+4) (j+4) = Mat F (basisE hu) Y i j := sorry

/-! ## 5. Linearity of conjugating maps -/

theorem lemma_5_1 (hu : Adm u) (S : Module.End F (V F)) (hS : S * A u = ↑(Aun u)⁻¹ * S) :
    IsLam F S := sorry

/-! ## 6. Matrices over `Λ` -/

theorem lemma_6_1 (hu : Adm u) (T : Matrix (Fin 2) (Fin 2) (Λ F)) (hT : T * Amat u = Amat u * T) :
    ∃ α β : Λ F, T = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat u := sorry

theorem det_comb (u : F) (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat u).det = α ^ 2 + q u * α * β + β ^ 2 := sorry

/-- order (lowest exponent) of a Laurent polynomial; `⊤` for `0` -/
def ord (f : Λ F) : WithTop ℤ := f.coeff.support.inf (fun n => (n : WithTop ℤ))

theorem lemma_6_2 (hu : Adm u) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry

/-- `A` as a unit of `M₂(Λ)` -/
def AmatU (u : F) : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ :=
  (Matrix.isUnit_iff_isUnit_det _ |>.2 (by rw [det_Amat u]; exact isUnit_one)).unit

/-- Proposition 6.3 -/
theorem prop_6_3 (hu : Adm u) (α β : Λ F)
    (hdet : IsUnit (α ^ 2 + q u * α * β + β ^ 2)) :
    ∃ (l : Fˣ) (i j : ℤ), α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat u =
      (C (l : F) * T j) • ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ) : Matrix _ _ _) := sorry

/-! ## 7. Proof of the theorem -/

/-- Proposition 7.1 -/
theorem prop_7_1 (hu : Adm u) (S : (Module.End F (V F))ˣ)
    (hS : S * Aun u * S⁻¹ = (Aun u)⁻¹) :
    ∃ (l : Fˣ) (i j : ℤ), (S : Module.End F (V F)) =
      mulV F (algebraMap F _ (l : F) * ((tUnit F ^ (2 * j) : (V F)ˣ) : V F))
        * ↑(Aun u ^ i) * mulV F (t F)
    ∧ (S : Module.End F (V F)) ^ 2 =
        mulV F (algebraMap F _ ((l : F) ^ 2) * ((tUnit F ^ (4 * j + 2) : (V F)ˣ) : V F)) := sorry

theorem not_prodTwoInv_Aun (hu : Adm u) : ¬ IsProdTwoInv (Aun u) := sorry

/-- **Theorem 1.1** (0-indexed matrices) -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : GLcf F,
      (∀ i j, i < j → stdMat F A i j = 0) ∧ (∀ i, stdMat F A i i = 1) ∧
      (∀ i j, i < j → stdMat F P i j = 0) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProdTwoInv A ∧
      (∀ i j, stdMat F A (i+4) (j+4) = stdMat F A i j) ∧
      (∀ i j, stdMat F P (i+4) (j+4) = stdMat F P i j) := by
  sorry

end Setup
end NonRev
