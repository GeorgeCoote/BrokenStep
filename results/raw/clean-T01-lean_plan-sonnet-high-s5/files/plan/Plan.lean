import Mathlib

/-!
# Plan: a lower triangular matrix similar to its inverse but not a product of two involutions

Formalisation skeleton for Theorem 1.1.  Every `sorry` below is a result *proved in the paper*
(or an elementary technical lemma needed for it); no axioms are needed, since the paper's proof is
self-contained and uses only Cayley–Hamilton and basic ring theory of Laurent polynomials.
(The finite-dimensional theorems of Wonenburger / Djokovic / Hoffman–Paige are only used in
Remark 8.4, not in the proof of 1.1.)

Indexing: the paper indexes rows/columns by `1,2,3,…`; here we use `ℕ = {0,1,2,…}`.
The periodicity `a_{i+4,j+4} = a_{ij}` is unaffected by the shift.
-/

open LaurentPolynomial

noncomputable section

namespace NhanAB

/-! ## §2  Column-finite matrices and filtrations -/

section Section2
variable {F : Type*} [Field F]

/-- The matrix `(a_ij)` of an endomorphism `φ` of the space `ℕ →₀ F` with basis `single j 1`:
`φ (e_j) = ∑ i, a_ij e_i`.  Column-finiteness is automatic (finite support). -/
def cfMatrix (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

/-- `GL_cf(F)` is (by §2 of the paper) `(Module.End F (ℕ →₀ F))ˣ`. -/
abbrev GLcf (F : Type*) [Field F] := (Module.End F (ℕ →₀ F))ˣ

def IsLowerTri (M : ℕ → ℕ → F) : Prop := ∀ i j, i < j → M i j = 0
/-- Element of `LT(F)` (apart from invertibility, which is carried by the `GLcf` type). -/
def IsLowerUnitri (M : ℕ → ℕ → F) : Prop := IsLowerTri M ∧ ∀ i, M i i = 1
/-- `a_{i+4,j+4} = a_{ij}` -/
def IsPeriod4 (M : ℕ → ℕ → F) : Prop := ∀ i j, M (i + 4) (j + 4) = M i j

/-- Lemma 2.1 (0-indexed: `X n` is the paper's `X_{n+1}`). -/
theorem filtration_basis {V : Type*} [AddCommGroup V] [Module F V]
    (X : ℕ → Submodule F V) (hX : Antitone X) (hX0 : X 0 = ⊤)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ →
        ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := by
  sorry

/-- Transport of an endomorphism along a basis indexed by `ℕ`: its `cfMatrix` is the matrix
of the endomorphism in that basis. -/
theorem cfMatrix_conj {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ℕ F V)
    (φ : Module.End F V) (i j : ℕ) :
    cfMatrix (b.repr.conjAlgEquiv F φ) i j = b.repr (φ (b j)) i := by
  sorry

/-- Lower triangularity in a basis ⇔ invariance of the tails `span {e_j | j ≥ n}`. -/
theorem lowerTri_iff_invariant {V : Type*} [AddCommGroup V] [Module F V]
    (b : Module.Basis ℕ F V) (φ : Module.End F V) :
    IsLowerTri (fun i j => b.repr (φ (b j)) i) ↔
      ∀ n, ∀ v ∈ Submodule.span F (b '' Set.Ici n), φ v ∈ Submodule.span F (b '' Set.Ici n) := by
  sorry

end Section2

/-! ## §3  The automorphism

`Λ = F[z,z⁻¹]` is `LaurentPolynomial F`; `V = F[t,t⁻¹]` is a *type synonym* so that we can put the
module structure `z • f = t² f` on it without an instance diamond. -/

section Section3

variable (F : Type*) [Field F]

abbrev Lam := LaurentPolynomial F

/-- `V = F[t,t⁻¹]`, type synonym. -/
def V : Type _ := LaurentPolynomial F

instance : CommRing (V F) := inferInstanceAs (CommRing (LaurentPolynomial F))
instance : Algebra F (V F) := inferInstanceAs (Algebra F (LaurentPolynomial F))
instance : IsDomain (V F) := inferInstanceAs (IsDomain (LaurentPolynomial F))

/-- `t` -/
def tV : V F := (LaurentPolynomial.T 1 : LaurentPolynomial F)
/-- `t ^ n` for `n : ℤ`. -/
def tpow (n : ℤ) : V F := (LaurentPolynomial.T n : LaurentPolynomial F)
/-- `z = T 1 ∈ Λ`. -/
def zL : Lam F := LaurentPolynomial.T 1

/-- the ring map `Λ → V`, `z ↦ t²` (i.e. `T n ↦ T (2n)`). -/
def iota : Lam F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))
-- `iota (T n) = T (2n)`, `iota` injective (`AddMonoidAlgebra.mapDomain_injective`).

instance : Algebra (Lam F) (V F) := (iota F).toRingHom.toAlgebra
instance : IsScalarTower F (Lam F) (V F) := sorry

lemma iota_z : algebraMap (Lam F) (V F) (zL F) = tV F ^ 2 := sorry
lemma iota_injective : Function.Injective (algebraMap (Lam F) (V F)) := sorry

/-- units of `V` are `λ t^n`. (used for `u t` being a unit, `t - c` not a unit, …) -/
lemma isUnit_V_iff (f : V F) : IsUnit f ↔ ∃ (a : F) (n : ℤ), a ≠ 0 ∧ f = algebraMap F (V F) a * tpow F n := sorry

/-- `V` is free over `Λ` with basis `1, t`. -/
def basis12 : Module.Basis (Fin 2) (Lam F) (V F) :=
  Module.Basis.mk (v := ![1, tV F]) sorry sorry

lemma basis12_apply_zero : basis12 F 0 = 1 := sorry
lemma basis12_apply_one : basis12 F 1 = tV F := sorry

/-- multiplication by `g` as an `F`-endomorphism of `V`. -/
def mulV (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

variable {F}

/-- Hypothesis on the parameter `u` (exists iff `|F| ≥ 4`). -/
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

theorem exists_admissible (h : 4 ≤ Cardinal.mk F) : ∃ u : F, Admissible u := by
  sorry

variable (u : F)

def mm : F := u - 1
def pL : Lam F := 1 + C (2 * u - 1) * zL F + C (u ^ 2) * zL F ^ 2
def rL : Lam F := C (mm u) + C (u ^ 2) * zL F
def sL : Lam F := 1 - C (u ^ 2) * zL F
def wL : Lam F := C (u ^ 2) * zL F - C (mm u ^ 2)
def qL : Lam F := 2 + zL F * wL u

/-- The matrix of `A` over `Λ` in the basis `(1, t)`. -/
def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![pL u, -(zL F * rL u); rL u, sL u]
/-- The matrix of `A⁻¹`. -/
def Ainvmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![sL u, zL F * rL u; -rL u, pL u]
/-- The matrix `J` of multiplication by `t`. -/
def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, zL F; 1, 0]

/-- `A` as a `Λ`-linear map. -/
def ALam : Module.End (Lam F) (V F) := Matrix.toLin (basis12 F) (basis12 F) (Amat u)
/-- `A` as an `F`-linear map. -/
def AF : Module.End F (V F) := (ALam u).restrictScalars F
def AFinv : Module.End F (V F) := ((Matrix.toLin (basis12 F) (basis12 F) (Ainvmat u)).restrictScalars F)

/-- `A(1) = p + t r`, `A(t) = -z r + t s` (3.2) -/
lemma AF_one : AF u 1 = algebraMap _ _ (pL u) + tV F * algebraMap _ _ (rL u) := sorry
lemma AF_t : AF u (tV F) = -(algebraMap _ _ (zL F * rL u)) + tV F * algebraMap _ _ (sL u) := sorry

/-- Lemma 3.1(a). -/
lemma det_Amat : (Amat u).det = 1 := by sorry          -- polynomial identity, `ring`
lemma pL_add_sL : pL u + sL u = qL u := by sorry       -- polynomial identity

/-- `A` is an automorphism of the `F`-space `V`, a unit of `End_F(V)`. -/
def AU : (Module.End F (V F))ˣ where
  val := AF u
  inv := AFinv u
  val_inv := sorry
  inv_val := sorry

/-- Lemma 3.1(b). -/
lemma Amat_add_inv : Amat u + Ainvmat u = (qL u) • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) := sorry
lemma Amat_sub_one_sq : (Amat u - 1) ^ 2 = (zL F * wL u) • Amat u := sorry
lemma AU_add_inv : ((AU u : Module.End F (V F)) + (↑((AU u)⁻¹) : Module.End F (V F))) =
    mulV F (algebraMap _ _ (qL u)) := sorry
lemma AF_sub_one_sq : (AF u - 1) ^ 2 = mulV F (algebraMap _ _ (zL F * wL u)) * AF u := sorry

/-- Lemma 3.1(c): `t A t⁻¹ = A⁻¹`, i.e. `J A = A⁻¹ J` on matrices and `t A = A⁻¹ t` on `V`. -/
lemma Jmat_Amat : Jmat * Amat u = Ainvmat u * Jmat := sorry
lemma t_conj_A : mulV F (tV F) * (AU u : Module.End F (V F)) =
    (↑((AU u)⁻¹) : Module.End F (V F)) * mulV F (tV F) := sorry

end Section3

/-! ## §4  A triangular basis -/

section Section4
variable {F : Type*} [Field F] (u : F)

/-- `c = -m/u`. -/
def cc : F := -(mm u) / u
/-- `h = t - c² t⁻¹` -/
def hV : V F := tV F - algebraMap F (V F) (cc u ^ 2) * tpow F (-1)

/-- `W_n = (A - id)^n (V)` -/
def Wsub (n : ℕ) : Submodule F (V F) := LinearMap.range ((AF u - 1) ^ n)

/-- Lemma 4.1 -/
lemma W_even (hu : Admissible u) (k : ℕ) :
    Wsub u (2 * k) = LinearMap.range (mulV F (algebraMap _ _ (wL u) ^ k)) := sorry
lemma W_odd (hu : Admissible u) (k : ℕ) :
    Wsub u (2 * k + 1) = LinearMap.range
      (mulV F (algebraMap _ _ (wL u) ^ k * (tV F - algebraMap F (V F) (cc u)))) := sorry

/-- The basis (4.2) (0-indexed): `e (2k) = h^k`, `e (2k+1) = h^k (t - c)`. -/
def eVec (n : ℕ) : V F :=
  if n % 2 = 0 then hV u ^ (n / 2) else hV u ^ (n / 2) * (tV F - algebraMap F (V F) (cc u))

/-- Proposition 4.2. -/
theorem triangular_basis (hu : Admissible u) :
    ∃ b : Module.Basis ℕ F (V F), (⇑b = eVec u) ∧
      -- `A` is lower unitriangular
      (IsLowerUnitri (fun i j => b.repr (AF u (b j)) i)) ∧
      -- `t` is lower triangular, with the explicit formulas (4.3)
      (IsLowerTri (fun i j => b.repr (tV F * b j) i)) ∧
      (∀ k, tV F * b (2 * k) = algebraMap F _ (cc u) * b (2 * k) + b (2 * k + 1)) ∧
      (∀ k, tV F * b (2 * k + 1) = -(algebraMap F _ (cc u)) * b (2 * k + 1)
          + algebraMap F _ (cc u) * b (2 * k + 2) + b (2 * k + 3)) ∧
      -- 4-periodicity of the matrices of `A` and of `t`
      IsPeriod4 (fun i j => b.repr (AF u (b j)) i) ∧
      IsPeriod4 (fun i j => b.repr (tV F * b j) i) := by
  sorry

end Section4

/-! ## §5  Every conjugator is `Λ`-linear -/

section Section5
variable {F : Type*} [Field F] (u : F)

/-- If `c ≠ 0` and `f` is divisible by `(c² - z)^n` in `V` for all `n`, then `f = 0`.
(Proof via `δ(f) = ` width of the support, additive on products.) -/
lemma eq_zero_of_forall_dvd (c : F) (hc : c ≠ 0) (f : V F)
    (h : ∀ n : ℕ, ∃ g : V F, f = (algebraMap F (V F) (c ^ 2) - tV F ^ 2) ^ n * g) : f = 0 := sorry

/-- Lemma 5.1 -/
theorem conj_is_Lam_linear (hu : Admissible u) (S : Module.End F (V F))
    (hS : S * (AU u : Module.End F (V F)) = (↑((AU u)⁻¹) : Module.End F (V F)) * S) :
    S * mulV F (tV F ^ 2) = mulV F (tV F ^ 2) * S := sorry

end Section5

/-! ## §6  Matrices over `Λ = F[z,z⁻¹]` -/

section Section6
variable {F : Type*} [Field F] (u : F)

/-- `ord γ`, the smallest exponent of `z` (`⊤` for `0`). -/
def ord (γ : Lam F) : WithTop ℤ := γ.coeff.support.min
/-- `deg γ`, the largest exponent of `z` (`⊥` for `0`). -/
def deg (γ : Lam F) : WithBot ℤ := LaurentPolynomial.degree γ

lemma ord_mul (a b : Lam F) : ord (a * b) = ord a + ord b := sorry
lemma deg_mul (a b : Lam F) : deg (a * b) = deg a + deg b := sorry
lemma units_Lam (a : Lam F) : IsUnit a ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ a = C l * T n := sorry

/-- Lemma 6.1 -/
theorem commute_Amat (hu : Admissible u) (T : Matrix (Fin 2) (Fin 2) (Lam F))
    (hT : T * Amat u = Amat u * T) :
    ∃ α β : Lam F, T = α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u := sorry

/-- (6.1): `det (α I + β A) = α² + q α β + β²`. -/
lemma det_comb (α β : Lam F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u).det
      = α ^ 2 + qL u * α * β + β ^ 2 := sorry

/-- Lemma 6.2 -/
theorem ord_det (hu : Admissible u) (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + qL u * α * β + β ^ 2) = min (ord (α + β) + ord (α + β)) (ord β + ord β + 1) := sorry

/-- `A` as a unit of `M₂(Λ)`. -/
def AmatU : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ :=
  ⟨Amat u, Ainvmat u, sorry, sorry⟩

/-- Proposition 6.3 -/
theorem unit_combination (hu : Admissible u) (α β : Lam F)
    (hdet : IsUnit (α ^ 2 + qL u * α * β + β ^ 2)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u
        = (C l * T j) • ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix (Fin 2) (Fin 2) (Lam F)) := sorry

end Section6

/-! ## §7  Proof of the theorem -/

section Section7
variable {F : Type*} [Field F] (u : F)

/-- Proposition 7.1 -/
theorem conjugators (hu : Admissible u) (S : (Module.End F (V F))ˣ)
    (hS : S * (AU u) * S⁻¹ = (AU u)⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) =
        mulV F (algebraMap F (V F) l * tpow F (2 * j)) * ((AU u ^ i : (Module.End F (V F))ˣ) : Module.End F (V F))
          * mulV F (tV F) ∧
      (S : Module.End F (V F)) ^ 2 = mulV F (algebraMap F (V F) (l ^ 2) * tpow F (4 * j + 2)) := sorry

theorem conjugator_sq_ne_one (hu : Admissible u) (S : (Module.End F (V F))ˣ)
    (hS : S * (AU u) * S⁻¹ = (AU u)⁻¹) : S ^ 2 ≠ 1 := sorry

/-- No product of two involutions. -/
theorem AU_not_product_of_involutions (hu : Admissible u) :
    ¬ ∃ S₁ S₂ : (Module.End F (V F))ˣ, S₁ ^ 2 = 1 ∧ S₂ ^ 2 = 1 ∧ AU u = S₁ * S₂ := sorry

end Section7

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1.** (0-indexed.) -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : GLcf F,
      IsLowerUnitri (cfMatrix (A : Module.End F (ℕ →₀ F))) ∧
      IsLowerTri (cfMatrix (P : Module.End F (ℕ →₀ F))) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      IsPeriod4 (cfMatrix (A : Module.End F (ℕ →₀ F))) ∧
      IsPeriod4 (cfMatrix (P : Module.End F (ℕ →₀ F))) ∧
      ¬ ∃ S₁ S₂ : GLcf F, S₁ ^ 2 = 1 ∧ S₂ ^ 2 = 1 ∧ A = S₁ * S₂ := by
  -- 1. `obtain ⟨u, hu⟩ := exists_admissible hF`; `obtain ⟨b, hb, hA, hP, -, -, hAper, hPper⟩ := triangular_basis u hu`.
  -- 2. `Φ : (End F (V F))ˣ ≃* GLcf F := Units.mapEquiv (b.repr.conjAlgEquiv F).toMulEquiv`.
  --    Take `A := Φ (AU u)`, `P := Φ (Units.mk (mulV t) (mulV t⁻¹) ..)`  (`t` is a unit by `isUnit_V_iff`).
  -- 3. Matrix properties from `cfMatrix_conj`, `hA`, `hP`, `hAper`, `hPper`.
  -- 4. `P A P⁻¹ = A⁻¹` from `t_conj_A` (`Φ` is a group isomorphism).
  -- 5. If `A = S₁ S₂` with `S₁² = S₂² = 1` then `S₁ A S₁⁻¹ = S₂ S₁ = A⁻¹`
  --    (because `S₁⁻¹ = S₁`, `S₂⁻¹ = S₂`); pull `S₁` back along `Φ` and apply `conjugator_sq_ne_one`.
  sorry

end NhanAB
