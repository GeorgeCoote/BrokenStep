import Mathlib

/-!
# Plan: a lower triangular matrix similar to its inverse, not a product of two involutions

Formalisation skeleton for Theorem 1.1 of `paper.pdf`.  Every statement below is meant to be
type-correct Lean 4 / Mathlib; proofs are `sorry` except where they are trivial.
No result of the paper is assumed, and no axiom is needed: everything used from outside the paper
(Cayley–Hamilton, `Matrix.det_fin_two`, Laurent polynomials over a field are a domain,
degree additivity in `AddMonoidAlgebra`, ...) is already in Mathlib.
(Wonenburger / Djokovic / Hoffman–Paige are only used in Remark 8.4 and are not needed.)

Indexing conventions.
* Paper indices `1,2,3,…` become `0,1,2,…`; so paper's `e_{2k+1}, e_{2k+2}` are `e (2k), e (2k+1)`.
* `V = F[t,t⁻¹]` is `LaurentPolynomial F`, `t = T 1`.
* `Λ = F[z,z⁻¹]` is *another copy* of `LaurentPolynomial F` (generator `T 1 = z`), embedded in `V` by
  the ring map `emb` sending `T n ↦ T (2n)`.  We do not use `Λ` as a subring of `V`, since then
  `p, r, s, w, q ∈ Λ` would all carry subtype coercions.
-/

open LaurentPolynomial Module

noncomputable section

namespace Nhan

/-! ## 0. Products of two involutions in an abstract group -/

section Group
variable {G H : Type*} [Group G] [Group H]

def IsProdTwoInv (g : G) : Prop := ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- First paragraph of the introduction (only this direction is needed). -/
theorem IsProdTwoInv.exists_conj_inv {g : G} (h : IsProdTwoInv g) :
    ∃ s : G, s * s = 1 ∧ s * g * s⁻¹ = g⁻¹ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  refine ⟨a, ha, ?_⟩
  rw [mul_inv_rev, ha', hb', ← mul_assoc a a b, ha, one_mul]

theorem isProdTwoInv_map (φ : G ≃* H) (g : G) : IsProdTwoInv (φ g) ↔ IsProdTwoInv g := by
  sorry  -- push `a, b` through `φ` / `φ.symm`

end Group

/-! ## 1. Column-finite matrices and the statement of Theorem 1.1

`GLcf(F)` is modelled as `GL(V) = (V ≃ₗ[F] V)` for `V = ℕ →₀ F` (finitely supported sequences), whose
`i,j` matrix entry w.r.t. the standard basis is the `i`-th coordinate of the image of `e_j`.
This is automatically column-finite, and (Section 2 of the paper) composition corresponds to
matrix multiplication (`matrixOf_comp`), so this is the same group as the paper's `GLcf(F)`. -/

section Matrices
variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Matrix of an endomorphism in a basis: `φ (b j) = ∑ i, matrixOf b φ i j • b i`. -/
def matrixOf {ι : Type*} (b : Basis ι F V) (φ : V →ₗ[F] V) (i j : ι) : F :=
  b.repr (φ (b j)) i

theorem matrixOf_colFinite {ι : Type*} (b : Basis ι F V) (φ : V →ₗ[F] V) (j : ι) :
    {i | matrixOf b φ i j ≠ 0}.Finite :=
  (b.repr (φ (b j))).support.finite_toSet.subset fun i hi => by simpa [matrixOf] using hi

/-- Composition ↔ matrix product (finite sums, written with `finsum`). -/
theorem matrixOf_comp {ι : Type*} (b : Basis ι F V) (φ ψ : V →ₗ[F] V) (i j : ι) :
    matrixOf b (φ ∘ₗ ψ) i j = ∑ᶠ k, matrixOf b φ i k * matrixOf b ψ k j := by
  sorry

/-- A matrix `ℕ × ℕ → F` is lower triangular / lower unitriangular / 4-periodic. -/
def IsLowerTri (M : ℕ → ℕ → F) : Prop := ∀ i j, i < j → M i j = 0
def IsLowerUnitri (M : ℕ → ℕ → F) : Prop := IsLowerTri M ∧ ∀ i, M i i = 1
def Periodic4 (M : ℕ → ℕ → F) : Prop := ∀ i j, M (i + 4) (j + 4) = M i j

/-- Transport of `GL(V)` along a linear isomorphism (used to move from the basis `e` to `ℕ →₀ F`). -/
def conjMulEquiv {W : Type*} [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) :
    (V ≃ₗ[F] V) ≃* (W ≃ₗ[F] W) where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  map_mul' g h := by ext; simp

theorem matrixOf_conj {ι : Type*} (b : Basis ι F V) (g : V ≃ₗ[F] V) :
    matrixOf (Finsupp.basisSingleOne (R := F) (ι := ι))
        ((conjMulEquiv b.repr g : (ι →₀ F) ≃ₗ[F] (ι →₀ F)) : (ι →₀ F) →ₗ[F] (ι →₀ F)) =
      matrixOf b (g : V →ₗ[F] V) := by
  sorry

end Matrices

/-! ## 2. Filtrations (Lemma 2.1), 0-indexed: `X 0 = ⊤`, `e n ∈ X n \ X (n+1)`. -/

section Filtration
variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

theorem filtration_linearIndependent (X : ℕ → Submodule F V) (hX : Antitone X) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) : LinearIndependent F e := by
  sorry

theorem filtration_eq_span (X : ℕ → Submodule F V) (hX : Antitone X) (hX0 : X 0 = ⊤) (e : ℕ → V)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) (hspan : Submodule.span F (Set.range e) = ⊤) (n : ℕ) :
    X n = Submodule.span F (e '' Set.Ici n) := by
  sorry

end Filtration

/-! ## 3. The ring `Λ`, its embedding in `V`, the module `V ≅ Λ ⊕ Λ t`, and the automorphism `A` -/

section Construction
variable (F : Type*) [Field F]

/-- `V = F[t,t⁻¹]` and `Λ = F[z,z⁻¹]` (a separate copy, `z = T 1`). -/
abbrev V := LaurentPolynomial F
abbrev Λ := LaurentPolynomial F

variable {F}

/-- `t`. -/
def t : V F := T 1
/-- `z = t²` as an element of `Λ`. -/
def z : Λ F := T 1

/-- The ring embedding `Λ → V`, `z ↦ t²`. -/
def emb : Λ F →+* V F :=
  LaurentPolynomial.eval₂ (algebraMap F (V F)) (isUnit_T (R := F) 2).unit

@[simp] theorem emb_T (n : ℤ) : emb (T n : Λ F) = T (2 * n) := by
  sorry
theorem emb_injective : Function.Injective (emb : Λ F →+* V F) := by sorry

/-- `S : V → V` is `Λ`-linear iff it commutes with multiplication by `z = t²`. -/
def mulV (f : V F) : V F →ₗ[F] V F := LinearMap.mulLeft F f
def IsLamLinear (S : V F →ₗ[F] V F) : Prop := S ∘ₗ mulV (emb z) = mulV (emb z) ∘ₗ S

/-- `(a, b) ↦ a + t b`: the `Λ`-basis `1, t` of `V`. -/
def Phi : (Fin 2 → Λ F) →ₗ[F] V F where
  toFun x := emb (x 0) + t * emb (x 1)
  map_add' := by intro x y; simp [mul_add]; ring
  map_smul' := by intro c x; sorry

theorem Phi_bijective : Function.Bijective (Phi (F := F)) := by
  sorry -- `V` is free over `Λ` with basis `1, t`: split exponents into even / odd

def PhiEquiv : (Fin 2 → Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective Phi Phi_bijective

/-- The `F`-linear endomorphism of `V` whose `Λ`-matrix in the basis `(1, t)` is `M`
(columns = images of `1` and `t`). -/
def matEnd (M : Matrix (Fin 2) (Fin 2) (Λ F)) : V F →ₗ[F] V F :=
  PhiEquiv.toLinearMap ∘ₗ (Matrix.mulVecLin M).restrictScalars F ∘ₗ PhiEquiv.symm.toLinearMap

theorem matEnd_mul (M N : Matrix (Fin 2) (Fin 2) (Λ F)) :
    matEnd (M * N) = matEnd M ∘ₗ matEnd N := by sorry
theorem matEnd_one : matEnd (1 : Matrix (Fin 2) (Fin 2) (Λ F)) = LinearMap.id := by sorry
theorem matEnd_add (M N : Matrix (Fin 2) (Fin 2) (Λ F)) :
    matEnd (M + N) = matEnd M + matEnd N := by sorry
theorem matEnd_scalar (γ : Λ F) :
    matEnd (Matrix.scalar (Fin 2) γ) = mulV (emb γ) := by sorry
/-- multiplication by `t` has matrix `J = !![0, z; 1, 0]`. -/
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, z; 1, 0]
theorem matEnd_J : matEnd (Jmat (F := F)) = mulV t := by sorry

theorem isLamLinear_iff (S : V F →ₗ[F] V F) :
    IsLamLinear S ↔ ∃ M : Matrix (Fin 2) (Fin 2) (Λ F), S = matEnd M := by sorry
theorem matEnd_injective : Function.Injective (matEnd : Matrix (Fin 2) (Fin 2) (Λ F) → _) := by
  sorry
theorem matEnd_bijective_iff (M : Matrix (Fin 2) (Fin 2) (Λ F)) :
    Function.Bijective (matEnd M) ↔ IsUnit M.det := by sorry

section Params
variable (u : F)

/-- Standing hypothesis of §3: `u ∉ {0, 1, -1}`; then `m = u - 1 ≠ 0`. -/
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

def mm : F := u - 1
def pp : Λ F := 1 + C (2 * u - 1) * z + C (u ^ 2) * z ^ 2
def rr : Λ F := C (u - 1) + C (u ^ 2) * z
def ss : Λ F := 1 - C (u ^ 2) * z
def ww : Λ F := C (u ^ 2) * z - C ((u - 1) ^ 2)
def qq : Λ F := 2 + z * ww u

/-- The matrix (3.2). -/
def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![pp u, -(z * rr u); rr u, ss u]
/-- Its adjugate `A⁻¹`. -/
def Ainvmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![ss u, z * rr u; -rr u, pp u]

/-- Over `F`: `A = matEnd Amat`. -/
def Aend : V F →ₗ[F] V F := matEnd (Amat u)

theorem eq_pp_add_ss : pp u + ss u = qq u := by sorry          -- Lemma 3.1(a)
theorem det_Amat (hu : Admissible u) : (Amat u).det = 1 := by sorry  -- Lemma 3.1(a)
theorem Amat_mul_Ainvmat (hu : Admissible u) : Amat u * Ainvmat u = 1 := by sorry
theorem Amat_add_Ainvmat : Amat u + Ainvmat u = Matrix.scalar (Fin 2) (qq u) := by sorry -- 3.1(b)
theorem Amat_sub_one_sq :
    (Amat u - 1) ^ 2 = Matrix.scalar (Fin 2) (z * ww u) * Amat u := by sorry              -- 3.1(b)
theorem Jmat_mul_Amat : Jmat * Amat u = Ainvmat u * Jmat := by sorry                      -- 3.1(c)

/-- `A` as an element of `GL(V)`. -/
def Aaut (hu : Admissible u) : V F ≃ₗ[F] V F :=
  LinearEquiv.ofBijective (Aend u)
    ((matEnd_bijective_iff _).2 (by rw [det_Amat u hu]; exact isUnit_one))

/-- Multiplication by `t` as an element of `GL(V)`. -/
def Taut : V F ≃ₗ[F] V F :=
  LinearEquiv.ofBijective (mulV t) sorry -- `t` is a unit

/-- Lemma 3.1(c): `t A t⁻¹ = A⁻¹` in `GL(V)`. -/
theorem Taut_conj (hu : Admissible u) : Taut * Aaut u hu * Taut⁻¹ = (Aaut u hu)⁻¹ := by sorry

end Params
end Construction

/-! ## 4. A triangular basis -/

section Basis4
variable {F : Type*} [Field F] (u : F)

/-- `c = -m/u`. -/
def cc : F := -(u - 1) / u
/-- `h = t - c² t⁻¹`. -/
def hh : V F := T 1 - C (cc u ^ 2) * T (-1)

/-- (4.1) `w = u² (t - c)(t + c) = u² t h`, as an identity in `V` after applying `emb`. -/
theorem emb_ww (hu : Admissible u) :
    emb (ww u) = C (u ^ 2) * (T 1 - C (cc u)) * (T 1 + C (cc u)) := by sorry
theorem emb_ww_eq_hh (hu : Admissible u) : emb (ww u) = C (u ^ 2) * T 1 * hh u := by sorry

/-- `W n = (A - id)^n V`. -/
def Wn (n : ℕ) : Submodule F (V F) := LinearMap.range ((Aend u - LinearMap.id) ^ n)

/-- Lemma 4.1. -/
theorem Wn_even (hu : Admissible u) (k : ℕ) :
    Wn u (2 * k) = Submodule.map (mulV (emb (ww u) ^ k)) ⊤ := by sorry
theorem Wn_odd (hu : Admissible u) (k : ℕ) :
    Wn u (2 * k + 1) = Submodule.map (mulV (emb (ww u) ^ k * (T 1 - C (cc u)))) ⊤ := by sorry
/-- Key factorisation in the proof: `A - id = u t (t - c) C` with `C` bijective. -/
theorem Aend_sub_id_factor (hu : Admissible u) :
    ∃ Cmat : Matrix (Fin 2) (Fin 2) (Λ F), IsUnit Cmat.det ∧
      Aend u - LinearMap.id = mulV (C u * T 1 * (T 1 - C (cc u))) ∘ₗ matEnd Cmat := by sorry

/-- (4.2) `e (2k) = h^k`, `e (2k+1) = h^k (t - c)`. -/
def ee (n : ℕ) : V F := hh u ^ (n / 2) * (if n % 2 = 0 then 1 else T 1 - C (cc u))

theorem ee_mem_Wn (hu : Admissible u) (n : ℕ) : ee u n ∈ Wn u n := by sorry
theorem ee_not_mem_Wn (hu : Admissible u) (n : ℕ) : ee u n ∉ Wn u (n + 1) := by
  sorry -- uses: `t - c`, `t + c` are not units (spread = 1), `h = t⁻¹ (t-c)(t+c)`
theorem Wn_antitone : Antitone (Wn u (F := F)) := by sorry
theorem Wn_zero : Wn u (F := F) 0 = ⊤ := by
  rw [Wn, pow_zero]; exact LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩

theorem span_ee : Submodule.span F (Set.range (ee u)) = (⊤ : Submodule F (V F)) := by
  sorry -- span `M = F[h] + F[h] t` is stable under `t`, `t⁻¹ = c⁻² (t - h)` (uses `t² = h t + c²`)
theorem linearIndependent_ee (hu : Admissible u) : LinearIndependent F (ee u) :=
  filtration_linearIndependent (Wn u) (Wn_antitone u) _ fun n => ⟨ee_mem_Wn u hu n, ee_not_mem_Wn u hu n⟩

/-- The basis `e₁, e₂, …` of Proposition 4.2. -/
def eBasis (hu : Admissible u) : Basis ℕ F (V F) :=
  Basis.mk (linearIndependent_ee u hu) (span_ee u).ge

theorem eBasis_apply (hu : Admissible u) (n : ℕ) : eBasis u hu n = ee u n := by
  simp [eBasis]

theorem Wn_eq_span (hu : Admissible u) (n : ℕ) :
    Wn u n = Submodule.span F (ee u '' Set.Ici n) :=
  filtration_eq_span (Wn u) (Wn_antitone u) (Wn_zero u) _
    (fun n => ⟨ee_mem_Wn u hu n, ee_not_mem_Wn u hu n⟩) (span_ee u) n

/-- Proposition 4.2: `A` is lower unitriangular in the basis `e`. -/
theorem matrixOf_Aend_unitri (hu : Admissible u) :
    IsLowerUnitri (matrixOf (eBasis u hu) (Aend u)) := by sorry

/-- (4.3) the multiplication by `t`. -/
theorem t_mul_ee_even (hu : Admissible u) (k : ℕ) :
    T 1 * ee u (2 * k) = C (cc u) * ee u (2 * k) + ee u (2 * k + 1) := by sorry
theorem t_mul_ee_odd (hu : Admissible u) (k : ℕ) :
    T 1 * ee u (2 * k + 1) =
      -C (cc u) * ee u (2 * k + 1) + C (cc u) * ee u (2 * k + 2) + ee u (2 * k + 3) := by sorry

theorem matrixOf_mulT_tri (hu : Admissible u) :
    IsLowerTri (matrixOf (eBasis u hu) (mulV t)) := by sorry

/-- `h²` lies in `Λ`, is invertible, and `e (j+4) = h² e j`; `A`, `t` commute with `h²`. -/
theorem ee_add_four (j : ℕ) : ee u (j + 4) = hh u ^ 2 * ee u j := by sorry
theorem Aend_comm_hh_sq (hu : Admissible u) :
    Aend u ∘ₗ mulV (hh u ^ 2) = mulV (hh u ^ 2) ∘ₗ Aend u := by sorry
theorem matrixOf_Aend_periodic (hu : Admissible u) : Periodic4 (matrixOf (eBasis u hu) (Aend u)) := by
  sorry
theorem matrixOf_mulT_periodic (hu : Admissible u) :
    Periodic4 (matrixOf (eBasis u hu) (mulV t)) := by sorry

end Basis4

/-! ## 5. Linearity of the conjugating maps -/

section Linearity
variable {F : Type*} [Field F] (u : F)

open Classical in
/-- `δ f` = (largest exponent) − (smallest exponent) of a Laurent polynomial; `δ 0 = 0`. -/
def spread (f : V F) : ℕ :=
  if h : f = 0 then 0 else
    (f.coeff.support.max' (by simpa [Finsupp.support_nonempty_iff] using h) -
      f.coeff.support.min' (by simpa [Finsupp.support_nonempty_iff] using h)).toNat

theorem spread_mul {f g : V F} (hf : f ≠ 0) (hg : g ≠ 0) :
    spread (f * g) = spread f + spread g := by
  sorry -- via `AddMonoidAlgebra.supDegree_mul` and the same for `infDegree`; `V` is a domain
theorem spread_T_sub_C (c : F) : spread (T 1 - C c : V F) = 1 ∨ c = 0 := by sorry
theorem isUnit_iff_spread (f : V F) : IsUnit f ↔ f ≠ 0 ∧ spread f = 0 := by sorry

theorem spread_ge_of_mem_pow {c : F} (hc : c ≠ 0) (n : ℕ) {f : V F}
    (hf : ∃ g, f = (C (c ^ 2) - T 2) ^ n * g) (hne : f ≠ 0) : 2 * n ≤ spread f := by sorry

theorem iInf_pow_ideal_eq_bot {c : F} (hc : c ≠ 0) (f : V F)
    (hf : ∀ n : ℕ, ∃ g, f = (C (c ^ 2) - T 2) ^ n * g) : f = 0 := by sorry

/-- Lemma 5.1: any `F`-linear `S` with `S A = A⁻¹ S` is `Λ`-linear. -/
theorem lamLinear_of_conj (hu : Admissible u) (S : V F →ₗ[F] V F)
    (hS : S ∘ₗ Aend u = (matEnd (Ainvmat u)) ∘ₗ S) : IsLamLinear S := by
  sorry
  -- 1. `S` commutes with `A + A⁻¹ = q`, i.e. with `mulV (emb q)`;
  -- 2. `D = S z - z S` satisfies `D z = (c² - z) D` (key computation with `q = 2 - m² z + u² z²`);
  -- 3. hence `D v ∈ (c² - z)^n V` for all `n`; `iInf_pow_ideal_eq_bot`.

end Linearity

/-! ## 6. Matrices over `Λ` commuting with `A` -/

section Matrices6
variable {F : Type*} [Field F] (u : F)

/-- `ord γ`: smallest exponent of `z` in `γ`, `ord 0 = ⊤`. -/
def ord (f : Λ F) : WithTop ℤ := f.coeff.support.min
/-- `deg γ`: largest exponent, `deg 0 = ⊥`. (This is Mathlib's `LaurentPolynomial.degree`.) -/
def deg (f : Λ F) : WithBot ℤ := f.degree

theorem ord_mul {f g : Λ F} : ord (f * g) = ord f + ord g := by sorry
theorem deg_mul {f g : Λ F} : deg (f * g) = deg f + deg g := by sorry
theorem ord_add_ge (f g : Λ F) : min (ord f) (ord g) ≤ ord (f + g) := by sorry
theorem ord_add_of_ne {f g : Λ F} (h : ord f ≠ ord g) : ord (f + g) = min (ord f) (ord g) := by sorry
theorem units_Lam_iff (f : Λ F) : IsUnit f ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ f = C l * T n := by sorry

theorem rr_ne_zero (hu : Admissible u) : rr u ≠ 0 := by sorry
theorem ord_ww (hu : Admissible u) : ord (ww u) = 0 := by sorry   -- constant term `-m² ≠ 0`
theorem deg_qq (hu : Admissible u) : deg (qq u) = 2 := by sorry

/-- Lemma 6.1. -/
theorem commute_Amat (hu : Admissible u) (T : Matrix (Fin 2) (Fin 2) (Λ F))
    (h : T * Amat u = Amat u * T) :
    ∃ α β : Λ F, T = Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u := by sorry

theorem det_comb (hu : Admissible u) (α β : Λ F) :
    (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u).det = α ^ 2 + qq u * α * β + β ^ 2 := by
  sorry   -- (6.1)

/-- Lemma 6.2. -/
theorem ord_quadratic (hu : Admissible u) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α ^ 2 + qq u * α * β + β ^ 2) = min (2 * ord (α + β)) (2 * ord β + 1) := by sorry

/-- `Amat` as a unit of the matrix ring (its determinant is `1`). -/
def AmatUnit (hu : Admissible u) : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ :=
  ⟨Amat u, Ainvmat u, Amat_mul_Ainvmat u hu, by sorry⟩

/-- (6.2)-(6.3): coefficients of `A^i T = α_i + β_i A` satisfy `β_{i+1} + β_{i-1} = q β_i`
and `β_i² - β_{i-1} β_{i+1} = det T`. -/
theorem exists_coeff_seq (hu : Admissible u) (α β : Λ F) :
    ∃ b : ℤ → Λ F, b 0 = β ∧ (∀ i, b (i + 1) + b (i - 1) = qq u * b i) ∧
      (∀ i, ((AmatUnit u hu ^ i : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ) : Matrix _ _ _) *
          (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u) =
        Matrix.scalar (Fin 2) (-(b (i - 1))) + Matrix.scalar (Fin 2) (b i) * Amat u) ∧
      (∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = α ^ 2 + qq u * α * β + β ^ 2) := by sorry

/-- Proposition 6.3. -/
theorem eq_scalar_mul_Apow (hu : Admissible u) (α β : Λ F)
    (hdet : IsUnit (Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u).det) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      Matrix.scalar (Fin 2) α + Matrix.scalar (Fin 2) β * Amat u =
        Matrix.scalar (Fin 2) (C l * T j) * ((AmatUnit u hu ^ i : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ) : Matrix _ _ _) := by
  sorry
  -- reduce `det T = μ z^n`, `n ∈ {0,1}`;  case some `β_i = 0`;  else `ord β_i ≥ 0`, choose `i`
  -- minimising `deg β_i`, get `n ≥ 2d+2 ≥ 2`, contradiction.

end Matrices6

/-! ## 7. Proof of the theorem -/

section Proof
variable {F : Type*} [Field F] (u : F)

/-- Proposition 7.1. -/
theorem conj_inv_form (hu : Admissible u) (S : V F ≃ₗ[F] V F)
    (hS : S * Aaut u hu * S⁻¹ = (Aaut u hu)⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      (S : V F →ₗ[F] V F) =
        mulV (C l * T (2 * j)) ∘ₗ ((Aaut u hu ^ i : V F ≃ₗ[F] V F) : V F →ₗ[F] V F) ∘ₗ mulV t ∧
      (S : V F →ₗ[F] V F) ∘ₗ (S : V F →ₗ[F] V F) = mulV (C (l ^ 2) * T (4 * j + 2)) := by
  sorry
  -- `S` is Λ-linear (Lemma 5.1) hence so is `S t⁻¹ = matEnd T`; `T` commutes with `A` (3.1(c));
  -- Lemma 6.1 → `T = α + β A`; `det T` unit (`matEnd_bijective_iff`); Prop 6.3.

theorem no_involution_conj (hu : Admissible u) (S : V F ≃ₗ[F] V F)
    (hS : S * Aaut u hu * S⁻¹ = (Aaut u hu)⁻¹) : S * S ≠ 1 := by
  sorry -- `t^(4j+2) ≠ id` (`T n = 1 ↔ n = 0`, `l^2 ≠ ...`), via `conj_inv_form`

/-- Corollary: `A` is not a product of two involutions in `GL(V)`. -/
theorem not_isProdTwoInv (hu : Admissible u) : ¬ IsProdTwoInv (Aaut u hu) := by
  intro h
  obtain ⟨s, hs, hsA⟩ := h.exists_conj_inv
  exact no_involution_conj u hu s hsA hs

/-- A field with at least four elements has an admissible `u`. -/
theorem exists_admissible (h : 4 ≤ Cardinal.mk F) : ∃ u : F, Admissible u := by
  sorry -- the finite set `{0, 1, -1}` has ≤ 3 elements, so it is not `Set.univ`

/-- **Theorem 1.1.** -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F),
      IsLowerUnitri (matrixOf Finsupp.basisSingleOne (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F))) ∧
      IsLowerTri (matrixOf Finsupp.basisSingleOne (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F))) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProdTwoInv A ∧
      Periodic4 (matrixOf Finsupp.basisSingleOne (A : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F))) ∧
      Periodic4 (matrixOf Finsupp.basisSingleOne (P : (ℕ →₀ F) →ₗ[F] (ℕ →₀ F))) := by
  obtain ⟨u, hu⟩ := exists_admissible hF
  -- take `A := conjMulEquiv (eBasis u hu).repr (Aaut u hu)`, `P := conjMulEquiv _ (Taut)`;
  -- use `matrixOf_conj`, `matrixOf_Aend_unitri`, `matrixOf_mulT_tri`, periodicity lemmas,
  -- `Taut_conj`, `not_isProdTwoInv` together with `isProdTwoInv_map`.
  sorry

end Proof

end Nhan
