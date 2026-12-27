/-
Skeleton for Theorem 1.1 of "A lower triangular matrix that is similar to its inverse
but is not a product of two involutions".

`sorry` marks a proof still to be written.  No `axiom` is declared.
Section numbers and lemma numbers refer to the paper.
Indices are 0-based: Lean's `e n` is the paper's `e_{n+1}`.
-/
import Mathlib

namespace Reversible

open LaurentPolynomial Module Matrix
open scoped LaurentPolynomial

variable (F : Type*) [Field F]

/-! ## §2  Column-finite matrices

A column-finite ℕ×ℕ matrix is the same thing as an endomorphism of `ℕ →₀ F`
(column `j` is the image of the `j`-th basis vector).  So `GLcf` is the unit group. -/

abbrev ColEnd := Module.End F (ℕ →₀ F)
abbrev GLcf := (ColEnd F)ˣ

variable {F}

noncomputable def entry (g : ColEnd F) (i j : ℕ) : F := g (Finsupp.single j 1) i

def IsLower (g : ColEnd F) : Prop := ∀ i j, i < j → entry g i j = 0
def IsUnitriangular (g : ColEnd F) : Prop := IsLower g ∧ ∀ i, entry g i i = 1
def IsPeriodic4 (g : ColEnd F) : Prop := ∀ i j, entry g (i + 4) (j + 4) = entry g i j

def IsProdTwoInvolutions {G : Type*} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

/-- Faithfulness 1: composition in `ColEnd` is the matrix product. -/
theorem entry_mul (g h : ColEnd F) (i j : ℕ) :
    entry (g * h) i j = ∑ᶠ k, entry g i k * entry h k j := by
  sorry

/-- Faithfulness 2: the endomorphisms are exactly the column-finite matrices. -/
theorem existsUnique_of_colFinite (M : ℕ → ℕ → F) (hM : ∀ j, {i | M i j ≠ 0}.Finite) :
    ∃! g : ColEnd F, ∀ i j, entry g i j = M i j := by
  sorry

/-! ## §3  The automorphism

`V F` is the ring of Laurent polynomials in `t`; `Λ F` is the ring of Laurent
polynomials in `z`.  They are the same Lean type, related by `ι : z ↦ t²`.
We do *not* install an `Algebra (Λ F) (V F)` instance (it would clash with
`Algebra.id`); `Λ`-linear maps are 2×2 matrices over `Λ F`, transported to `V F`. -/

variable (F)
abbrev V := F[T;T⁻¹]
abbrev Λ := F[T;T⁻¹]
abbrev Mat := Matrix (Fin 2) (Fin 2) (Λ F)
abbrev EndV := Module.End F (V F)
variable {F}

/-- multiplication by `g` on `V` -/
noncomputable abbrev mulV (g : V F) : EndV F := Algebra.lmul F (V F) g

/-- `z ↦ t²` -/
noncomputable def ι : Λ F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

theorem ι_C_mul_T (a : F) (n : ℤ) : ι (C a * T n) = C a * T (2 * n) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapDomain_single

/-- `V` is free over `Λ` on `1, t` -/
noncomputable def Φfun : (Fin 2 → Λ F) →ₗ[F] V F :=
  ι.toLinearMap ∘ₗ LinearMap.proj 0 + mulV (T 1) ∘ₗ ι.toLinearMap ∘ₗ LinearMap.proj 1

theorem Φfun_bijective : Function.Bijective (Φfun (F := F)) := by
  sorry

noncomputable def Φ : (Fin 2 → Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective Φfun Φfun_bijective

/-- The action of a matrix over `Λ` on `V`, in the basis `1, t`. -/
noncomputable def ρ : Mat F →ₐ[F] EndV F :=
  (Φ.conjAlgEquiv F).toAlgHom.comp
    { toFun := fun M => (Matrix.toLin' M).restrictScalars F
      map_one' := by ext; simp
      map_mul' := fun M N => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun M N => by ext; simp
      commutes' := fun a => by
        ext v i
        simp [Algebra.algebraMap_eq_smul_one] }

theorem ρ_apply (M : Mat F) (v : Fin 2 → Λ F) : ρ M (Φ v) = Φ (M *ᵥ v) := by
  simp [ρ, LinearEquiv.conjAlgEquiv_apply]

theorem Φ_apply (v : Fin 2 → Λ F) : Φ v = ι (v 0) + T 1 * ι (v 1) := rfl

theorem ι_T_one : ι (T 1 : Λ F) = T 1 * T 1 := by
  rw [← T_add]
  exact AddMonoidAlgebra.mapDomain_single

theorem ρ_injective : Function.Injective (ρ (F := F)) := by sorry

/-- `Λ`-linear = commutes with multiplication by `z = t²`. -/
theorem commute_z_iff (S : EndV F) : Commute S (mulV (T 2)) ↔ ∃ M, ρ M = S := by sorry

theorem isUnit_ρ_iff (M : Mat F) : IsUnit (ρ M) ↔ IsUnit M.det := by sorry

theorem ρ_scalar (γ : Λ F) : ρ (γ • (1 : Mat F)) = mulV (ι γ) := by sorry

/-! ### The elements of (3.1), (3.3) and the two matrices -/

variable (u : F)

noncomputable def p : Λ F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
noncomputable def r : Λ F := C (u - 1) + C (u ^ 2) * T 1
noncomputable def s : Λ F := 1 - C (u ^ 2) * T 1
noncomputable def w : Λ F := C (u ^ 2) * T 1 - C ((u - 1) ^ 2)
noncomputable def q : Λ F := 2 + T 1 * w u

noncomputable def Amat : Mat F := !![p u, -(T 1 * r u); r u, s u]
noncomputable def Jmat : Mat F := !![0, T 1; 1, 0]

theorem det_Amat : (Amat u).det = 1 := by
  have h2 : (T 2 : Λ F) = T 1 ^ 2 := by rw [T_pow]; norm_num
  simp only [Amat, p, r, s, Matrix.det_fin_two_of, h2, map_sub, map_mul, map_pow, map_ofNat,
    map_one]
  ring          -- Lemma 3.1(a)
theorem trace_Amat : (Amat u).trace = q u := by
  have h2 : (T 2 : Λ F) = T 1 ^ 2 := by rw [T_pow]; norm_num
  simp only [Amat, p, q, s, w, Matrix.trace_fin_two_of, h2, map_sub, map_mul, map_pow, map_ofNat,
    map_one]
  ring    -- Lemma 3.1(a)

noncomputable def Aunit : (Mat F)ˣ :=
  Matrix.nonsingInvUnit (Amat u) (by rw [det_Amat]; exact isUnit_one)

noncomputable def Junit : (Mat F)ˣ :=
  Matrix.nonsingInvUnit (Jmat : Mat F) (by
    have : (Jmat : Mat F).det = -T 1 := by simp [Jmat, Matrix.det_fin_two]
    rw [this]; exact (isUnit_T 1).neg)

/-- the automorphisms `A` and `t` of `V` -/
noncomputable def A : (EndV F)ˣ := Units.map (ρ (F := F)).toMonoidHom (Aunit u)
noncomputable def tV : (EndV F)ˣ := Units.map (ρ (F := F)).toMonoidHom Junit

theorem tV_apply (f : V F) : (tV : (EndV F)ˣ).val f = T 1 * f := by sorry

-- Lemma 3.1(b), (c)
theorem A_add_inv : (A u).val + ((A u)⁻¹).val = mulV (ι (q u)) := by sorry
theorem A_sub_one_sq : ((A u).val - 1) ^ 2 = mulV (ι (T 1 * w u)) * (A u).val := by sorry
theorem t_A_t_inv : tV * A u * tV⁻¹ = (A u)⁻¹ := by
  have key : Amat u * Jmat * Amat u = (Jmat : Mat F) := by
    have h2 : (T 2 : Λ F) = T 1 ^ 2 := by rw [T_pow]; norm_num
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp only [Amat, Jmat, p, r, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, h2, map_sub, map_mul, map_pow, map_ofNat,
        map_one] <;> ring
  have hu : Aunit u * Junit * Aunit u = Junit := Units.ext key
  have hV := congrArg (Units.map (ρ (F := F)).toMonoidHom) hu
  rw [map_mul, map_mul] at hV
  change A u * tV * A u = tV at hV
  refine eq_inv_of_mul_eq_one_right ?_
  calc A u * (tV * A u * tV⁻¹) = (A u * tV * A u) * tV⁻¹ := by group
    _ = 1 := by rw [hV, mul_inv_cancel]

/-! ## §4  A triangular basis -/

noncomputable def c : F := -(u - 1) / u

/-- the subspace `g·V` -/
noncomputable def mulRange (g : V F) : Submodule F (V F) := LinearMap.range (mulV g)

noncomputable def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((A u).val - 1) ^ n)

/-- the matrix `C` in the proof of Lemma 4.1 -/
noncomputable def Cmat : Mat F := !![1 + C u * T 1, -(C u * T 1); 1, -1]

theorem det_Cmat : (Cmat u).det = -1 := by
  rw [Cmat, Matrix.det_fin_two_of]; ring

/-- key computation of Lemma 4.1: `A - 1 = t (u t + m) C` -/
theorem A_sub_one :
    (A u).val - 1 = mulV (T 1 * (C u * T 1 + C (u - 1))) * ρ (Cmat u) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := (Φ (F := F)).surjective x
  change ρ (Amat u) (Φ v) - Φ v = (T 1 * (C u * T 1 + C (u - 1))) * ρ (Cmat u) (Φ v)
  have h2 : (T 2 : Λ F) = T 1 * T 1 := by rw [← T_add]; norm_num
  have hC : ∀ a : F, ι (C a) = C a := fun a => by
    simpa using ι_C_mul_T a 0
  rw [ρ_apply, ρ_apply]
  simp only [Φ_apply, Amat, Cmat, p, r, s, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h2, map_add, map_sub, map_mul, map_neg,
    map_one, map_pow, map_ofNat, ι_T_one, hC]
  ring

-- Lemma 4.1
theorem W_even (hu0 : u ≠ 0) (k : ℕ) : W u (2 * k) = mulRange (ι (w u) ^ k) := by sorry
theorem W_odd (hu0 : u ≠ 0) (k : ℕ) :
    W u (2 * k + 1) = mulRange (ι (w u) ^ k * (T 1 - C (c u))) := by sorry

noncomputable def h : V F := T 1 - C (c u ^ 2) * T (-1)

noncomputable def e (n : ℕ) : V F := h u ^ (n / 2) * (T 1 - C (c u)) ^ (n % 2)

/-- Lemma 2.1 -/
theorem flag_lemma {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (X : ℕ → Submodule K M) (hX : Antitone X) (h0 : X 0 = ⊤) (b : ℕ → M)
    (hb : ∀ n, b n ∈ X n ∧ b n ∉ X (n + 1)) :
    LinearIndependent K b ∧
      (Submodule.span K (Set.range b) = ⊤ → ∀ n, X n = Submodule.span K (b '' Set.Ici n)) := by
  sorry

-- Proposition 4.2
theorem e_mem_W (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) : e u n ∈ W u n ∧ e u n ∉ W u (n + 1) := by
  sorry
theorem span_e (hu0 : u ≠ 0) (hu1 : u ≠ 1) : Submodule.span F (Set.range (e u)) = ⊤ := by sorry
theorem linearIndependent_e (hu0 : u ≠ 0) (hu1 : u ≠ 1) : LinearIndependent F (e u) := by sorry

noncomputable def eBasis (hu0 : u ≠ 0) (hu1 : u ≠ 1) : Basis ℕ F (V F) :=
  Basis.mk (linearIndependent_e u hu0 hu1) (span_e u hu0 hu1).ge

theorem W_eq_span (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) :
    W u n = Submodule.span F (e u '' Set.Ici n) := by sorry

theorem T_one_sq : (T 1 : V F) * T 1 = h u * T 1 + C (c u) ^ 2 := by
  have h1 : (T (-1) : V F) * T 1 = 1 := by rw [← T_add]; simp
  rw [h, map_pow, sub_mul, mul_assoc, h1]
  ring

theorem e_even (k : ℕ) : e u (2 * k) = h u ^ k := by simp [e]
theorem e_odd (k : ℕ) : e u (2 * k + 1) = h u ^ k * (T 1 - C (c u)) := by
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  simp [e, h1, h2]

theorem t_mul_e_even (k : ℕ) :      -- (4.3)
    T 1 * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) := by
  rw [e_even, e_odd, LaurentPolynomial.smul_eq_C_mul]; ring
theorem t_mul_e_odd (k : ℕ) :       -- (4.3)
    T 1 * e u (2 * k + 1) =
      -(c u) • e u (2 * k + 1) + c u • e u (2 * k + 2) + e u (2 * k + 3) := by
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, show 2 * k + 3 = 2 * (k + 1) + 1 by ring,
    e_odd, e_even, e_odd]
  simp only [LaurentPolynomial.smul_eq_C_mul, map_neg, pow_succ]
  linear_combination (h u ^ k) * T_one_sq u

/-- `h²` lies in `Λ` and shifts the basis by four -/
theorem h_sq_mem : h u ^ 2 ∈ (ι (F := F)).range := by sorry
theorem h_sq_mul_e (n : ℕ) : h u ^ 2 * e u n = e u (n + 4) := by
  have h1 : (n + 4) / 2 = n / 2 + 2 := by omega
  have h2 : (n + 4) % 2 = n % 2 := by omega
  rw [e, e, h1, h2, pow_add]; ring

/-- identification `GL(V) ≃ GLcf(F)` through the basis `e` -/
noncomputable def toCF (b : Basis ℕ F (V F)) : (EndV F)ˣ ≃* GLcf F :=
  Units.mapEquiv (b.repr.conjAlgEquiv F).toMulEquiv

-- generic transfer lemmas, stated for an arbitrary basis
theorem isLower_toCF (b : Basis ℕ F (V F)) (g : (EndV F)ˣ) :
    IsLower (toCF b g).val ↔
      ∀ n, ∀ x ∈ Submodule.span F (b '' Set.Ici n), g.val x ∈ Submodule.span F (b '' Set.Ici n) := by
  sorry
theorem isPeriodic4_toCF (b : Basis ℕ F (V F)) (g : (EndV F)ˣ) (m : V F)
    (hm : ∀ n, m * b n = b (n + 4)) (hg : Commute g.val (mulV m)) :
    IsPeriodic4 (toCF b g).val := by
  sorry

theorem A_unitriangular (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    IsUnitriangular (toCF (eBasis u hu0 hu1) (A u)).val := by sorry
theorem t_lower (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    IsLower (toCF (eBasis u hu0 hu1) tV).val := by sorry
theorem A_periodic (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    IsPeriodic4 (toCF (eBasis u hu0 hu1) (A u)).val := by sorry
theorem t_periodic (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    IsPeriodic4 (toCF (eBasis u hu0 hu1) tV).val := by sorry

/-! ## §5  Conjugating maps are Λ-linear -/

theorem iInf_range_eq_bot (a : F) (ha : a ≠ 0) :
    ⨅ n : ℕ, mulRange ((C a - T 2 : V F) ^ n) = ⊥ := by sorry

/-- Lemma 5.1.  `S` need not be invertible. -/
theorem commute_z_of_conj (hu0 : u ≠ 0) (hu1 : u ≠ 1) (S : EndV F)
    (hS : S * (A u).val = ((A u)⁻¹).val * S) : Commute S (mulV (T 2)) := by sorry

/-! ## §6  Matrices over Λ -/

/-- largest exponent; `⊥` for `0`.  (This is Mathlib's `LaurentPolynomial.degree`.) -/
noncomputable abbrev deg (f : Λ F) : WithBot ℤ := f.degree
/-- smallest exponent; `⊤` for `0` -/
noncomputable def ord (f : Λ F) : WithTop ℤ := f.coeff.support.min

-- groundwork missing from Mathlib
theorem deg_mul (f g : Λ F) : deg (f * g) = deg f + deg g := by sorry
theorem ord_mul (f g : Λ F) : ord (f * g) = ord f + ord g := by sorry
theorem isUnit_iff (f : Λ F) : IsUnit f ↔ ∃ a : F, a ≠ 0 ∧ ∃ n : ℤ, f = C a * T n := by sorry

/-- Lemma 6.1 -/
theorem commutant (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (M : Mat F)
    (hM : Commute M (Amat u)) : ∃ α β : Λ F, M = α • 1 + β • Amat u := by sorry

/-- (6.1) -/
theorem det_pencil (α β : Λ F) :
    (α • (1 : Mat F) + β • Amat u).det = α ^ 2 + q u * α * β + β ^ 2 := by
  have hd := det_Amat u
  have ht := trace_Amat u
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at ht
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, zero_add]
  linear_combination β ^ 2 * hd + α * β * ht

/-- Lemma 6.2 -/
theorem ord_norm (hu1 : u ≠ 1) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (2 • ord (α + β)) (2 • ord β + 1) := by sorry

/-- (6.2), (6.3): coordinates `(-β (i-1), β i)` of `A^i (α + β A)` -/
theorem pencil_recurrence (hu0 : u ≠ 0) (α β : Λ F) :
    ∃ b : ℤ → Λ F, b 0 = β ∧ -b (-1) = α ∧
      (∀ i, (↑(Aunit u ^ i) : Mat F) * (α • 1 + β • Amat u) =
              (-b (i - 1)) • 1 + b i • Amat u) ∧
      (∀ i, b (i + 1) + b (i - 1) = q u * b i) ∧
      (∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = (α • (1 : Mat F) + β • Amat u).det) := by
  sorry

/-- the descent at the end of Proposition 6.3 -/
theorem no_descent (hu0 : u ≠ 0) (hu1 : u ≠ 1) (b : ℤ → Λ F) (hb : ∀ i, b i ≠ 0)
    (hrec : ∀ i, b (i + 1) + b (i - 1) = q u * b i)
    (a : F) (ha : a ≠ 0) (n : ℤ) (hn : n = 0 ∨ n = 1)
    (hdet : ∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = C a * T n) : False := by sorry

/-- Proposition 6.3 -/
theorem unit_pencil (hu0 : u ≠ 0) (hu1 : u ≠ 1) (α β : Λ F)
    (hdet : IsUnit (α • (1 : Mat F) + β • Amat u).det) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ,
      α • (1 : Mat F) + β • Amat u = (C a * T j : Λ F) • (↑(Aunit u ^ i) : Mat F) := by
  sorry

/-! ## §7  Proof of the theorem

These two proofs are complete modulo the statements above. -/

/-- Proposition 7.1 -/
theorem conjugator_sq_ne_one (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1)
    (S : (EndV F)ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) : S ^ 2 ≠ 1 := by
  have hSA : S * A u = (A u)⁻¹ * S := by rw [← hS]; group
  have hSz : Commute S.val (mulV (T 2)) :=
    commute_z_of_conj u hu0 hu1 _ (by simpa only [Units.val_mul] using congrArg Units.val hSA)
  obtain ⟨MS, hMS⟩ := (commute_z_iff _).1 hSz
  -- `R = S t⁻¹` is Λ-linear, invertible, and commutes with `A`
  set R : (EndV F)ˣ := S * tV⁻¹ with hR
  set M : Mat F := MS * (↑(Junit⁻¹ : (Mat F)ˣ) : Mat F) with hMdef
  have hM : ρ M = R.val := by
    rw [hMdef, map_mul, hMS]; rfl
  clear_value M
  have htinv : tV⁻¹ * A u * tV = (A u)⁻¹ := by
    have h1 := congrArg (·⁻¹) (t_A_t_inv u)
    simp only [_root_.mul_inv_rev, inv_inv] at h1
    calc tV⁻¹ * A u * tV = tV⁻¹ * (tV * (A u)⁻¹ * tV⁻¹) * tV := by rw [mul_assoc tV, h1]
      _ = (A u)⁻¹ := by group
  have hRA : Commute R (A u) := by
    have h2 : S * (A u)⁻¹ * S⁻¹ = A u := by
      simpa only [_root_.mul_inv_rev, inv_inv, ← mul_assoc] using congrArg (·⁻¹) hS
    have h1 : R * A u * R⁻¹ = A u := by
      calc R * A u * R⁻¹ = S * (tV⁻¹ * A u * tV) * S⁻¹ := by rw [hR]; group
        _ = A u := by rw [htinv, h2]
    exact mul_inv_eq_iff_eq_mul.1 h1
  have hMA : Commute M (Amat u) := by
    apply ρ_injective
    rw [map_mul, map_mul, hM]
    exact congrArg Units.val hRA.eq
  obtain ⟨α, β, hαβ⟩ := commutant u hu0 hu1 hu2 M hMA
  have hdet : IsUnit (α • (1 : Mat F) + β • Amat u).det := by
    rw [← hαβ, ← isUnit_ρ_iff, hM]; exact R.isUnit
  obtain ⟨a, ha, j, i, hpen⟩ := unit_pencil u hu0 hu1 α β hdet
  -- hence `S = a z^j A^i t`
  set m : V F := ι (C a * T j) with hm
  have hRval : R.val = mulV m * (A u ^ i : (EndV F)ˣ).val := by
    rw [← hM, hαβ, hpen, ← smul_one_mul, map_mul, ρ_scalar]
    simp only [A, ← map_zpow]
    rfl
  have hSval : S.val = mulV m * (A u ^ i * tV : (EndV F)ˣ).val := by
    have : S = R * tV := by rw [hR]; group
    conv_lhs => rw [this]
    rw [Units.val_mul, hRval, Units.val_mul, mul_assoc]
  have hmA : Commute (mulV m) (A u ^ i : (EndV F)ˣ).val := by
    have : (A u ^ i : (EndV F)ˣ).val = ρ (↑(Aunit u ^ i) : Mat F) := by
      simp only [A, ← map_zpow]; rfl
    rw [this, hm, ← ρ_scalar]
    exact ((Commute.one_left _).smul_left _).map ρ
  have hmt : Commute (mulV m) (tV : (EndV F)ˣ).val :=
    LinearMap.ext fun f => by
      change m * (tV : (EndV F)ˣ).val f = (tV : (EndV F)ˣ).val (m * f)
      rw [tV_apply, tV_apply]; ring
  have htA : SemiconjBy (tV : (EndV F)ˣ) (A u ^ i) (A u ^ (-i)) := by
    have h1 : SemiconjBy (tV : (EndV F)ˣ) (A u) (A u)⁻¹ := by
      unfold SemiconjBy; rw [← t_A_t_inv u]; group
    simpa only [_root_.inv_zpow'] using h1.zpow_right i
  have hsq : (A u ^ i * tV) * (A u ^ i * tV) = tV ^ 2 := by
    calc (A u ^ i * tV) * (A u ^ i * tV)
        = A u ^ i * (tV * A u ^ i) * tV := by group
      _ = A u ^ i * (A u ^ (-i) * tV) * tV := by rw [htA.eq]
      _ = tV ^ 2 := by rw [sq]; group
  intro hS2
  have hS2' : S.val * S.val = 1 := by rw [← Units.val_mul, ← sq, hS2, Units.val_one]
  have hcomm : Commute (A u ^ i * tV : (EndV F)ˣ).val (mulV m) := by
    rw [Units.val_mul]; exact (hmA.symm).mul_left hmt.symm
  have key : mulV (m * m) * (tV ^ 2 : (EndV F)ˣ).val = 1 := by
    rw [← hS2', hSval, hcomm.mul_mul_mul_comm, ← Units.val_mul, hsq]
    exact congrArg (· * _) (map_mul (Algebra.lmul F (V F)) m m)
  -- evaluate at `1`: `a² t^(4j+2) = 1`, impossible as `4j+2 ≠ 0`
  have h3 : m * m * (T 1 * T 1) = 1 := by
    have := LinearMap.congr_fun key 1
    simp only [sq, Units.val_mul, mul_apply_eq_comp, tV_apply, mul_one] at this
    exact this
  have h4 : m = C a * T (2 * j) := ι_C_mul_T a j
  have h5 : (C (a * a) * T (4 * j + 2) : V F) = 1 := by
    rw [← h3, h4, map_mul, show (4 * j + 2 : ℤ) = 2 * j + 2 * j + (1 + 1) by ring]
    simp only [T_add]
    ring
  have h6 := congrArg LaurentPolynomial.degree h5
  rw [degree_C_mul_T _ _ (mul_ne_zero ha ha), ← T_zero, degree_T] at h6
  have h7 : (4 * j + 2 : ℤ) = 0 := by exact_mod_cast h6
  omega

theorem exists_admissible (hF : 4 ≤ ENat.card F) : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by sorry

/-- **Theorem 1.1** -/
theorem theorem_1_1 (hF : 4 ≤ ENat.card F) :
    ∃ A₀ P : GLcf F,
      IsUnitriangular A₀.val ∧ IsLower P.val ∧
      P * A₀ * P⁻¹ = A₀⁻¹ ∧
      ¬ IsProdTwoInvolutions A₀ ∧
      IsPeriodic4 A₀.val ∧ IsPeriodic4 P.val := by
  obtain ⟨u, hu0, hu1, hu2⟩ := exists_admissible hF
  set f := toCF (eBasis u hu0 hu1) with hf
  refine ⟨f (A u), f tV, A_unitriangular u hu0 hu1, t_lower u hu0 hu1, ?_, ?_,
    A_periodic u hu0 hu1, t_periodic u hu0 hu1⟩
  · rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, t_A_t_inv]
  · rintro ⟨a, b, ha, hb, hab⟩
    set S₁ := f.symm a
    set S₂ := f.symm b
    have h1 : S₁ ^ 2 = 1 := by rw [← map_pow, ha, map_one]
    have h2 : S₂ ^ 2 = 1 := by rw [← map_pow, hb, map_one]
    have hA : A u = S₁ * S₂ := by rw [← map_mul, ← hab, f.symm_apply_apply]
    have i1 : S₁⁻¹ = S₁ := inv_eq_of_mul_eq_one_left (by rw [← sq, h1])
    have i2 : S₂⁻¹ = S₂ := inv_eq_of_mul_eq_one_left (by rw [← sq, h2])
    refine conjugator_sq_ne_one u hu0 hu1 hu2 S₁ ?_ h1
    rw [hA, _root_.mul_inv_rev, i1, i2, ← mul_assoc, ← sq, h1, one_mul]

end Reversible

#print axioms Reversible.theorem_1_1
