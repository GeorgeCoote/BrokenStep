import Mathlib

/-!
# Theorem 1.1: a lower unitriangular matrix conjugate to its inverse,
# but not a product of two involutions

`sorry` marks the work still to be done.  No axioms are declared.
Indices start at 0 here (the paper starts at 1).
-/

open LaurentPolynomial
open scoped Polynomial

namespace Reversible

variable (F : Type*) [Field F]

/-! ## 0. The statement (independent of the construction) -/

/-- The algebra of column-finite `ℕ × ℕ` matrices over `F`. -/
abbrev CFEnd := Module.End F (ℕ →₀ F)

/-- The `(i, j)` entry: the `i`-th coordinate of the image of the `j`-th basis vector. -/
noncomputable def entry (φ : CFEnd F) (i j : ℕ) : F := φ (Finsupp.single j 1) i

def IsLowerTriangular (φ : CFEnd F) : Prop := ∀ i j, i < j → entry F φ i j = 0

def IsLowerUnitriangular (φ : CFEnd F) : Prop :=
  IsLowerTriangular F φ ∧ ∀ i, entry F φ i i = 1

def IsPeriodic (n : ℕ) (φ : CFEnd F) : Prop := ∀ i j, entry F φ (i + n) (j + n) = entry F φ i j

def IsProductOfTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

def MainStatement : Prop :=
  ∃ A P : (CFEnd F)ˣ,
    IsLowerUnitriangular F A.val ∧ IsLowerTriangular F P.val ∧
    P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProductOfTwoInvolutions A ∧
    IsPeriodic F 4 A.val ∧ IsPeriodic F 4 P.val

/-! ## 1. Rings, elements, maps (paper §3) -/

/-- `Λ = F[z, z⁻¹]`; here `z` is `T 1`. -/
abbrev Lam := F[T;T⁻¹]

/-- `V = Λ[t]/(t² - z)`, a copy of `F[t, t⁻¹]`, free over `Λ` on `1, t`. -/
abbrev V := QuadraticAlgebra (Lam F) (T 1) 0

noncomputable abbrev basisV : Module.Basis (Fin 2) (Lam F) (V F) :=
  QuadraticAlgebra.basis (T 1 : Lam F) 0

/-- The hypotheses on the parameter `u`. -/
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

theorem exists_admissible (hF : (4 : ℕ∞) ≤ ENat.card F) : ∃ u : F, Admissible F u := by
  sorry

variable {F}
variable (u : F)

noncomputable def p : Lam F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
noncomputable def r : Lam F := C (u - 1) + C (u ^ 2) * T 1
noncomputable def s : Lam F := 1 - C (u ^ 2) * T 1
noncomputable def w : Lam F := C (u ^ 2) * T 1 - C ((u - 1) ^ 2)
noncomputable def q : Lam F := 2 + T 1 * w u
def c : F := -(u - 1) / u

noncomputable def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![p u, -(T 1) * r u; r u, s u]
noncomputable def AmatInv : Matrix (Fin 2) (Fin 2) (Lam F) := !![s u, T 1 * r u; -r u, p u]

/-- Lemma 3.1(a). -/
theorem det_Amat : (Amat u).det = 1 := by sorry
theorem p_add_s : p u + s u = q u := by sorry
theorem Amat_mul_inv : Amat u * AmatInv u = 1 := by sorry
theorem AmatInv_mul : AmatInv u * Amat u = 1 := by sorry

noncomputable def AmatU : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ :=
  ⟨Amat u, AmatInv u, Amat_mul_inv u, AmatInv_mul u⟩

/-- The automorphism `A`, as a `Λ`-linear equivalence. -/
noncomputable def A : V F ≃ₗ[Lam F] V F :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin (basisV F) (basisV F) (Amat u))
    (Matrix.toLin (basisV F) (basisV F) (AmatInv u))
    (by rw [← Matrix.toLin_mul, Amat_mul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, AmatInv_mul, Matrix.toLin_one])

/-- The element `t`. -/
noncomputable def t : V F := ⟨0, 1⟩

theorem t_sq : (t : V F) * t = algebraMap (Lam F) (V F) (T 1) := by sorry

noncomputable def tUnit : (V F)ˣ :=
  ⟨t, ⟨0, T (-1)⟩, by sorry, by sorry⟩

/-- Multiplication by `t`. -/
noncomputable def P : V F ≃ₗ[Lam F] V F :=
  LinearEquiv.ofLinearMap
    (LinearMap.mulLeft (Lam F) (tUnit.val : V F))
    (LinearMap.mulLeft (Lam F) (tUnit.inv : V F))
    (by ext1 v; simp [← mul_assoc])
    (by ext1 v; simp [← mul_assoc])

/-- Lemma 3.1(b). -/
theorem A_add_A_symm (v : V F) : A u v + (A u).symm v = q u • v := by sorry

theorem A_sub_one_sq (v : V F) :
    A u (A u v - v) - (A u v - v) = (T 1 * w u) • A u v := by sorry

/-- Lemma 3.1(c). -/
theorem P_A_conj : P * A u * P⁻¹ = (A u)⁻¹ := by sorry

/-! ## 2. The triangular basis (paper §2, §4) -/

/-- Lemma 2.1, for an arbitrary filtration. -/
theorem lemma_2_1 {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (X : ℕ → Submodule K M) (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → M) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) :
    LinearIndependent K e ∧
      (Submodule.span K (Set.range e) = ⊤ → ∀ n, X n = Submodule.span K (e '' Set.Ici n)) := by
  sorry

/-- `Wₙ = (A - 1)ⁿ V`. -/
noncomputable def W (n : ℕ) : Submodule (Lam F) (V F) :=
  LinearMap.range (((A u).toLinearMap - 1) ^ n)

/-- Lemma 4.1. -/
theorem mem_W_even (k : ℕ) (v : V F) :
    v ∈ W u (2 * k) ↔ algebraMap (Lam F) (V F) (w u) ^ k ∣ v := by sorry

theorem mem_W_odd (k : ℕ) (v : V F) :
    v ∈ W u (2 * k + 1) ↔
      algebraMap (Lam F) (V F) (w u) ^ k * (t - algebraMap (Lam F) (V F) (C (c u))) ∣ v := by sorry

/-- `t - c` and `t + c` are not units (use the norm `c² - z`). -/
theorem not_isUnit_t_sub (hu : Admissible F u) (a : F) (ha : a ^ 2 = c u ^ 2) :
    ¬ IsUnit (t - algebraMap (Lam F) (V F) (C a)) := by sorry

/-- `h = t - c² t⁻¹`. -/
noncomputable def h : V F := ⟨0, 1 - C (c u ^ 2) * T (-1)⟩

/-- `e_{2k} = h^k`, `e_{2k+1} = h^k (t - c)`. -/
noncomputable def e (n : ℕ) : V F :=
  h u ^ (n / 2) * (if Even n then 1 else t - algebraMap (Lam F) (V F) (C (c u)))

/-- Formulas (4.3). -/
theorem t_mul_e_even (k : ℕ) : t * e u (2 * k) = C (c u) • e u (2 * k) + e u (2 * k + 1) := by sorry

theorem t_mul_e_odd (hu : Admissible F u) (k : ℕ) :
    t * e u (2 * k + 1) =
      -(C (c u) • e u (2 * k + 1)) + C (c u) • e u (2 * k + 2) + e u (2 * k + 3) := by sorry

noncomputable def hsq : Lam F := T (-1) * (T 1 - C (c u ^ 2)) ^ 2

theorem h_sq : h u ^ 2 = algebraMap (Lam F) (V F) (hsq u) := by sorry

theorem hsq_smul_e (n : ℕ) : hsq u • e u n = e u (n + 4) := by sorry

/-- Proposition 4.2: basis and filtration. -/
theorem linearIndependent_e (hu : Admissible F u) : LinearIndependent F (e u) := by sorry

theorem span_e (hu : Admissible F u) : Submodule.span F (Set.range (e u)) = ⊤ := by sorry

noncomputable def eBasis (hu : Admissible F u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (linearIndependent_e u hu) (span_e u hu).ge

theorem W_eq_span (hu : Admissible F u) (n : ℕ) :
    (W u n).restrictScalars F = Submodule.span F (e u '' Set.Ici n) := by sorry

/-! ## 3. Linearity of conjugating maps (paper §5)

**The paper's proof of Lemma 5.1 has a gap.**  It sets `D g = S g - g S` and uses
`D g = g' · D z`.  But `D` takes values in `End_F V`, where left and right multiplication by
`z` differ, so only `D (z²) = D z ∘ z + z ∘ D z` holds.  The formula is false for general `S`: -/

theorem paper_derivation_formula_fails :
    ∃ S : Lam F →ₗ[F] Lam F,
      let D : Lam F → Lam F → Lam F := fun g x => S (g * x) - g * S x
      D (T 2) 1 ≠ 2 * T 1 * D (T 1) 1 := by
  let S : Lam F →ₗ[F] Lam F :=
    { toFun := fun g => C (g.coeff 0)
      map_add' := by simp
      map_smul' := by
        intro a g
        change C ((a • g).coeff 0) = a • C (g.coeff 0)
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_C_mul, smul_eq_mul, map_mul] }
  have hT : ∀ n : ℤ, n ≠ 0 → S (T n) = 0 := by
    intro n hn
    change C ((AddMonoidAlgebra.single n (1 : F)).coeff 0) = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hn.symm, map_zero]
  have h1 : S 1 = 1 := by
    change C ((AddMonoidAlgebra.single (0 : ℤ) (1 : F)).coeff 0) = 1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_one]
  refine ⟨S, ?_⟩
  intro D hD
  simp only [D, mul_one, h1, hT 2 (by norm_num), hT 1 one_ne_zero, zero_sub] at hD
  have h2 : (T 2 : Lam F) = T 1 * T 1 := by rw [← T_add]; norm_num
  have h3 : (T 2 : Lam F) = 0 := by rw [h2] at hD ⊢; linear_combination hD
  exact (isUnit_T (R := F) 2).ne_zero h3

/-! ### Replacement argument (complete)

With `y = q - 2 = z w`, the ring `F[y]` is `y`-adically dense in `Λ`, and `⋂ yⁿΛ = 0`.
So every `F`-linear endomorphism of `Λ` commuting with `y` is multiplication by an element. -/

noncomputable def y : Lam F := T 1 * w u

theorem c_ne_zero (hu : Admissible F u) : c u ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hu.ne_one)) hu.ne_zero

/-- `z - c²` divides `a - a(c²)`. -/
theorem dvd_sub_eval (x : Fˣ) (a : Lam F) :
    (T 1 - C (x : F)) ∣ a - C (eval₂ (RingHom.id F) x a) := by
  set I : Ideal (Lam F) := Ideal.span {T 1 - C (x : F)}
  have key : (Ideal.Quotient.mk I).comp (C.comp (eval₂ (RingHom.id F) x))
      = Ideal.Quotient.mk I := by
    have hT : Ideal.Quotient.mk I (T 1) = Ideal.Quotient.mk I (C (x : F)) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
    have h1 : (T 1 : Lam F) * T (-1) = 1 := by rw [← T_add]; simp
    have h2 : (C (x : F) : Lam F) * C ((x⁻¹ : Fˣ) : F) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hT' : Ideal.Quotient.mk I (T (-1)) = Ideal.Quotient.mk I (C ((x⁻¹ : Fˣ) : F)) := by
      have e1 := congrArg (Ideal.Quotient.mk I) h1
      have e2 := congrArg (Ideal.Quotient.mk I) h2
      rw [map_mul, map_one, hT] at e1
      rw [map_mul, map_one] at e2
      exact (left_inv_eq_right_inv (by rw [mul_comm]; exact e2) e1).symm
    have hC : ∀ b : F, eval₂ (RingHom.id F) x (C b) = b := fun b => by simp
    have hev1 : eval₂ (RingHom.id F) x (T 1) = (x : F) := by simp [eval₂_T]
    have hev2 : eval₂ (RingHom.id F) x (T (-1)) = ((x⁻¹ : Fˣ) : F) := by simp [eval₂_T]
    have hpow : ∀ n : ℕ, (T (n : ℤ) : Lam F) = T 1 ^ n := fun n => by simp [T_pow]
    have hneg : ∀ n : ℕ, (T (-(n : ℤ)) : Lam F) = T (-1) ^ n := fun n => by simp [T_pow]
    refine RingHom.ext fun f => ?_
    induction f using LaurentPolynomial.induction_on with
    | h_C a => simp only [RingHom.comp_apply, hC]
    | h_add hf hg => simp only [map_add, hf, hg]
    | h_C_mul_T n a _ =>
      have : (T ((n : ℤ) + 1) : Lam F) = T 1 ^ (n + 1) := by exact_mod_cast hpow (n + 1)
      simp only [this, RingHom.comp_apply, map_mul, map_pow, hC, hev1, hT]
    | h_C_mul_T_Z n a _ =>
      have : (T (-(n : ℤ) - 1) : Lam F) = T (-1) ^ (n + 1) := by
        rw [← hneg]; congr 1; push_cast; ring
      simp only [this, RingHom.comp_apply, map_mul, map_pow, hC, hev2, hT']
  rw [← Ideal.mem_span_singleton]
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun key a).symm

theorem y_eq (hu : Admissible F u) : y u = (T 1 * C (u ^ 2)) * (T 1 - C (c u ^ 2)) := by
  have h0 := hu.ne_zero
  have : (u - 1) ^ 2 = u ^ 2 * c u ^ 2 := by unfold c; field_simp
  unfold y w
  rw [this, map_mul]; ring

theorem isUnit_cofactor (hu : Admissible F u) : IsUnit (T 1 * C (u ^ 2) : Lam F) :=
  (isUnit_T 1).mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hu.ne_zero)).map C)

theorem approx (hu : Admissible F u) (g : Lam F) (n : ℕ) :
    ∃ π : F[X], y u ^ n ∣ g - Polynomial.aeval (y u) π := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨π, a, ha⟩ := ih
    let x : Fˣ := Units.mk0 (c u ^ 2) (pow_ne_zero 2 (c_ne_zero u hu))
    have hy : y u ∣ a - C (eval₂ (RingHom.id F) x a) := by
      rw [y_eq u hu, (isUnit_cofactor u hu).mul_left_dvd]
      exact dvd_sub_eval x a
    refine ⟨π + Polynomial.monomial n (eval₂ (RingHom.id F) x a), ?_⟩
    obtain ⟨b, hb⟩ := hy
    refine ⟨b, ?_⟩
    rw [map_add, Polynomial.aeval_monomial, ← C_eq_algebraMap, pow_succ]
    linear_combination ha + (y u) ^ n * hb

theorem separated (hu : Admissible F u) (g : Lam F) (hg : ∀ n, y u ^ n ∣ g) : g = 0 := by
  have : IsNoetherianRing (Lam F) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : F[X])) (Lam F) inferInstance
  have htop : Ideal.span {y u} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hunit
    let x : Fˣ := Units.mk0 (c u ^ 2) (pow_ne_zero 2 (c_ne_zero u hu))
    have h0 : eval₂ (RingHom.id F) x (y u) = 0 := by
      rw [y_eq u hu, map_mul, map_sub, eval₂_C]
      simp [eval₂_T, x]
    exact not_isUnit_zero (h0 ▸ hunit.map (eval₂ (RingHom.id F) x))
  have hmem : g ∈ ⨅ n, Ideal.span {y u} ^ n := by
    simp only [Ideal.mem_iInf, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hg
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ htop, Ideal.mem_bot] at hmem

theorem end_commuting_with_y (hu : Admissible F u) (f : Lam F →ₗ[F] Lam F)
    (hf : ∀ g, f (y u * g) = y u * f g) (g : Lam F) : f g = g * f 1 := by
  have hpow : ∀ (n : ℕ) g, f (y u ^ n * g) = y u ^ n * f g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro g; rw [pow_succ, mul_assoc, ih, hf, ← mul_assoc]
  have hpoly : ∀ π : F[X], f (Polynomial.aeval (y u) π) = Polynomial.aeval (y u) π * f 1 := by
    intro π
    induction π using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_mul]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, smul_mul_assoc]
      congr 1
      simpa using hpow n 1
  refine sub_eq_zero.mp (separated u hu _ fun n => ?_)
  obtain ⟨π, d, hd⟩ := approx u hu g n
  have hg : g = Polynomial.aeval (y u) π + y u ^ n * d := by linear_combination hd
  refine ⟨f d - d * f 1, ?_⟩
  rw [hg, map_add, hpoly, hpow]; ring

/-- Stronger than Lemma 5.1: commuting with `q` already forces `Λ`-linearity. -/
theorem linear_of_commute_q (hu : Admissible F u) (S : V F →ₗ[F] V F)
    (hS : ∀ v, S (q u • v) = q u • S v) (g : Lam F) (v : V F) : S (g • v) = g • S v := by
  have hy : ∀ v, S (y u • v) = y u • S v := by
    intro v
    have : y u = q u - 2 := by unfold y q; ring
    rw [this, sub_smul, sub_smul, map_sub, hS, two_smul, two_smul, map_add]
  -- the matrix entry `Λ → Λ` of `S` from coordinate `j` to coordinate `i`
  have key : ∀ (i j : Fin 2) (g : Lam F),
      (basisV F).repr (S (g • basisV F j)) i = g * (basisV F).repr (S (basisV F j)) i := by
    intro i j g
    let f : Lam F →ₗ[F] Lam F :=
      (((basisV F).coord i).restrictScalars F) ∘ₗ S ∘ₗ
        ((LinearMap.toSpanSingleton (Lam F) (V F) (basisV F j)).restrictScalars F)
    have := end_commuting_with_y u hu f (fun a => by
      change (basisV F).repr (S ((y u * a) • basisV F j)) i
        = y u * (basisV F).repr (S (a • basisV F j)) i
      rw [mul_smul, hy, map_smul, smul_apply, smul_eq_mul]) g
    simpa [f] using this
  have hb : ∀ (j : Fin 2) (g : Lam F), S (g • basisV F j) = g • S (basisV F j) := by
    intro j g
    refine (basisV F).repr.injective (Finsupp.ext fun i => ?_)
    rw [(basisV F).repr.map_smul, smul_apply, smul_eq_mul]
    exact key i j g
  have hdec : ∀ (a : Lam F) (v : V F),
      S (a • v) = ∑ j, (a * (basisV F).repr v j) • S (basisV F j) := by
    intro a v
    conv_lhs => rw [← (basisV F).sum_repr v]
    simp only [Finset.smul_sum, smul_smul, map_sum, hb]
  have h1 := hdec 1 v
  simp only [one_smul, one_mul] at h1
  rw [hdec, h1, Finset.smul_sum]
  simp only [smul_smul]

/-- Lemma 5.1. -/
theorem lemma_5_1 (hu : Admissible F u) (S : V F →ₗ[F] V F)
    (hS : ∀ v, S (A u v) = (A u).symm (S v)) (g : Lam F) (v : V F) : S (g • v) = g • S v := by
  refine linear_of_commute_q u hu S (fun v => ?_) g v
  have h2 : S ((A u).symm v) = A u (S v) := by
    have := hS ((A u).symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, LinearEquiv.apply_symm_apply]
  rw [← A_add_A_symm, ← A_add_A_symm, map_add, hS, h2, add_comm]

/-! ## 4. Matrices over `Λ` (paper §6) -/

/-- Lowest exponent; `⊤` for `0`.  (The highest exponent is `LaurentPolynomial.degree`.) -/
noncomputable def ord (g : Lam F) : WithTop ℤ := g.coeff.support.min

theorem ord_mul (a b : Lam F) : ord (a * b) = ord a + ord b := by sorry

theorem degree_mul (a b : Lam F) : (a * b).degree = a.degree + b.degree := by sorry

theorem isUnit_Lam_iff (g : Lam F) : IsUnit g ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ g = C l * T n := by
  sorry

theorem lemma_6_1 (hu : Admissible F u) (M : Matrix (Fin 2) (Fin 2) (Lam F))
    (hM : M * Amat u = Amat u * M) : ∃ α β : Lam F, M = α • 1 + β • Amat u := by sorry

/-- Formula (6.1). -/
theorem det_pencil (α β : Lam F) :
    (α • 1 + β • Amat u).det = α ^ 2 + q u * α * β + β ^ 2 := by sorry

theorem lemma_6_2 (hu : Admissible F u) (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (2 • ord (α + β)) (2 • ord β + 1) := by sorry

/-- The descent in Proposition 6.3, isolated as a statement about sequences. -/
theorem no_odd_solution (hu : Admissible F u) (β : ℤ → Lam F)
    (hrec : ∀ i, β (i + 1) + β (i - 1) = q u * β i)
    (hnorm : ∀ i, (β i ^ 2 - β (i - 1) * β (i + 1)).degree ≤ 1)
    (hne : ∀ i, β i ≠ 0) (hord : ∀ i, 0 ≤ ord (β i)) : False := by sorry

theorem prop_6_3 (hu : Admissible F u) (α β : Lam F)
    (hdet : IsUnit (α • 1 + β • Amat u).det) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      α • 1 + β • Amat u
        = (C l * T j) • ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix _ _ _) := by
  sorry

/-! ## 5. Conclusion (paper §7) -/

theorem toMatrix_A_zpow (i : ℤ) :
    LinearMap.toMatrix (basisV F) (basisV F) (A u ^ i).toLinearMap
      = ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix _ _ _) := by sorry

/-- The first half of Proposition 7.1, after Lemma 5.1 has made `S` `Λ`-linear. -/
theorem classify (hu : Admissible F u) (S : V F ≃ₗ[Lam F] V F) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧ ∀ v, S v = (C l * T j) • (A u ^ i) (P v) := by
  have h1 : S * (A u)⁻¹ * S⁻¹ = A u := by
    simpa [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) hS
  have h2 : P⁻¹ * A u * P = (A u)⁻¹ := by
    have h3 : P * (A u)⁻¹ * P⁻¹ = A u := by
      simpa [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) (P_A_conj u)
    calc P⁻¹ * A u * P = P⁻¹ * (P * (A u)⁻¹ * P⁻¹) * P := by rw [h3]
      _ = (A u)⁻¹ := by group
  have hcomm : (S * P⁻¹) * A u = A u * (S * P⁻¹) :=
    calc (S * P⁻¹) * A u = S * (P⁻¹ * A u * P) * P⁻¹ := by group
      _ = (S * (A u)⁻¹ * S⁻¹) * (S * P⁻¹) := by rw [h2]; group
      _ = A u * (S * P⁻¹) := by rw [h1]
  let mat : (V F ≃ₗ[Lam F] V F) → Matrix (Fin 2) (Fin 2) (Lam F) :=
    fun f => LinearMap.toMatrix (basisV F) (basisV F) f.toLinearMap
  have mat_mul : ∀ f g, mat (f * g) = mat f * mat g := fun f g =>
    LinearMap.toMatrix_comp (basisV F) (basisV F) (basisV F) f.toLinearMap g.toLinearMap
  have mat_one : mat 1 = 1 := LinearMap.toMatrix_id (basisV F)
  have mat_A : mat (A u) = Amat u := LinearMap.toMatrix_toLin _ _ _
  have hM : mat (S * P⁻¹) * Amat u = Amat u * mat (S * P⁻¹) := by
    rw [← mat_A, ← mat_mul, ← mat_mul, hcomm]
  obtain ⟨α, β, hab⟩ := lemma_6_1 u hu _ hM
  have hdet : IsUnit (α • 1 + β • Amat u).det := by
    rw [← hab]
    refine Matrix.isUnit_det_of_right_inverse (B := mat (P * S⁻¹)) ?_
    rw [← mat_mul, ← mat_one]; congr 1; group
  obtain ⟨l, j, i, hl, hT⟩ := prop_6_3 u hu α β hdet
  have hlin : (S * P⁻¹).toLinearMap = (C l * T j : Lam F) • (A u ^ i).toLinearMap := by
    apply (LinearMap.toMatrix (basisV F) (basisV F)).injective
    rw [map_smul, toMatrix_A_zpow, ← hT, ← hab]
  refine ⟨l, j, i, hl, fun v => ?_⟩
  have h4 : (S * P⁻¹ : V F ≃ₗ[Lam F] V F) (P v) = S v := by
    change S (P.symm (P v)) = S v
    rw [LinearEquiv.symm_apply_apply]
  rw [← h4]
  exact LinearMap.congr_fun hlin (P v)

theorem P_P (v : V F) : P (P v) = (T 1 : Lam F) • v := by sorry

theorem prop_7_1 (hu : Admissible F u) (S : V F ≃ₗ[F] V F)
    (hS : ∀ v, S (A u v) = (A u).symm (S v)) : ¬ ∀ v, S (S v) = v := by
  intro hinv
  let S' : V F ≃ₗ[Lam F] V F :=
    { S with map_smul' := lemma_5_1 u hu S.toLinearMap hS }
  have hS' : S' * A u * S'⁻¹ = (A u)⁻¹ := by
    refine mul_inv_eq_of_eq_mul (LinearEquiv.ext fun v => ?_)
    exact hS v
  obtain ⟨l, j, i, hl, hform⟩ := classify u hu S' hS'
  -- `S² = λ² z^(2j+1)`
  have hsq : ∀ v, S' (S' v) = (C (l ^ 2) * T (2 * j + 1) : Lam F) • v := by
    have hPA : P * A u ^ i = (A u ^ i)⁻¹ * P := by
      have h1 := conj_zpow (i := i) (a := P) (b := A u)
      rw [P_A_conj, inv_zpow] at h1
      rw [h1]; group
    intro v
    have h2 : P ((A u ^ i) (P v)) = (A u ^ i)⁻¹ (P (P v)) := LinearEquiv.congr_fun hPA (P v)
    rw [hform, hform, map_smul, map_smul, h2]
    have h3 : ∀ x, (A u ^ i) ((A u ^ i)⁻¹ x) = x := fun x =>
      LinearEquiv.congr_fun (mul_inv_cancel (A u ^ i)) x
    rw [h3, P_P, smul_smul, smul_smul]
    congr 1
    rw [map_pow, show (2 * j + 1 : ℤ) = j + j + 1 by ring, T_add, T_add]; ring
  have h1 : (C (l ^ 2) * T (2 * j + 1) : Lam F) = 1 := by
    have := (hsq 1).symm.trans (hinv 1)
    have := congrArg QuadraticAlgebra.re this
    simpa [QuadraticAlgebra.re_one] using this
  have h2 := congrArg (fun f : Lam F => f.coeff 0) h1
  have h3 : (2 * j + 1 : ℤ) ≠ 0 := by omega
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h3.symm,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
  exact zero_ne_one h2

/-! ## 6. Transport to matrices (proof of Theorem 1.1) -/

/-- Automorphisms of `V` as invertible column-finite matrices in the basis `b`. -/
noncomputable def toMat (b : Module.Basis ℕ F (V F)) : (V F ≃ₗ[F] V F) ≃* (CFEnd F)ˣ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv F (V F)).symm.trans
    (Units.mapEquiv b.repr.conjRingEquiv.toMulEquiv)

theorem entry_toMat (b : Module.Basis ℕ F (V F)) (f : V F ≃ₗ[F] V F) (i j : ℕ) :
    entry F (toMat b f).val i j = b.repr (f (b j)) i := by sorry

noncomputable def AF : V F ≃ₗ[F] V F := (A u).restrictScalars F
noncomputable def PF : V F ≃ₗ[F] V F := (P (F := F)).restrictScalars F

theorem unitriangular_A (hu : Admissible F u) :
    IsLowerUnitriangular F (toMat (eBasis u hu) (AF u)).val := by sorry

theorem triangular_P (hu : Admissible F u) :
    IsLowerTriangular F (toMat (eBasis u hu) PF).val := by sorry

/-- Periodicity for any `f` commuting with multiplication by `h²`. -/
theorem periodic_of_linear (hu : Admissible F u) (f : V F ≃ₗ[Lam F] V F) :
    IsPeriodic F 4 (toMat (eBasis u hu) (f.restrictScalars F)).val := by sorry

theorem theorem_1_1 (F : Type*) [Field F] (hF : (4 : ℕ∞) ≤ ENat.card F) : MainStatement F := by
  obtain ⟨u, hu⟩ := exists_admissible F hF
  set Φ := toMat (eBasis u hu) with hΦ
  have hconj : PF * AF u * PF⁻¹ = (AF u)⁻¹ :=
    LinearEquiv.ext fun v => LinearEquiv.congr_fun (P_A_conj u) v
  refine ⟨Φ (AF u), Φ PF, unitriangular_A u hu, triangular_P u hu, ?_, ?_,
    periodic_of_linear u hu (A u), periodic_of_linear u hu P⟩
  · rw [← map_inv, ← map_mul, ← map_mul, hconj, map_inv]
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨S₁, rfl⟩ := Φ.surjective a
    obtain ⟨S₂, rfl⟩ := Φ.surjective b
    rw [← map_pow, map_eq_one_iff Φ Φ.injective] at ha hb
    rw [← map_mul] at hab
    replace hab := Φ.injective hab
    have h1 : S₁ * S₁ = 1 := by rw [← pow_two, ha]
    have h2 : S₂ * S₂ = 1 := by rw [← pow_two, hb]
    have key : S₁ * AF u = (AF u)⁻¹ * S₁ := by
      rw [hab, mul_inv_rev, inv_eq_of_mul_eq_one_right h1, inv_eq_of_mul_eq_one_right h2,
        ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
    refine prop_7_1 u hu S₁ (fun v => LinearEquiv.congr_fun key v) (fun v => ?_)
    exact LinearEquiv.congr_fun h1 v

#print axioms end_commuting_with_y
#print axioms linear_of_commute_q
#print axioms paper_derivation_formula_fails

end Reversible
