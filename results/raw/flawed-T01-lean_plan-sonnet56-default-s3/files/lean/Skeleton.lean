import Mathlib

/-!
# Skeleton for Theorem 1.1
"A lower triangular matrix that is similar to its inverse but is not a product of
two involutions".  Indices are 0-based: paper's `e_{n+1}` is `e n` here.
-/

open LaurentPolynomial Matrix

namespace TwoInvolutions

noncomputable section

variable {F : Type*} [Field F]

/-! ## 0. Statement-level definitions (to be audited by a human) -/

/-- Invertible column-finite `ℕ × ℕ` matrices: automorphisms of `ℕ →₀ F`. -/
abbrev GLcf (F : Type*) [Field F] := LinearMap.GeneralLinearGroup F (ℕ →₀ F)

/-- The `(i, j)` matrix entry. -/
def entry (g : GLcf F) (i j : ℕ) : F := (g : Module.End F (ℕ →₀ F)) (Finsupp.single j 1) i

def IsLowerTriangular (g : GLcf F) : Prop := ∀ i j, i < j → entry g i j = 0

/-- Membership in `LT(F)`. -/
def IsLowerUnitriangular (g : GLcf F) : Prop := IsLowerTriangular g ∧ ∀ i, entry g i i = 1

def IsPeriodic4 (g : GLcf F) : Prop := ∀ i j, entry g (i + 4) (j + 4) = entry g i j

def IsProductOfTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-! ## 1. Section 2: filtrations -/

/-- Lemma 2.1. -/
theorem lemma_2_1 {W : Type*} [AddCommGroup W] [Module F W]
    (X : ℕ → Submodule F W) (hX0 : X 0 = ⊤) (hX : Antitone X) (e : ℕ → W)
    (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ →
        ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := by
  sorry

/-! ## 2. The rings `Λ = F[z^±]`, `V = F[t^±]` and matrices over `Λ`

`Λ` and `V` are both `LaurentPolynomial F`; `ι` sends `z` to `t²`.  We deliberately do
NOT make `V` a `Λ`-algebra by an instance (it would clash with `Algebra.id`). -/

abbrev Lp (F : Type*) [Field F] := LaurentPolynomial F

/-- `z ↦ t²`. -/
def ι : Lp F →ₐ[F] Lp F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

theorem ι_T (n : ℤ) : ι (T n : Lp F) = T (2 * n) := by
  show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

/-- `V` is free over `Λ` on `1, t`. -/
def split : (Fin 2 → Lp F) ≃ₗ[F] Lp F :=
  LinearEquiv.ofBijective
    ((ι.toLinearMap ∘ₗ LinearMap.proj 0) +
      (LinearMap.mulLeft F (T 1) ∘ₗ ι.toLinearMap ∘ₗ LinearMap.proj 1))
    (by sorry)

/-- Forget `Λ`-linearity. -/
def restr : Module.End (Lp F) (Fin 2 → Lp F) →ₐ[F] Module.End F (Fin 2 → Lp F) :=
  AlgHom.ofLinearMap
    { toFun := fun f => f.restrictScalars F
      map_add' := fun _ _ => rfl
      map_smul' := fun a f => by
        refine LinearMap.ext fun v => ?_
        rfl }
    rfl (fun _ _ => rfl)

/-- A `2 × 2` matrix over `Λ`, viewed as an `F`-linear endomorphism of `V`. -/
def act : Matrix (Fin 2) (Fin 2) (Lp F) →ₐ[F] Module.End F (Lp F) :=
  (split.conjAlgEquiv F).toAlgHom.comp
    (restr.comp ((Matrix.toLinAlgEquiv' (R := Lp F) (n := Fin 2)).toAlgHom.restrictScalars F))

/-- Multiplication by an element of `V`. -/
abbrev mul (g : Lp F) : Module.End F (Lp F) := Algebra.lmul F (Lp F) g

theorem act_injective : Function.Injective (act (F := F)) := by sorry

theorem act_scalar (g : Lp F) : act (g • (1 : Matrix (Fin 2) (Fin 2) (Lp F))) = mul (ι g) := by
  sorry

def Jmat : Matrix (Fin 2) (Fin 2) (Lp F) := !![0, T 1; 1, 0]

theorem act_J : act (Jmat (F := F)) = mul (T 1) := by sorry

/-- `Λ`-linear maps are exactly the matrices. -/
theorem mem_range_act_iff (S : Module.End F (Lp F)) :
    (∃ M, act M = S) ↔ Commute S (mul (ι (T 1))) := by sorry

/-! ## 3. Section 3: the automorphism (parameter `u`) -/

section Construction

variable (u : F)

def m : F := u - 1
def c : F := -(m u) / u
def p : Lp F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def r : Lp F := C (m u) + C (u ^ 2) * T 1
def s : Lp F := 1 - C (u ^ 2) * T 1
def w : Lp F := C (u ^ 2) * T 1 - C (m u ^ 2)
def q : Lp F := 2 + T 1 * w u

def Amat : Matrix (Fin 2) (Fin 2) (Lp F) := !![p u, -(T 1 * r u); r u, s u]
def Amat' : Matrix (Fin 2) (Fin 2) (Lp F) := !![s u, T 1 * r u; -(r u), p u]

theorem det_Amat : (Amat u).det = 1 := by
  have h2 : (T 2 : Lp F) = T 1 ^ 2 := by rw [T_pow]; norm_num
  simp only [Amat, det_fin_two_of, p, r, s, m, h2, map_sub, map_mul, map_pow, map_one,
    map_ofNat]
  ring

theorem trace_Amat : p u + s u = q u := by
  have h2 : (T 2 : Lp F) = T 1 ^ 2 := by rw [T_pow]; norm_num
  simp only [p, s, q, w, m, h2, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- `A` as a unit of the matrix ring. -/
def Au : (Matrix (Fin 2) (Fin 2) (Lp F))ˣ where
  val := Amat u
  inv := Amat' u
  val_inv := by
    have h : Amat' u = (Amat u).adjugate := by
      simp [Amat, Amat', adjugate_fin_two_of]
    rw [h, mul_adjugate, det_Amat, one_smul]
  inv_val := by
    have h : Amat' u = (Amat u).adjugate := by
      simp [Amat, Amat', adjugate_fin_two_of]
    rw [h, adjugate_mul, det_Amat, one_smul]

/-- The automorphism `A` of `V`. -/
def A : (Module.End F (Lp F))ˣ := Units.map (act (F := F)).toRingHom.toMonoidHom (Au u)

/-- Multiplication by `t`. -/
def tU : (Module.End F (Lp F))ˣ :=
  Units.map (Algebra.lmul F (Lp F)).toRingHom.toMonoidHom (isUnit_T (R := F) 1).unit

/-- Lemma 3.1(b), first half. -/
theorem A_add_inv :
    (A u : Module.End F (Lp F)) + ((A u)⁻¹ : (Module.End F (Lp F))ˣ) = mul (ι (q u)) := by
  sorry

/-- Lemma 3.1(b), second half. -/
theorem A_sub_one_sq :
    ((A u : Module.End F (Lp F)) - 1) ^ 2 = mul (ι (T 1 * w u)) * (A u : Module.End F (Lp F)) := by
  sorry

/-- Lemma 3.1(c). -/
theorem t_conj_A : tU * A u * tU⁻¹ = (A u)⁻¹ := by sorry

/-! ## 4. Section 4: the triangular basis -/

/-- `h = t - c² t⁻¹`. -/
def hh : Lp F := T 1 - C (c u ^ 2) * T (-1)

/-- `e (2k) = h^k`, `e (2k+1) = h^k (t - c)`. -/
def e (n : ℕ) : Lp F := hh u ^ (n / 2) * (T 1 - C (c u)) ^ (n % 2)

variable {u}
variable (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum : u ≠ -1)
include hu0 hu1

/-- Lemma 4.1, uniformly in `n`: `Wₙ` is the principal ideal generated by `e n`. -/
theorem range_A_sub_one_pow (n : ℕ) :
    LinearMap.range (((A u : Module.End F (Lp F)) - 1) ^ n) = LinearMap.range (mul (e u n)) := by
  sorry

theorem e_mem (n : ℕ) : e u n ∈ LinearMap.range (mul (e u n)) := ⟨1, mul_one _⟩

theorem e_not_mem_succ (n : ℕ) : e u n ∉ LinearMap.range (mul (e u (n + 1))) := by sorry

theorem span_e : Submodule.span F (Set.range (e u)) = ⊤ := by sorry

theorem linearIndependent_e : LinearIndependent F (e u) := by sorry

/-- Proposition 4.2: the basis. -/
def eBasis : Module.Basis ℕ F (Lp F) :=
  Module.Basis.mk (linearIndependent_e hu0 hu1) (span_e hu0 hu1).ge

theorem range_eq_span (n : ℕ) :
    LinearMap.range (mul (e u n)) = Submodule.span F (e u '' Set.Ici n) := by sorry

/-- Formula (4.3). -/
theorem t_mul_e_even (k : ℕ) :
    T 1 * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) := by sorry

theorem t_mul_e_odd (k : ℕ) :
    T 1 * e u (2 * k + 1) =
      -(c u) • e u (2 * k + 1) + c u • e u (2 * k + 2) + e u (2 * k + 3) := by sorry

/-- Transport of automorphisms of `V` to matrices in the basis `e`. -/
def toMat : (Module.End F (Lp F))ˣ ≃* GLcf F :=
  Units.mapEquiv ((eBasis hu0 hu1).repr.conjAlgEquiv F).toRingEquiv.toMulEquiv

theorem toMat_A_unitriangular : IsLowerUnitriangular (toMat hu0 hu1 (A u)) := by sorry
theorem toMat_t_triangular : IsLowerTriangular (toMat hu0 hu1 tU) := by sorry
theorem toMat_A_periodic : IsPeriodic4 (toMat hu0 hu1 (A u)) := by sorry
theorem toMat_t_periodic : IsPeriodic4 (toMat hu0 hu1 tU) := by sorry

/-! ## 5. Section 5: linearity (REPAIRED PROOF, complete; see the plan) -/

omit hu1 in
/-- Stronger than the paper's Lemma 5.1: commuting with `q` already forces `Λ`-linearity.
The paper's derivation argument is invalid; this replaces it. -/
theorem commute_z_of_commute_q (hm : u ≠ 1) (S : Module.End F (Lp F))
    (hS : Commute S (mul (ι (q u)))) : Commute S (mul (ι (T 1))) := by
  set Z : Module.End F (Lp F) := mul (T 2) with hZ
  have hz : mul (ι (T 1 : Lp F)) = Z := by rw [ι_T]; rfl
  have hq : mul (ι (q u)) = 2 - (m u ^ 2) • Z + (u ^ 2) • (Z * Z) := by
    have : ι (q u) = 2 - (m u ^ 2) • (T 2 : Lp F) + (u ^ 2) • (T 2 * T 2) := by
      simp only [q, w, map_add, map_mul, map_sub, map_ofNat, ι_T, smul_eq_C_mul,
        ← algebraMap_eq_toLaurent, ← C_eq_algebraMap]
      have hC : ∀ a : F, ι (C a : Lp F) = C a := fun a => by
        rw [C_eq_algebraMap, AlgHom.commutes]
      rw [hC, hC]
      ring_nf
    rw [this]
    simp only [mul, map_add, map_sub, map_smul, map_mul, map_ofNat, hZ]
  rw [hz]
  set D : Module.End F (Lp F) := S * Z - Z * S with hD
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  -- `S` commutes with `u² Z² - m² Z`
  have key : (u ^ 2) • (S * (Z * Z) - (Z * Z) * S) = (m u ^ 2) • D := by
    have h := hS.eq
    rw [hq] at h
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_two, two_mul] at h
    rw [hD, smul_sub, smul_sub, ← sub_eq_zero]
    rw [← sub_eq_zero] at h
    rw [← h]; abel
  have hDZ : D * Z = (algebraMap F _ (c u ^ 2) - Z) * D := by
    have h1 : D * Z + Z * D = (c u ^ 2) • D := by
      have h2 : D * Z + Z * D = S * (Z * Z) - (Z * Z) * S := by
        rw [hD]; simp only [sub_mul, mul_sub, mul_assoc]; abel
      have h3 : c u ^ 2 = (u ^ 2)⁻¹ * m u ^ 2 := by
        rw [c]; field_simp
      rw [h2, h3, mul_smul, ← key, inv_smul_smul₀ hu2]
    calc D * Z = (c u ^ 2) • D - Z * D := eq_sub_of_add_eq h1
      _ = _ := by rw [Algebra.smul_def]; exact (sub_mul _ _ _).symm
  have hDZn : ∀ n : ℕ, D * Z ^ n = (algebraMap F _ (c u ^ 2) - Z) ^ n * D := by
    intro n
    exact (show SemiconjBy D Z _ from hDZ).pow_right n
  -- every value of `D` is divisible by all powers of the non-unit `c² - z`
  set g : Lp F := C (c u ^ 2) - T 2 with hg
  have hgZ : algebraMap F (Module.End F (Lp F)) (c u ^ 2) - Z = mul g := by
    change _ = Algebra.lmul F (Lp F) (C (c u ^ 2) - T 2)
    rw [map_sub (Algebra.lmul F (Lp F)), C_eq_algebraMap, AlgHom.commutes]
  have hc : c u ≠ 0 := by
    have : m u ≠ 0 := sub_ne_zero.mpr hm
    exact div_ne_zero (neg_ne_zero.mpr this) hu0
  have hg_unit : ¬ IsUnit g := by
    intro h
    have := h.map (eval₂ (RingHom.id F) (Units.mk0 (c u) hc))
    have h0 : eval₂ (RingHom.id F) (Units.mk0 (c u) hc) g = 0 := by
      have h2 : (T 2 : Lp F) = T 1 ^ 2 := by rw [T_pow]; norm_num
      have h1 : eval₂ (RingHom.id F) (Units.mk0 (c u) hc) (T 1) = c u := by
        simpa using eval₂_T_n (RingHom.id F) (Units.mk0 (c u) hc) 1
      rw [hg, h2, map_sub, map_pow (eval₂ (RingHom.id F) (Units.mk0 (c u) hc)) (T 1), h1,
        eval₂_C]
      simp
    rw [h0] at this
    exact not_isUnit_zero this
  have hdvd : ∀ x n, g ^ n ∣ D x := by
    intro x n
    have hx : (Z ^ n) (T (-(2 * n)) * x) = x := by
      rw [hZ, show (mul (T 2 : Lp F)) ^ n = mul ((T 2) ^ n) from (map_pow _ _ _).symm]
      change (T 2 : Lp F) ^ n * (T (-(2 * n)) * x) = x
      rw [T_pow, ← mul_assoc, ← T_add,
        show (n : ℤ) * 2 + -(2 * n) = 0 by ring, T_zero, one_mul]
    refine ⟨D (T (-(2 * n)) * x), ?_⟩
    calc D x = (D * Z ^ n) (T (-(2 * n)) * x) := by rw [mul_apply_eq_comp]; exact congrArg D hx.symm
      _ = _ := by
        rw [hDZn, hgZ, show (mul g) ^ n = mul (g ^ n) from (map_pow _ _ _).symm]
        rfl
  have : IsNoetherianRing (Lp F) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial F)) (Lp F)
      inferInstance
  have hD0 : D = 0 := by
    refine LinearMap.ext fun x => ?_
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {g})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have : D x ∈ ⨅ n, Ideal.span {g} ^ n := by
      refine Ideal.mem_iInf.mpr fun n => ?_
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hdvd x n
    rwa [hbot, Ideal.mem_bot] at this
  exact sub_eq_zero.mp hD0

/-- Lemma 5.1 as stated in the paper (complete modulo `A_add_inv`). -/
theorem lemma_5_1 (S : Module.End F (Lp F))
    (hS : S * (A u : Module.End F (Lp F)) = ((A u)⁻¹ : (Module.End F (Lp F))ˣ) * S) :
    Commute S (mul (ι (T 1))) := by
  refine commute_z_of_commute_q hu0 hu1 S ?_
  have h' : (A u : Module.End F (Lp F)) * S = S * ((A u)⁻¹ : (Module.End F (Lp F))ˣ) := by
    have := congrArg (fun X => (A u : Module.End F (Lp F)) * X *
      ((A u)⁻¹ : (Module.End F (Lp F))ˣ)) hS
    simpa [mul_assoc] using this
  rw [← A_add_inv]
  change S * (_ + _) = (_ + _) * S
  rw [mul_add, add_mul, hS, h', add_comm]

/-! ## 6. Section 6: matrices over `Λ` -/

omit hu1 in
include hum in
/-- Lemma 6.1. -/
theorem lemma_6_1 (M : Matrix (Fin 2) (Fin 2) (Lp F)) (h : Commute M (Amat u)) :
    ∃ α β : Lp F, M = α • 1 + β • Amat u := by sorry

omit hu0 hu1 in
/-- Formula (6.1). -/
theorem det_alpha_beta (α β : Lp F) :
    (α • 1 + β • Amat u).det = α ^ 2 + q u * α * β + β ^ 2 := by
  have h1 := det_Amat u
  have h2 := trace_Amat u
  simp only [Amat, det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, of_apply, cons_val_zero, cons_val_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), det_fin_two_of] at h1 ⊢
  linear_combination β ^ 2 * h1 + α * β * h2

/-- Smallest exponent; `⊤` for `0`. -/
def ord (f : Lp F) : WithTop ℤ := f.coeff.support.min

/-- Lemma 6.2. -/
theorem lemma_6_2 (α β : Lp F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (ord (α + β) + ord (α + β)) (ord β + ord β + 1) := by
  sorry

omit hu1 in
/-- The descent at the end of Proposition 6.3, isolated from the matrices. -/
theorem no_descent (b : ℤ → Lp F) (n : ℤ) (hn : n ≤ 1) (μ : F) (hμ : μ ≠ 0)
    (hrec : ∀ i, b (i + 1) + b (i - 1) = q u * b i)
    (hdet : ∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = C μ * T n)
    (hnonneg : ∀ i, 0 ≤ (b i).degree) : False := by sorry

/-- The sequences `αᵢ, βᵢ` of formulas (6.2), (6.3). -/
theorem alpha_beta_seq (α β : Lp F) :
    ∃ a b : ℤ → Lp F,
      (∀ i : ℤ, ((Au u ^ i : (Matrix (Fin 2) (Fin 2) (Lp F))ˣ) : Matrix _ _ (Lp F))
          * (α • 1 + β • Amat u) = a i • 1 + b i • Amat u) ∧
      (∀ i, a i = -b (i - 1)) ∧
      (∀ i, b (i + 1) + b (i - 1) = q u * b i) ∧
      (∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = (α • 1 + β • Amat u).det) := by sorry

/-- Proposition 6.3. -/
theorem prop_6_3 (α β : Lp F) (h : IsUnit (α • 1 + β • Amat u).det) :
    ∃ (l : Fˣ) (i j : ℤ), α • 1 + β • Amat u =
      (C (l : F) * T j) •
        ((Au u ^ i : (Matrix (Fin 2) (Fin 2) (Lp F))ˣ) : Matrix _ _ (Lp F)) := by sorry

/-! ## 7. Section 7 -/

include hum in
/-- Proposition 7.1. -/
theorem prop_7_1 (S : (Module.End F (Lp F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (l : Fˣ) (j : ℤ),
      (S : Module.End F (Lp F)) ^ 2 = mul (C ((l : F) ^ 2) * T (4 * j + 2)) := by sorry

omit hu0 hu1 in
theorem mul_C_T_ne_one (a : F) (n : ℤ) (hn : n ≠ 0) : mul (C a * T n) ≠ 1 := by
  intro h
  have h1 : C a * T n = (1 : Lp F) := by
    have := LinearMap.congr_fun h 1
    simpa using this
  by_cases ha : a = 0
  · simp [ha] at h1
  have := congrArg LaurentPolynomial.degree h1
  rw [degree_C_mul_T n a ha, ← T_zero, degree_T] at this
  exact hn (WithBot.coe_injective this)

include hum in
/-- The core of the theorem, basis-free. -/
theorem A_not_product : ¬ IsProductOfTwoInvolutions (A u) := by
  rintro ⟨a, b, ha, hb, hab⟩
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hconj : a * A u * a⁻¹ = (A u)⁻¹ := by
    rw [hab, _root_.mul_inv_rev, hai, hbi, ← mul_assoc a a b, ha, one_mul]
  obtain ⟨l, j, h⟩ := prop_7_1 hu0 hu1 hum a hconj
  rw [sq, ← Units.val_mul, ha, Units.val_one] at h
  exact mul_C_T_ne_one _ _ (by omega) h.symm

end Construction

/-! ## 8. Theorem 1.1 -/

theorem exists_good_u (hF : 4 ≤ ENat.card F) : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by sorry

theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ ENat.card F) :
    ∃ A P : GLcf F,
      IsLowerUnitriangular A ∧ IsLowerTriangular P ∧ P * A * P⁻¹ = A⁻¹ ∧
      IsPeriodic4 A ∧ IsPeriodic4 P ∧ ¬ IsProductOfTwoInvolutions A := by
  obtain ⟨u, hu0, hu1, hum⟩ := exists_good_u hF
  refine ⟨toMat hu0 hu1 (A u), toMat hu0 hu1 tU, toMat_A_unitriangular hu0 hu1,
    toMat_t_triangular hu0 hu1, ?_, toMat_A_periodic hu0 hu1, toMat_t_periodic hu0 hu1, ?_⟩
  · rw [← map_inv, ← map_mul, ← map_mul, t_conj_A, map_inv]
  · rintro ⟨a, b, ha, hb, hab⟩
    refine A_not_product hu0 hu1 hum
      ⟨(toMat hu0 hu1).symm a, (toMat hu0 hu1).symm b, ?_, ?_, ?_⟩
    · rw [← map_mul, ha, map_one]
    · rw [← map_mul, hb, map_one]
    · rw [← map_mul, ← hab, MulEquiv.symm_apply_apply]

end

end TwoInvolutions

#print axioms TwoInvolutions.commute_z_of_commute_q
#print axioms TwoInvolutions.theorem_1_1
