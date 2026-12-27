/-
Statement skeleton for Theorem 1.1. `sorry` marks work still to be done.
No `axiom` declarations: the paper's proof uses no literature result missing from Mathlib.

Check with:  cd ~/mathlib_env && lake env lean <absolute path>/lean/Skeleton.lean
-/
import Mathlib

open LaurentPolynomial Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace Reversible

variable (F : Type*) [Field F]

/-! ## 0. The statement of Theorem 1.1 -/

/-- Column-finite `ℕ × ℕ` matrices: each column is a finitely supported vector. -/
abbrev CF := Module.End F (ℕ →₀ F)

variable {F}

/-- The `(i,j)` entry. Indices start at 0 (the paper starts at 1). -/
def entry (a : CF F) (i j : ℕ) : F := a (Finsupp.single j 1) i

/-- Sanity check for the definition: composition is matrix multiplication. -/
theorem entry_mul (a b : CF F) (i j : ℕ) :
    entry (a * b) i j = ∑ᶠ k, entry a i k * entry b k j := sorry

def IsLower (a : CF F) : Prop := ∀ i j, i < j → entry a i j = 0
def IsLowerUni (a : CF F) : Prop := IsLower a ∧ ∀ i, entry a i i = 1
def Periodic4 (a : CF F) : Prop := ∀ i j, entry a (i + 4) (j + 4) = entry a i j

/-- A product of two involutions, in any monoid. -/
def IsProdTwoInvol {G : Type*} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

/-! ## 1. The two rings and the splitting `V = Λ ⊕ tΛ` -/

variable (F)
/-- Coefficient ring, variable `z`. -/
abbrev Λ := F[T;T⁻¹]
/-- The space, variable `t`. Same type as `Λ`, different role. -/
abbrev V := F[T;T⁻¹]

/-- `z ↦ t²`. Deliberately not an `Algebra Λ V` instance (it would clash with `Algebra.id`). -/
def ι : Λ F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

def splitFun : (Fin 2 → Λ F) →ₗ[F] V F :=
  (ι F).toLinearMap ∘ₗ LinearMap.proj 0 +
  LinearMap.mulLeft F (T 1 : V F) ∘ₗ (ι F).toLinearMap ∘ₗ LinearMap.proj 1

theorem splitFun_bijective : Function.Bijective (splitFun F) := sorry

def split : (Fin 2 → Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective _ (splitFun_bijective F)

abbrev M₂ := Matrix (Fin 2) (Fin 2) (Λ F)

/-- The `F`-linear endomorphism of `V` with matrix `M` in the `Λ`-basis `1, t`. -/
def matOp : M₂ F →+* Module.End F (V F) where
  toFun M := (split F).toLinearMap ∘ₗ (M.mulVecLin.restrictScalars F) ∘ₗ (split F).symm.toLinearMap
  map_one' := LinearMap.ext fun v => by simp
  map_mul' M N := LinearMap.ext fun v => by
    change split F ((M * N).mulVec _) =
      split F (M.mulVec ((split F).symm (split F (N.mulVec ((split F).symm v)))))
    rw [LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec]
    rfl
  map_zero' := LinearMap.ext fun v => by simp
  map_add' M N := LinearMap.ext fun v => by
    change split F ((M + N).mulVec _) = split F (M.mulVec _) + split F (N.mulVec _)
    rw [Matrix.add_mulVec, map_add]

/-- Multiplication operator on `V`. -/
abbrev mulOp : V F →ₐ[F] Module.End F (V F) := Algebra.lmul F (V F)

/-! ## 2. Lemma 2.1 (general linear algebra) -/

theorem lemma_2_1 {W : Type*} [AddCommGroup W] [Module F W]
    (X : ℕ → Submodule F W) (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → W) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' Set.Ici n)) :=
  sorry

/-! ## 3. The automorphism -/

variable {F}
variable (u : F)

def p : Λ F := 1 + LaurentPolynomial.C (2 * u - 1) * T 1 + LaurentPolynomial.C (u ^ 2) * T 2
def r : Λ F := LaurentPolynomial.C (u - 1) + LaurentPolynomial.C (u ^ 2) * T 1
def s : Λ F := 1 - LaurentPolynomial.C (u ^ 2) * T 1
def w : Λ F := LaurentPolynomial.C (u ^ 2) * T 1 - LaurentPolynomial.C ((u - 1) ^ 2)
/-- `y = zw`; `A + A⁻¹ - 2` is multiplication by `y`. -/
def y : Λ F := T 1 * w u
def q : Λ F := 2 + y u

def Am : M₂ F := !![p u, -(T 1 * r u); r u, s u]
def Ai : M₂ F := !![s u, T 1 * r u; -(r u), p u]
variable (F) in
def Jm : M₂ F := !![0, T 1; 1, 0]

theorem det_Am : (Am u).det = 1 := sorry
theorem trace_Am : p u + s u = q u := sorry

/-- `A` as a unit, so that `Aunit u ^ (i : ℤ)` makes sense. Inverse is the adjugate. -/
def Aunit : (M₂ F)ˣ where
  val := Am u
  inv := Ai u
  val_inv := by
    have h : Ai u = (Am u).adjugate := by simp [Am, Ai, Matrix.adjugate_fin_two_of]
    rw [h, Matrix.mul_adjugate, det_Am, one_smul]
  inv_val := by
    have h : Ai u = (Am u).adjugate := by simp [Am, Ai, Matrix.adjugate_fin_two_of]
    rw [h, Matrix.adjugate_mul, det_Am, one_smul]

/-- `A` as an automorphism of `V`. -/
def A : (Module.End F (V F))ˣ := Units.map (matOp F : M₂ F →* Module.End F (V F)) (Aunit u)

theorem lemma_3_1b : Am u + Ai u = q u • (1 : M₂ F) ∧ (Am u - 1) ^ 2 = y u • Am u := sorry
theorem lemma_3_1c : Jm F * Am u = Ai u * Jm F := sorry
theorem matOp_J : matOp F (Jm F) = mulOp F (T 1) := sorry
theorem matOp_scalar (g : Λ F) : matOp F (g • 1) = mulOp F (ι F g) := sorry

/-! ## 4. The triangular basis -/

def c : F := -(u - 1) / u
/-- `t - c` -/
def tc : V F := T 1 - LaurentPolynomial.C (c u)
def h : V F := T 1 - LaurentPolynomial.C (c u ^ 2) * T (-1)
def e (n : ℕ) : V F := h u ^ (n / 2) * if Even n then 1 else tc u

variable {u}
variable (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1)

variable (u) in
/-- The `Λ`-linear map `C` in the proof of Lemma 4.1. -/
def Cm : M₂ F := !![1 + LaurentPolynomial.C u * T 1, -(LaurentPolynomial.C u * T 1); 1, -1]

theorem det_Cm : (Cm u).det = -1 := sorry
theorem A_sub_one :
    (A u : Module.End F (V F)) - 1
      = mulOp F (T 1 * (LaurentPolynomial.C u * T 1 + LaurentPolynomial.C (u - 1)))
          * matOp F (Cm u) := sorry

include hu0 hu1 in
theorem lemma_4_1 (k : ℕ) :
    LinearMap.range (((A u : Module.End F (V F)) - 1) ^ (2 * k))
      = LinearMap.range (mulOp F (ι F (w u) ^ k)) ∧
    LinearMap.range (((A u : Module.End F (V F)) - 1) ^ (2 * k + 1))
      = LinearMap.range (mulOp F (ι F (w u) ^ k * tc u)) := sorry

include hu0 hu1 in
theorem prop_4_2_basis : ∃ b : Module.Basis ℕ F (V F), ⇑b = e u := sorry

include hu0 hu1 in
/-- `A - 1` strictly raises the filtration, i.e. `A` is lower unitriangular in the basis `e`. -/
theorem prop_4_2_A (n : ℕ) :
    ((A u : Module.End F (V F)) - 1) (e u n) ∈ Submodule.span F (e u '' Set.Ioi n) := sorry

include hu0 in
theorem eq_4_3 (k : ℕ) :
    T 1 * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) ∧
    T 1 * e u (2 * k + 1) = -(c u) • e u (2 * k + 1) + c u • e u (2 * k + 2) + e u (2 * k + 3) :=
  sorry

/-- Source of the period 4: `h²` lies in `Λ`, so commutes with `A` and `t`. -/
theorem h_sq_mem : h u ^ 2 ∈ (ι F).range := sorry
theorem h_sq_mul_e (n : ℕ) : h u ^ 2 * e u n = e u (n + 4) := sorry

/-! ## 5. Linearity of conjugating maps

The paper's proof of Lemma 5.1 uses `D g = g' · D z` for `D g = S g - g S`.
That is false for a general `F`-linear `S` (the two actions of `Λ` on `End_F V` differ): -/

theorem paper_identity_fails :
    ∃ S : Module.End F (Λ F),
      let D : Λ F → Module.End F (Λ F) := fun g =>
        S * LinearMap.mulLeft F g - LinearMap.mulLeft F g * S
      D (T 2) ≠ LinearMap.mulLeft F (2 * T 1) * D (T 1) := by
  classical
  -- `S f` = constant term of `f`
  let S : Module.End F (Λ F) :=
    Algebra.linearMap F (Λ F) ∘ₗ
      { toFun := fun f => f.coeff 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hS : ∀ f, S f = LaurentPolynomial.C (f.coeff 0) := fun _ => rfl
  have h1 : S 1 = 1 := by
    rw [hS, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_one]
    exact AddMonoidAlgebra.one_def
  have hT : ∀ n : ℤ, n ≠ 0 → S (T n) = 0 := by
    intro n hn
    rw [hS, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hn, map_zero]
  refine ⟨S, fun hD => ?_⟩
  have := LinearMap.congr_fun hD 1
  simp [h1, hT, two_mul, add_mul, ← T_add] at this
  exact (isUnit_T (R := F) 2).ne_zero this

/-! Replacement proof. It needs only that `S` commutes with `y`. -/

/-- Every `g ∈ Λ` is a polynomial in `y` modulo `yⁿ`. -/
theorem approx (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) (g : Λ F) :
    ∃ (P : F[X]) (g' : Λ F), g = Polynomial.aeval (y u) P + y u ^ n * g' := by
  -- the point `z = c²` where `w` vanishes
  have hc : c u ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hu1)) hu0)
  let ev : Λ F →+* F := LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 _ hc)
  have step : ∀ g : Λ F, ∃ g1 : Λ F, g = LaurentPolynomial.C (ev g) + y u * g1 := by
    intro g
    -- `w ∣ g - g(c²)`
    have key : ∀ g : Λ F, w u ∣ g - LaurentPolynomial.C (ev g) := by
      intro g
      let π := Ideal.Quotient.mk (Ideal.span {w u})
      have : π.comp (LaurentPolynomial.C.comp ev) = π := by
        have hz : π (T 1) = π (LaurentPolynomial.C (c u ^ 2)) := by
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨LaurentPolynomial.C (u⁻¹ ^ 2), ?_⟩
          have e1 : u ^ 2 * u⁻¹ ^ 2 = 1 := by field_simp
          have e2 : (u - 1) ^ 2 * u⁻¹ ^ 2 = c u ^ 2 := by unfold c; field_simp
          rw [w, sub_mul, mul_right_comm, ← map_mul, ← map_mul, e1, e2, map_one, one_mul]
        apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : F[X]))
        apply Polynomial.ringHom_ext
        · intro a
          simp [ev, LaurentPolynomial.algebraMap_eq_toLaurent]
        · simpa [ev, LaurentPolynomial.algebraMap_eq_toLaurent] using hz.symm
      have h2 := RingHom.congr_fun this g
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
      exact h2.symm
    obtain ⟨k, hk⟩ := key g
    refine ⟨T (-1) * k, ?_⟩
    have hz : (T 1 : Λ F) * T (-1) = 1 := by rw [← T_add]; simp
    rw [y, mul_mul_mul_comm, hz, one_mul, ← hk]; ring
  induction n generalizing g with
  | zero => exact ⟨0, g, by simp⟩
  | succ n ih =>
    obtain ⟨g1, hg⟩ := step g
    obtain ⟨P, g', hP⟩ := ih g1
    refine ⟨Polynomial.C (ev g) + Polynomial.X * P, g', ?_⟩
    conv_lhs => rw [hg, hP]
    simp
    ring

theorem y_not_isUnit (hu0 : u ≠ 0) (hu1 : u ≠ 1) : ¬ IsUnit (y u) := by
  intro hy
  have hc : c u ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hu1)) hu0)
  have := hy.map (LaurentPolynomial.eval₂ (RingHom.id F) (Units.mk0 _ hc))
  have e0 : u ^ 2 * c u ^ 2 - (u - 1) ^ 2 = 0 := by unfold c; field_simp; ring
  simp [y, w, e0] at this

/-- Core of Lemma 5.1: commuting with `y` forces `Λ`-linearity. -/
theorem linear_of_comm_y (hu0 : u ≠ 0) (hu1 : u ≠ 1) {n : Type*} [Finite n]
    (S : (n → Λ F) →ₗ[F] (n → Λ F)) (hS : ∀ v, S (y u • v) = y u • S v)
    (g : Λ F) (v : n → Λ F) : S (g • v) = g • S v := by
  have hpow : ∀ (k : ℕ) v, S (y u ^ k • v) = y u ^ k • S v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro v; rw [pow_succ, mul_smul, ih, hS, ← mul_smul]
  have hpoly : ∀ (P : F[X]) v,
      S (Polynomial.aeval (y u) P • v) = Polynomial.aeval (y u) P • S v := by
    intro P
    induction P using Polynomial.induction_on' with
    | add a b ha hb => intro v; simp [add_smul, ha, hb]
    | monomial k a =>
      intro v
      rw [Polynomial.aeval_monomial, mul_smul, mul_smul, algebraMap_smul, algebraMap_smul,
        map_smul, hpow]
  funext i
  rw [← sub_eq_zero]
  by_contra hne
  -- the commutator is divisible by every power of the non-unit `y`
  have hdvd : ∀ k, y u ^ k ∣ S (g • v) i - (g • S v) i := by
    intro k
    obtain ⟨P, g', hg⟩ := approx hu0 hu1 k g
    have : S (g • v) - g • S v = y u ^ k • (S (g' • v) - g' • S v) := by
      conv_lhs => rw [hg]
      simp only [add_smul, map_add, hpoly, mul_smul, hpow, smul_sub]
      abel
    exact ⟨_, congr_fun this i⟩
  -- Krull's intersection theorem in the noetherian domain `Λ`
  have : IsNoetherianRing (Λ F) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : F[X])) (Λ F) inferInstance
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {y u})
    (by simpa [Ideal.span_singleton_eq_top] using y_not_isUnit hu0 hu1)
  refine hne ((Submodule.mem_bot (Λ F)).mp (hbot ▸ Ideal.mem_iInf.mpr fun k => ?_))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hdvd k

include hu0 hu1 in
/-- Lemma 5.1: an `S` conjugating `A` to `A⁻¹` is given by a matrix over `Λ`. -/
theorem lemma_5_1 (S : Module.End F (V F))
    (hS : S * (A u : Module.End F (V F)) = ((A u)⁻¹ : (Module.End F (V F))ˣ) * S) :
    ∃ M : M₂ F, matOp F M = S := sorry

/-! ## 6. Matrices over `Λ` -/

/-- Lowest exponent, `ord 0 = ⊤`. The highest one is Mathlib's `LaurentPolynomial.degree`. -/
def ordΛ (g : Λ F) : WithTop ℤ := g.coeff.support.min

/-! Missing from Mathlib: elementary facts to be proved (not literature results to assume). -/

theorem degree_mul (a b : Λ F) : (a * b).degree = a.degree + b.degree := sorry
theorem ordΛ_mul (a b : Λ F) : ordΛ (a * b) = ordΛ a + ordΛ b := sorry
theorem ordΛ_add_of_lt (a b : Λ F) (hab : ordΛ a < ordΛ b) : ordΛ (a + b) = ordΛ a := sorry
theorem isUnit_iff_monomial (g : Λ F) :
    IsUnit g ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ g = LaurentPolynomial.C l * T n := sorry

include hu0 hu2 in
theorem lemma_6_1 (M : M₂ F) (hM : M * Am u = Am u * M) :
    ∃ α β : Λ F, M = α • 1 + β • Am u := sorry

theorem eq_6_1 (α β : Λ F) :
    (α • (1 : M₂ F) + β • Am u).det = α ^ 2 + q u * α * β + β ^ 2 := sorry

include hu1 in
theorem lemma_6_2 (α β : Λ F) (hβ : β ≠ 0) :
    ordΛ (α ^ 2 + q u * α * β + β ^ 2)
      = min (ordΛ (α + β) + ordΛ (α + β)) (ordΛ β + ordΛ β + 1) := sorry

include hu0 hu1 in
theorem prop_6_3 (α β : Λ F) (hd : IsUnit (α • (1 : M₂ F) + β • Am u).det) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      α • (1 : M₂ F) + β • Am u = (LaurentPolynomial.C l * T j) • ((Aunit u ^ i : (M₂ F)ˣ) : M₂ F) :=
  sorry

/-! ## 7. The theorem -/

include hu0 hu1 hu2 in
theorem prop_7_1 (S : (Module.End F (V F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F))
        = mulOp F (LaurentPolynomial.C l * T (2 * j)) * (A u ^ i : (Module.End F (V F))ˣ)
            * mulOp F (T 1) ∧
      (S : Module.End F (V F)) ^ 2 = mulOp F (LaurentPolynomial.C (l ^ 2) * T (4 * j + 2)) := sorry

include hu0 hu1 hu2 in
theorem sq_ne_one (S : (Module.End F (V F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) : S ^ 2 ≠ 1 := by
  obtain ⟨l, j, i, hl, -, h2⟩ := prop_7_1 hu0 hu1 hu2 S hS
  intro h1
  have := LinearMap.congr_fun (h2.symm.trans (by simpa using congrArg Units.val h1)) 1
  have hj : 4 * j + 2 ≠ 0 := by omega
  change (LaurentPolynomial.C (l ^ 2) * T (4 * j + 2) * 1 : V F) = 1 at this
  have := congrArg (fun f : V F => f.coeff 0) this
  rw [mul_one, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.one_def] at this
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hj,
    Finsupp.single_eq_same] at this
  exact zero_ne_one this

include hu0 hu1 hu2 in
theorem not_prod : ¬ IsProdTwoInvol (A u) := by
  rintro ⟨a, b, ha, hb, hab⟩
  refine sq_ne_one hu0 hu1 hu2 a ?_ ha
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have haa : a * a = 1 := by rwa [← sq]
  rw [hab, mul_inv_rev, ia, ib, ← mul_assoc, haa, one_mul]

theorem exists_admissible (hF : 4 ≤ ENat.card F) : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := sorry

theorem theorem_1_1 (hF : 4 ≤ ENat.card F) :
    ∃ a P : (CF F)ˣ,
      IsLowerUni (a : CF F) ∧ IsLower (P : CF F) ∧ Periodic4 (a : CF F) ∧ Periodic4 (P : CF F) ∧
      P * a * P⁻¹ = a⁻¹ ∧ ¬ IsProdTwoInvol a := by
  obtain ⟨u, hu0, hu1, hu2⟩ := exists_admissible hF
  obtain ⟨b, hb⟩ := prop_4_2_basis hu0 hu1
  -- transport along the basis `e`
  let Φ : (Module.End F (V F))ˣ ≃* (CF F)ˣ :=
    Units.mapEquiv (b.repr.conjAlgEquiv F).toMulEquiv
  let t : (Module.End F (V F))ˣ :=
    Units.map (mulOp F : V F →* Module.End F (V F)) (isUnit_T (R := F) 1).unit
  have htA : t * A u * t⁻¹ = (A u)⁻¹ := sorry -- from `lemma_3_1c`, `matOp_J`
  have hA1 : IsLowerUni (Φ (A u) : CF F) := sorry -- `prop_4_2_A`
  have hP1 : IsLower (Φ t : CF F) := sorry -- `eq_4_3`
  have hA4 : Periodic4 (Φ (A u) : CF F) := sorry -- `h_sq_mem`, `h_sq_mul_e`
  have hP4 : Periodic4 (Φ t : CF F) := sorry -- same
  refine ⟨Φ (A u), Φ t, hA1, hP1, hA4, hP4, ?_, ?_⟩
  · rw [← map_inv, ← map_mul, ← map_mul, htA, map_inv]
  · rintro ⟨x, z, hx, hz, hxz⟩
    refine not_prod hu0 hu1 hu2 ⟨Φ.symm x, Φ.symm z, ?_, ?_, ?_⟩
    · rw [← map_pow, hx, map_one]
    · rw [← map_pow, hz, map_one]
    · rw [← map_mul, ← hxz, MulEquiv.symm_apply_apply]

end Reversible
