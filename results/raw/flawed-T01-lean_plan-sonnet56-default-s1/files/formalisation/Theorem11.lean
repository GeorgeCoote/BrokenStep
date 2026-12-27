import Mathlib

/-!
# A lower triangular matrix similar to its inverse but not a product of two involutions

Skeleton of the formalisation of Theorem 1.1.  `sorry` marks work still to be done.
No `axiom` is used: the paper is self-contained and Mathlib has everything it quotes.

§5 (`lambdaLinear_of_conj`) is proved here by an argument DIFFERENT from the paper's,
because the paper's proof of Lemma 5.1 is not valid (see `PLAN.md`).
-/

noncomputable section

open scoped Polynomial
open LaurentPolynomial

namespace Involutions

variable {F : Type*} [Field F]

/-! ## Vocabulary of the statement -/

/-- `GL_cf(F)`: column-finite matrices are exactly the endomorphisms of `ℕ →₀ F`.
Indices are 0-based: the paper's `e_{n+1}` is `Finsupp.single n 1`. -/
abbrev GLcf (F : Type*) [Field F] := (Module.End F (ℕ →₀ F))ˣ

/-- The `(i, j)` entry of the matrix of `g`. -/
def entry (g : GLcf F) (i j : ℕ) : F := (g : Module.End F (ℕ →₀ F)) (Finsupp.single j 1) i

def IsLowerTriangular (g : GLcf F) : Prop := ∀ i j, i < j → entry g i j = 0

/-- Membership of `LT(F)`. -/
def IsLowerUnitriangular (g : GLcf F) : Prop := IsLowerTriangular g ∧ ∀ i, entry g i i = 1

def IsPeriodic (k : ℕ) (g : GLcf F) : Prop := ∀ i j, entry g (i + k) (j + k) = entry g i j

/-- The identity counts as an involution, as in the paper. -/
def IsProdTwoInvolutions {G : Type*} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

/-- The only hypothesis on the parameter `u` of §3. -/
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

theorem exists_admissible (hF : 4 ≤ Cardinal.mk F) : ∃ u : F, Admissible u := by
  classical
  by_contra h
  have hsub : ∀ x : F, x ∈ ({0, 1, -1} : Finset F) := by
    intro x
    by_contra hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h ⟨x, hx.1, hx.2.1, hx.2.2⟩
  have : Fintype F := ⟨{0, 1, -1}, hsub⟩
  have h3 : Fintype.card F ≤ 3 := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card fun x _ => hsub x).trans Finset.card_le_three
  rw [Cardinal.mk_fintype] at hF
  have : 4 ≤ Fintype.card F := by exact_mod_cast hF
  omega

/-! ## §3  The automorphism

`Λ = F[z, z⁻¹]`, and `V = Λ[t]/(t² - z)`, free over `Λ` on `1, t`.
(This `V` is `F[t, t⁻¹]`; the isomorphism is never needed for Theorem 1.1.) -/

abbrev Lam (F : Type*) [Field F] := LaurentPolynomial F
abbrev V (F : Type*) [Field F] := QuadraticAlgebra (Lam F) (T 1) 0

abbrev z : Lam F := T 1

variable (u : F)

def m : F := u - 1
def c : F := -(m u) / u
def p : Lam F := 1 + C (2 * u - 1) * z + C (u ^ 2) * z ^ 2
def r : Lam F := C (m u) + C (u ^ 2) * z
def s : Lam F := 1 - C (u ^ 2) * z
def w : Lam F := C (u ^ 2) * z - C (m u ^ 2)
def q : Lam F := 2 + z * w u

def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![p u, -(z * r u); r u, s u]
def Ainvmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![s u, z * r u; -r u, p u]

/-- `det A = 1` and `p + s = q` (Lemma 3.1(a)). -/
theorem det_identity : p u * s u + z * r u ^ 2 = 1 := by
  simp only [p, r, s, m, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring

theorem p_add_s : p u + s u = q u := by
  simp only [p, s, q, w, m, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring

def AmatU : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ where
  val := Amat u
  inv := Ainvmat u
  val_inv := by
    have h := det_identity u
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Amat, Ainvmat, Matrix.mul_apply] <;>
      first | linear_combination h | ring
  inv_val := by
    have h := det_identity u
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Amat, Ainvmat, Matrix.mul_apply] <;>
      first | linear_combination h | ring

/-- The basis `1, t` of `V` over `Λ`. -/
abbrev bV : Module.Basis (Fin 2) (Lam F) (V F) := QuadraticAlgebra.basis (z : Lam F) 0

/-- Restriction of scalars as a ring map. -/
def resF : Module.End (Lam F) (V F) →+* Module.End F (V F) where
  toFun f := f.restrictScalars F
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `A` as a `Λ`-linear automorphism, and as an `F`-linear one. -/
def ALam : (Module.End (Lam F) (V F))ˣ := Units.map (Matrix.toLinAlgEquiv bV).toMonoidHom (AmatU u)
def Aop : (Module.End F (V F))ˣ := Units.map (resF (F := F)).toMonoidHom (ALam u)

def t : V F := ⟨0, 1⟩
def tinv : V F := ⟨0, T (-1)⟩

theorem t_mul_tinv : (t : V F) * tinv = 1 := by
  have h : (T 1 : Lam F) * T (-1) = 1 := by rw [← T_add]; simp
  ext1 <;> simp [t, tinv, h]

def tU : (V F)ˣ := ⟨t, tinv, t_mul_tinv, by rw [mul_comm]; exact t_mul_tinv⟩

/-- Multiplication by an element of `V`, as an `F`-linear map. -/
abbrev mul (x : V F) : Module.End F (V F) := Algebra.lmul F (V F) x
def mulU : (V F)ˣ →* (Module.End F (V F))ˣ :=
  Units.map (Algebra.lmul F (V F)).toRingHom.toMonoidHom

/-- Lemma 3.1(b), first half. -/
theorem A_add_Ainv (v : V F) :
    (Aop u : Module.End F (V F)) v + ((Aop u)⁻¹ : (Module.End F (V F))ˣ).val v = q u • v := by
  have hm : Amat u + Ainvmat u = q u • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) := by
    rw [← p_add_s]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Amat, Ainvmat, add_comm]
  have := congrArg (fun M => Matrix.toLinAlgEquiv (bV (F := F)) M v) hm
  change Matrix.toLinAlgEquiv bV (Amat u) v + Matrix.toLinAlgEquiv bV (Ainvmat u) v = q u • v
  simpa only [map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self] using this

/-- Lemma 3.1(b), second half. -/
theorem A_sub_one_sq :
    ((ALam u : Module.End (Lam F) (V F)) - 1) ^ 2 = (z * w u) • (ALam u : Module.End _ _) := by
  sorry

/-- Lemma 3.1(c). -/
theorem t_conj_A : mulU tU * Aop u * (mulU tU)⁻¹ = (Aop u)⁻¹ := by
  sorry

/-! ## §2 and §4  A triangular basis -/

/-- Lemma 2.1. -/
theorem filtration_basis {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (X : ℕ → Submodule K M) (hX : Antitone X) (h0 : X 0 = ⊤) (e : ℕ → M)
    (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1)) :
    LinearIndependent K e ∧
      (Submodule.span K (Set.range e) = ⊤ → ∀ n, X n = Submodule.span K (e '' Set.Ici n)) := by
  sorry

/-- `W n = (A - 1)ⁿ V`. -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((Aop u : Module.End F (V F)) - 1) ^ n)

abbrev wV : V F := algebraMap (Lam F) (V F) (w u)
abbrev tc : V F := t - algebraMap F (V F) (c u)

/-- Lemma 4.1, even and odd terms. -/
theorem mem_W_even (hu : Admissible u) (k : ℕ) (x : V F) : x ∈ W u (2 * k) ↔ wV u ^ k ∣ x := by
  sorry

theorem mem_W_odd (hu : Admissible u) (k : ℕ) (x : V F) :
    x ∈ W u (2 * k + 1) ↔ wV u ^ k * tc u ∣ x := by
  sorry

/-- Non-units used in Proposition 4.2.  Proof: `norm (t ∓ c) = c² - z`. -/
theorem not_isUnit_t_sub_c (hu : Admissible u) : ¬ IsUnit (tc u) := by sorry
theorem not_isUnit_t_add_c (hu : Admissible u) : ¬ IsUnit (t + algebraMap F (V F) (c u)) := by
  sorry

instance : IsDomain (V F) := by
  -- `a² = z b²` forces `a = b = 0`: compare the parity of the degrees.
  sorry

def h : V F := t - c u ^ 2 • tinv

/-- `e (2k) = hᵏ`, `e (2k+1) = hᵏ (t - c)`. -/
def e (n : ℕ) : V F := h u ^ (n / 2) * tc u ^ (n % 2)

theorem e_mem_W (hu : Admissible u) (n : ℕ) : e u n ∈ W u n ∧ e u n ∉ W u (n + 1) := by sorry

theorem span_e (hu : Admissible u) : Submodule.span F (Set.range (e u)) = ⊤ := by sorry

theorem linearIndependent_e (hu : Admissible u) : LinearIndependent F (e u) := by sorry

def eBasis (hu : Admissible u) : Module.Basis ℕ F (V F) :=
  Module.Basis.mk (linearIndependent_e u hu) (span_e u hu).ge

theorem W_eq_span (hu : Admissible u) (n : ℕ) : W u n = Submodule.span F (e u '' Set.Ici n) := by
  sorry

/-- Formula (4.3). -/
theorem t_mul_e_even (hu : Admissible u) (k : ℕ) :
    t * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) := by sorry

theorem t_mul_e_odd (hu : Admissible u) (k : ℕ) :
    t * e u (2 * k + 1) =
      -(c u) • e u (2 * k + 1) + c u • e u (2 * k + 2) + e u (2 * k + 3) := by sorry

/-- Source of the 4-periodicity: `h² ∈ Λ`. -/
theorem h_sq_mem (hu : Admissible u) : ∃ g : Lam F, h u ^ 2 = algebraMap (Lam F) (V F) g := by
  sorry

theorem h_sq_mul_e (n : ℕ) : h u ^ 2 * e u n = e u (n + 4) := by
  have h1 : (n + 4) / 2 = n / 2 + 2 := by omega
  have h2 : (n + 4) % 2 = n % 2 := by omega
  simp only [e, h1, h2, pow_add]; ring

/-- Transport of an operator on `V` to its matrix in the basis `e`. -/
def toGL (hu : Admissible u) : (Module.End F (V F))ˣ ≃* GLcf F :=
  Units.mapEquiv (eBasis u hu).repr.conjRingEquiv.toMulEquiv

theorem A_lowerUnitriangular (hu : Admissible u) :
    IsLowerUnitriangular (toGL u hu (Aop u)) := by sorry

theorem t_lowerTriangular (hu : Admissible u) : IsLowerTriangular (toGL u hu (mulU tU)) := by
  sorry

theorem A_periodic (hu : Admissible u) : IsPeriodic 4 (toGL u hu (Aop u)) := by sorry

theorem t_periodic (hu : Admissible u) : IsPeriodic 4 (toGL u hu (mulU tU)) := by sorry

/-! ## §5  Linearity of the conjugating maps  (REPAIRED PROOF, complete) -/

/-- The paper's step "`D g = g' D z`" would apply to any `F`-linear `S` commuting with `q`.
In the polynomial ring such an `S` need not commute with `z`: take `z ↦ c² - z`.
So the step is invalid, and the proof must use that `z` is inverted in `Λ`. -/
theorem commute_q_not_imp_commute_X (hu : Admissible u) :
    ∃ S : F[X] →ₗ[F] F[X],
      (∀ f, S ((2 - Polynomial.C (m u ^ 2) * .X + Polynomial.C (u ^ 2) * .X ^ 2) * f) =
          (2 - Polynomial.C (m u ^ 2) * .X + Polynomial.C (u ^ 2) * .X ^ 2) * S f) ∧
      S .X ≠ .X := by
  have hc : m u ^ 2 = u ^ 2 * c u ^ 2 := by
    have := hu.ne_zero; simp only [c]; field_simp
  refine ⟨(Polynomial.aeval (Polynomial.C (c u ^ 2) - .X) : F[X] →ₐ[F] F[X]).toLinearMap,
    fun f => ?_, fun h => ?_⟩
  · simp only [AlgHom.toLinearMap_apply, map_mul]
    congr 1
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.algebraMap_eq, hc]
    ring
  · have h0 := congrArg (Polynomial.eval 0) h
    have : c u ≠ 0 := by
      simp only [c, m, ne_eq, div_eq_zero_iff, neg_eq_zero, sub_eq_zero, not_or]
      exact ⟨hu.ne_one, hu.ne_zero⟩
    simp [this] at h0

theorem c_ne_zero (hu : Admissible u) : c u ≠ 0 := by
  simp only [c, m, ne_eq, div_eq_zero_iff, neg_eq_zero, sub_eq_zero, not_or]
  exact ⟨hu.ne_one, hu.ne_zero⟩

/-- `π = q - 2` is, up to a unit, `z - c²`. -/
theorem q_sub_two (hu : Admissible u) :
    q u - 2 = z * C (u ^ 2) * (z - C (c u ^ 2)) := by
  have hc : m u ^ 2 = u ^ 2 * c u ^ 2 := by
    have := hu.ne_zero; simp only [c]; field_simp
  simp only [q, w, hc, map_mul]; ring

/-- Residue field of `Λ` at `π` is `F`. -/
theorem exists_const_sub_dvd (hu : Admissible u) (x : Lam F) : ∃ a : F, (q u - 2) ∣ x - C a := by
  set d := c u ^ 2 with hd
  have hd0 : d ≠ 0 := pow_ne_zero _ (c_ne_zero u hu)
  have hass : (q u - 2) ∣ (z - C d) := by
    have hunit : IsUnit (z * C (u ^ 2) : Lam F) :=
      (isUnit_T 1).mul ((isUnit_iff_ne_zero.2 (pow_ne_zero 2 hu.ne_zero)).map C)
    rw [q_sub_two u hu, ← hd]
    exact hunit.mul_left_dvd.2 dvd_rfl
  suffices H : ∀ y : Lam F, ∃ a : F, (z - C d) ∣ y - C a by
    obtain ⟨a, ha⟩ := H x
    exact ⟨a, hass.trans ha⟩
  intro y
  induction y using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha hb
  | C_mul_T n a =>
    suffices H : ∃ b : F, (z - C d) ∣ T n - C b by
      obtain ⟨b, hb⟩ := H
      refine ⟨a * b, ?_⟩
      rw [map_mul, ← mul_sub]
      exact hb.mul_left _
    have hnat : ∀ k : ℕ, (z - C d : Lam F) ∣ T k - C (d ^ k) := by
      intro k
      have : (T k : Lam F) = z ^ k := by simp [T_pow]
      rw [this, map_pow (C : F →+* Lam F) d k]
      exact (Commute.all (z : Lam F) (C d)).sub_dvd_pow_sub_pow k
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact ⟨_, hnat k⟩
    · refine ⟨(d ^ k)⁻¹, ?_⟩
      have h1 : (T (-k) : Lam F) * T k = 1 := by rw [← T_add]; simp
      have h2 : (C (d ^ k)⁻¹ : Lam F) * C (d ^ k) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hd0), map_one]
      have : (T (-k) - C (d ^ k)⁻¹ : Lam F) =
          -(T (-k) * C (d ^ k)⁻¹) * (T k - C (d ^ k)) := by
        linear_combination (C (d ^ k)⁻¹ : Lam F) * h1 - (T (-k) : Lam F) * h2
      rw [this]
      exact (hnat k).mul_left _

/-- `F[q]` is dense in `Λ` for the `π`-adic topology. -/
theorem exists_poly_approx (hu : Admissible u) (x : Lam F) (n : ℕ) :
    ∃ f : F[X], (q u - 2) ^ n ∣ x - Polynomial.aeval (q u) f := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨f, y, hy⟩ := ih
    obtain ⟨a, y', hy'⟩ := exists_const_sub_dvd u hu y
    refine ⟨f + Polynomial.C a * (.X - 2) ^ n, y', ?_⟩
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, Polynomial.aeval_C,
      Polynomial.aeval_X]
    rw [show algebraMap F (Lam F) a = C a from rfl, pow_succ]
    linear_combination hy + (q u - 2) ^ n * hy'

/-- Separatedness. -/
theorem eq_zero_of_forall_pow_dvd (hu : Admissible u) (x : Lam F)
    (hx : ∀ n, (q u - 2) ^ n ∣ x) : x = 0 := by
  have : IsNoetherianRing (Lam F) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : F[X])) (Lam F) inferInstance
  have hnu : ¬ IsUnit (q u - 2) := by
    intro hunit
    have := hunit.map (eval₂ (RingHom.id F) (Units.mk0 _ (pow_ne_zero 2 (c_ne_zero u hu))))
    rw [q_sub_two u hu] at this
    simp at this
  by_contra h0
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hnu h0
  exact hn (hx _)

/-- `End_{F[q]}(V) = End_Λ(V)`. -/
theorem lambdaLinear_of_commute_q (hu : Admissible u) (S : Module.End F (V F))
    (hS : ∀ v, S (q u • v) = q u • S v) (g : Lam F) (v : V F) : S (g • v) = g • S v := by
  have hpoly : ∀ (f : F[X]) (v : V F),
      S (Polynomial.aeval (q u) f • v) = Polynomial.aeval (q u) f • S v := by
    intro f
    induction f using Polynomial.induction_on with
    | C a =>
      intro v
      rw [Polynomial.aeval_C, algebraMap_smul, algebraMap_smul, map_smul]
    | add f g hf hg => intro v; simp only [map_add, add_smul, hf, hg]
    | monomial n a ih =>
      intro v
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, mul_smul, ih, hS, ← mul_smul]
  have key : ∀ n, ∃ d : V F, S (g • v) - g • S v = (q u - 2) ^ n • d := by
    intro n
    obtain ⟨f, y, hy⟩ := exists_poly_approx u hu g n
    have hg : g = Polynomial.aeval (q u) f + (q u - 2) ^ n * y := by linear_combination hy
    have hpi : (q u - 2) ^ n = Polynomial.aeval (q u) ((.X - 2 : F[X]) ^ n) := by
      simp [map_ofNat]
    have hcomm : ∀ v, S ((q u - 2) ^ n • v) = (q u - 2) ^ n • S v := by
      intro v; rw [hpi]; exact hpoly _ v
    refine ⟨S (y • v) - y • S v, ?_⟩
    rw [hg]
    simp only [add_smul, map_add, mul_smul, hpoly, hcomm, smul_sub]
    abel
  have hre : (S (g • v) - g • S v).re = 0 := by
    apply eq_zero_of_forall_pow_dvd u hu
    intro n
    obtain ⟨d, hd⟩ := key n
    exact ⟨d.re, by rw [hd]; rfl⟩
  have him : (S (g • v) - g • S v).im = 0 := by
    apply eq_zero_of_forall_pow_dvd u hu
    intro n
    obtain ⟨d, hd⟩ := key n
    exact ⟨d.im, by rw [hd]; rfl⟩
  exact sub_eq_zero.1 (QuadraticAlgebra.ext hre him)

/-- Lemma 5.1. -/
theorem lambdaLinear_of_conj (hu : Admissible u) (S : Module.End F (V F))
    (hS : S * (Aop u : Module.End F (V F)) = ((Aop u)⁻¹ : (Module.End F (V F))ˣ).val * S)
    (g : Lam F) (v : V F) : S (g • v) = g • S v := by
  refine lambdaLinear_of_commute_q u hu S (fun v => ?_) g v
  have hS' : (Aop u : Module.End F (V F)) * S = S * ((Aop u)⁻¹ : (Module.End F (V F))ˣ).val := by
    have := congrArg (fun X => (Aop u : Module.End F (V F)) * X *
      ((Aop u)⁻¹ : (Module.End F (V F))ˣ).val) hS
    simpa only [mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one] using this
  have h1 := LinearMap.congr_fun hS v
  have h2 := LinearMap.congr_fun hS' v
  simp only [mul_apply_eq_comp] at h1 h2
  rw [← A_add_Ainv, ← A_add_Ainv, map_add, h1, ← h2, add_comm]

/-! ## §6  `2 × 2` matrices over `Λ` -/

/-- Lowest exponent; `⊤` for `0`.  Highest exponent is `LaurentPolynomial.degree`. -/
def ord (f : Lam F) : WithTop ℤ := f.coeff.support.min

theorem isUnit_Lam_iff (f : Lam F) : IsUnit f ↔ ∃ a : F, a ≠ 0 ∧ ∃ n : ℤ, f = C a * T n := by
  sorry

/-- Lemma 6.1. -/
theorem commutant (hu : Admissible u) (M : Matrix (Fin 2) (Fin 2) (Lam F))
    (hM : M * Amat u = Amat u * M) : ∃ α β : Lam F, M = α • 1 + β • Amat u := by
  sorry

/-- Formula (6.1). -/
theorem det_pencil (α β : Lam F) :
    (α • 1 + β • Amat u).det = α ^ 2 + q u * α * β + β ^ 2 := by
  have h := det_identity u
  rw [← p_add_s, Matrix.det_fin_two]
  simp [Amat]
  linear_combination β ^ 2 * h

/-- Lemma 6.2. -/
theorem ord_det_pencil (hu : Admissible u) (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) =
      min (ord (α + β) + ord (α + β)) (ord β + ord β + 1) := by
  sorry

/-- The descent at the end of Proposition 6.3, isolated. -/
theorem no_positive_orbit (hu : Admissible u) (β : ℤ → Lam F)
    (hrec : ∀ i, β (i + 1) + β (i - 1) = q u * β i)
    (hne : ∀ i, β i ≠ 0) (hord : ∀ i, 0 ≤ ord (β i))
    (μ : F) (hμ : μ ≠ 0) (n : ℤ) (hn : n ≤ 1)
    (hdet : ∀ i, β i ^ 2 - β (i - 1) * β (i + 1) = C μ * T n) : False := by
  sorry

/-- Proposition 6.3. -/
theorem unit_pencil (hu : Admissible u) (α β : Lam F) (hdet : IsUnit (α • 1 + β • Amat u).det) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ,
      α • 1 + β • Amat u =
        (C a * T j : Lam F) • ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) :
          Matrix (Fin 2) (Fin 2) (Lam F)) := by
  sorry

/-! ## §7  Proof of the theorem -/

/-- The unit `a zʲ` of `V`. -/
def lamU (a : Fˣ) (j : ℤ) : (V F)ˣ :=
  Units.map (algebraMap (Lam F) (V F)).toMonoidHom
    (Units.map (C : F →+* Lam F).toMonoidHom a * (isUnit_T (R := F) j).unit)

/-- Proposition 7.1, classification (the converse also holds, by Lemma 3.1(c)). -/
theorem conjugators (hu : Admissible u) (S : (Module.End F (V F))ˣ)
    (hS : S * Aop u * S⁻¹ = (Aop u)⁻¹) :
    ∃ (a : Fˣ) (i j : ℤ), S = mulU (lamU a j) * Aop u ^ i * mulU tU := by
  sorry

/-- Proposition 7.1, the square. -/
theorem conjugator_sq (hu : Admissible u) (S : (Module.End F (V F))ˣ)
    (hS : S * Aop u * S⁻¹ = (Aop u)⁻¹) :
    ∃ a : F, a ≠ 0 ∧ ∃ j : ℤ,
      (S : Module.End F (V F)) ^ 2 =
        mul (algebraMap (Lam F) (V F) (C (a ^ 2) * T (2 * j + 1))) := by
  sorry

theorem conjugator_sq_ne_one (hu : Admissible u) (S : (Module.End F (V F))ˣ)
    (hS : S * Aop u * S⁻¹ = (Aop u)⁻¹) : S ^ 2 ≠ 1 := by
  intro h1
  obtain ⟨a, ha, j, hj⟩ := conjugator_sq u hu S hS
  have h2 : (S : Module.End F (V F)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have h3 := LinearMap.congr_fun (hj.symm.trans h2) 1
  change algebraMap (Lam F) (V F) (C (a ^ 2) * T (2 * j + 1)) * 1 = 1 at h3
  rw [mul_one] at h3
  have h4 : (C (a ^ 2) * T (2 * j + 1) : Lam F) = 1 := congrArg QuadraticAlgebra.re h3
  have h5 := congrArg LaurentPolynomial.degree h4
  rw [degree_C_mul_T _ _ (pow_ne_zero 2 ha), ← T_zero, degree_T] at h5
  have : 2 * j + 1 = 0 := by exact_mod_cast h5
  omega

theorem A_not_prod_two_involutions (hu : Admissible u) : ¬ IsProdTwoInvolutions (Aop u) := by
  rintro ⟨S₁, S₂, h1, h2, hA⟩
  have i1 : S₁⁻¹ = S₁ := inv_eq_of_mul_eq_one_left (by rw [← pow_two, h1])
  have i2 : S₂⁻¹ = S₂ := inv_eq_of_mul_eq_one_left (by rw [← pow_two, h2])
  refine conjugator_sq_ne_one u hu S₁ ?_ h1
  rw [hA, mul_inv_rev, i1, i2, ← mul_assoc S₁, ← pow_two, h1, one_mul]

/-- **Theorem 1.1.** -/
theorem theorem_1_1 (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : GLcf F, IsLowerUnitriangular A ∧ IsLowerTriangular P ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvolutions A ∧ IsPeriodic 4 A ∧ IsPeriodic 4 P := by
  obtain ⟨u, hu⟩ := exists_admissible hF
  refine ⟨toGL u hu (Aop u), toGL u hu (mulU tU), A_lowerUnitriangular u hu,
    t_lowerTriangular u hu, ?_, ?_, A_periodic u hu, t_periodic u hu⟩
  · rw [← map_inv (toGL u hu), ← map_mul, ← map_mul, ← map_inv (toGL u hu), t_conj_A]
  · rintro ⟨a, b, ha, hb, hab⟩
    refine A_not_prod_two_involutions u hu
      ⟨(toGL u hu).symm a, (toGL u hu).symm b, ?_, ?_, ?_⟩
    · rw [← map_pow, ha, map_one]
    · rw [← map_pow, hb, map_one]
    · rw [← map_mul, ← hab, MulEquiv.symm_apply_apply]

end Involutions
