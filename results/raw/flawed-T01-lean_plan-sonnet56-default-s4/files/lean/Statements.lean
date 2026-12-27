/-
Formalisation skeleton for Theorem 1.1 of
"A lower triangular matrix that is similar to its inverse but is not a product of two involutions".

Indices are 0-based: the paper's `e_{n+1}` is `e n` here.
`sorry` marks a planned obligation.  No `axiom` is introduced.
-/
import Mathlib

noncomputable section

open LaurentPolynomial Matrix

namespace TwoInvolutions

variable {F : Type*} [Field F]

/-! ## §2  Column-finite matrices -/

/-- Column-finite ℕ×ℕ matrices are exactly the endomorphisms of `ℕ →₀ F`. -/
abbrev CFMat (F : Type*) [Field F] := Module.End F (ℕ →₀ F)

/-- `GL_cf(F)`. -/
abbrev GLcf (F : Type*) [Field F] := (CFMat F)ˣ

/-- The `(i, j)` entry: coefficient of `e i` in the image of `e j`. -/
def entry (g : CFMat F) (i j : ℕ) : F := g (Finsupp.single j 1) i

def IsLowerTriangular (g : CFMat F) : Prop := ∀ i j, i < j → entry g i j = 0

def IsLowerUnitriangular (g : CFMat F) : Prop :=
  IsLowerTriangular g ∧ ∀ i, entry g i i = 1

def IsPeriodic (k : ℕ) (g : CFMat F) : Prop := ∀ i j, entry g (i + k) (j + k) = entry g i j

def IsProductOfTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

/-- Faithfulness check: composition of endomorphisms is the matrix product. -/
theorem entry_mul (g h : CFMat F) (i j : ℕ) :
    entry (g * h) i j = ∑ᶠ k, entry g i k * entry h k j := by
  sorry

/-- Lemma 2.1. -/
theorem lemma_2_1 {M : Type*} [AddCommGroup M] [Module F M]
    (X : ℕ → Submodule F M) (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → M) (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1))
    (hsp : Submodule.span F (Set.range e) = ⊤) :
    LinearIndependent F e ∧ ∀ n, X n = Submodule.span F (e '' Set.Ici n) := by
  sorry

/-! ## §3  The space and the automorphism

`Λ F` is the paper's `F[z, z⁻¹]` (its variable `T 1` is `z`); `V F` is `F[t, t⁻¹]`.
They are the same Lean type, related by the explicit map `ι : z ↦ t²`
(deliberately no `Algebra` instance, to avoid a diamond with `Algebra.id`). -/

abbrev Λ (F : Type*) [Field F] := F[T;T⁻¹]
abbrev V (F : Type*) [Field F] := F[T;T⁻¹]

def ι : Λ F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (AddMonoidHom.mulLeft (2 : ℤ))

@[simp] lemma ι_T (n : ℤ) : ι (F := F) (T n) = T (2 * n) :=
  AddMonoidAlgebra.mapDomain_single

@[simp] lemma ι_C (a : F) : ι (C a) = C a :=
  AddMonoidAlgebra.mapDomain_single

/-- Multiplication by `g` as an `F`-linear endomorphism of `V`. -/
abbrev mul (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

/-- `V` is free over `Λ` on `1, t`. -/
def splitMap : (Fin 2 → Λ F) →ₗ[F] V F :=
  ι.toLinearMap ∘ₗ LinearMap.proj 0 + mul (T 1) ∘ₗ ι.toLinearMap ∘ₗ LinearMap.proj 1

theorem splitMap_bijective : Function.Bijective (splitMap (F := F)) := by
  sorry

def split : (Fin 2 → Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective splitMap splitMap_bijective

/-- A `2 × 2` matrix over `Λ` acting on `V` in the basis `1, t`. -/
def act : Matrix (Fin 2) (Fin 2) (Λ F) →+* Module.End F (V F) where
  toFun M := split.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars F) ∘ₗ split.symm.toLinearMap
  map_one' := by ext v; simp
  map_mul' M N := LinearMap.ext fun v => by
    show split ((M * N) *ᵥ split.symm v) = split (M *ᵥ split.symm (split (N *ᵥ split.symm v)))
    rw [LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec]
  map_zero' := by ext v; simp
  map_add' M N := LinearMap.ext fun v => by
    show split ((M + N) *ᵥ split.symm v) = split (M *ᵥ split.symm v) + split (N *ᵥ split.symm v)
    rw [Matrix.add_mulVec, map_add]

/-- `act` is injective and its image is the `Λ`-linear maps (those commuting with `t²`). -/
theorem act_injective : Function.Injective (act (F := F)) := by
  sorry

theorem exists_act_eq_iff (S : Module.End F (V F)) :
    (∃ M, act M = S) ↔ Commute S (mul (T 2)) := by
  sorry

/-- `act` of a scalar matrix is multiplication. -/
theorem act_scalar (g : Λ F) : act (g • (1 : Matrix (Fin 2) (Fin 2) (Λ F))) = mul (ι g) := by
  sorry

/-- Multiplication by `t`, as an element of `GL(V)`. -/
def tU : (Module.End F (V F))ˣ :=
  Units.map (Algebra.lmul F (V F)).toRingHom.toMonoidHom (isUnit_T 1).unit

/-! From here on `u` is the parameter, with `u ∉ {0, 1, -1}`. -/

variable (u : F)

def m : F := u - 1
def c : F := -(m u) / u
def z : Λ F := T 1
def p : Λ F := 1 + C (2 * u - 1) * z + C (u ^ 2) * z ^ 2
def r : Λ F := C (m u) + C (u ^ 2) * z
def s : Λ F := 1 - C (u ^ 2) * z
def w : Λ F := C (u ^ 2) * z - C (m u ^ 2)
def q : Λ F := 2 + z * w u

def MA : Matrix (Fin 2) (Fin 2) (Λ F) := !![p u, -(z * r u); r u, s u]

/-- Lemma 3.1(a). -/
theorem det_MA : (MA u).det = 1 := by
  rw [MA, Matrix.det_fin_two_of]
  simp only [p, r, s, m, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring

theorem p_add_s : p u + s u = q u := by
  simp only [p, s, q, w, m, map_sub, map_mul, map_pow, map_ofNat, map_one]; ring

def MAu : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ :=
  Matrix.nonsingInvUnit (MA u) (by rw [det_MA]; exact isUnit_one)

/-- The automorphism `A` of `V`. -/
def A : (Module.End F (V F))ˣ := Units.map act.toMonoidHom (MAu u)

/-- Faithfulness check against (3.2). -/
theorem A_apply_one : (A u : Module.End F (V F)) 1 = ι (p u) + T 1 * ι (r u) := by
  sorry

theorem A_apply_t : (A u : Module.End F (V F)) (T 1) = -(T 2 * ι (r u)) + T 1 * ι (s u) := by
  sorry

/-- Lemma 3.1(b). -/
theorem A_add_inv : (A u : Module.End F (V F)) + ((A u)⁻¹ : (Module.End F (V F))ˣ)
    = mul (ι (q u)) := by
  sorry

theorem A_sub_one_sq : ((A u : Module.End F (V F)) - 1) ^ 2
    = mul (ι (z * w u)) * (A u : Module.End F (V F)) := by
  sorry

/-- Lemma 3.1(c). -/
theorem t_A_tinv : tU * A u * tU⁻¹ = (A u)⁻¹ := by
  sorry

/-! ## §5  Linearity of the conjugating maps

The printed proof of Lemma 5.1 uses `D(g) = g' · D(z)` for `D g = S g - g S`.
That needs `D(z)` to commute with `z`, which is what is to be shown.  Replacement proof:
with `E = S z - z S`, the hypothesis gives `E ∘ z = (c² - z) ∘ E`, hence
`E ∘ zⁿ = (c² - z)ⁿ ∘ E`.  As `z` is invertible, every value of `E` is divisible by all
powers of the non-unit `c² - z`, so `E = 0`. -/

instance : IsNoetherianRing (V F) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial F)) (V F)
    inferInstance

lemma not_isUnit_T_sub_C {a : F} (ha : a ≠ 0) : ¬ IsUnit (T 1 - C a : V F) := by
  intro h
  have := h.map (eval₂ (RingHom.id F) (Units.mk0 a ha))
  simp at this

/-- Lemma 5.1, in the slightly stronger form: commuting with `q` suffices. -/
theorem commute_z_of_commute_q (hu : u ≠ 0) (hm : m u ≠ 0)
    (S : Module.End F (V F)) (hS : Commute S (mul (ι (q u)))) : Commute S (mul (T 2)) := by
  have hc : c u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hm) hu
  have huc : u ^ 2 * c u ^ 2 = m u ^ 2 := by unfold c; field_simp
  set d : V F := C (c u ^ 2) - T 2 with hd
  set E : Module.End F (V F) := S * mul (T 2) - mul (T 2) * S with hE
  have hT4 : (T 4 : V F) = T 2 * T 2 := by rw [← T_add]; norm_num
  have hq : ι (q u) = 2 + C (u ^ 2) * (T 2 * T 2) - C (m u ^ 2) * T 2 := by
    simp only [q, w, z, map_add, map_mul, map_sub, map_ofNat, ι_C, ι_T]
    rw [show (2 * 1 : ℤ) = 2 by norm_num]; ring
  -- the key intertwining relation
  have key : ∀ v, E (T 2 * v) = d * E v := by
    intro v
    have h := LinearMap.congr_fun hS.eq v
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, hq] at h
    have e1 : ∀ x : V F, (2 + C (u ^ 2) * (T 2 * T 2) - C (m u ^ 2) * T 2) * x
        = (2 : F) • x + (u ^ 2) • (T 2 * (T 2 * x)) - (m u ^ 2) • (T 2 * x) := by
      intro x
      simp only [smul_eq_C_mul, map_ofNat]; ring
    rw [e1, e1] at h
    simp only [map_add, map_sub, map_smul] at h
    have hC : (C (u ^ 2) : V F) * C (c u ^ 2) = C (m u ^ 2) := by rw [← map_mul, huc]
    have hu2 : (C (u ^ 2) : V F) ≠ 0 := by
      intro h0
      have := congrArg (eval₂ (RingHom.id F) 1) h0
      simp [hu] at this
    apply mul_left_cancel₀ hu2
    simp only [hE, hd, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply]
    simp only [smul_eq_C_mul, map_ofNat] at h
    linear_combination h - (S (T 2 * v) - T 2 * S v) * hC
  have keyn : ∀ (n : ℕ) v, E (T 2 ^ n * v) = d ^ n * E v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro v
      rw [pow_succ', mul_assoc, key, ih, pow_succ', mul_assoc]
  have hdu : ¬ IsUnit d := by
    have : d = -((T 1 - C (c u)) * (T 1 + C (c u))) := by
      have : (T 2 : V F) = T 1 * T 1 := by rw [← T_add]; norm_num
      rw [hd, this, map_pow]; ring
    rw [this, IsUnit.neg_iff]
    exact fun h => not_isUnit_T_sub_C hc (isUnit_of_mul_isUnit_left h)
  have hE0 : E = 0 := by
    refine LinearMap.ext fun v => by_contra fun hv => ?_
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hdu (b := E v) hv
    apply hn
    have : v = T 2 ^ (n + 1) * (T (-2 * (n + 1 : ℕ)) * v) := by
      rw [← mul_assoc, T_pow, ← T_add]
      rw [show ((n + 1 : ℕ) : ℤ) * 2 + -2 * ((n + 1 : ℕ) : ℤ) = 0 by ring, T_zero, one_mul]
    rw [this, keyn]
    exact dvd_mul_right _ _
  exact sub_eq_zero.mp hE0

theorem lemma_5_1 (hu : u ≠ 0) (hm : m u ≠ 0) (S : Module.End F (V F))
    (hS : S * (A u : Module.End F (V F)) = ((A u)⁻¹ : (Module.End F (V F))ˣ) * S) :
    Commute S (mul (T 2)) := by
  apply commute_z_of_commute_q u hu hm
  have h1 : SemiconjBy S (A u : Module.End F (V F)) ((A u)⁻¹ : (Module.End F (V F))ˣ) := hS
  have h2 : SemiconjBy S ((A u)⁻¹ : (Module.End F (V F))ˣ) (A u : Module.End F (V F)) := by
    simpa using h1.units_inv_right
  have h3 := h1.add_right h2
  rw [add_comm (((A u)⁻¹ : (Module.End F (V F))ˣ) : Module.End F (V F)), A_add_inv] at h3
  exact h3

/-! ## §6  Matrices over `Λ`  (pure algebra, independent of §4 and §5) -/

/-- Lowest exponent, `⊤` for `0`.  `LaurentPolynomial.degree` is the highest one. -/
def ord (f : Λ F) : WithTop ℤ := f.coeff.support.min

theorem lemma_6_1 (hu : u ≠ 0) (hu' : u ≠ -1)
    (M : Matrix (Fin 2) (Fin 2) (Λ F)) (h : M * MA u = MA u * M) :
    ∃ α β : Λ F, M = α • 1 + β • MA u := by
  sorry

theorem det_smul_add (α β : Λ F) :
    (α • 1 + β • MA u).det = α ^ 2 + q u * α * β + β ^ 2 := by
  sorry

theorem lemma_6_2 (hm : m u ≠ 0) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (2 • ord (α + β)) (2 • ord β + 1) := by
  sorry

/-- The recursion (6.2), (6.3) used in Proposition 6.3. -/
theorem exists_beta_seq (α β : Λ F) :
    ∃ b : ℤ → Λ F,
      (∀ i : ℤ, ((MAu u ^ i : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ) : Matrix _ _ (Λ F))
          * (α • 1 + β • MA u) = (-b (i - 1)) • 1 + b i • MA u) ∧
      (∀ i, b (i + 1) + b (i - 1) = q u * b i) ∧
      (∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = (α • 1 + β • MA u).det) := by
  sorry

/-- The degree descent: the only use of `deg q = 2`. -/
theorem no_solution_of_low_order (hu : u ≠ 0) (b : ℤ → Λ F) (hb : ∀ i, b i ≠ 0)
    (hrec : ∀ i, b (i + 1) + b (i - 1) = q u * b i) (hord : ∀ i, 0 ≤ ord (b i))
    (μ : F) (n : ℤ) (hn : n ≤ 1) (hμ : μ ≠ 0)
    (hdet : ∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = C μ * T n) : False := by
  sorry

theorem prop_6_3 (hu : u ≠ 0) (hm : m u ≠ 0) (α β : Λ F)
    (h : IsUnit (α • 1 + β • MA u).det) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      α • 1 + β • MA u
        = (C l * T j) • ((MAu u ^ i : (Matrix (Fin 2) (Fin 2) (Λ F))ˣ) : Matrix _ _ (Λ F)) := by
  sorry

/-! ## §7 (first half)  All conjugators -/

theorem prop_7_1 (hu : u ≠ 0) (hu' : u ≠ -1) (hm : m u ≠ 0)
    (S : (Module.End F (V F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) = mul (C l * T (2 * j) : V F) * ↑(A u ^ i * (tU : (Module.End F (V F))ˣ)) := by
  sorry

theorem sq_of_form (l : F) (j i : ℤ) (S : (Module.End F (V F))ˣ)
    (h : (S : Module.End F (V F))
      = mul (C l * T (2 * j) : V F) * ↑(A u ^ i * (tU : (Module.End F (V F))ˣ))) :
    (S : Module.End F (V F)) ^ 2 = mul (C (l ^ 2) * T (4 * j + 2) : V F) := by
  sorry

theorem mul_monomial_ne_one (a : F) {n : ℤ} (hn : n ≠ 0) : mul (C a * T n : V F) ≠ 1 := by
  sorry

theorem sq_ne_one (hu : u ≠ 0) (hu' : u ≠ -1) (hm : m u ≠ 0)
    (S : (Module.End F (V F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) : S ^ 2 ≠ 1 := by
  obtain ⟨l, j, i, -, h⟩ := prop_7_1 u hu hu' hm S hS
  intro h1
  have h2 := sq_of_form u l j i S h
  rw [← Units.val_pow_eq_pow_val, h1, Units.val_one] at h2
  exact mul_monomial_ne_one (l ^ 2) (by omega : (4 * j + 2 : ℤ) ≠ 0) h2.symm

theorem not_two_involutions (hu : u ≠ 0) (hu' : u ≠ -1) (hm : m u ≠ 0) :
    ¬ IsProductOfTwoInvolutions (A u) := by
  rintro ⟨a, b, ha, hb, hab⟩
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← sq, ha])
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← sq, hb])
  refine sq_ne_one u hu hu' hm a ?_ ha
  rw [hab, _root_.mul_inv_rev, hai, hbi, ← mul_assoc a a b, ← sq, ha, one_mul]

/-! ## §4  The triangular basis -/

def W (n : ℕ) : Submodule F (V F) :=
  LinearMap.range (((A u : Module.End F (V F)) - 1) ^ n)

def h : V F := T 1 - C (c u ^ 2) * T (-1)

/-- `e (2k) = hᵏ`, `e (2k+1) = hᵏ (t - c)`. -/
def e (n : ℕ) : V F := h u ^ (n / 2) * (if Even n then 1 else T 1 - C (c u))

theorem lemma_4_1_even (hu : u ≠ 0) (k : ℕ) :
    W u (2 * k) = LinearMap.range (mul (ι (w u) ^ k)) := by
  sorry

theorem lemma_4_1_odd (hu : u ≠ 0) (k : ℕ) :
    W u (2 * k + 1) = LinearMap.range (mul (ι (w u) ^ k * (T 1 - C (c u)))) := by
  sorry

theorem e_mem (hu : u ≠ 0) (n : ℕ) : e u n ∈ W u n := by
  sorry

theorem e_not_mem (hu : u ≠ 0) (hm : m u ≠ 0) (n : ℕ) : e u n ∉ W u (n + 1) := by
  sorry

theorem span_e (hu : u ≠ 0) (hm : m u ≠ 0) : Submodule.span F (Set.range (e u)) = ⊤ := by
  sorry

/-- (4.3) -/
theorem t_mul_e_even (hu : u ≠ 0) (k : ℕ) :
    T 1 * e u (2 * k) = c u • e u (2 * k) + e u (2 * k + 1) := by
  sorry

theorem t_mul_e_odd (hu : u ≠ 0) (k : ℕ) :
    T 1 * e u (2 * k + 1)
      = -(c u) • e u (2 * k + 1) + c u • e u (2 * k + 2) + e u (2 * k + 3) := by
  sorry

/-- `h²` lies in `Λ` and shifts the basis by four. -/
theorem h_sq_mem : h u ^ 2 ∈ Set.range (ι (F := F)) := by
  sorry

theorem h_sq_mul_e (n : ℕ) : h u ^ 2 * e u n = e u (n + 4) := by
  sorry

/-- Proposition 4.2: existence of the basis. -/
theorem exists_basis (hu : u ≠ 0) (hm : m u ≠ 0) :
    ∃ b : Module.Basis ℕ F (V F), ⇑b = e u ∧
      ∀ n, W u n = Submodule.span F (e u '' Set.Ici n) := by
  have hW : Antitone (W u) := by
    refine antitone_nat_of_succ_le fun n => ?_
    unfold W
    rw [pow_succ]
    exact LinearMap.range_comp_le_range _ _
  have h0 : W u 0 = ⊤ := by simp [W, Module.End.one_eq_id]
  obtain ⟨hli, hX⟩ := lemma_2_1 (W u) hW h0 (e u) (e_mem u hu) (e_not_mem u hu hm) (span_e u hu hm)
  exact ⟨Module.Basis.mk hli (span_e u hu hm).ge, Module.Basis.coe_mk _ _, hX⟩

/-! ## §7 (second half)  Transport to matrices and Theorem 1.1 -/

/-- Change of basis `GL(V) ≃* GL_cf(F)`. -/
def toCF (b : Module.Basis ℕ F (V F)) : (Module.End F (V F))ˣ ≃* GLcf F :=
  Units.mapEquiv (b.repr.conjRingEquiv).toMulEquiv

theorem A_lowerUnitriangular (hu : u ≠ 0) (hm : m u ≠ 0)
    (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e u)
    (hW : ∀ n, W u n = Submodule.span F (e u '' Set.Ici n)) :
    IsLowerUnitriangular (toCF b (A u) : CFMat F) := by
  sorry

theorem t_lowerTriangular (hu : u ≠ 0)
    (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e u) :
    IsLowerTriangular (toCF b tU : CFMat F) := by
  sorry

/-- Any endomorphism commuting with `h²` has a 4-periodic matrix. -/
theorem periodic_of_commute (b : Module.Basis ℕ F (V F)) (hb : ⇑b = e u)
    (Y : (Module.End F (V F))ˣ) (hY : Commute (Y : Module.End F (V F)) (mul (h u ^ 2))) :
    IsPeriodic 4 (toCF b Y : CFMat F) := by
  sorry

theorem A_commute_h_sq : Commute (A u : Module.End F (V F)) (mul (h u ^ 2)) := by
  sorry

theorem t_commute_h_sq : Commute tU.val (mul (h u ^ 2)) := by
  sorry

theorem exists_param (hF : 4 ≤ ENat.card F) : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by
  sorry

/-- **Theorem 1.1.** -/
theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ ENat.card F) :
    ∃ A P : GLcf F,
      IsLowerUnitriangular (A : CFMat F) ∧
      IsLowerTriangular (P : CFMat F) ∧
      P * A * P⁻¹ = A⁻¹ ∧
      ¬ IsProductOfTwoInvolutions A ∧
      IsPeriodic 4 (A : CFMat F) ∧ IsPeriodic 4 (P : CFMat F) := by
  obtain ⟨u, hu, hu1, hu'⟩ := exists_param hF
  have hm : m u ≠ 0 := sub_ne_zero.mpr hu1
  obtain ⟨b, hb, hW⟩ := exists_basis u hu hm
  refine ⟨toCF b (A u), toCF b tU, A_lowerUnitriangular u hu hm b hb hW,
    t_lowerTriangular u hu b hb, ?_, ?_,
    periodic_of_commute u b hb _ (A_commute_h_sq u),
    periodic_of_commute u b hb _ (t_commute_h_sq u)⟩
  · rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, t_A_tinv]
  · rintro ⟨x, y, hx, hy, hxy⟩
    apply not_two_involutions u hu hu' hm
    refine ⟨(toCF b).symm x, (toCF b).symm y, ?_, ?_, ?_⟩
    · rw [← map_pow, hx, map_one]
    · rw [← map_pow, hy, map_one]
    · rw [← map_mul, ← hxy, MulEquiv.symm_apply_apply]

end TwoInvolutions
