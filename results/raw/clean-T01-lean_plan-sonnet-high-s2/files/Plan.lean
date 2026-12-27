import Mathlib
open LaurentPolynomial
noncomputable section
namespace TwoInvol

/-! ## §0  Generic group theory -/

/-- `g` is a product of two involutions. -/
def IsProdTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- (Intro) if `g = a b` with `a,b` involutions then `a g a⁻¹ = g⁻¹`. -/
lemma conj_inv_of_prod {G : Type*} [Group G] {g a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (h : g = a * b) : a * g * a⁻¹ = g⁻¹ := sorry

/-- The transport of the property along a group isomorphism. -/
lemma isProdTwoInvolutions_map {G H : Type*} [Group G] [Group H] (φ : G ≃* H) (g : G) :
    IsProdTwoInvolutions g ↔ IsProdTwoInvolutions (φ g) := sorry

/-! ## §1  The ring `Λ = F[z,z⁻¹]`, the space `V = F[t,t⁻¹]` and `V` as a free `Λ`-module -/

variable (F : Type*) [Field F]

abbrev Lam := LaurentPolynomial F
def V : Type _ := LaurentPolynomial F
instance : CommRing (V F) := inferInstanceAs (CommRing (LaurentPolynomial F))
instance : Algebra F (V F) := inferInstanceAs (Algebra F (LaurentPolynomial F))
instance : IsDomain (V F) := inferInstanceAs (IsDomain (LaurentPolynomial F))

/-- the monomial `tⁿ`. -/
def tm (n : ℤ) : V F := (T n : LaurentPolynomial F)
/-- `t`. -/
def tV : V F := tm F 1
/-- support of an element of `V` (resp. `Λ`) -/
def suppV (f : V F) : Finset ℤ := (AddMonoidAlgebra.coeffEquiv (show LaurentPolynomial F from f)).support
def supp (γ : LaurentPolynomial F) : Finset ℤ := (AddMonoidAlgebra.coeffEquiv γ).support
/-- the embedding `Λ ↪ V`, `z ↦ t²`. -/
def zHom : Lam F →ₐ[F] V F :=
  AddMonoidAlgebra.mapDomainAlgHom F F (zmultiplesHom ℤ (2:ℤ) : ℤ →+ ℤ)
instance : Algebra (Lam F) (V F) := (zHom F).toRingHom.toAlgebra
instance : IsScalarTower F (Lam F) (V F) := inferInstance

lemma zHom_injective : Function.Injective (zHom F) := sorry
lemma zHom_T (n : ℤ) : zHom F (T n) = tm F (2 * n) := sorry
lemma tm_add (a b : ℤ) : tm F (a + b) = tm F a * tm F b := sorry

/-- units of `V` are `λ tⁿ` (and likewise for `Λ`). -/
lemma isUnit_V_iff (f : V F) : IsUnit f ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ f = algebraMap F (V F) l * tm F n := sorry
lemma isUnit_Lam_iff (γ : Lam F) : IsUnit γ ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ γ = C l * T n := sorry

def tUnit : (V F)ˣ := ⟨tm F 1, tm F (-1), sorry, sorry⟩
/-- multiplication by `t` as an element of `GL(V)`. -/
def tEquiv : V F ≃ₗ[F] V F := DistribMulAction.toLinearEquiv F (V F) (tUnit F)

/-- `V` is free over `Λ` with basis `1, t`. -/
def bV : Module.Basis (Fin 2) (Lam F) (V F) := sorry
lemma bV_zero : bV F 0 = 1 := sorry
lemma bV_one : bV F 1 = tV F := sorry
/-- `Λ`-linear iff commutes with `z`. -/
lemma isLamLinear_iff (S : V F →ₗ[F] V F) :
    (∃ S' : V F →ₗ[Lam F] V F, (S' : V F → V F) = S) ↔ S ∘ₗ (LinearMap.mulLeft F (tm F 2)) = (LinearMap.mulLeft F (tm F 2)) ∘ₗ S := sorry

/-! ## §3  The automorphism -/

variable {F}
/-- The admissibility hypothesis on `u` (exists iff `#F ≥ 4`). -/
structure Adm (u : F) : Prop where
  ne0 : u ≠ 0
  ne1 : u ≠ 1
  neg1 : u ≠ -1

variable (u : F)
def z : Lam F := T 1
def m : F := u - 1
def p : Lam F := 1 + C (2*u-1) * z + C (u^2) * z^2
def r : Lam F := C (m u) + C (u^2) * z
def s : Lam F := 1 - C (u^2) * z
def w : Lam F := C (u^2) * z - C ((m u)^2)
def q : Lam F := 2 + z * w u

/-- the matrix (3.2) -/
def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![p u, -(z * r u); r u, s u]
def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, z; 1, 0]   -- mult. by t

/-- `A` as a `Λ`-linear map. -/
def Aop : V F →ₗ[Lam F] V F := Matrix.toLin (bV F) (bV F) (Amat u)

lemma det_Amat : (Amat u).det = 1 := sorry
lemma trace_Amat : p u + s u = q u := sorry
lemma Amat_sq : Amat u * Amat u = q u • Amat u - 1 := sorry     -- Cayley–Hamilton
lemma Amat_add_inv : Amat u + (Amat u)⁻¹ = q u • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) := sorry
lemma Amat_sub_one_sq : (Amat u - 1) ^ 2 = (z * w u) • Amat u := sorry
lemma Jmat_conj : Jmat * Amat u = (Amat u)⁻¹ * Jmat := sorry      -- (c) at matrix level

/-- `A ∈ GL(V)` as an `F`-linear automorphism. -/
def Aeq (u : F) : V F ≃ₗ[F] V F := sorry   -- built from `Aop u` and `toLin` of `(Amat u)⁻¹`
lemma Aeq_apply_one : Aeq u (1 : V F) = zHom F (p u) + tV F * zHom F (r u) := sorry
lemma Aeq_apply_t : Aeq u (tV F) = - zHom F (z * r u) + tV F * zHom F (s u) := sorry
/-- Lemma 3.1 (b): `A + A⁻¹ = q` -/
lemma Aeq_add_inv (f : V F) : Aeq u f + (Aeq u)⁻¹ f = zHom F (q u) * f := sorry
/-- Lemma 3.1 (b), second part: `(A - id)² = z w A` -/
lemma Aeq_sub_one_sq (f : V F) :
    ((((Aeq u : V F →ₗ[F] V F) - LinearMap.id) ^ 2 : Module.End F (V F))) f = zHom F (z * w u) * Aeq u f := sorry
/-- Lemma 3.1 (c): `t A t⁻¹ = A⁻¹` -/
lemma t_conj_A : tEquiv F * Aeq u * (tEquiv F)⁻¹ = (Aeq u)⁻¹ := sorry

/-! ## §4  The triangular basis -/

def c : F := -(m u) / u
lemma c_ne_zero (hu : Adm u) : c u ≠ 0 := sorry
lemma w_eq (hu : Adm u) : zHom F (w u) = algebraMap F (V F) (u^2) * (tV F - algebraMap F _ (c u)) * (tV F + algebraMap F _ (c u)) := sorry  -- (4.1)

/-- `Wₙ = (A - id)ⁿ (V)` -/
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((Aeq u : V F →ₗ[F] V F) - LinearMap.id) ^ n)

def hV : V F := tV F - algebraMap F _ (c u ^ 2) * tm F (-1)     -- h = t - c² t⁻¹

/-- Lemma 4.1 (0-indexed statement identical): `W_{2k} = wᵏ V`, `W_{2k+1} = wᵏ (t-c) V`. -/
lemma W_even (hu : Adm u) (k : ℕ) :
    (W u (2*k) : Set (V F)) = Set.range (fun f => zHom F (w u) ^ k * f) := sorry
lemma W_odd (hu : Adm u) (k : ℕ) :
    (W u (2*k+1) : Set (V F)) = Set.range (fun f => zHom F (w u) ^ k * (tV F - algebraMap F _ (c u)) * f) := sorry

/-- the basis (4.2), 0-indexed: `e (2k) = hᵏ`, `e (2k+1) = hᵏ (t - c)`. -/
def e (n : ℕ) : V F :=
  if n % 2 = 0 then hV u ^ (n / 2) else hV u ^ (n / 2) * (tV F - algebraMap F _ (c u))

/-- Lemma 2.1 (filtrations). -/
lemma filtration_lemma {M : Type*} [AddCommGroup M] [Module F M]
    (X : ℕ → Submodule F M) (hX0 : X 0 = ⊤) (hX : Antitone X) (e : ℕ → M)
    (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' Set.Ici n)) := sorry

lemma span_e (hu : Adm u) : Submodule.span F (Set.range (e u)) = (⊤ : Submodule F (V F)) := sorry
lemma e_mem_W (hu : Adm u) (n : ℕ) : e u n ∈ W u n ∧ e u n ∉ W u (n+1) := sorry
/-- Proposition 4.2: basis -/
def eBasis (hu : Adm u) : Module.Basis ℕ F (V F) := sorry   -- `Basis.mk` from the above
lemma W_eq_span (hu : Adm u) (n : ℕ) : W u n = Submodule.span F (e u '' Set.Ici n) := sorry

/-! ## §2/§4  Column-finite matrices -/

/-- matrix of an endomorphism of `ℕ →₀ F` (column `j` is the image of the `j`th basis vector). -/
def cfMat (φ : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

/-- `LT(F)` : lower unitriangular -/
def IsLT (φ : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) : Prop := (∀ i j, i < j → cfMat φ i j = 0) ∧ ∀ i, cfMat φ i i = 1
def IsLowerTri (φ : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) : Prop := ∀ i j, i < j → cfMat φ i j = 0
def IsPeriod4 (φ : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) : Prop := ∀ i j, cfMat φ (i+4) (j+4) = cfMat φ i j

/-- transporting `GL(V)` to `GL_cf(F)` along a basis. -/
def transport {V' : Type*} [AddCommGroup V'] [Module F V'] (b : Module.Basis ℕ F V') :
    (V' ≃ₗ[F] V') ≃* ((ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) := sorry

lemma lowerTri_iff_stable {V' : Type*} [AddCommGroup V'] [Module F V'] (b : Module.Basis ℕ F V')
    (g : V' ≃ₗ[F] V') :
    IsLowerTri (transport b g) ↔ ∀ n, ∀ v ∈ Submodule.span F (b '' Set.Ici n), g v ∈ Submodule.span F (b '' Set.Ici n) := sorry

/-- general periodicity criterion: if `g` commutes with the shift `b j ↦ b (j+4)` -/
lemma period4_of_commute {V' : Type*} [AddCommGroup V'] [Module F V'] (b : Module.Basis ℕ F V')
    (σ : V' ≃ₗ[F] V') (hσ : ∀ j, σ (b j) = b (j+4)) (g : V' ≃ₗ[F] V') (hg : g * σ = σ * g) :
    IsPeriod4 (transport b g) := sorry

/-- Proposition 4.2 -/
theorem A_lowerUnitriangular (hu : Adm u) : IsLT (transport (eBasis u hu) (Aeq u)) := sorry
theorem t_lowerTriangular (hu : Adm u) : IsLowerTri (transport (eBasis u hu) (tEquiv F)) := sorry
/-- (4.3), 0-indexed -/
lemma t_mul_e_even (hu : Adm u) (k : ℕ) :
    tV F * e u (2*k) = algebraMap F _ (c u) * e u (2*k) + e u (2*k+1) := sorry
lemma t_mul_e_odd (hu : Adm u) (k : ℕ) :
    tV F * e u (2*k+1) = - algebraMap F _ (c u) * e u (2*k+1) + algebraMap F _ (c u) * e u (2*k+2) + e u (2*k+3) := sorry
lemma h_sq_mul_e (hu : Adm u) (j : ℕ) : hV u ^ 2 * e u j = e u (j+4) := sorry
lemma hsq_mem_Lam (hu : Adm u) : ∃ γ : Lam F, zHom F γ = hV u ^ 2 := sorry   -- h² = z⁻¹ (z - c²)²
lemma A_period4 (hu : Adm u) : IsPeriod4 (transport (eBasis u hu) (Aeq u)) := sorry
lemma t_period4 (hu : Adm u) : IsPeriod4 (transport (eBasis u hu) (tEquiv F)) := sorry

/-! ## §5  Conjugating maps are Λ-linear -/

/-- the key identity `D z = (c² - z) D` for `D = S z - z S` -/
lemma D_identity (hu : Adm u) (S : V F →ₗ[F] V F) (hS : S ∘ₗ (Aeq u : V F →ₗ[F] V F) = ((Aeq u)⁻¹ : V F ≃ₗ[F] V F) ∘ₗ S) :
    let zz := LinearMap.mulLeft F (tm F 2)
    let D := S ∘ₗ zz - zz ∘ₗ S
    D ∘ₗ zz = (algebraMap F (V F) (c u ^ 2) • (LinearMap.id : V F →ₗ[F] V F) - zz) ∘ₗ D := sorry
/-- `δ(f)` = (max exponent − min exponent) -/
def delta (f : V F) : ℤ := (WithBot.unbotD 0 (suppV F f).max) - (WithTop.untopD 0 (suppV F f).min)  -- max − min exponent
lemma delta_mul {f g : V F} (hf : f ≠ 0) (hg : g ≠ 0) : delta (f * g) = delta f + delta g := sorry
lemma delta_c_sub_z (hu : Adm u) : delta (algebraMap F (V F) (c u ^ 2) - tm F 2) = 2 := sorry
lemma delta_ge {f : V F} (hf : f ≠ 0) (n : ℕ) (g : V F) (hg : f = (algebraMap F (V F) (c u ^ 2) - tm F 2) ^ n * g) : (2 * n : ℤ) ≤ delta f := sorry
lemma eq_zero_of_dvd_all_pow (hu : Adm u) (f : V F) (hf : ∀ n : ℕ, ∃ g, f = (algebraMap F (V F) (c u ^ 2) - tm F 2) ^ n * g) : f = 0 := sorry
/-- Lemma 5.1 : an `F`-linear `S` with `S A = A⁻¹ S` commutes with `z`, i.e. is `Λ`-linear -/
theorem lamLinear_of_conj (hu : Adm u) (S : V F →ₗ[F] V F)
    (hS : S ∘ₗ (Aeq u : V F →ₗ[F] V F) = ((Aeq u)⁻¹ : V F ≃ₗ[F] V F) ∘ₗ S) (f : V F) :
    S (tm F 2 * f) = tm F 2 * S f := sorry

/-- the `Λ`-linear structure: `S` as an element of `End_Λ(V)`. -/
def toLamLinear (S : V F →ₗ[F] V F) (hS : ∀ f, S (tm F 2 * f) = tm F 2 * S f) : V F →ₗ[Lam F] V F := sorry

/-! ## §6  2 × 2 matrices over Λ -/

/-- Lemma 6.1 -/
lemma comm_Amat (hu : Adm u) (T : Matrix (Fin 2) (Fin 2) (Lam F)) (hT : T * Amat u = Amat u * T) :
    ∃ α β : Lam F, T = α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u := sorry

lemma det_comb (α β : Lam F) :
    ((α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u)).det = α ^ 2 + q u * α * β + β ^ 2 := sorry   -- (6.1)

/-- `ord γ` = smallest exponent in the support (`⊤` for `0`) ; `deg` is `Finset.max`. -/
def ord (γ : Lam F) : WithTop ℤ := (supp F γ).min
def deg' (γ : Lam F) : WithBot ℤ := (supp F γ).max
lemma ord_mul {a b : Lam F} (ha : a ≠ 0) (hb : b ≠ 0) : ord (a * b) = ord a + ord b := sorry
lemma deg_mul {a b : Lam F} (ha : a ≠ 0) (hb : b ≠ 0) : deg' (a * b) = deg' a + deg' b := sorry
lemma ord_w (hu : Adm u) : ord (w u) = 0 := sorry

/-- Lemma 6.2 -/
lemma ord_det (hu : Adm u) (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (2 * ord (α + β)) (2 * ord β + 1) := sorry

/-- `A` as an element of `GL₂(Λ)`; powers `Aᵢ` for `i : ℤ` are zpowers in this group. -/
def AGL (u : F) : Matrix.GeneralLinearGroup (Fin 2) (Lam F) := sorry   -- `Matrix.GeneralLinearGroup.mk'' (Amat u) (by simp [det_Amat])`

/-- Proposition 6.3 -/
theorem unit_comb (hu : Adm u) (α β : Lam F)
    (hT : IsUnit ((α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u)).det) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • Amat u
        = (C l * T j : Lam F) • (((AGL u ^ i : Matrix.GeneralLinearGroup (Fin 2) (Lam F)) : Matrix (Fin 2) (Fin 2) (Lam F))) := sorry

/-! ## §7  Proof of the theorem -/

/-- Proposition 7.1 (the heart of the matter): -/
theorem conj_classification (hu : Adm u) (S : V F ≃ₗ[F] V F) (hS : S * Aeq u * S⁻¹ = (Aeq u)⁻¹) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧ ∀ f : V F,
      S f = algebraMap F _ (l) * zHom F (T j) * (Aeq u ^ i) (tV F * f) := sorry

theorem sq_of_conj (hu : Adm u) (S : V F ≃ₗ[F] V F) (hS : S * Aeq u * S⁻¹ = (Aeq u)⁻¹) :
    ∃ (l : F) (j : ℤ), l ≠ 0 ∧ ∀ f : V F,
      (S * S) f = algebraMap F _ (l ^ 2) * tm F (4 * j + 2) * f := sorry

theorem sq_ne_one (hu : Adm u) (S : V F ≃ₗ[F] V F) (hS : S * Aeq u * S⁻¹ = (Aeq u)⁻¹) : S * S ≠ 1 := sorry

/-- `A` is not a product of two involutions of `GL(V)`. -/
theorem A_not_prod (hu : Adm u) : ¬ IsProdTwoInvolutions (Aeq u) := sorry

/-- existence of an admissible `u` when `#F ≥ 4`. -/
lemma exists_adm (h : 4 ≤ Cardinal.mk F) : ∃ u : F, Adm u := sorry

/-- **Theorem 1.1** -/
theorem main (h : 4 ≤ Cardinal.mk F) :
    ∃ A P : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F),
      IsLT A ∧ IsLowerTri P ∧ P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvolutions A ∧
      IsPeriod4 A ∧ IsPeriod4 P := sorry

end TwoInvol
