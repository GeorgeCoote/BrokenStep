import Mathlib

open LaurentPolynomial Matrix

namespace TwoInvolutions

variable (F : Type*) [Field F]

/-- V = F[t,t⁻¹] and Λ = F[z,z⁻¹] (a separate copy; z ↦ t² via `ι`). -/
abbrev V := LaurentPolynomial F
abbrev Λ := LaurentPolynomial F

/-- Admissible parameter: needs |F| ≥ 4. -/
structure Param where
  u : F
  u0 : u ≠ 0
  u1 : u ≠ 1
  um1 : u ≠ -1

lemma exists_param (h : 4 ≤ Nat.card F) : Nonempty (Param F) := sorry  -- counting, §3

variable {F}
variable (c : Param F)

/-! ## §3 -/
noncomputable section
def t : V F := T 1
def z : Λ F := T 1
/-- ι : Λ → V, z ↦ t². -/
def ι : Λ F →ₐ[F] V F := AddMonoidAlgebra.mapDomainAlgHom F F (nsmulAddMonoidHom 2 : ℤ →+ ℤ)

def Param.m (c : Param F) : F := c.u - 1
def p : Λ F := 1 + C (2*c.u-1) * z + C (c.u^2) * z^2
def r : Λ F := C (c.m) + C (c.u^2) * z
def s : Λ F := 1 - C (c.u^2) * z
def w : Λ F := C (c.u^2) * z - C (c.m^2)
def q : Λ F := 2 + z * w c

/-- Λ-module structure of V: V = Λ·1 ⊕ Λ·t. Ψ(a,b) = ι a + t ι b. -/
def Ψ : (Fin 2 → Λ F) →ₗ[F] V F := sorry
lemma Ψ_bijective : Function.Bijective (Ψ (F := F)) := sorry
def Φ : (Fin 2 → Λ F) ≃ₗ[F] V F := LinearEquiv.ofBijective _ Ψ_bijective

/-- transport of a 2×2 matrix over Λ to an F-endomorphism of V. -/
def toEnd (M : Matrix (Fin 2) (Fin 2) (Λ F)) : Module.End F (V F) :=
  (Φ.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars F)) ∘ₗ Φ.symm.toLinearMap

def Amat : Matrix (Fin 2) (Fin 2) (Λ F) := !![p c, -(z * r c); r c, s c]
def Jmat : Matrix (Fin 2) (Fin 2) (Λ F) := !![0, z; 1, 0]
def A : Module.End F (V F) := toEnd (Amat c)

lemma toEnd_mul (M N) : toEnd (F := F) (M * N) = toEnd M * toEnd N := sorry
lemma toEnd_one : toEnd (F := F) 1 = 1 := sorry
lemma toEnd_J : toEnd (F := F) Jmat = LinearMap.mulLeft F (t : V F) := sorry
lemma toEnd_scalar (g : Λ F) : toEnd (F := F) (g • 1) = LinearMap.mulLeft F (ι g) := sorry
/-- F-linear S is Λ-linear iff S z = z S, iff it is `toEnd M` for a unique M. -/
lemma exists_matrix_of_commutes (S : Module.End F (V F))
    (hS : S * LinearMap.mulLeft F (ι z) = LinearMap.mulLeft F (ι z) * S) :
    ∃! M, S = toEnd M := sorry

lemma three_one_a : (Amat c).det = 1 ∧ p c + s c = q c := sorry
lemma three_one_b : Amat c + (Amat c)⁻¹ = q c • 1 ∧
    (Amat c - 1)^2 = (z * w c) • Amat c := sorry
lemma three_one_c : Jmat * Amat c = (Amat c)⁻¹ * Jmat := sorry
/-- A as a unit of End(V) = GL(V). -/
def Aunit (c : Param F) : (Module.End F (V F))ˣ := sorry   -- inverse is toEnd (q•1 - Amat), by 3.1(a),(b)
lemma Aunit_val : (Aunit c : Module.End F (V F)) = A c := sorry
def tUnit : (Module.End F (V F))ˣ := sorry   -- mult by t, inverse mult by t⁻¹
lemma t_A : tUnit (F := F) * Aunit c * (tUnit)⁻¹ = (Aunit c)⁻¹ := sorry    -- 3.1(c)

/-! ## §2 filtration lemma -/
lemma filtration_lin_indep {X : ℕ → Submodule F (V F)} (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) : LinearIndependent F e := sorry
lemma filtration_eq_span {X : ℕ → Submodule F (V F)} (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → V F) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) (hs : Submodule.span F (Set.range e) = ⊤)
    (n : ℕ) : X n = Submodule.span F (e '' Set.Ici n) := sorry

/-! ## §4 triangular basis -/
def cc : F := -(c.m) / c.u
lemma cc_ne : cc c ≠ 0 := sorry
lemma w_factor : ι (w c) = C (c.u^2) * (t - C (cc c)) * (t + C (cc c)) := sorry  -- (4.1)

def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((A c - 1)^n)
lemma W_even (k : ℕ) : W c (2*k) = Submodule.span F {x | ∃ y, x = ι (w c)^k * y} := sorry
lemma W_odd (k : ℕ) : W c (2*k+1) =
    (Submodule.span F {x | ∃ y, x = ι (w c)^k * (t - C (cc c)) * y}) := sorry   -- Lemma 4.1

def h : V F := t - C (cc c ^2) * T (-1)
/-- e₁,e₂,… (0-indexed: e (2k) = hᵏ, e (2k+1) = hᵏ (t-c)). -/
def e : ℕ → V F := fun n => if n % 2 = 0 then h c ^ (n/2) else h c ^ (n/2) * (t - C (cc c))

lemma e_span : Submodule.span F (Set.range (e c)) = ⊤ := sorry
def eBasis (c : Param F) : Module.Basis ℕ F (V F) := sorry  -- from filtration_lin_indep + e_span
lemma W_eq_span (n : ℕ) : W c n = Submodule.span F (e c '' Set.Ici n) := sorry

/-- matrix of φ in basis e, as in the paper. -/
def mat (c : Param F) (φ : Module.End F (V F)) : Matrix ℕ ℕ F := fun i j => (eBasis c).repr (φ (eBasis c j)) i

lemma A_lowerUni : (∀ i j, i < j → mat c (A c) i j = 0) ∧ ∀ i, mat c (A c) i i = 1 := sorry
lemma t_lower (i j) (hij : i < j) : mat c (LinearMap.mulLeft F t) i j = 0 := sorry
lemma t_formula (k : ℕ) :
    LinearMap.mulLeft F t (e c (2*k)) = cc c • e c (2*k) + e c (2*k+1) ∧
    LinearMap.mulLeft F t (e c (2*k+1)) =
      -(cc c) • e c (2*k+1) + cc c • e c (2*k+2) + e c (2*k+3) := sorry     -- (4.3)
lemma periodic (φ : Module.End F (V F))
    (hφ : φ * LinearMap.mulLeft F (h c ^ 2) = LinearMap.mulLeft F (h c ^ 2) * φ) (i j) :
    mat c φ (i+4) (j+4) = mat c φ i j := sorry   -- applied to φ = A, t

/-! ## §5 -/
lemma conj_lambda_linear (S : Module.End F (V F)) (hS : S * A c = ((Aunit c)⁻¹ : (Module.End F (V F))ˣ) * S) :
    S * LinearMap.mulLeft F (ι z) = LinearMap.mulLeft F (ι z) * S := sorry
  -- uses: derivation D(g)=g' D z on Λ, D(q)=0, V domain

/-! ## §6 -/
lemma commute_amat (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * Amat c = Amat c * T') :
    ∃ α β : Λ F, T' = α • 1 + β • Amat c := sorry                             -- Lemma 6.1
lemma det_comb (α β : Λ F) : (α • 1 + β • Amat c).det = α^2 + q c * α * β + β^2 := sorry
/-- order = lowest exponent (`Polynomial`-free: define via `support.min'`), ⊤ for 0. -/
def ord (f : Λ F) : WithTop ℤ := f.coeff.support.inf (fun n => (n : WithTop ℤ))
def deg (f : Λ F) : WithBot ℤ := f.coeff.support.sup (fun n => (n : WithBot ℤ))
lemma ord_mul (f g : Λ F) : ord (f*g) = ord f + ord g := sorry
lemma deg_mul {f g : Λ F} (hf : f ≠ 0) (hg : g ≠ 0) : deg (f*g) = deg f + deg g := sorry
lemma ord_w : ord (w c) = 0 := sorry
lemma ord_comb {α β : Λ F} (hβ : β ≠ 0) :
    ord (α^2 + q c * α * β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry  -- 6.2
lemma units_Lambda (f : Λ F) : IsUnit f ↔ ∃ (l : F) (n : ℤ), l ≠ 0 ∧ f = C l * T n := sorry
lemma prop_6_3 (α β : Λ F) (hd : IsUnit (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat c).det) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • Amat c = (C l * T j : Λ F) • (Amat c)^i := sorry

/-! ## §7 -/
lemma prop_7_1 (S : (Module.End F (V F))ˣ) (hS : S * Aunit c * S⁻¹ = (Aunit c)⁻¹) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) =
        LinearMap.mulLeft F (C l * T (2*j) : V F) * ((Aunit c ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) * LinearMap.mulLeft F t ∧
      (S : Module.End F (V F))^2 = LinearMap.mulLeft F (C (l^2) * T (4*j+2) : V F) := sorry
lemma not_sq_one (S : (Module.End F (V F))ˣ) (hS : S * Aunit c * S⁻¹ = (Aunit c)⁻¹) : S^2 ≠ 1 := sorry

lemma not_product_of_involutions :
    ¬ ∃ S₁ S₂ : (Module.End F (V F))ˣ, S₁^2 = 1 ∧ S₂^2 = 1 ∧ Aunit c = S₁ * S₂ := sorry

/-! ## Theorem 1.1, stated for column-finite matrices -/
/-- GL_cf(F) = automorphisms of F^(ℕ) (column-finite invertible matrices); matrix entry (i,j) = i-th coord of φ(e_j). -/
def cfMat {F : Type*} [Field F] (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i

theorem theorem_1_1 {F : Type*} [Field F] (hF : 4 ≤ Nat.card F) :
    ∃ A P : (Module.End F (ℕ →₀ F))ˣ,
      (∀ i j, i < j → cfMat (A : Module.End F (ℕ →₀ F)) i j = 0) ∧ (∀ i, cfMat (A : Module.End F (ℕ →₀ F)) i i = 1) ∧       -- A ∈ LT(F)
      (∀ i j, i < j → cfMat (P : Module.End F (ℕ →₀ F)) i j = 0) ∧                                 -- P lower triangular
      P * A * P⁻¹ = A⁻¹ ∧
      (∀ i j, cfMat (A : Module.End F (ℕ →₀ F)) (i+4) (j+4) = cfMat (A : Module.End F (ℕ →₀ F)) i j) ∧
      (∀ i j, cfMat (P : Module.End F (ℕ →₀ F)) (i+4) (j+4) = cfMat (P : Module.End F (ℕ →₀ F)) i j) ∧
      ¬ ∃ S₁ S₂ : (Module.End F (ℕ →₀ F))ˣ, S₁^2 = 1 ∧ S₂^2 = 1 ∧ A = S₁ * S₂ := sorry
end
end TwoInvolutions
