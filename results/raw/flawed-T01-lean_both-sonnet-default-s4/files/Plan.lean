import Mathlib

open LaurentPolynomial Module

noncomputable section
namespace NhanTheorem

variable (F : Type*) [Field F]

/-- `V = F[t,t⁻¹]`, and `Λ = F[z,z⁻¹]` (a second copy of the Laurent polynomial ring). -/
abbrev V := LaurentPolynomial F
abbrev Λ := LaurentPolynomial F

/-- `ι : Λ → V`, `z ↦ t^2`. -/
def ι : Λ F →ₐ[F] V F := sorry  -- e.g. `AddMonoidAlgebra.mapDomainAlgHom` along `n ↦ 2n`

/-- `V` as a `Λ`-module via `ι`. -/
instance : Module (Λ F) (V F) := Module.compHom (V F) (ι F).toRingHom

/-- `V` is free over `Λ` with basis `1, t` (`f = a(z) + t b(z)`). -/
def bV : Basis (Fin 2) (Λ F) (V F) := sorry
theorem bV_zero : bV F 0 = 1 := sorry
theorem bV_one : bV F 1 = T 1 := sorry

/-! ### Section 2 : `GL_cf(F)` as automorphisms of `ℕ →₀ F` -/

abbrev GLcf := (Module.End F (ℕ →₀ F))ˣ
variable {F}
/-- matrix entry `(i,j)`: coefficient of `e_i` in `φ e_j` (0-indexed). -/
def entry (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLowerTri (g : GLcf F) : Prop := ∀ i j : ℕ, i < j → entry (g : Module.End F (ℕ →₀ F)) i j = 0
def IsLT (g : GLcf F) : Prop := IsLowerTri g ∧ ∀ i, entry (g : Module.End F (ℕ →₀ F)) i i = 1
def Periodic4 (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, entry φ (i+4) (j+4) = entry φ i j

def IsProdTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

/-- Lemma 2.1 (0-indexed). -/
theorem lemma_2_1 {M : Type*} [AddCommGroup M] [Module F M] (X : ℕ → Submodule F M)
    (hX : Antitone X) (hX0 : X 0 = ⊤) (e : ℕ → M) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-! ### Section 3 : the automorphism -/

/-- admissible parameter: `u ∉ {0,1,-1}`. -/
structure Adm (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

variable (a : Adm F)

def Adm.m : F := a.u - 1
def zz : Λ F := T 1
def tV : V F := T 1
def Adm.p : Λ F := 1 + C (2*a.u-1) * zz + C (a.u^2) * zz^2
def Adm.r : Λ F := C a.m + C (a.u^2) * zz
def Adm.s : Λ F := 1 - C (a.u^2) * zz
def Adm.w : Λ F := C (a.u^2) * zz - C (a.m^2)
def Adm.q : Λ F := 2 + zz * a.w
def Adm.mat : Matrix (Fin 2) (Fin 2) (Λ F) := !![a.p, -(zz * a.r); a.r, a.s]

/-- The `Λ`-linear map `A` with matrix (3.2) in the basis `1, t`. -/
def Adm.Alam : V F →ₗ[Λ F] V F := Matrix.toLin (bV F) (bV F) a.mat
/-- `A` as `F`-linear map and its inverse. -/
def Adm.A (a : Adm F) : Module.End F (V F) := sorry
def Adm.Ainv (a : Adm F) : Module.End F (V F) := sorry

theorem lemma_3_1a : a.mat.det = 1 ∧ a.p + a.s = a.q := sorry
theorem Adm.A_mul_Ainv : a.A * a.Ainv = 1 ∧ a.Ainv * a.A = 1 := sorry
theorem lemma_3_1b (v : V F) : a.A v + a.Ainv v = ι F a.q * v := sorry
theorem lemma_3_1b' (v : V F) : (a.A - 1) ((a.A - 1) v) = ι F (zz * a.w) * a.A v := sorry
theorem lemma_3_1c (v : V F) : (tV : V F) * a.A (T (-1) * v) = a.Ainv v := sorry

/-! ### Section 4 : triangular basis -/

def Adm.c : F := -a.m / a.u
def Adm.h : V F := T 1 - C (a.c^2) * T (-1)
/-- (4.2), 0-indexed: `e (2k) = h^k`, `e (2k+1) = h^k (t - c)`. -/
def Adm.e (n : ℕ) : V F := if n % 2 = 0 then a.h ^ (n/2) else a.h ^ (n/2) * (T 1 - C a.c)
/-- `W n = (A - id)^n V`. -/
def Adm.W (a : Adm F) (n : ℕ) : Submodule F (V F) := LinearMap.range ((a.A - 1) ^ n)

/-- Lemma 4.1 -/
theorem lemma_4_1 (k : ℕ) :
    a.W (2*k) = LinearMap.range (LinearMap.mulLeft F (ι F a.w ^ k)) ∧
    a.W (2*k+1) = LinearMap.range (LinearMap.mulLeft F (ι F a.w ^ k * (T 1 - C a.c))) := sorry
  -- (as subspaces: `(Ideal.span _ : Set (V F))`, or `LinearMap.range (LinearMap.mulLeft F g)`)

/-- Prop 4.2 : basis, LT, and the formula (4.3) for `t`. -/
theorem prop_4_2_basis : ∃ b : Basis ℕ F (V F), ∀ n, b n = a.e n := sorry
theorem prop_4_2_W (b : Basis ℕ F (V F)) (hb : ∀ n, b n = a.e n) (n : ℕ) :
    a.W n = Submodule.span F (a.e '' {j | n ≤ j}) := sorry
theorem prop_4_2_t (k : ℕ) :
    tV * a.e (2*k) = C a.c * a.e (2*k) + a.e (2*k+1) ∧
    tV * a.e (2*k+1) = - C a.c * a.e (2*k+1) + C a.c * a.e (2*k+2) + a.e (2*k+3) := sorry
theorem prop_4_2_periodic (j : ℕ) :
    a.h^2 * a.e j = a.e (j+4) := sorry

/-! ### Section 5 -/
theorem lemma_5_1 (S : Module.End F (V F)) (hS : S * a.A = a.Ainv * S) :
    S * LinearMap.mulLeft F (ι F zz) = LinearMap.mulLeft F (ι F zz) * S := sorry

/-! ### Section 6 : 2×2 matrices over Λ -/
theorem lemma_6_1 (T' : Matrix (Fin 2) (Fin 2) (Λ F)) (h : T' * a.mat = a.mat * T') :
    ∃ α β : Λ F, T' = α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • a.mat := sorry
theorem det_formula (α β : Λ F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • a.mat).det = α^2 + a.q*α*β + β^2 := sorry
/-- `ord` = `LaurentPolynomial` lowest exponent; defined e.g. via `Polynomial.natTrailingDegree`
  after shifting, or as `(AddMonoidAlgebra.coeff f).support.min'`. -/
def ordL (f : Λ F) : ℤ := if h : (AddMonoidAlgebra.coeff f).support.Nonempty then (AddMonoidAlgebra.coeff f).support.min' h else 0
def degL (f : Λ F) : ℤ := if h : (AddMonoidAlgebra.coeff f).support.Nonempty then (AddMonoidAlgebra.coeff f).support.max' h else 0
theorem lemma_6_2 (α β : Λ F) (hβ : β ≠ 0) :
    ordL (α^2 + a.q*α*β + β^2) = min (2 * ordL (α+β)) (2 * ordL β + 1) := sorry
  -- (careful: ordL 0 should be ⊤; use `WithTop ℤ`)
def Adm.matInv : Matrix (Fin 2) (Fin 2) (Λ F) := !![a.s, zz * a.r; -a.r, a.p]
theorem prop_6_3 (α β : Λ F) (hdet : IsUnit (α^2 + a.q*α*β + β^2)) :
    ∃ (l : F) (_ : l ≠ 0) (j : ℤ) (i : ℕ),
      α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • a.mat = (C l * T j) • a.mat ^ i ∨
      α • (1 : Matrix (Fin 2) (Fin 2) (Λ F)) + β • a.mat = (C l * T j) • a.matInv ^ i := sorry

/-! ### Section 7 -/
theorem prop_7_1 (S : (V F ≃ₗ[F] V F)) (hS : ∀ v, S (a.A (S.symm v)) = a.Ainv v) :
    ∃ (l : F) (_ : l ≠ 0) (i j : ℤ), (∀ v, S (S v) = C l ^ 2 * T (4*j+2) * v) ∧ 4*j+2 ≠ 0 := sorry

theorem main (hF : 4 ≤ Nat.card F) :   -- F with at least 4 elements (incl. infinite: use `Cardinal`)
    ∃ A P : GLcf F, IsLT A ∧ IsLowerTri P ∧ P * A * P⁻¹ = A⁻¹ ∧
      Periodic4 (A : Module.End F (ℕ →₀ F)) ∧ Periodic4 (P : Module.End F (ℕ →₀ F)) ∧
      ¬ IsProdTwoInvolutions A := sorry

end NhanTheorem
