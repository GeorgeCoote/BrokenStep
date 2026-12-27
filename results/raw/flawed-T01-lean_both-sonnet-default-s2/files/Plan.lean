import Mathlib
open LaurentPolynomial

noncomputable section
namespace TwoInvol
variable {F : Type*} [Field F]

/-! ## Section 2: column-finite matrices = End of ℕ →₀ F -/
abbrev GLcf (F : Type*) [Field F] := (Module.End F (ℕ →₀ F))ˣ
/-- matrix entry a_{ij} (indices from 0 instead of 1) -/
def ent (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLower (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, i < j → ent φ i j = 0
def IsUniLower (φ : Module.End F (ℕ →₀ F)) : Prop := IsLower φ ∧ ∀ i, ent φ i i = 1
def Per4 (φ : Module.End F (ℕ →₀ F)) : Prop := ∀ i j, ent φ (i+4) (j+4) = ent φ i j
def IsInvolution {G : Type*} [Group G] (g : G) : Prop := g ^ 2 = 1
def ProdTwoInvol {G : Type*} [Group G] (g : G) : Prop := ∃ a b : G, a^2 = 1 ∧ b^2 = 1 ∧ g = a * b

/-- Lemma 2.1 (decreasing filtration) -/
theorem filtration_basis {W : Type*} [AddCommGroup W] [Module F W] (X : ℕ → Submodule F W)
    (hX0 : X 0 = ⊤) (hanti : Antitone X) (e : ℕ → W) (he : ∀ n, e n ∈ X n ∧ e n ∉ X (n+1)) :
    LinearIndependent F e ∧ (Submodule.span F (Set.range e) = ⊤ →
      ∀ n, X n = Submodule.span F (e '' {j | n ≤ j})) := sorry

/-! ## Section 3: the automorphism -/
abbrev V (F : Type*) [Field F] := LaurentPolynomial F
abbrev z : V F := T 2

structure Param (F : Type*) [Field F] where
  u : F
  h0 : u ≠ 0
  h1 : u ≠ 1
  h2 : u ≠ -1

/-- exists when |F| ≥ 4 -/
theorem exists_param (hF : 4 ≤ Nat.card F) (hfin : Finite F ∨ True) : Nonempty (Param F) := sorry

namespace Param
variable (P : Param F)
def m : F := P.u - 1
def p : V F := 1 + C (2*P.u-1) * z + C (P.u^2) * z^2
def r : V F := C P.m + C (P.u^2) * z
def s : V F := 1 - C (P.u^2) * z
def w : V F := C (P.u^2) * z - C (P.m^2)
def q : V F := 2 + z * P.w

def mulL (g : V F) : Module.End F (V F) := LinearMap.mulLeft F g

def LamLin (S : Module.End F (V F)) : Prop := S * mulL z = mulL z * S

/-- (3.2): A is the Λ-linear map with A 1 = p + t r, A t = -z r + t s. -/
def IsA (A : Module.End F (V F)) : Prop :=
  LamLin A ∧ A 1 = P.p + T 1 * P.r ∧ A (T 1) = -(z * P.r) + T 1 * P.s
theorem exists_unique_A : ∃! A : Module.End F (V F), P.IsA A := sorry   -- V = Λ ⊕ tΛ
def A : Module.End F (V F) := (P.exists_unique_A).choose
theorem A_spec : P.IsA P.A := (P.exists_unique_A).choose_spec.1

/-- Lemma 3.1 -/
theorem det_A : P.p * P.s + z * P.r ^ 2 = 1 := sorry                          -- (a)
theorem p_add_s : P.p + P.s = P.q := sorry                                      -- (a)
theorem A_sq : P.A * P.A - mulL P.q * P.A + 1 = 0 := sorry                      -- Cayley–Hamilton
def Ainv : Module.End F (V F) := mulL P.q - P.A
theorem A_mul_Ainv : P.A * P.Ainv = 1 ∧ P.Ainv * P.A = 1 := sorry              -- (a),(b)
theorem A_sub_one_sq : (P.A - 1)^2 = mulL (z * P.w) * P.A := sorry              -- (b)
theorem t_conj : mulL (T 1) * P.A = P.Ainv * mulL (T 1) := sorry                -- (c)

/-- A as an element of GL(V) -/
def Au : (Module.End F (V F))ˣ := ⟨P.A, P.Ainv, P.A_mul_Ainv.1, P.A_mul_Ainv.2⟩
def tu : (Module.End F (V F))ˣ :=
  ⟨mulL (T 1), mulL (T (-1)), sorry, sorry⟩

/-! ## Section 4: triangular basis -/
def c : F := -P.m / P.u
theorem c_ne : P.c ≠ 0 := sorry
theorem w_eq : P.w = C (P.u^2) * (T 1 - C P.c) * (T 1 + C P.c) := sorry         -- (4.1)
def W (n : ℕ) : Submodule F (V F) := LinearMap.range ((P.A - 1)^n)

/-- Lemma 4.1 -/
theorem W_even (k : ℕ) : P.W (2*k) = Submodule.map (mulL (P.w^k)) ⊤ := sorry
theorem W_odd (k : ℕ) :
    P.W (2*k+1) = Submodule.map (mulL (P.w^k * (T 1 - C P.c))) ⊤ := sorry

def h : V F := T 1 - C (P.c^2) * T (-1)
/-- (4.2) basis, indexed from 0: e 2k = h^k, e (2k+1) = h^k (t - c) -/
def e : ℕ → V F
  | n => if n % 2 = 0 then P.h ^ (n/2) else P.h ^ (n/2) * (T 1 - C P.c)

/-- Proposition 4.2 : the e_n form a basis; get the identification V ≃ ℕ →₀ F -/
theorem e_basis : ∃ b : Module.Basis ℕ F (V F), ∀ n, b n = P.e n := sorry
/-- transport of an endomorphism of V to ℕ →₀ F -/
def toCF (b : Module.Basis ℕ F (V F)) (φ : Module.End F (V F)) : Module.End F (ℕ →₀ F) :=
  b.repr.toLinearMap ∘ₗ φ ∘ₗ b.repr.symm.toLinearMap
theorem t_formula (k : ℕ) :
    T 1 * P.e (2*k) = C P.c * P.e (2*k) + P.e (2*k+1) ∧
    T 1 * P.e (2*k+1) = -(C P.c) * P.e (2*k+1) + C P.c * P.e (2*k+2) + P.e (2*k+3) := sorry
theorem A_lower (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = P.e n) : IsUniLower (toCF b P.A) := sorry
theorem t_lower (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = P.e n) : IsLower (toCF b (mulL (T 1))) := sorry
theorem periodic (b : Module.Basis ℕ F (V F)) (hb : ∀ n, b n = P.e n) :
    Per4 (toCF b P.A) ∧ Per4 (toCF b (mulL (T 1))) := sorry                     -- h² e_j = e_{j+4}

/-! ## Section 5 -/
/-- Lemma 5.1 -- see report: the paper's proof is flawed. -/
theorem lamLin_of_conj (S : Module.End F (V F)) (hS : S * P.A = P.Ainv * S) : LamLin S := sorry

/-! ## Section 6: 2×2 matrices over Λ.  Λ := F[z,z⁻¹] is `LaurentPolynomial F` itself (variable z),
  embedded in V by ι (T n ↦ T (2n)). -/
abbrev Lam (F : Type*) [Field F] := LaurentPolynomial F
axiom ι : Lam F →ₐ[F] V F -- plan: AddMonoidAlgebra.lift F ℤ (V F) (zpowersHom of unit z); image = F[t²,t⁻²]
/-- matrix of A in the Λ-basis (1,t), entries in Λ -/
def pΛ : Lam F := 1 + C (2*P.u-1) * T 1 + C (P.u^2) * T 1 ^ 2
def rΛ : Lam F := C P.m + C (P.u^2) * T 1
def sΛ : Lam F := 1 - C (P.u^2) * T 1
def qΛ : Lam F := 2 + T 1 * (C (P.u^2) * T 1 - C (P.m^2))
def AΛ : Matrix (Fin 2) (Fin 2) (Lam F) := !![P.pΛ, -(T 1 * P.rΛ); P.rΛ, P.sΛ]
/-- Λ-linear maps V → V  ≃  2×2 matrices over Λ (basis 1, t); determinant a unit iff bijective -/
theorem lamLin_equiv_matrix : True := trivial   -- plan: build via Module.Basis (Fin 2) Lam V, then `LinearMap.toMatrix`
theorem det_AΛ : P.AΛ.det = 1 := sorry

/-- Lemma 6.1 -/
theorem comm_AΛ (T' : Matrix (Fin 2) (Fin 2) (Lam F)) (h : T' * P.AΛ = P.AΛ * T') :
    ∃ α β : Lam F, T' = α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • P.AΛ := sorry
theorem det_comb (α β : Lam F) :
    (α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • P.AΛ).det = α^2 + P.qΛ*α*β + β^2 := sorry  -- (6.1)

-- order = lowest exponent
open Classical in
def ord (f : Lam F) : WithTop ℤ := ⨅ n ∈ {n : ℤ | f.coeff n ≠ 0}, (n : WithTop ℤ)   -- ⊤ for f = 0
open Classical in
def deg (f : Lam F) : WithBot ℤ := ⨆ n ∈ {n : ℤ | f.coeff n ≠ 0}, (n : WithBot ℤ)   -- ⊥ for f = 0

/-- Lemma 6.2 -/
theorem ord_det (α β : Lam F) (hβ : β ≠ 0) :
    ord (α^2 + P.qΛ*α*β + β^2) = min (2 * ord (α+β)) (2 * ord β + 1) := sorry

/-- Prop 6.3 : units of Λ are λ z^n -/
theorem units_Lam (a : Lam F) (ha : IsUnit a) : ∃ (l : F) (n : ℤ), l ≠ 0 ∧ a = C l * T n := sorry
theorem unit_det_comb (α β : Lam F) (hd : IsUnit (α^2 + P.qΛ*α*β + β^2)) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      α • (1 : Matrix (Fin 2) (Fin 2) (Lam F)) + β • P.AΛ = (C l * T j) • (P.AΛ ^ i) := sorry

/-! ## Section 7 -/
/-- Proposition 7.1 -/
theorem conj_inv_form (S : (Module.End F (V F))ˣ) (hS : (S : Module.End F (V F)) * P.A = P.Ainv * S) :
    ∃ (l : F) (i j : ℤ), l ≠ 0 ∧
      (S : Module.End F (V F)) = mulL (C l * T (2*j)) * ((P.Au ^ i : (Module.End F (V F))ˣ) : Module.End F (V F)) * mulL (T 1) := sorry
theorem conj_inv_sq (S : (Module.End F (V F))ˣ) (hS : (S : Module.End F (V F)) * P.A = P.Ainv * S) :
    ∃ (l : F) (j : ℤ), l ≠ 0 ∧ (S : Module.End F (V F)) ^ 2 = mulL (C (l^2) * T (4*j+2)) := sorry
theorem no_involution_conj (S : (Module.End F (V F))ˣ) (hS : (S : Module.End F (V F)) * P.A = P.Ainv * S) :
    S ^ 2 ≠ 1 := sorry

/-- not a product of two involutions in GL(V) -/
theorem A_not_prod_invol : ¬ ProdTwoInvol P.Au := sorry

end Param

/-- Theorem 1.1 -/
theorem main (hF : ∃ a b c d : F, [a,b,c,d].Nodup) :   -- at least four elements
    ∃ (A P : GLcf F), IsUniLower (A : Module.End F (ℕ →₀ F)) ∧ IsLower (P : Module.End F (ℕ →₀ F)) ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ ProdTwoInvol A ∧
      Per4 (A : Module.End F (ℕ →₀ F)) ∧ Per4 (P : Module.End F (ℕ →₀ F)) := sorry

end TwoInvol
