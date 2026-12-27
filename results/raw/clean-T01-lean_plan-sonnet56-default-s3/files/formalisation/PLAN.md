# Lean 4 formalisation plan: Theorem 1.1

`Skeleton.lean` (same folder) holds all definitions and statements. It compiles with Lean /
Mathlib v4.37.1:

    cd ~/mathlib_env && lake env lean <absolute path>/Skeleton.lean

## 0. Status

- `theorem_1_1 : Theorem11 F` is **derived from the stated lemmas**. Prop. 7.1 and the final
  argument are fully written.
- 38 statements are still `sorry`. So the theorem is **not yet formalised**: `#print axioms`
  shows `sorryAx`.
- **No axioms are needed.** The paper's proof is self-contained. Its references [1], [2], [6],
  [7] are used only in the introduction and remarks.
- Already proved, mostly to catch sign and index errors: Lemma 3.1(a), the matrix forms of
  3.1(b) and (c), the factorisation in Lemma 4.1, both formulas (4.3), the periodicity identity
  `e (n+4) = h² e n`, and (6.1).
- I checked the paper's argument by hand and found no error. That check is no substitute for
  proving the 38 remaining statements, and any of them could still need adjusting.

Out of scope: Examples 8.1, 8.2 and Remarks 8.3, 8.4. (Remark 8.4 would need [1], [2], [7].)

## 1. Design decisions

| Paper | Lean | Reason |
|---|---|---|
| Column-finite matrices, `GL_cf(F)` | `(Module.End F (ℕ →₀ F))ˣ`, entries via `entry` | Column-finiteness is automatic. `entry_mul` and `exists_of_columnFinite` certify that this is the matrix algebra. |
| `V = F[t,t⁻¹]` | `LaurentPolynomial F` | Ring structure and `IsDomain` come from Mathlib. |
| `Λ = F[z,z⁻¹] ⊆ V` | A second copy `Lam F`, with `expand : z ↦ t²` | An `Algebra Lam V` instance would clash with `Algebra.id`. |
| "Matrix of a Λ-linear map in basis 1, t" | `act : Matrix (Fin 2) (Fin 2) Λ →ₐ[F] End F V` | §6 becomes pure 2×2 matrix algebra. |
| "S is Λ-linear" | `Commute S (mulV (T 2))` | Equivalent to `S ∈ range act` (`mem_range_act_iff`). |
| Basis `e₁, e₂, …` | `e u n = h^(n/2) * (t-c)^(n%2)`, `n : ℕ` | **0-based.** The paper's `e_{2k+1}` is `e u (2k)`. |

## 2. Key definitions

```lean
abbrev EndCF (F) [Field F] := Module.End F (ℕ →₀ F)
def entry (φ : EndCF F) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLowerTriangular (φ : EndCF F) : Prop := ∀ i j, i < j → entry φ i j = 0
def IsLowerUnitriangular (φ : EndCF F) : Prop := IsLowerTriangular φ ∧ ∀ i, entry φ i i = 1
def IsDiagPeriodic (d : ℕ) (φ : EndCF F) : Prop := ∀ i j, entry φ (i+d) (j+d) = entry φ i j
def IsProductOfTwoInvolutions {G} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

def Theorem11 (F) [Field F] : Prop :=
  4 ≤ ENat.card F → ∃ A P : (EndCF F)ˣ,
    IsLowerUnitriangular (A : EndCF F) ∧ IsLowerTriangular (P : EndCF F) ∧
    P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProductOfTwoInvolutions A ∧
    IsDiagPeriodic 4 (A : EndCF F) ∧ IsDiagPeriodic 4 (P : EndCF F)

structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

def pp : Lam F := 1 + C (2*u - 1) * T 1 + C (u^2) * T 2
def rr : Lam F := C (m u) + C (u^2) * T 1                 -- m u = u - 1
def ss : Lam F := 1 - C (u^2) * T 1
def w  : Lam F := C (u^2) * T 1 - C (m u ^ 2)
def q  : Lam F := 2 + T 1 * w u
def expand : Lam F →ₐ[F] V F          -- z ↦ t²
def split : (Fin 2 → Lam F) ≃ₗ[F] V F  -- (a, b) ↦ expand a + t * expand b
def act : Matrix (Fin 2) (Fin 2) (Lam F) →ₐ[F] Module.End F (V F)
def Jmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![0, T 1; 1, 0]
def Cmat : Matrix (Fin 2) (Fin 2) (Lam F) := !![1 + C u * T 1, -(C u * T 1); 1, -1]
def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![pp u, -(T 1) * rr u; rr u, ss u]
def AmatU : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ   -- Amat, inverse = adjugate
def A : (Module.End F (V F))ˣ        -- `act` applied to `Amat`
def tU : (Module.End F (V F))ˣ       -- multiplication by t; this is P
def c : F := -(m u) / u
def h : V F := T 1 - C (c u ^ 2) * T (-1)
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((A u : Module.End F (V F)) - 1) ^ n)
def e (n : ℕ) : V F := h u ^ (n / 2) * (T 1 - C (c u)) ^ (n % 2)
def eB : Module.Basis ℕ F (V F)        -- the vectors e, shown to be a basis
def toCF : Module.End F (V F) ≃ₐ[F] EndCF F   -- matrix in the basis eB
abbrev mulRange (g : V F) : Submodule F (V F) := (Ideal.span {g}).restrictScalars F
def ord (f : Lam F) : WithTop ℤ := f.coeff.support.min    -- degree is Mathlib's `.degree`
```

## 3. Important intermediate results

Hypothesis `hu : Admissible u` is omitted below. The exact signatures are in the skeleton.

```lean
-- Module structure
theorem splitMap_bijective : Function.Bijective (splitMap (F := F))   -- V = Λ ⊕ tΛ
theorem mem_range_act_iff (S) : S ∈ Set.range act ↔ Commute S (mulV (T 2))

-- §3, §4
theorem tU_conj : tU F * A u * (tU F)⁻¹ = (A u)⁻¹
theorem Amat_sub_one_factor : Amat u - 1 = Jmat * (C u • Jmat + C (m u) • 1) * Cmat u
theorem W_even (k) : W u (2*k)   = mulRange (expand (w u) ^ k)
theorem W_odd  (k) : W u (2*k+1) = mulRange (expand (w u) ^ k * (T 1 - C (c u)))
theorem e_mem (n)     : e u n ∈ W u n
theorem e_not_mem (n) : e u n ∉ W u (n+1)
theorem W_eq_span (n) : W u n = Submodule.span F (e u '' Set.Ici n)   -- with eB, Prop. 4.2
theorem A_lowerUnitriangular : IsLowerUnitriangular (toCF u hu (A u))

-- §5
theorem commute_z_of_conj (S : Module.End F (V F)) (hS : S * A u = ((A u)⁻¹ : _ˣ) * S) :
    Commute S (mulV (T 2))

-- §6
theorem exists_eq_of_commute (M) (hM : Commute M (Amat u)) : ∃ α β, M = α • 1 + β • Amat u
theorem ord_norm (α β) (hβ : β ≠ 0) :
    ord (α^2 + q u * α * β + β^2) = min (ord (α+β) + ord (α+β)) (ord β + ord β + 1)
theorem no_positive_orbit (β : ℤ → Lam F) (μ : F) (n : ℤ) (hn : n ≤ 1)
    (hne : ∀ i, β i ≠ 0) (hord : ∀ i, 0 ≤ ord (β i))
    (hrec : ∀ i, β (i+1) + β (i-1) = q u * β i)
    (hinv : ∀ i, β i ^ 2 - β (i-1) * β (i+1) = C μ * T n) : False
theorem unit_in_centraliser (α β) (hdet : IsUnit (α • 1 + β • Amat u).det) :
    ∃ (lam : F) (j i : ℤ), lam ≠ 0 ∧ α • 1 + β • Amat u = (C lam * T j) • ↑(AmatU u ^ i)

-- §7 (proved in the skeleton)
theorem conj_normal_form (S : (Module.End F (V F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ lam j i, lam ≠ 0 ∧ (S : Module.End F (V F)) =
      mulV (C lam * T (2*j)) * ↑(A u ^ i * tU F)
theorem conj_sq_ne_one (S) (hS : S * A u * S⁻¹ = (A u)⁻¹) : S ^ 2 ≠ 1
theorem A_not_product : ¬ IsProductOfTwoInvolutions (A u)
theorem theorem_1_1 : Theorem11 F
```

## 4. Work packages, in order

Sizes are rough judgements: S is routine, M needs some care, L is the bulk of the work.

**WP1. Laurent polynomial toolkit (M).** Do this first.
- `expand_injective`, `splitMap_bijective`: first prove that the coefficient of `splitMap x` at
  `2n` is `(x 0).coeff n`, and at `2n+1` is `(x 1).coeff n`.
- `ord_mul`, `degree_mul`: use the extreme coefficients
  (`AddMonoidAlgebra.supDegree_mul`); for `ord`, apply `LaurentPolynomial.invert`.
- `isUnit_iff_monomial`: from `ord f + degree f` additivity applied to `f * g = 1`.
- Also needed, and worth stating as helpers: `ord (x+y) = ord x` when `ord x < ord y`, and the
  analogue for `degree`.

**WP2. The action (S/M).** `act_injective`, `act_scalar`, `act_Jmat`, `mem_range_act_iff`,
`isUnit_det_of_isUnit_act`.
- For `mem_range_act_iff`, commuting with `z` gives commuting with `z⁻¹`, hence with all of `Λ`
  (`LaurentPolynomial.induction_on'`). The columns of the matrix are `split.symm (S 1)` and
  `split.symm (S t)`.
- For the determinant, the inverse of `act M` also commutes with `z`, so it is `act N`.
  Injectivity gives `M * N = 1`.

**WP3. §3 (S).** `exists_admissible`, `tU_conj`, `A_add_inv`: transport the proved matrix
identities through `act`. In characteristic 2 there are only two excluded elements, which is
harmless.

**WP4. §4 filtration and basis (L).**
- `linearIndependent_of_filtration`, `filtration_eq_span`: general linear algebra, Lemma 2.1.
- `W_antitone` is immediate. For `W_even`, use `(A-1)^{2k} = (zw)^k A^k` (`Amat_sub_one_sq`)
  and surjectivity of `A`. For `W_odd`, use `Amat_sub_one_factor` and `det_Cmat`.
- `e_mem`, `e_not_mem`: use `w = u² t h`. Non-membership reduces to `t - c` and `t + c` not
  being units (two-term support, since `c ≠ 0`), then cancel `h^k` in the domain `V`.
- `span_e`: the span contains 1 and is stable under `t` and `t⁻¹`. Use `t_mul_e_*` and
  `t⁻¹ = c⁻² (t - h)`.

**WP5. Matrix properties (M).** `A_lowerUnitriangular` (from `(A-1) W n ≤ W (n+1)` and
`W_eq_span`), `tU_lowerTriangular`, `periodic_of_commute`, `A_periodic`, `tU_periodic`.

**WP6. §5 (S/M).** `D_mul_z`, then `eq_zero_of_forall_pow_dvd` (degree minus order is at
least `2n`), then `commute_z_of_conj` via `D = (c² - z)^n D z^{-n}`.

**WP7. §6 (L).** The mathematical core.
- `exists_eq_of_commute`: two entries of `M A = A M`; cancel `r ≠ 0` and the unit `u(u+1)z`.
- `ord_norm`: substitute `γ = α + β`; exactly one of three terms has least order.
- `exists_orbit`: take `(a i, b i)` to be the `i`-th power of the equivalence
  `(a, b) ↦ (-b, a + q b)` of `Λ × Λ`.
- `no_positive_orbit`: pick `i` minimising `degree (β i)` (`Int.exists_least_of_bdd`).
- `unit_in_centraliser`: reduce the exponent of `det` to `{0,1}` by a power of `z`; use
  `ord_norm` to get `ord (b i) ≥ 0`; then some `b i = 0`.

**WP0. Faithfulness (S).** `entry_injective`, `entry_mul`, `exists_of_columnFinite`. These can
be done at any time, since `theorem_1_1` does not depend on them.

Dependencies: WP1 → WP2 → WP3 → WP4 → WP5. WP6 and WP7 build on WP1–WP3 only, and are
independent of each other and of WP4 and WP5.

## 5. Details the paper leaves implicit

- `S` commuting with `z` also commutes with `z⁻¹`.
- A Λ-linear bijection has unit determinant, because its inverse is Λ-linear.
- `α² = μzⁿ` with `n ∈ {0,1}` forces `α` to be a constant and `n = 0`.
- A minimal degree exists only because all `β i` have non-negative order.
- `P⁻¹` is also lower triangular. The theorem does not ask for this, so it is not stated.
