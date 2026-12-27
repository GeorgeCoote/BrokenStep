# Formalisation plan for Theorem 1.1

Companion file: `Theorem11.lean`. It compiles with the installed Mathlib and has 41 `sorry`s
and no new `axiom`s. All definitions are written out, although `split`, `AmatU` and `basis`
rest on lemmas that are still `sorry`. The deductions of Prop. 7.1 and Theorem 1.1 from the lemmas are fully
proved, so the list of intermediate statements is sufficient.

## 0. Scope and axioms

- **No literature axioms are needed.** The proof of Theorem 1.1 is elementary linear and
  commutative algebra. The cited results of Wonenburger, Djoković, Hoffman–Paige and
  de Seguins Pazzis appear only in the introduction and remarks.
- Remarks 8.3 and 8.4 and the examples are out of scope. Remark 8.4 would need the
  finite-dimensional two-involutions theorem as an axiom.
- I found no error in the proof on reading it. That is a hand check, not a Lean verification.

## 1. Design decisions

| Paper | Lean | Reason |
|---|---|---|
| column-finite matrices, `GL_cf(F)` | `Module.End F (ℕ →₀ F)` and its units | column-finiteness is automatic; `entry φ i j` recovers the matrix |
| `LT(F)` | unit with `IsLowerUnitriangular` | |
| indices 1, 2, 3, … | 0, 1, 2, … | `e n` in Lean is `e_{n+1}` |
| `V = F[t,t⁻¹]` | `F[T;T⁻¹]` | need the ring structure for §4 |
| `Λ = F[z,z⁻¹] ⊂ V` | a second copy of `F[T;T⁻¹]`, embedded by `expand2 : z ↦ t²` | degree and order are then in `z` directly; no subring or `Algebra` instance diamond |
| V free over Λ on `1, t` | `split : (Fin 2 → Λ) ≃ₗ[F] V` | |
| Λ-linear maps | image of `op : Matrix (Fin 2) (Fin 2) Λ →ₐ[F] End F V` | §6 is pure matrix algebra; §4–5 use `op` |

## 2. Key definitions

```lean
def entry (φ : Module.End F (ℕ →₀ F)) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLowerTriangular φ   : Prop := ∀ i j, i < j → entry φ i j = 0
def IsLowerUnitriangular φ : Prop := IsLowerTriangular φ ∧ ∀ i, entry φ i i = 1
def IsPeriodic (d : ℕ) φ  : Prop := ∀ i j, entry φ (i + d) (j + d) = entry φ i j
def IsProductOfTwoInvolutions (g : G) : Prop := ∃ a b, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

def ord (f : F[T;T⁻¹]) : WithTop ℤ := f.coeff.support.min     -- degree is in Mathlib

def p u := 1 + C (2*u - 1) * T 1 + C (u^2) * T 2
def r u := C (u - 1) + C (u^2) * T 1
def s u := 1 - C (u^2) * T 1
def w u := C (u^2) * T 1 - C ((u-1)^2)
def q u := 2 + T 1 * w u
def Amat u : Mat2 F := !![p u, -(T 1 * r u); r u, s u]
def c u := -((u - 1) / u)
def h u := T 1 - C (c u ^ 2) * T (-1)
def e u (n : ℕ) := h u ^ (n / 2) * (if Even n then 1 else T 1 - C (c u))
def W u (n : ℕ) := LinearMap.range (((A u).val - 1) ^ n)
```

## 3. Target and main intermediate results

```lean
theorem theorem_1_1 (F) [Field F] (hF : 4 ≤ ENat.card F) :
    ∃ A P : GLcf F, IsLowerUnitriangular A.val ∧ IsLowerTriangular P.val ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProductOfTwoInvolutions A ∧
      IsPeriodic 4 A.val ∧ IsPeriodic 4 P.val
```

| Paper | Lean name | Content | Hypotheses on `u` |
|---|---|---|---|
| Lemma 2.1 | `linearIndependent_of_filtration`, `filtration_eq_span` | adapted vectors to a filtration | – |
| Lemma 3.1 | `det_Amat`, `trace_Amat`, `A_add_inv`, `A_sub_one_sq`, `t_conj_A` | `det = 1`, `tAt⁻¹ = A⁻¹` | – |
| Lemma 4.1 | `W_even`, `W_odd` | `W₂ₖ = wᵏV`, `W₂ₖ₊₁ = wᵏ(t−c)V` | `u≠0` |
| Prop 4.2 | `basis`, `toMat_A_unitriangular`, `toMat_t_lower`, `toMat_periodic` | triangular periodic basis | `u≠0,1` |
| Lemma 5.1 | `eq_zero_of_twisted_commute`, `commute_Z_of_conj` | conjugators are Λ-linear | `u≠0,1` |
| Lemma 6.1 | `centraliser_Amat` | centraliser is `Λ·I + Λ·A` | `u≠0,−1` |
| Lemma 6.2 | `ord_norm_form` | `ord(α²+qαβ+β²)` | `u≠1` |
| Prop 6.3 | `no_nonvanishing_orbit`, `unit_pencil_classification` | unit determinant ⇒ `λzʲAⁱ` | `u≠0,1` |
| Prop 7.1 | `conjugator_classification` (proved), `conjugator_sq`, `conjugator_sq_ne_one` (proved) | `S = λzʲAⁱt`, `S² ≠ 1` | `u≠0,1,−1` |

The full statements are in `Theorem11.lean`.

## 4. Work packages, in order

The packages after WP1 are largely independent of one another.

**WP1. Model of V (infrastructure, do first).** `splitFun_bijective`, `op_injective`,
`op_Jmat`, `op_scalar`, `exists_matrix_of_commute_Z`, `isUnit_det_of_isUnit_op`.
- `splitFun_bijective`: the inverse takes coefficients at `2n` and `2n+1`
  (`Finsupp.comapDomain`).
- `exists_matrix_of_commute_Z`: conjugate `S` by `split`. It commutes with the scalar `T 1`,
  hence also with `T (-1)`, hence with all of Λ by `LaurentPolynomial.induction_on`. So it is
  Λ-linear; take `Matrix.toLinAlgEquiv'.symm`.

**WP2. Degree and order.** `ord_mul`, `degree_mul`, `isUnit_iff_monomial`. Use the
`supDegree`/`infDegree` lemmas in `Mathlib/Algebra/MonoidAlgebra/Degree.lean`.
`isUnit_iff_monomial` then follows by comparing `ord` and `degree` of `f * g = 1`.
You also need the rules for `ord` and `degree` of a sum with distinct extreme terms.

**WP3. Lemma 3.1.** Matrix identities: `Matrix.det_fin_two`, `ring_nf`, `map_sub C`,
`map_pow C`. Then transport along `op`.

**WP4. §4 and matrices.**
0. `linearIndependent_of_filtration`, `filtration_eq_span` (Lemma 2.1, as in the paper).
1. `A − 1 = mult(t(ut+m)) ∘ op Cmat` with `det Cmat = −1`. This is an extra lemma to add.
   It gives `W 1`, and then `W_even` and `W_odd` via `A_sub_one_sq`.
2. `w = u² t h`, so `wᵏV = hᵏV`. Then `e_mem` is immediate.
3. `e_notMem`: cancel `hᵏ` and show that `t ± c` is not a unit (by WP2).
4. `span_e`: the span is stable under `t` (the recurrences) and under `t⁻¹ = c⁻²(t − h)`,
   and contains 1.
5. Triangularity: `toMat_*` follow from `filtration_eq_span` and `Module.Basis.mem_span_image`.
   For `t`, use the two recurrences.
6. Periodicity: `e_add_four`, `h_sq_mem`, `A_commute_h_sq`, `t_commute_h_sq`, then
   `toMat_periodic`.

**WP5. Lemma 5.1.** Derive `S` commutes with `op (q • 1)`, then `D * Z = op((c² − z)•1) * D`
for `D = S*Z − Z*S`. In `eq_zero_of_twisted_commute`, iterate to get
`range D ⊆ (c² − t²)ⁿ V` for all `n`. A non-zero `f` cannot be divisible by every power of
the non-unit `c² − t²`, because the width `degree − ord` is additive.

**WP6. §6.** `centraliser_Amat`: compare entries (0,0) and (1,0), then cancel `r ≠ 0` in the
domain Λ. `det_pencil` is `det_fin_two`. `ord_norm_form`: substitute `α = γ − β` and case on `γ = 0` and on
`ord γ ≤ ord β`. `no_nonvanishing_orbit`: choose `i` minimising `(degree (β i)).toNat` with
`Nat.find`. `unit_pencil_classification`: normalise `n` to `{0,1}` by a power of `z`, define
`β i` as the (1,0) entry of `AⁱT` divided by `r`, then either some `β i = 0` or apply the
two lemmas above. To define `β i`, prove by `Int.induction_on` that
`∃ α β, AⁱT = α•1 + β•A`.

**WP7. Wrap-up.** `exists_u` (a set of at most three elements cannot exhaust F),
`conjugator_sq` (uses `tAⁱ = A⁻ⁱt`, from `t_conj_A` and `conj_zpow`), `entry_mul`,
`mulLeft_monomial_ne_one`.

**Where the effort is.** WP4 and `unit_pencil_classification` are likely the longest, because
of coercions and index bookkeeping. WP2 is the main risk for missing API. WP3 should be
routine.

## 5. Differences from the paper

- Lemma 5.1 is split so that the divisibility argument stands alone.
- `no_nonvanishing_orbit` isolates the degree descent, with no matrices involved.
- Lemma 2.1 does not need the hypothesis `V = X₁`.
- Theorem 1.1 asks only that `P` be lower triangular. Its diagonal is `±c`, not 1.
- Some stated hypotheses on `u` (for example in `h_sq_mem` and `conjugator_sq`) may turn out
  to be unnecessary.

## 6. Checks done so far

- `lake env lean Theorem11.lean` succeeds. `#print axioms theorem_1_1` shows `sorryAx` plus
  the three standard axioms.
- The first column in Example 8.1 was recomputed with sympy from the definition of `e`, and
  it matches the paper.
- The `sorry`ed statements were checked by hand only. A compiling `sorry` does not show that
  a statement is true.
