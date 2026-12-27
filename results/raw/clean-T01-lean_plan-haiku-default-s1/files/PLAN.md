# Lean 4 / Mathlib formalisation plan: Theorem 1.1

Source: `paper.pdf` (lower triangular matrix similar to its inverse, not a product of two involutions).
Skeleton: `Theorem11.lean` (definitions and statements; every proof is `sorry`).
Status: the skeleton compiles against Mathlib v4.37.1 with **0 errors** and 30 `sorry` declarations.

## 1. Mathematical check of the paper

I checked every step of Sections 3–7 by hand, and the key identities numerically (u = 2, sympy):

* Lemma 3.1 (det A = 1, A + A⁻¹ = qI, (A−I)² = zwA, tA = A⁻¹t): correct.
* Lemma 4.1 and Prop 4.2 (basis, t-action (4.3), periodicity): correct. The paper's formulas are
  1-based; the skeleton is 0-based, so the t-action becomes `t e(2k) = c e(2k) + e(2k+1)` and
  `t e(2k+1) = −c e(2k+1) + c e(2k+2) + e(2k+3)`. Confirmed numerically.
* Lemma 5.1 (S A = A⁻¹ S ⇒ S is Λ-linear): correct.
* Lemma 6.1, formula (6.1), Lemma 6.2 and Prop 6.3: correct. The γ = 0 case is handled by the
  convention ord 0 = ∞, which the Lean statement encodes via `WithTop ℤ`.
* Prop 7.1 and the final argument: correct. S² = λ² t^{4j+2} ≠ id.
* Example 8.1: A(1) = 1 + t + 3t² + 4t³ + 4t⁴ for u = 2, as stated.

Points to get right in the formal proof (not errors, but easy to get wrong):

1. **P is not unitriangular.** Its diagonal alternates between c and −c. Theorem 1.1 only asks for
   "invertible lower triangular", so the statement is correct, but do not assume diag P = 1.
2. **Lemma 2.1 needs spanning.** Its second part uses `span = ⊤`. Prove spanning (the set M = F[h] + F[h]t
   equals V, Prop 4.2) before invoking Lemma 2.1.
3. **Lemma 5.1 is an infinite-intersection argument.** Use the t-span δ (max minus min exponent of t),
   which is additive on products in the domain V. Then δ((c²−z)ⁿ g) ≥ 2n for g ≠ 0.
4. **Prop 6.3 needs a minimal-degree choice over ℤ-indexed sequences.** Set d = min_i deg β_i ≥ 0
   (from Lemma 6.2 applied to every i), then pick i attaining it. Degrees are in ℕ after the bound.
5. **Lemma 6.1 uses u(u+1) ≠ 0** (so u ≠ −1), and r ≠ 0 (so u ≠ 0 and u ≠ 1 for m ≠ 0). The
   `Admissible u` structure bundles u ≠ 0, 1, −1.

No hole in the argument was found.

## 2. Design decisions (where the skeleton departs from the paper's presentation)

| Topic | Choice | Reason |
|---|---|---|
| Ambient space | `V F := LaurentPolynomial F`, `t = T 1`, `z = T 2` | Mathlib has it, and it is a domain (checked) |
| Λ-computations | a second copy `R F := LaurentPolynomial F` with `X = z`, plus `ι : R →ₐ V`, `X ↦ z` | Section 6 is then ordinary 2×2 matrices over a Laurent ring, with `ordE`/`degE` in one place |
| Operators from matrices | `opOfMatrix M` (a `Λ`-linear map from its `2×2` matrix in the basis `(1,t)`), defined via `Finsupp.linearCombination` composed with `AddMonoidAlgebra.coeffLinearEquiv` | Avoids Λ-module bases; the monomial lemma `opOfMatrix_T` is the sanity check |
| Column-finite matrices | functions `ℕ → ℕ → F`, product `cfMul` as `finsum` | Well defined because the right factor is column-finite; no Mathlib type for GLcf needed |
| GL(V) ↔ GLcf | `colMat φ e` for a `Module.Basis ℕ F V` (Section 2 of the paper) | Lets us transfer "involution / product of involutions" in both directions |
| Involutions and units | `IsCFUnit`, `IsCFInvolution`, `IsCFInverse` defined explicitly | Faithful to "invertible in the algebra of column-finite matrices" |
| Non-vacuity | the main theorem also asserts `IsCFUnit A`, `IsCFUnit P` and the inverses exist | Otherwise "∀ inverses, P A P⁻¹ = A⁻¹" would be trivially true |
| Field hypothesis | `Admissible u` for the chosen u; `exists_admissible` from `4 ≤ Cardinal.mk F` | The only use of |F| ≥ 4 in the paper |
| Indexing | 0-based (`eVec n` = paper's e_{n+1}) | All conditions in the theorem are shift-invariant |

## 3. Axioms

**None are needed.** Every ingredient of the paper is either in Mathlib (Laurent polynomials,
`Matrix.det_fin_two`, `Module.Basis`, `Finsupp.linearCombination`, `Matrix.isUnit_det_of_left_inverse`;
the Cayley–Hamilton identity A² − qA + I = 0 is a direct 2×2 computation, since the paper's proof
uses only that) or elementary and to be proved directly (Lemma 2.1, the Laurent
polynomial facts below). If the proof of a Laurent-polynomial fact proves too heavy, it could be
introduced as an axiom, but I do not expect this.

## 4. Mathlib gaps to fill in the proof

* Units of `F[X,X⁻¹]` (`isUnit_R_iff`): exactly `λ Xⁿ`, `λ ≠ 0`. Mathlib has `isUnit_T` only.
* `ordE`, `degE` are additive on products of nonzero elements, and satisfy the usual min/max
  inequalities. Needed by Lemma 6.2, Prop 6.3 and Lemma 5.1.
* `opOfMatrix_T`, `opOfMatrix_mul`, `opOfMatrix_one` (from the Λ-freeness of V with basis `1, t`).
  The monomial lemma's `coeffLinearEquiv (T n) = single n 1` step already goes through.
* `colMat_mul`, `colMat_one`, `colMat_injective`, `colMat_surj`: the column-finite bridge. This is
  routine but tedious, and is the main infrastructure cost.
* `lam_linear_is_opOfMatrix`: every Λ-linear endomorphism of V has a 2×2 matrix over R (needs the
  decomposition f = a + b t with a, b ∈ Λ, which is parity splitting of exponents).

## 5. Proof order (each step only depends on earlier ones)

1. Infrastructure: `opOfMatrix_T`, `ordE`/`degE` lemmas, `isUnit_R_iff`, `colMat_*`, `lem_2_1`,
   `exists_admissible`.
2. Section 3 identities over R: `lem_3_1a`, `lem_3_1b`, `lem_3_1c`. These are polynomial identities
   after clearing u ≠ 0 (use `linear_combination` / `ring` / `field_simp`). `AU` and `AUop` units follow.
3. Section 4: `lem_4_1`, `prop_4_2_basis` (spanning first), `eBasis`, `prop_4_2_t_action`,
   `eVec_periodic`, `A_lower_tri`.
4. Section 5: `lem_5_1` (δ-valuation argument above).
5. Section 6 over R: `lem_6_1`, `det_alpha_beta`, `lem_6_2`, `prop_6_3`. Hardest step: the case
   "all β_i ≠ 0" needs the minimal-degree argument, and the case "some β_i = 0" gives T = λ A^{-i}.
6. Section 7: `lam_linear_is_opOfMatrix`, `prop_7_1`, then `main_theorem`:
   take A = colMat (Aop u) (eBasis u), P = colMat (mulLeft t) (eBasis u), and
   for the last clause pull an involution pair back through `colMat_injective`/`colMat_surj`
   and apply `prop_7_1` with S = S₁.

Estimated difficulty: the easiest parts are Section 3 (ring identities) and the bridge lemmas.
The hardest are `prop_6_3` (case analysis over ℤ-indexed sequences) and `lem_5_1` (valuation
argument with an infinite intersection). `lem_6_2` is a three-term order comparison.

## 6. What is and is not verified

* Verified: the skeleton elaborates (0 errors), and `opOfMatrix` reduces on monomials (checked via
  `coeffLinearEquiv (T n) = single n 1`, which goes through).
* Verified numerically for u = 2 with sympy: det A = 1, the identities of Lemma 3.1, the 0-based
  t-action, periodicity, lower triangularity of A on a 14-vector window, and Example 8.1.
* Not done: no proofs. All `sorry`s are the intended proof obligations.
