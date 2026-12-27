# Plan: Lean 4 formalisation of Theorem 1.1

Source: `paper.pdf` (lower triangular `A`, conjugate to `A⁻¹` by lower triangular `P`, but not a
product of two involutions in `GLcf(F)`; `|F| ≥ 4`).

Files
* `Skeleton.lean`: definitions and all intermediate statements, proofs `sorry`.
  Type-checks with `cd ~/mathlib_env && lake env lean <path>`: 0 errors, 31 `sorry`s (all planned).
* `PLAN.md`: this file.

## 1. Checks done before planning

* Symbolic check (sympy): `det A = 1`, `tr A = q`, `A(1) - 1 = t(ut+m)(1+t+ut²)`,
  `A(t) - t = -t(ut+m)(t+ut²)`, `h² = z⁻¹(z-c²)²`, `w = u²(t-c)(t+c)`, `t(t-c) = h(t-c)+ch-c(t-c)`.
* By hand: Lemma 3.1(b),(c); Lemma 4.1; Prop 4.2 (basis, recursions (4.3), periodicity);
  Lemma 6.1; Lemma 6.2 (the three orders `2k`, `k+j+1`, `2j+1` have a unique minimum, as claimed);
  Prop 6.3 (recursion `β_{i+1}+β_{i-1} = qβ_i`, degree argument); Prop 7.1 (`S² = λ² t^{4j+2}`);
  Theorem 1.1 (`S₁ A S₁⁻¹ = A⁻¹` gives `S₁² ≠ 1`). All correct.

## 2. Gap that blocks a complete formalisation: Lemma 5.1

The paper's proof of Lemma 5.1 (`SA = A⁻¹S ⇒ SZ = ZS`) says `D(g) = g′·D(z)` for `D(g) = Sg − gS`.
That formula needs `D(z)` to commute with `z`. The argument only gives `D(q) = 0`, i.e.
`X z + z X = (m²/u²) X` for `X = D(z)`. This does not force `X = 0`: an operator that swaps the
`z`-eigenspaces for `a ↔ m²/u² − a` satisfies it. So the step is incomplete as written.

What is true (and proved here):
* `S` conjugates `A` to `A⁻¹` iff `R := S t⁻¹` commutes with `A` (since `t A t⁻¹ = A⁻¹`).
  So Lemma 5.1 is equivalent to: **every F-linear `R` commuting with `A` is Λ-linear.**
  This is the statement that must be proved; it is the only mathematically open point I found.
* `S A = A⁻¹ S` also implies `(S z) A = A⁻¹ (S z)` and `(z S) A = A⁻¹ (z S)`, since `z` commutes with `A`.
* `S W_n = W_n` for all `n`, where `W_n = (A - id)^n V`.

Options: (a) find a repair (use the `W_n` invariance and the subspaces `wᵏV`, `(t−c)V`, or the
full commutant of `A`); (b) check whether the source (Nhan, arXiv:2611.31887) has a fuller argument.
I could not check (b): the sandbox is offline. Until this is settled, `lin_of_conjugates` stays a
`sorry` with a GAP note, and Prop 7.1 and the main theorem depend on it.
The other parts (Sections 3, 4, 6, 7, given Lemma 5.1) do not depend on it.

## 3. Formalisation choices

* `V := LaurentPolynomial F` (`F[T;T⁻¹]`, Mathlib `AddMonoidAlgebra F ℤ`), `t = T 1`, `z = T 2`.
  `Λ := Algebra.adjoin F {T 2, T (-2)}`. The ring is commutative, so the 2×2 matrix calculus in
  Section 6 works over `V` directly (`Matrix (Fin 2) (Fin 2) V`).
* Λ-linearity is `∀ g ∈ Λ, S (g*v) = g*S v` (`IsLamLin`).
* `A` is defined as a Λ-linear extension using `evenPart`/`oddPart` (F-linear projections onto
  even/odd powers of `t`). These two are SPEC constructions, to be built with `Finsupp.filter`.
  `AAinv` is the Λ-linear map with matrix `[[s, zr],[-r, p]]`. `AAe` packs `A` as a
  `V ≃ₗ[F] V` via `LinearEquiv.ofLinearMap`, so `Group` structure gives `S*A*S⁻¹`.
* Basis: `bas u : Module.Basis ℕ+ F V` built from `Module.Basis.mk` on `ee u`, with
  `e_{2k+1} = h^k`, `e_{2k+2} = h^k(t−c)`. Matrices: `matOf u φ i j = (bas u).repr (φ (bas u j)) i`.
* Column-finite matrices are `ℕ+ → ℕ+ → F`. Products use `finsum` (`cfMul`), so column-finite
  products make sense. `IsGLcf`, `IsCFInvol`, `IsProdTwoInvol` are predicates, not a `Group`.
  That avoids building the whole group structure; the bridge lemmas below do the transfer.
* `ordZ g := min of (t-exponent/2)` over `g.coeff.support`, valued in `WithTop ℤ`, for Λ-elements.
* Field hypothesis: `(4 : Cardinal) ≤ Cardinal.mk F` gives `u ∉ {0, 1, -1}` (`exists_u_of_four`).
  The converse is not needed.
* No `axiom`s. Nothing from outside Mathlib is needed for Theorem 1.1. The literature results
  [1],[2],[7] are only used in Remark 8.4, which is not part of Theorem 1.1.

## 4. Dependency order and proof obligations

| Step | Skeleton name | Proof idea / Mathlib tools | Difficulty |
|---|---|---|---|
| 0 | `exists_u_of_four` | card argument on `{0,1,-1}` | easy |
| 1 | `det_fact`, `trace_fact` | ring identities in `T 1`, `T (-1)` (rewrite `T 2 = T 1^2`, `T (-1) * T 1 = 1`) | easy |
| 2 | `AA_comp_AAinv`, `AAinv_comp_AA` | ring identities after `evenPart`/`oddPart` spec | medium |
| 3 | `AA_add_AAinv`, `AA_sub_one_sq`, `t_conj_AA` | identities; use `linear_combination` | easy–medium |
| 4 | `filtration_basis`, `filtration_span` | §2 proofs, index `ℕ+` | medium |
| 5 | `W_even`, `W_odd` | induction on `k`, `(AA−id)² = zwA`, `A` bijective | medium |
| 6 | `ee_linIndep`, `ee_span`, `bas` | `filtration_basis` with `X n = Wn u (n−1)`; `M = F[h]+F[h]t` closed under `t, t⁻¹` | medium |
| 7 | `t_mul_even`, `t_mul_odd` | `t² = h t + c²` identity | easy |
| 8 | `matOf_AA_lowerUni`, `matOf_t_lowerTri`, `matOf_periodic` | from `(AA−id)(W_n) = W_{n+1}`, (4.3), `h² ∈ Λ`, `h² e_j = e_{j+4}` | medium |
| 9 | `lin_of_conjugates` | **GAP**, see §2 | open |
| 10 | `det_Amat`, `lem61` | entrywise `Matrix.ext`; cancellation in the domain `V` | medium |
| 11 | `ord_quadratic` | `Λ`-element support: even exponents; the three terms' orders are distinct | medium |
| 12 | `prop63` | induction on `i` for `A^i T = α_i I + β_i A`; `Finset`/`WithTop` degree argument | hard |
| 13 | `prop71` | `tA = A⁻¹t`, `t^{-1} A t = A⁻¹`; `S² = λ² t^{4j+2}` | medium (needs 9, 12) |
| 14 | `main_operator` | `S₁ A S₁⁻¹ = A⁻¹` from `A = S₁S₂`; then 13 | easy (needs 9, 12, 13) |
| 15 | `matOf_*` bridge | `matOf` multiplicative and injective; surjective onto `IsGLcf`; involutions lift | medium |
| 16 | `theorem_1_1` | from 8, 14, 15 | easy |

Critical path: 9 → 12 → 13 → 14 → 16. Everything except 9 is independent of the gap.

## 5. Optional items (not required for Theorem 1.1)

* Example 8.1, Example 8.2: concrete `norm_num`/`decide` checks over `ZMod 2` / `GF(4)`.
* Remark 8.3 (`A` not similar to an element of `UT(F)`) and Remark 8.4 (leading principal
  submatrices are products of two involutions, citing [1],[2],[7]). Remark 8.4 would need
  finite-dimensional Wonenburger/Djoković/Hoffman–Paige as axioms. Those are standard results
  outside Mathlib, so this would be allowed. It is not needed for the theorem.

## 6. Suggested next steps

1. Resolve the Lemma 5.1 gap (§2). This is the only item that could stop the formalisation.
2. Build `evenPart`/`oddPart`, then Section 2 to 3 (identities).
3. Section 4 (basis, matrices). Then Section 6 (Lemmas 6.1 to 6.3).
4. Section 7 and the bridge, then the final theorem.
