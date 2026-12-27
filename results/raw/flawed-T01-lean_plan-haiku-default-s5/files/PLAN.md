# Lean 4 / Mathlib plan for Theorem 1.1

Source: `paper.pdf` (Theorem 1.1, Sections 2–7). Skeleton: `Theorem11.lean`, which typechecks
against Mathlib (Lean 4.37.1). It has 0 errors. Its `sorry`s are the open items below. Its
`theorem_1_1` depends only on `propext, choice, Quot.sound, sorryAx`. No `axiom` is used.

**Blocking issue.** Lemma 5.1 (Λ-linearity of any S with SA = A⁻¹S) has a gap in the paper's
proof. It must be repaired before the formalisation can be finished. See §3.

## 1. Modelling decisions

| Paper | Lean |
|---|---|
| `V = F[t,t⁻¹]` | `LaurentPolynomial F` (`abbrev V`), `t^n = T n` |
| `z = t²`, `Λ = F[z^{±1}]` | `zz := T 2`; `InLam x` = nonzero coefficients only at even exponents |
| Λ-linear S (`Sz = zS`) | `IsLam S := ∀ x, S (zz*x) = zz*S x` |
| `A` (3.2), extended Λ-linearly | `Aop u := Finsupp.linearCombination (Aval u) ∘ coeffLinearEquiv`, `Aval u n = z^{⌊n/2⌋}·A(t^{n mod 2})` |
| `A⁻¹` (adjugate) | `Ainv u`, same construction from `Aval'` |
| GL(V) ≅ GL_cf(F) (§2) | `GLf F (V F) := LinearMap.GeneralLinearGroup F (V F)`; the statement is in GL(V) |
| matrix entries in basis `e` | `coeffM e φ i j := e.repr (φ (e j)) i` (0-indexed) |
| LT(F), periodic | `IsUnitriLower`, `IsLowerTri`, `IsPeriodic` (0-indexed: `a(i+4)(j+4) = a i j`) |
| "≥ 4 elements" | `(4 : Cardinal) ≤ Cardinal.mk F` (`Nat.card` is 0 for infinite F) |
| `u ∉ {0,1,-1}` | `Adm u` |
| `Λ`-coefficient order (`ord`, `deg`) | `zOrd x : WithTop ℤ` (min exponent of z; ⊤ for 0). `deg` is not defined; the proof needs it |

Everything in the main statement is over `Module.Basis ℕ F (V F)` (Mathlib renamed `Basis`).
The basis is existentially quantified in `theorem_1_1`; the proof uses the basis of Prop 4.2.

## 2. Structure of the formalisation

Dependency chain (arrows = "used by"):

```
exists_adm_of_four ─────────────────────────────────────────────┐
lem21_filtration ─► prop42_basis ─► eBasis ─► prop42_matrices ─┤
lem31a_det, lem31a_trace (ring, DONE)                          │
lem31b_CH ─► lem31b_sq ─► lem41_even/odd ─► prop42_basis        │
lem31c ─► construction ───────────────────────────────────────┤
lem51_linear (GAP) ─► prop71 ─► no_factorization ─────────────┤
lem61 ─► prop71 ; lem62 ─► prop63 ─► prop71 ──────────────────┤
                                                              ▼
                                                        theorem_1_1
```

Proved in the skeleton (no `sorry`): `lem31a_det`, `lem31a_trace`, `tUnit` (multiplication by t
is a unit), `no_factorization` (from `prop71`), `theorem_1_1` (from `construction`, `prop71`
and `exists_adm_of_four`), and `hconj` in `no_factorization`.

Left as `sorry` (by item):

| Item | Paper | Plan for the proof |
|---|---|---|
| `exists_adm_of_four` | §3 | If `F ⊆ {0,1,-1}` then `#F ≤ 3`. Cardinal counting. |
| `lem21_filtration` | Lem 2.1 | Direct, copy of the paper's argument (leading index). |
| `lem31b_CH` | Lem 3.1(b) | Check on the Λ-basis `{1,t}`. Needs the lemma "a Λ-linear F-map is determined by its values on 1 and t" (V = Λ ⊕ Λt). This is the main technical lemma; prove it by the even/odd split of exponents. |
| `lem31b_sq` | Lem 3.1(b) | From `lem31b_CH` and `q − 2 = z w`. Operator ring computation. |
| `lem31c` | Lem 3.1(c) | Check on `{1,t}` using `Aval`, `Aval'`, `T_add`. |
| `Aunit` inverse proofs | Lem 3.1(a) | Same as `lem31c`: `Aop · Ainv = 1` on `{1,t}`. |
| `lem41_even`, `lem41_odd` | Lem 4.1 | Induction on k, using `(A−1)² = zwA` (Lem 3.1(b)) and `W₁ = (t−c)V`. `W₁` uses the factorisation `A(1)−1 = t(ut+m)(1+t+ut²)` etc. |
| `prop42_basis` | Prop 4.2 | Lemma 2.1 applied to `X_n = W_{n−1}`, plus `span = V` via `M = F[h] + F[h]t` and `t⁻¹ = c⁻²(t−h)`. |
| `prop42_t_even/odd` | (4.3) | Ring identities: `t = (t−c)+c`, `t(t−c) = h(t−c)+ch−c(t−c)`, `t² = ht + c²`. |
| `prop42_shift` | Prop 4.2 | `h² = z⁻¹(z−c²)²` lies in Λ; `h² e_n = e_{n+4}`. |
| `prop42_matrices` | Prop 4.2 | Matrix entries from (4.3) and the shift; periodicity from `h²` commuting with A and t. |
| `lem51_linear` | Lem 5.1 | **GAP, see §3.** |
| `lem61` | Lem 6.1 | Entrywise computation of `TA = AT` over the 2×2 Λ-matrix; uses `s−p = −z(r+u(u+1))`. |
| `lem62` | Lem 6.2 | `α²+qαβ+β² = γ² + zwγβ − zwβ²` with `γ = α+β`; compare orders. Needs `zOrd` as `WithTop ℤ` arithmetic. |
| `prop63` | Prop 6.3 | Recurrence `β_{i+1}+β_{i−1} = qβ_i`, `det(A^i T)` identity, minimal-degree argument. Needs a `deg` function (not yet in the skeleton). |
| `prop71` | Prop 7.1 | See proof plan in the file: uses `lem51_linear`, `lem61`, `prop63`, `tA = A⁻¹t`. |
| `construction` (last conjunct) | Thm 1.1 proof | `Units.ext` plus `lem31c`. |

Estimated size: the Laurent-polynomial parts (lem31b_CH, lem41, prop42, lem62, prop63) are the
bulk. The group-theoretic parts (no_factorization, theorem_1_1) are already done.

### Items I checked by hand, not by machine

Lemmas 3.1, 4.1, 4.2, 6.1, 6.2, 6.3 and Prop 7.1 were checked by hand against the paper.
Identities in 3.1(a), the factorisations in 4.1, the relation (4.3) and the order argument in 6.2 are
correct. The Lean statements follow the paper's conventions, with 0-indexing and the Λ-linear
definition by commuting with `z`.

## 3. The gap in Lemma 5.1 (blocking)

The paper's proof of Lemma 5.1 writes `D(g) = Sg − gS` as a derivation with `D(g) = g′·D(z)`.
That formula needs `D(z)` to commute with `z`, which is not justified. Concretely
`D(z²) = z·D(z) + D(z)·z`. So the step `0 = D(q) = (2u²z − m²)D(z)` is unsupported.

What holds with the paper's hypotheses (I checked these by hand):
- Let `X = Sz − zS`. From `SA = A⁻¹S` and `zA = Az`: `XA = A⁻¹X`. So X lies in the same
  solution space as S.
- Every X in that solution space commutes with `q`, hence `u²(zX + Xz) = m²X` for X = [S,z].

What is missing: an argument that `X = 0`. The relation `u²(zX+Xz) = m²X` alone does not force
`X = 0` in general (diagonal operators `Y(t^n) = a_n t^n` with `a_{n+2} = −a_n` satisfy the
same kind of equation).

Options, in order of preference:
1. Find a proof that the solution space `{S : SA = A⁻¹S}` consists of Λ-linear maps, using
   more than commuting with `q`.
2. Check numerically (on a finite truncation of the grading in which A is banded) whether a
   non-Λ-linear solution exists. This would tell us whether Lemma 5.1 is true or false.
3. Reduce to a different statement: replacing Lemma 5.1 by "any F-linear X commuting with A is
   Λ-linear" would suffice for Prop 7.1, because Prop 7.1 only needs `S t⁻¹` to commute with A.
   I believe that statement is false (V looks like a large free F[A]-module, so the commutant of A
   is large). I have not verified this.

Until this is resolved, `lem51_linear` cannot be proved, and so `prop71`, `no_factorization`,
and `theorem_1_1` are conditional on it. The rest of the formalisation does not depend on it.

## 4. Axioms

None are needed. The paper's proof uses only Mathlib-level algebra, so no "standard result from
the literature" has to be assumed. (The results of Wonenburger, Djoković, Hoffman–Paige and de
Seguins Pazzis are only mentioned in the introduction and in Remark 8.4. The formal proof does
not use them.)

## 5. Next steps

1. Decide how to handle the Lemma 5.1 gap (§3). This is the only item that could make the
   formalisation impossible as planned.
2. Prove the Λ-basis lemma (`V = Λ ⊕ Λt`, even/odd split), since lem31b, lem31c, and lem41 depend
   on it.
3. Prove `prop42_basis` and `prop42_matrices` (uses `lem21_filtration`).
4. Prove lem61, lem62, prop63 (add `deg` to the skeleton).
5. Fill in `prop71` and the last conjunct of `construction`.
