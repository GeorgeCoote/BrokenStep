# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Source: `paper.pdf` (A lower triangular matrix that is similar to its inverse but is not a product of two involutions).
Skeleton: `NhanLT.lean`. It type-checks against the local Mathlib (`lake env lean`, 0 errors, 15 `sorry`s).

## 0. Summary and blocking issue

I checked the paper's algebra with sympy and by hand. Almost everything is correct. The one exception is **Lemma 5.1**, which the rest of the proof depends on (Prop 7.1 and Thm 1.1 use it). Its proof has a gap:

- The paper defines `D(g) = Sg - gS` and claims `D(g) = g' D(z)`. The Leibniz rule gives `D(z^n) = Σ z^k D(z) z^{n-1-k}`, which equals `n z^{n-1} D(z)` only if `D(z)` commutes with `z`. Nothing in the paper shows that.
- What is actually derived is `u²(zX + Xz) = m² X` with `X = D(z)`. The paper then reads this as `(2u² z - m²) X = 0`, and that reading needs `Xz = zX`.

What I could establish about the gap:

- Valid, new: `X` commutes with `A`. Put `Φ(Y) = S Y S⁻¹`. Then `Φ(z) = z + X` commutes with `Φ(A) = A⁻¹`, and `z` commutes with `A⁻¹`, so `[X, A] = 0`.
- Not established: that `X = 0`. Equivalently, that every F-linear operator commuting with `A` commutes with `z`. I did not find an argument for this.
- I checked a candidate counterexample to the naive route and it fails. A homogeneous shift `X(tⁿ) = cₙ t^{n+k}` does not satisfy `u²(zX+Xz) = m²X`, because the two sides have different degrees.

**Decision needed from you.** The skeleton states `lem5_1` as the paper does and leaves it `sorry`, with a comment. I have not added it as an axiom, since you said paper results may not be axioms. Options:
1. Find the missing argument (the paper may be a preprint with a corrected Lemma 5.1; I cannot check, since the sandbox is offline).
2. Replace Lemma 5.1 by a different route to Λ-linearity of `S`.

Everything else in the plan is independent of this gap, and can be developed and checked now.

## 1. Verified mathematical facts (sympy, symbolic in `u`)

- Lemma 3.1: `det A = 1`, `p + s = q`, `A + A⁻¹ = q`, `(A-1)² = zwA`, `JA = A⁻¹J`. All hold.
- Lemma 3.1 (the `A(1)-1` and `A(t)-t` factorisations in §4): hold.
- Lemma 6.2 rewriting `α²+qαβ+β² = γ² + zwγβ - zwβ²` with `γ = α+β`: holds.
- The recursion in Prop 6.3, `β_{i+1}+β_{i-1} = qβ_i` and `det(A^i T) = β_i² - β_{i-1}β_{i+1}`: holds.
- Prop 4.2 identities: `t² = ht + c²`, `h² = z⁻¹(z-c²)²`, `t(t-c) = h(t-c) + ch - c(t-c)`, `w = u²(t-c)(t+c)`: hold.
- Example 8.1 (`u = 2`): `A(1) = 1 + t + 3t² + 4t³ + 4t⁴` and `A(t) = t - t² - 4t³ - 4t⁴` are correct.
- Prop 7.1: `S = λ z^j A^i t` gives `S² = λ² t^{4j+2}`, because `tA^i t = A^{-i} t²`. Correct.
- Thm 1.1 assembly: `S₁ A S₁⁻¹ = A⁻¹` from `A = S₁S₂`. Correct.

Lemma 6.2 (the order formula) was also checked by hand. The case split is right: when `k ≤ j` the minimum is attained uniquely at `2k`, and when `k > j` it is attained uniquely at `2j+1`.

## 2. Formalisation choices

| Topic | Choice | Reason |
|---|---|---|
| `V = F[t,t⁻¹]` | `LaurentPolynomial F` (`T n` = `tⁿ`) | Mathlib's model; basis `(T n)` is available |
| `Λ = F[z,z⁻¹]` | `LaurentPolynomial F` with variable `z = T 1`, embedded in `V` by `iota` (`z ↦ t²`) | Lets §6 run as ordinary Laurent algebra over a commutative ring |
| `ord`, `deg` | `min` / `max` of `γ.coeff.support` (exponent of `z`) | Matches the paper exactly |
| Matrices | `matOf b φ i j = b.repr (φ (b j)) i`, with `b : Module.Basis ℕ F V` | Column-finite by construction. Infinite bases are handled without `Matrix` |
| Column-finite / LT / periodic | Predicates `ColFin`, `IsLT`, `IsLowerTriCF`, `Period4` on `ℕ → ℕ → F` | The paper's definitions |
| `GLcf(F)` vs `GL(V)` | Theorem stated in `GLV F := V ≃ₗ V`, with the matrices in a basis | Paper §2 says these are equivalent. **Still to prove** (see §4, item T1) |
| "at least four elements" | `∃ u, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1` | Exactly what the proof uses. Equivalence with `|F| ≥ 4` is a small separate lemma |
| Indexing | 0-based. `e_n` (paper) is `b (n-1)` | Shift-invariant conditions |
| Units / involutions | Group `GLV F` (Mathlib `LinearEquiv.automorphismGroup`) | `IsProdTwoInvol` as `∃ s₁ s₂` with `s² = 1` |

Axioms: none. No standard-literature results are needed. The only place a "standard result" might be used is Lemma 2.1 and the basis claim, and both have short direct proofs.

## 3. Statement inventory (all in `NhanLT.lean`)

| Lean name | Paper | Status |
|---|---|---|
| `V`, `Lam`, `iota`, `tT`, `zL`, `GLV` | §0 | defined |
| `degL`, `ordL` | §3 | defined |
| `ColFin`, `IsLT`, `IsLowerTriCF`, `Period4`, `matOf` | §2, Thm 1.1 | defined |
| `IsInvol`, `IsProdTwoInvol` | Intro | defined |
| `chain_basis` | Lemma 2.1 | sorry |
| `pL`, `rL`, `sL`, `qL`, `wL`, `Amat`, `Jmat` | (3.1), (3.3), (3.2) | defined |
| `lem3_1a`, `lem3_1b`, `lem3_1c` | Lemma 3.1 | sorry (Λ-matrix identities) |
| `IsLamLinear`, `exists_opA` | (3.2) | sorry |
| `V_free_over_Lam` | §3, freeness of V over Λ | sorry |
| `cc`, `hh` | §4 | defined |
| `lem4_1` | Lemma 4.1 | sorry |
| `prop4_2` | Prop 4.2 (basis, LT, periodicity) | sorry |
| `lem5_1` | Lemma 5.1 | **sorry, GAP** |
| `lem6_1` | Lemma 6.1 | sorry |
| `lem6_2` | Lemma 6.2 | sorry |
| `Ag`, `prop6_3` | Prop 6.3 | sorry (`Ag` has two `sorry` obligations) |
| `prop7_1` | Prop 7.1 | sorry |
| `theorem1_1` | Theorem 1.1 | sorry (assembly) |

## 4. Proof plan, in dependency order

Each item lists its input, the Mathlib tools, and my estimate of effort.

**Layer 0: Λ and V infrastructure.**
- **F1. `V_free_over_Lam`** (every `g = a + t b`, `a, b ∈ Λ`). Split the support by parity of exponent. Also prove uniqueness: `1` and `t` are Λ-independent (parity again). Tools: `Finsupp.filter`, `AddMonoidAlgebra` coefficient lemmas. Effort: medium.
- **F2. Order arithmetic on Λ.** `ord(γδ) = ord γ + ord δ` and `deg(γδ) = deg γ + deg δ` for nonzero `γ, δ` in a domain. Reduce to polynomials using `LaurentPolynomial.exists_T_pow` (every Laurent polynomial is `Tⁿ` times a polynomial), then use Mathlib's polynomial `natDegree` lemmas. Effort: medium. Needed for Lemmas 6.2 and 6.3.
- **F3. Units of Λ.** `IsUnit γ ↔ γ = λ T n` with `λ ≠ 0`. Effort: small, given F2.
- **F4. `chain_basis`** (Lemma 2.1). Prove by induction, using the fact that a nonzero element's "first index with nonzero coefficient" is well defined in a chain. Effort: small-medium.

**Layer 1: §3 identities (pure algebra).**
- **A1. `lem3_1a`, `lem3_1b`, `lem3_1c`.** These are `2×2` identities over Λ. Use `Matrix.det_fin_two`, `Matrix.adjugate_fin_two`, and `ext i j; fin_cases i <;> fin_cases j <;> simp [Amat, Jmat]; linear_combination ...`. Here `z = T 1` is treated as an atom, so `ring` works on the polynomial identities. Effort: small. Sympy has already confirmed each identity.
- **A2. `exists_opA`.** Define `A(a + t b) := a·A(1) + b·A(t)` using F1 for the decomposition. Prove Λ-linearity from the definition and uniqueness of the coordinates. Effort: medium.
- **A3. Operator form of §3.** Show that `A` is an element of `GLV` with `A + A⁻¹ = q` and `(A-1)² = zwA` as operators. Transfer each identity from the Λ-matrix form by checking on the Λ-basis `(1, t)`. Effort: medium.

**Layer 2: §4 basis and triangularity.**
- **B1. `lem4_1`.** Induction on `k`. Uses `(A-1)² = zwA`, and the factorisation `A(1)-1 = t(ut+m)(1+t+ut²)`, `A(t)-t = -t(ut+m)(t+ut²)`. Requires `C` (the paper's `1+t+uz` map) to be bijective. Effort: medium.
- **B2. `prop4_2`.** Build the basis with `Module.Basis.mk` or `chain_basis`, using `W_n` from B1. The matrix identities (4.3) follow by `ring` after rewriting `t² = ht + c²`. Periodicity follows from `h² ∈ Λ` and `A`, `t` being Λ-linear. Effort: medium-large (the largest bookkeeping step).

**Layer 3: §5 (blocked).**
- **C1. `lem5_1`.** Blocked by the gap in §0. Everything in Layer 4 depends on it, so the theorem cannot be finished until it is resolved.

**Layer 4: §6 and §7 (Λ-algebra; formalisable now, assuming `lem5_1`).**
- **D1. `lem6_1`.** The Λ-linear commutant of `A`. Follows the paper's `(x, y, x', y')` computation. Uses `u(u+1)z` is a unit (needs `u ≠ 0, -1`). Effort: small-medium.
- **D2. `lem6_2`.** Pure order arithmetic (F2). The paper's case split works verbatim. Effort: small once F2 is done.
- **D3. `prop6_3`.** Induction via `A^i T = α_i I + β_i A` and the recursion (6.2). Uses `det(A^i T) = det T` and (6.1)/(6.3). Effort: medium. Note the statement uses `Ag` as a `Units` of `Matrix (Fin 2) (Fin 2) Λ`.
- **D4. `prop7_1`.** Combine `lem5_1`, `lem6_1`, `prop6_3`, and `lem3_1c`. Then compute `S²`. Effort: small-medium.
- **D5. `theorem1_1`.** Assemble from `prop4_2` and `prop7_1`. Use `S₁ A S₁⁻¹ = A⁻¹` and `S₁² ≠ 1`. Effort: small.

**Gaps in the formal statement to close (T-items).**
- **T1.** Prove that `GLcf(F)` and `GLV F` agree, as the paper's §2 asserts. This needs the column-finite matrix product, plus the correspondence `End_F(V) ↔ ColFin` via `matOf`. Medium effort. Until it is done, the theorem is stated for `GLV`, which is equivalent but not literally the paper's `GLcf` wording.
- **T2.** Show that `|F| ≥ 4` gives `∃ u ∉ {0, 1, -1}`. Small.
- **T3.** Lean's `LinearEquiv` group has `Inv` and `Mul` conventions that need checking against the paper (`s₁ * s₂` acts as `s₁ ∘ s₂`).

## 5. Suggested order of work

1. Close F1, F2, F4, then A1 (all algebraic and quickly checkable).
2. Do A2, A3, B1, B2 (the basis and triangularity part of the theorem). This gives the first conjuncts of `theorem1_1` (LT, periodicity, `P` lower triangular) without any gap.
3. Do D1, D2, D3 (the §6 algebra, independent of the gap).
4. Resolve `lem5_1`, then do D4 and D5.
5. Do T1 and T2 to make the statement match the paper exactly.

## 6. How to check

```
cd ~/mathlib_env && lake env lean /home/runner/runs/48aa776582a30ebba5191cd9846196ab/formalisation/NhanLT.lean
```

Current result: exit 0, 0 errors, 15 `declaration uses sorry` warnings (one per declaration. `Ag` is one of them, and it contains two inline `sorry`s for its unit proof obligations).
