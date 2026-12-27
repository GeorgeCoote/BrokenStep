# Formalisation plan: Theorem 1.1

All Lean statements are in [`Statements.lean`](Statements.lean). It type-checks on the installed Mathlib.

| Status | Content |
|---|---|
| Proved | `det_MA`, `p_add_s`, `commute_z_of_commute_q`, `lemma_5_1` (modulo `A_add_inv`), `ι_T`, `ι_C` |
| Proved from the planned lemmas | `sq_ne_one`, `not_two_involutions`, `exists_basis`, `theorem_1_1` |
| `sorry` | 35 statements; checked by hand against the paper, not proved |
| New `axiom`s | none |

No literature axioms are needed. References [1], [2], [6], [7] appear only in the introduction and Remarks 8.3 and 8.4, not in the proof of Theorem 1.1.

## 0. A gap in the paper (Lemma 5.1)

The paper sets `D(g) = Sg − gS` and uses `D(g) = g'·D(z)`. The product rule here is
`D(gh) = D(g)∘h + g∘D(h)`, and the two sides of `D(z)` act differently. So
`D(z²) = D(z)∘z + z∘D(z)`, which equals `2z∘D(z)` only if `D(z)` commutes with `z`, the thing
being proved. The line `0 = D(q) = (2u²z − m²)D(z)` is therefore unjustified.

The lemma is still true. Replacement proof, with `E = Sz − zS` and `c = −m/u`:

1. `Sq = qS` gives `u²(E∘z + z∘E) = m²E`, that is, `E∘z = (c² − z)∘E`.
2. By induction, `E∘zⁿ = (c² − z)ⁿ∘E`.
3. `z` is invertible, so `E v = (c² − z)ⁿ · E(z⁻ⁿv)` for every `n`.
4. `c² − z = −(t − c)(t + c)` is a non-zero non-unit of `F[t,t⁻¹]`, so `E v = 0`.

This works in every characteristic and uses only `u ≠ 0`, `m ≠ 0`. The statement of Theorem 1.1
is unaffected. If the paper is yours or under your review, this step needs changing.

## 1. Key definitions

```lean
abbrev CFMat (F) [Field F] := Module.End F (ℕ →₀ F)     -- column-finite ℕ×ℕ matrices
abbrev GLcf  (F) [Field F] := (CFMat F)ˣ
def entry (g : CFMat F) (i j : ℕ) : F := g (Finsupp.single j 1) i
def IsLowerTriangular (g) := ∀ i j, i < j → entry g i j = 0
def IsLowerUnitriangular (g) := IsLowerTriangular g ∧ ∀ i, entry g i i = 1
def IsPeriodic (k) (g) := ∀ i j, entry g (i+k) (j+k) = entry g i j
def IsProductOfTwoInvolutions (g : G) := ∃ a b : G, a^2 = 1 ∧ b^2 = 1 ∧ g = a*b
```

The space and the automorphism:

```lean
abbrev Λ F := F[T;T⁻¹]                  -- F[z^±]
abbrev V F := F[T;T⁻¹]                  -- F[t^±]
def ι : Λ F →ₐ[F] V F                   -- z ↦ t²
def split : (Fin 2 → Λ F) ≃ₗ[F] V F     -- (a, b) ↦ ι a + t·ι b
def act : Matrix (Fin 2) (Fin 2) (Λ F) →+* Module.End F (V F)
def MA u := !![p u, -(z * r u); r u, s u]
def A u : (Module.End F (V F))ˣ         -- act applied to the unit MA u
def h u : V F := T 1 - C (c u ^ 2) * T (-1)
def e u n := h u ^ (n/2) * (if Even n then 1 else T 1 - C (c u))
```

Design choices:

- **Indices are 0-based.** `e n` is the paper's `e_{n+1}`.
- **`Λ` and `V` are the same type, linked by `ι`.** There is no `Algebra Λ V` instance, because it would clash with `Algebra.id`. "`Λ`-linear" means `Commute S (mul (T 2))`.
- **`GL(V)` is `(Module.End F (V F))ˣ`.** `toCF b` transports it to `GLcf F` as a `MulEquiv`, so involutions and conjugacy transfer for free.
- **`CFMat` is the endomorphism algebra.** `entry_mul` records that its product is matrix multiplication, so a reader can trust the statement of the theorem.
- **`A_apply_one` and `A_apply_t`** check `A` against formula (3.2).

## 2. Important intermediate results

```lean
theorem t_A_tinv : tU * A u * tU⁻¹ = (A u)⁻¹                                   -- 3.1(c)
theorem lemma_5_1 (hu) (hm) (S) (hS : S * A u = (A u)⁻¹ * S) : Commute S (mul (T 2))
theorem lemma_6_1 (hu) (hu') (M) (h : M * MA u = MA u * M) : ∃ α β, M = α • 1 + β • MA u
theorem lemma_6_2 (hm) (α β) (hβ : β ≠ 0) :
    ord (α^2 + q u*α*β + β^2) = min (2 • ord (α+β)) (2 • ord β + 1)
theorem prop_6_3 (hu) (hm) (α β) (h : IsUnit (α • 1 + β • MA u).det) :
    ∃ l j i, l ≠ 0 ∧ α • 1 + β • MA u = (C l * T j) • (MAu u ^ i)
theorem prop_7_1 (hu) (hu') (hm) (S) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ l j i, l ≠ 0 ∧ S = mul (C l * T (2*j)) * (A u ^ i * tU)
theorem lemma_4_1_even (hu) (k) : W u (2*k)   = range (mul (ι (w u) ^ k))
theorem lemma_4_1_odd  (hu) (k) : W u (2*k+1) = range (mul (ι (w u) ^ k * (T 1 - C (c u))))
theorem exists_basis (hu) (hm) : ∃ b : Module.Basis ℕ F (V F), ⇑b = e u ∧
    ∀ n, W u n = span F (e u '' Set.Ici n)
theorem theorem_1_1 (F) [Field F] (hF : 4 ≤ ENat.card F) :
    ∃ A P : GLcf F, IsLowerUnitriangular A.val ∧ IsLowerTriangular P.val ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProductOfTwoInvolutions A ∧
      IsPeriodic 4 A.val ∧ IsPeriodic 4 P.val
```

(This listing is abbreviated; the file has the exact signatures.)

## 3. Order of work

Phases B, C and D depend only on A, so they can run in parallel. Line counts are rough guesses.

| Phase | Obligations | Approach | Lines |
|---|---|---|---|
| **A. Foundations** | `splitMap_bijective`, `act_injective`, `exists_act_eq_iff`, `act_scalar` | Even/odd decomposition of the `Finsupp` support. For `exists_act_eq_iff`, commuting with `z` gives commuting with `z⁻¹`, hence with all of `Λ` by `LaurentPolynomial.induction_on`. | 100–150 |
| **B. §3** | `A_apply_*`, `A_add_inv`, `A_sub_one_sq`, `t_A_tinv` | 2×2 identities pushed through `act`. For `t`, use `act !![0, z; 1, 0] = tU`. | 60–90 |
| **C. §6** | `lemma_6_1`, `det_smul_add`, `lemma_6_2`, `exists_beta_seq`, `no_solution_of_low_order`, `prop_6_3` | Pure algebra over `Λ`, see below. | 180–250 |
| **D. §4** | `lemma_4_1_*`, `e_mem`, `e_not_mem`, `span_e`, `t_mul_e_*`, `h_sq_*`, `lemma_2_1` | See below. | 150–220 |
| **E. §7** | `prop_7_1`, `sq_of_form`, `mul_monomial_ne_one` | Needs A, B, C and `lemma_5_1`. | 60–90 |
| **F. Matrices** | `entry_mul`, `A_lowerUnitriangular`, `t_lowerTriangular`, `periodic_of_commute`, `*_commute_h_sq`, `exists_param` | `Basis.repr` computations. | 80–120 |

### Notes on the harder steps

- **`ord` and `deg` (phase C, the main risk).** Mathlib has `LaurentPolynomial.degree` but, as far as I saw, no lowest-order function. The file defines `ord` as `support.min`. First build `ord_mul`, `degree_mul`, `ord_add_eq_of_lt`, and `ord_neg`. `LaurentPolynomial.invert` swaps the two, so each fact may only need proving once.
- **`lemma_6_2`.** Put `γ = α + β`; the form becomes `γ² + zwγβ − zwβ²`. Split into `γ = 0`, `ord γ ≤ ord β`, and `ord γ > ord β`.
- **`no_solution_of_low_order`.** Choose `b i` of minimal degree with `Nat.find` (degrees are non-negative because `ord ≥ 0`). `deg q = 2` uses `u ≠ 0`.
- **`lemma_4_1`.** Prove `A − 1 = mul (t(ut+m)) ∘ act C'`, where `det C' = −1`. Then use `(A−1)² = zwA` for the even powers.
- **`e_not_mem`.** Cancel `hᵏ` in the domain and reduce to `t ± c` not being units. `not_isUnit_T_sub_C` is already proved by evaluating at `c`; `t + c` is the same with `−c`.
- **`span_e`.** Show that the span is stable under `t` (from `t_mul_e_*`) and `t⁻¹`, and contains `1`.

## 4. Scope

Section 8 (the examples and Remarks 8.3 and 8.4) is not part of the proof and is left out. Remark 8.4 is the only place that would need a literature axiom (finite-dimensional products of two involutions).
