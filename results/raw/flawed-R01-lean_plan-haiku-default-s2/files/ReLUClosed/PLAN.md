# Lean 4 / Mathlib formalisation plan: Theorem 1.1

Source: `paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).
Statements: `ReLUClosed/Statements.lean`. It compiles against the local Mathlib (v4.37.1)
with 0 errors and 10 `sorry`s (the proof obligations). It has 3 literature `axiom`s.

## 1. Gap found in the paper (Proposition 5.1, eq. (5.2))

The paper proves that `v_{k,n} → A_k σ(z_k)` uniformly on compacts D. On the strip
`|z_k| ≤ δ_n` it bounds `|v_{k,n}| ≤ 2δ_n Σ_i |a_{i,n}|`, and then says this tends to 0.
Convergence of `P_{k,n} = Σ_i a_{i,n} z_{i,n}` does **not** bound `Σ_i |a_{i,n}|`, so the
step does not follow as written.

**Repair (formalised as `prop_5_1`; the rest of the paper is unchanged).** Cluster-wise L¹
convergence on all of D is never needed.
(a) Take a ball `B_0` with closure in `Ω` and missing every `H_k`, `k ∈ K`. On `B_0`
the sign of each `z_{i,n}` is eventually fixed, so `v_{k,n} = ε_k P_{k,n}` (ε_k ∈ {0,1}),
and `v_{k,n} = 0` for `k ∉ K`. Hence `ℓ_n = u_n − Σ ε_k P_{k,n}` on `B_0`. This is
Cauchy in L¹(B_0), so Lemma 2.1 gives `ℓ_n → ℓ` in A.
(b) For every ball `B` with closure in `Ω ∖ ⋃_{k∈K} H_k`, the same identity gives
`f = ℓ + Σ_{k∈K} A_k σ(z_k)` a.e. on `B`.
(c) `Ω ∖ ⋃ H_k` is open, hence a countable union of such balls. Each `H_k` is Lebesgue-null
(`Measure.addHaar_affineSubspace`). So the identity holds a.e. on Ω.

This uses only Proposition 4.1 (which is correct, and whose proof I checked) and Lemma 2.1.

Other checks (no problems found): Prop 3.1 (sorting, including (i) and (ii)); Prop 4.1;
Lemma 2.2; (2.1), (2.2); the counting argument in the proof of Theorem 1.1; Remark 5.2;
Examples 6.3 and 6.4; Corollaries 6.1 and 6.2; the second statement of Theorem 1.1.

## 2. Statement-level changes I made (to be confirmed)

* **Clustering sign convention.** `Clustering.neg_of_not_meet` records that `z_{θ(k)} < 0`
  on Ω when `H_{θ(k)}` misses Ω (the paper's sign normalisation). Needed so that the
  cluster sum over k ∈ K alone represents f.
* **Corollary 6.1.** Added `hinv`: E depends only on the a.e.-class on Ω. Without it the
  conclusion `f ∈ Net` does not follow, since the proof yields only `f` a.e. equal to a network.
* **Weak convergence in W^{1,p}** is defined as weak convergence of values and weak gradients
  in L^p(Ω), tested against L^q(Ω), with q the dual exponent (q = 1 gives weak-* for p = ∞).
  This is equivalent to weak convergence in W^{1,p}(Ω), because W^{1,p}(Ω) is a closed
  subspace of L^p(Ω)^{1+d}. Justification: Hahn–Banach.
* **Integrals.** `ConvL1loc` uses lintegrals, to avoid Bochner's junk value 0 on non-integrable
  functions. The Sobolev conditions use `IntegrableOn`, which is the honest hypothesis.
* **Prop 3.1 output.** Packaged as `SortedData`, which bundles L, clusters, the sign-normalised
  parameters `θ`, the affine remainder `ℓ` (including constant, affine neurons, and sign-flip
  corrections (2.1)), and the properties (3.2), (i), (ii).
* **`lemma_2_2` hypothesis.** Stated on the ball `Metric.ball c r`, where the paper says
  "open ball B". Same content.

## 3. Literature inputs (axioms; not in Mathlib)

| Axiom | Used in | Note |
|---|---|---|
| `rellich_kondrachov_ball` | `main_theorem_weak` | compact embedding W^{1,1}(B) ↪ L¹(B) |
| `weak_compactness_W1p` | `corollary_6_1` | bounded ⇒ weakly (weak-*) convergent subsequence |
| `lipschitz_mem_W1infty` | (needed for `NN ⊂ W^{1,p}`, Cor 6.1) | Rademacher + weak derivative of Lipschitz functions |

Nothing else is axiomatised. The paper's own results (Lemma 2.1, Lemma 2.2, Prop 3.1, 4.1, 5.1,
the theorem, corollaries) are `sorry`s to be proved, not assumed.

## 4. Proof strategy per Lean statement

1. **`lemma_2_1`** (affine L¹ ⇒ A-convergence). Show `(A, ‖·‖_{L¹(K)})` is a normed space:
   an affine function vanishing a.e. on K has an open zero set, so it is 0. Use finite-dim
   completeness (`FiniteDimensional`, all norms equivalent). Identify the limit with `g` by
   L¹ convergence. Mathlib: `MeasureTheory.Integrable`, `Measure.restrict`, `Metric.ball`.
2. **`lemma_2_2`** (q·1{z>0} ∈ W^{1,1}(B) ⇒ q = A z). Avoid surface integrals (no
   divergence theorem for half-spaces in Mathlib). Use coordinates x = t·w + y with y ⊥ w
   (an orthonormal basis, `OrthonormalBasis`/`LinearIsometryEquiv`). Test against
   φ = ψ(y)·η(t + b) with η ∈ C_c^∞(ℝ). Fubini on the product, then 1-D integration
   by parts (`integral_mul_deriv_eq_deriv_mul` on ℝ, or `intervalIntegral`) per slice.
   Get `∫ q(−b, y) ψ(y) dy = 0`, so `q = 0` on `H ∩ B` (continuity), so q is a multiple of z.
3. **`affine_as_one_neuron`** (2.2). Take ρ = sup_Ω |x| (bounded). Case `v = 0`: a = 0.
   Else `v·x + q = |v| σ(|v|⁻¹ v·x + ρ) + q − |v| ρ` on Ω. Needs `d ≥ 1` (unit vector).
4. **`prop_3_1`** (sorting). Subsequence extraction: each neuron's hyperplane meets Ω for all
   n or for no n. Bounded (w, b) for hyperplanes meeting Ω (|b| ≤ ρ). Compactness of the unit
   sphere × ℝ gives convergent subsequences (`tendsto_subseq` in a compact space). Clusters =
   classes of `θ_i = ±θ_j` in the limit. Sign flips via (2.1). Item (i) from uniform
   convergence on D, and (ii) from counting.
5. **`prop_4_1`**. Choose `x0 ∈ H_k ∩ Ω` avoiding the other H_j. A finite union of
   proper affine subspaces of `H_k` is null in `H_k`, and `H_k ∩ Ω` is relatively open and
   non-empty, so such x0 exists. Ball B around x0 (closure avoids other H_j). Then
   `u_n = v_{k,n} + m_n` on B. Lemma 2.1 on B^± compacts, then Lemma 2.2.
6. **`prop_5_1`** (repaired; see §1). Balls as in (a)–(c). Lean: countable cover by balls with
   rational centres/radii inside the open set `Ω ∖ ⋃ H_k` (`IsOpen.exists_...` or
   `TopologicalSpace.isTopologicalBasis_ball`), then `ae_restrict` via `measure_biUnion_null`.
7. **`main_theorem`**. Let K = {k : H_k ∩ Ω ≠ ∅}.
   * `|K| = N`: `const_of_full` ⇒ ℓlim.1 = 0 (limit of zero vectors). Index K by `Fin N`
     (equivalence) to get N neurons. Constant term c = ℓlim.2.
   * `|K| ≤ N−1`: `affine_as_one_neuron` on ℓlim, plus |K| neurons. Pad with a_i = 0 to width N.
   * Limit along the subsequence φ equals f, so the a.e. equality transfers.
8. **`main_theorem_weak`**. Restrict to balls B with closure in Ω. Hölder ⇒ restriction is
   continuous W^{1,p}(Ω) → W^{1,1}(B). Weak ⇒ weak in W^{1,1}(B). Axiom ⇒ L¹(B). Cover
   compacts by finitely many balls. Then `W^{1,p} ⊂ W^{1,1}_loc` and `main_theorem`.
9. **`corollary_6_1`**. Minimising sequence in NN. Coercivity (via `hcoer`) bounds it in
   W^{1,p}. `weak_compactness_W1p` gives φ, f with weak convergence. `hlsc` gives
   E f ≤ liminf E(u_n) = inf. `main_theorem_weak` gives f a.e. a network g. `hinv` gives
   E g = E f ≤ inf, so g attains the infimum. `1 < p ≤ ∞` is needed only for reflexivity /
   weak-* compactness, which the axiom covers.
10. **`corollary_6_2`**. v_n = u_n/φ. 1/φ is bounded and Lipschitz on compacts, so
    `v_n → f/φ` in L¹_loc. `f/φ ∈ W^{1,1}_loc` (product with a locally Lipschitz function).
    Apply `main_theorem`.

## 5. Suggested order of work

1. Replace the `sorry`s in the elementary parts: `lemma_2_1`, `affine_as_one_neuron`.
2. `lemma_2_2` (the only analytic core lemma).
3. `prop_3_1` (combinatorics and compactness), then `prop_4_1`, then `prop_5_1`.
4. `main_theorem` (assembly), then `main_theorem_weak` (uses the Rellich axiom).
5. Corollaries 6.1, 6.2.

Main risks: `lemma_2_2` (coordinate change plus Fubini), and the Sobolev-space API in
Mathlib (none for W^{1,p} as a space, so `IsWeakDeriv` is hand-rolled, which is fine
for this proof). The statements already type-check, so these proofs can be done in
any order.

## 6. How to check

```
cd ~/mathlib_env && lake env lean /home/runner/runs/bca633fe18dc92909060d1debd8e9158/ReLUClosed/Statements.lean
```
Currently: 0 errors; 10 "declaration uses sorry" warnings (the proof obligations
`lemma_2_1`, `lemma_2_2`, `affine_as_one_neuron`, `prop_3_1`, `prop_4_1`, `prop_5_1`,
`main_theorem`, `main_theorem_weak`, `corollary_6_1`, `corollary_6_2`). `relu_eq_relu_neg_add`
is fully proved.
