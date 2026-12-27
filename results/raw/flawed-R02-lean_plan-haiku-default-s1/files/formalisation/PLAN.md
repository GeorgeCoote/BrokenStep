# Formalisation plan: Theorem 1.1 (closedness of ReLU networks of width N in W^{1,1}_loc)

File: `ReLUClosed.lean` (typechecks against Mathlib v4.37.1; 12 declarations left as `sorry`).

## 1. Status of the skeleton

| Kind | Items |
|---|---|
| Definitions (final) | `relu`, `Hyp` (θ=(w,b), ‖w‖=1), `Hyp.z/H/neg/toProd`, `Aff`, `AffConv`, `scalarAff`, `Net`, `Net.eval`, `InNN`, `GoodDomain`, `L1locConv`, `TestFns`, `HasWeakGrad`, `IsW11`, `IsW11loc`, `WeakConvW1p`, `InPhiNN`, `WSeqLSC`, `Coercive`, `clusterSum`, `clusterAff`, `activeSet`, `SortedDecomp` |
| Proved in Lean | `relu_neg_identity` (2.1), `z_neg` (2.1 for hyperplanes), `clusterSum_eq_clusterAff_eval` (4.1) |
| Axioms (standard, not in Mathlib) | `gauss_green_halfspace`, `rellich_kondrachov_ball`, `weak_compact_W1p` |
| Paper results left as `sorry` | `affine_one_neuron` (2.2), `lem_2_1`, `lem_2_2`, `prop_3_1`, `prop_4_1`, `prop_5_1`, `thm_1_1_strong`, `thm_1_1_weak`, `cor_6_1`, `cor_6_2` |
| Paper-implicit facts, `sorry` | `hyperplane_null`, `lem_product_lip` |

No axiom in the file is a result of this paper. The Lean `axiom`s are Gauss–Green on a half-space (used only in Lemma 2.2), Rellich–Kondrachov on balls (Thm 1.1(ii)), and weak sequential compactness in W^{1,p} (Cor 6.1).

## 2. Mathlib gaps and design choices

* **No local Sobolev spaces.** Mathlib's `Analysis/Distribution/Sobolev.lean` is Bessel-potential theory on the whole space, so it does not cover `W^{1,1}_loc(Ω)`. Weak derivatives are defined directly with test functions in `C_c^∞(Ω)` (`HasWeakGrad`).
* **Weak convergence in W^{1,p}.** Not available as a topology. `WeakConvW1p` is a bounded sequence plus distributional convergence. This is implied by genuine weak convergence, so Thm 1.1(ii) for this notion is at least as strong as the paper's statement. The proof is unaffected, since Rellich plus distributional limits identify the limit.
* **Networks.** `Net d N` has `N` slots with `a_i` allowed to be 0. Its functions are exactly the networks with at most `N` neurons.
* **Affine space 𝔸** is `Aff d`, with convergence defined coefficientwise.
* **L¹ convergence** uses `lintegral` of `ENNReal.ofReal |·|`, so no integrability side conditions are needed.
* **Hausdorff measure** `Measure.hausdorffMeasure (d-1)` is used for the boundary term in Gauss–Green.
* **Sorting data.** `SortedDecomp` bundles the output of Prop 3.1 (subsequence, clusters, sign-adjusted networks `g n`, affine remainder `ℓ n`, and properties (i), (ii)). Props 4.1 and 5.1 take a `SortedDecomp` as input.

## 3. Dependency order for the proofs

1. `hyperplane_null`: `Measure.addHaar_affineSubspace` (Mathlib, checked to exist), applied to `H_θ` as an `AffineSubspace`.
2. `lem_2_1`: `ℓ ↦ ∫_K |ℓ|` is a norm on the finite-dimensional space `𝔸`, since `K` has nonempty interior. Cauchy plus completeness gives the limit. Then `g = ℓ` a.e. on `K` by `L¹` convergence.
3. `affine_one_neuron`: explicit `ρ = sup_Ω |x|`, `θ = (v/|v|, ρ)`, `a = |v|`, `c = q − |v|ρ`.
4. `lem_2_2`: test with `ψ · χ(m z_θ)`, `m → ∞`, dominated convergence. Then `q` vanishes on `H_θ ∩ B`, and an affine function vanishing on a hyperplane is a multiple of `z_θ`.
5. `prop_3_1`: Bolzano–Weierstrass on `ℝ^d × ℝ` (`tendsto_subseq`-style lemma; check the exact Mathlib name) for `θ_{i,n}`, using `|b| ≤ ρ`. Then cluster by `θ_i = ±θ_j`, and flip with `relu_neg_identity`.
6. `prop_4_1`: `x₀ ∈ H_k ∩ Ω` off all other hyperplanes (finitely many nowhere-dense subsets of `H_k`), a ball `B` around it, `lem_2_1` on two half-balls, then `lem_2_2`.
7. `prop_5_1`: uniform convergence of cluster sums on `D_ε`, `lem_2_1`, exhaustion of `Ω` by countably many compacts.
8. `thm_1_1_strong`: counting. `|K| = N` gives constant `ℓ` (3.1(ii)). Otherwise `affine_one_neuron` adds one neuron. Building a `Net d N` from clusters needs an equivalence between active clusters and `N` slots, with unused slots set to `a = 0`.
9. `thm_1_1_weak`: Hölder on a finite measure gives `W^{1,1}(B)` bounds. `rellich_kondrachov_ball` gives a subsequence converging in `L¹(B)`. Distributional convergence identifies the limit, so the full sequence converges. Cover compacts by finitely many balls.
10. `cor_6_1`: `weak_compact_W1p`, then Thm 1.1, then `WSeqLSC`. Use `liminf` in `EReal`.
11. `cor_6_2`: `lem_product_lip` applied to `1/φ` and `u`, then Thm 1.1.

Nothing needs more than one new axiom beyond the three listed.

## 4. Issues found in the paper

I read the paper's argument line by line. None of these is a false theorem.

1. **Prop 3.1(i)** (p. 3–4): "all the functions `z_{i,n}` are negative on Ω" should read "on each compact `D ⊆ Ω`". `z_k` may vanish on `∂Ω`, and the uniform convergence gives negativity only on compacts. The compact version is all that is used later. The formalisation states (i) for compact `D`.
2. **Cor 6.1** (p. 5): "`lim E(u_n)`" should be `liminf`. For `p = ∞`, sequential weak-∗ compactness needs the predual `L¹` to be separable. That holds, but the paper does not say so. Hence the axiom `weak_compact_W1p`.
3. **Cor 6.2** (p. 6): the paper asserts `u/φ ∈ W^{1,1}_loc` without proof. This is a product rule for a `W^{1,1}_loc` function and a locally Lipschitz function. It is stated as `lem_product_lip`.
4. **Hyperplane null sets, exhaustion of Ω, finite-cover by balls:** used without proof. Routine, but they must be proved or cited.
5. **Lemma 2.2** uses `C^1_c` test functions in the derivation, while `W^{1,1}` in the formalisation uses `C^∞_c`. This is fine by density.
6. **Theorem 1.1(ii)** (p. 5) for `p = ∞`: "weak-∗ in W^{1,∞} implies weak in W^{1,1}(B)" is correct, since `L^∞` embeds in the dual of `L¹`. It is simplest to argue directly through distributional convergence and Rellich, as in `thm_1_1_weak`.

Checked and correct: Lemma 2.1, Lemma 2.2 (sign and boundary terms in (2.3)), Prop 3.1(ii), Prop 4.1, Prop 5.1 including the `|K| = N` count, the neuron count in Remark 5.2, Examples 6.3 and 6.4, and Cor 6.2 once the product rule is granted.

## 5. Next steps

* Prove `hyperplane_null`, `affine_one_neuron`, and `lem_2_1` (self-contained).
* Then prove `lem_2_2` once the Gauss–Green axiom is in place.
* Then the sorting and limit steps (3.1, 4.1, 5.1), and finally Theorem 1.1 and the corollaries.
