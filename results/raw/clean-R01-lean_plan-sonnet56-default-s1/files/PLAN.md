# Formalisation plan for Theorem 1.1

All Lean statements are in [`ShallowReLU.lean`](ShallowReLU.lean). Line numbers below refer to it.

Check with `cd ~/mathlib_env && lake env lean <absolute path>/ShallowReLU.lean`.

## Status

- The file type-checks against the installed Mathlib.
- **Proved:** both statements of Theorem 1.1, *assuming* the intermediate results, and `relu_flip` (2.1).
- **Not proved:** 20 lemmas marked `sorry`. So Theorem 1.1 is not yet verified, and a `sorry`'d statement could still turn out to need adjustment.
- **One axiom:** `rellich_kondrachov_ball` (compactness of `W^{1,1}(B) ↪ L¹(B)`). Mathlib has no `W^{k,p}` on domains. No result of the paper is assumed as an axiom.

I read the paper's argument while planning and found no gap in the proof of Theorem 1.1.

## 1. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| `θ = (w,b)` and `v·x+q` | one type `Param d = E d × ℝ`, one function `aff` | Convergence in `A`, negation `-θ` and `P_{k,n} = Σ aᵢθᵢ` come for free. |
| `\|wᵢ\| = 1` in (1.1) | `IsNet` allows any `w` | With unit weights there are no networks when `d = 0`. `isNet_iff_normalised` proves equivalence for `d ≥ 1`. |
| `u ∈ NN` in `L¹_loc` | `MemNN`: a.e. equal to a network on `Ω` | As in the paper. |
| `W^{1,1}_loc`, `W^{1,p}` | `HasWeakGrad`, tested against `C_c^∞` | Not in Mathlib. |
| weak / weak-∗ convergence | `TendstoWeakW1p`: test `u` and `∂ᵥu` against `L^q` | One definition for all `1 ≤ p ≤ ∞`. It is implied by the usual notion, so the theorem is no weaker. |
| Ω connected | `IsConnected` (includes nonempty) | Proposition 5.1 needs `Ω ≠ ∅`. |
| "after passing to a subsequence" | `prop_3_1` returns `φ` and a `Decomposition` of `g ∘ φ` | Later results never extract again. |
| `\|K\| = N` | `L = N` and every limit meets `Ω` | Equivalent, since `\|K\| ≤ L ≤ N`. |

`N ≥ 1` is not needed, so it is not assumed.

## 2. Dependency graph

```
relu_normalise, relu_flip, abs_snd_le, const_sign ──► prop_3_1
integral_halfspace_fderiv, memW11loc_relu_aff ──► eq_zero_of_jump ──► lemma_2_2
lemma_2_1, exists_isolating_ball ──► local_jump_form ──► (+ lemma_2_2) prop_4_1
lemma_2_1, cluster_tendstoUniformlyOn, cluster_eventually_zero ──► prop_5_1
prop_3_1, prop_4_1, prop_5_1, exists_isNet_of_limit_form ──► theorem_1_1_L1loc   [proved]
weak_bounded_on_ball, RK axiom ──► tendsto_L1_ball_of_weak
    ──► (+ tendstoL1loc_of_balls, theorem_1_1_L1loc) theorem_1_1_weak            [proved]
```

## 3. Proof notes per lemma

Difficulty and size (lines of Lean) are rough guesses.

### Preliminaries (l.94–163)

| Lemma | Approach | Size |
|---|---|---|
| `relu_normalise` | positive homogeneity, `max_mul_of_nonneg` | 10 |
| `isNet_iff_normalised` | For `w ≠ 0` use the above. For `w = 0`, set `a = 0`, move the constant into `c`, pick any unit vector. | 40 |
| `exists_isNet_of_limit_form` | Enumerate `S` into `Fin N`, pad with `a = 0`. If `l.1 ≠ 0` then `S.card < N`; spend one neuron using (2.2). | 60 |
| `lemma_2_1` | `Param d →ₗ Lp ℝ 1 (volume.restrict K)` is injective (`Measure.eqOn_open_of_ae_eq` on `interior K`), hence a closed embedding (`LinearMap.isClosedEmbedding_of_injective`). | 60 |
| `memW11loc_relu_aff` | `σ∘z` is Lipschitz; use `LipschitzWith.integral_lineDeriv_mul_eq`. The gradient is `1_{z>0} w`. | 60 |

### Lemma 2.2 (l.138–163): a deliberate change of proof

The paper uses a surface integral over `H_θ` and a cutoff `χ(m z_θ)`. The plan avoids both.

1. Put `A = ⟪q.1, w⟫` and `q₀ = q − A·θ`. Then `q₀` is constant along `w`, and `q₀ 1_{z>0} = q 1_{z>0} − A σ(z)` is still in `W^{1,1}_loc`. This reduces `lemma_2_2` to `eq_zero_of_jump_memW11loc`.
2. Off `H_θ`, the derivative of `q₀ 1_{z>0}` along `w` is `0`. So its weak derivative vanishes a.e. (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` on `B \ H_θ`, and `H_θ` is null).
3. Hence `∫_{z>0} ∂_w(q₀ φ) = 0` for every test function `φ`.
4. Suppose `q₀(x₀) ≠ 0` with `x₀ ∈ H_θ ∩ B`. Take `φ = β q₀` with `β ≥ 0` a bump at `x₀`. By `integral_halfspace_fderiv`, `∫_{H} β q₀² = 0`, which is impossible.
5. So `q₀ = 0` on `H_θ ∩ B`, therefore on `H_θ` (affine), therefore everywhere (constant along `w`).

`integral_halfspace_fderiv` is Fubini on `ℝ·w ⊕ w^⊥` followed by `HasCompactSupport.integral_Ioi_deriv_eq`. The work is in showing that the splitting preserves volume (`Submodule.orthogonalDecomposition`, or an orthonormal basis containing `w`). Size: about 80 lines for this lemma, 100 for the rest of Lemma 2.2.

### Section 3 (l.165–223)

`prop_3_1` is mostly bookkeeping (about 200 lines). Suggested private steps:

1. Choose parameters for each `g n` (`choose`).
2. By pigeonhole on `Fin N → Bool`, pass to a subsequence on which the set `I = {i | wᵢ ≠ 0 ∧ Meets Ω θᵢ}` is constant.
3. Normalise the neurons in `I`. Outside `I` each neuron is affine on `Ω` (`const_sign_of_not_meets`), so it goes into `ℓ`.
4. The parameters lie in `sphere × [−ρ, ρ]`; extract with `IsCompact.tendsto_subseq` on the product.
5. Take the quotient of `I` by `θᵢ = ±θⱼ`, number the classes with `Fintype.equivFin`, and choose a sign for each representative.
6. Flip signs with `relu_flip`.

`abs_snd_le_of_meets`, `const_sign_of_not_meets` (intermediate value theorem) and `cluster_eventually_zero` are short (15–25 lines each).

### Section 4 (l.224–249)

| Lemma | Approach | Size |
|---|---|---|
| `exists_isolating_ball` | Each `H_j ∩ H_k` (`j ≠ k`) is closed with empty interior *in `H_k`*. A finite union of them cannot cover the open set `H_k ∩ Ω`. Work in the subtype `H_k` or in `w^⊥`. | 70 |
| `local_jump_form` | Show `v_{j,n}` is affine on the ball for large `n`; apply `lemma_2_1` on a small closed ball in `B⁻`, then in `B⁺`. Show `m` does not depend on the small ball, and exhaust `B^±` by countably many. | 150 |
| `prop_4_1` | Combine the two above; `u − aff m ∈ W^{1,1}_loc`; apply `lemma_2_2`. | 40 |

### Section 5 (l.250–272)

- `cluster_tendstoUniformlyOn`: once `sup_S |zᵢ,ₙ − z_k| < ε`, the signs agree, so the cluster is `P_{k,n}` or `0`. About 50 lines.
- `prop_5_1`: fix one closed ball and a small `ε` to get the limit `l`. Then, for every closed ball in `Ω` and every `ε = 1/m`, identify the same `l`. Cover `Ω` by countably many balls; the hyperplanes are null (`Measure.addHaar_submodule`, translated). About 120 lines.

### Weak convergence (l.325–357)

- `weak_bounded_on_ball`: apply `banach_steinhaus` to the functionals `h ↦ ∫_B uₙ h` on `L^∞(B)`, whose norms are `‖uₙ‖_{L¹(B)}` (test with `h = sign uₙ`). Do the same for each coordinate of the gradient. About 90 lines.
- `tendsto_L1_ball_of_weak`: by `Filter.tendsto_of_subseq_tendsto`, every subsequence has a further one converging in `L¹(B)` to some `v` (axiom). Testing against `C_c^∞(B)` gives `v = u` a.e. About 60 lines.
- `tendstoL1loc_of_balls`: finite subcover and subadditivity of `eLpNorm`. About 30 lines.

## 4. Order of work

Total: very roughly 1,300–1,500 lines. Do the steps most likely to force a change of statement first.

1. **Analytic core:** `integral_halfspace_fderiv`, `memW11loc_relu_aff`, `lemma_2_2`. This tests whether `HasWeakGrad` is convenient to use.
2. `lemma_2_1`, `local_jump_form`, `prop_4_1`. This tests the `Decomposition` interface.
3. `prop_5_1`.
4. `prop_3_1` and the counting lemmas. These are independent of steps 1–3 and can be done in parallel.
5. The weak-convergence part, also independent.

Once the proofs are complete, split the file into `Defs`, `Preliminaries`, `Sorting`, `Cluster`, `Main` and `Weak`.

**Done when** `#print axioms` for both theorems lists only `propext`, `Classical.choice`, `Quot.sound`, plus `rellich_kondrachov_ball` for the weak version. `theorem_1_1_L1loc` should not depend on the axiom.

## 5. Optional sanity checks on the definitions

These are not needed for Theorem 1.1, but they guard against definitions that are accidentally vacuous or too strong.

- Every network lies in `MemW1p Ω p` for bounded `Ω`. This shows `TendstoWeakW1p` can be satisfied (e.g. by constant sequences).
- The Heaviside function is not in `W^{1,1}_loc(-1,1)` (Example 6.3). It follows from `lemma_2_2`.
- Example 6.4 (disconnected `Ω`), to confirm that connectedness is really used.
