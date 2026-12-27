# Formalisation plan: Theorem 1.1 (closedness of shallow ReLU networks)

The Lean statements are in [`ReLUClosed.lean`](ReLUClosed.lean). Check it with

    cd ~/mathlib_env && lake env lean <absolute path>/ReLUClosed.lean

## 0. Status

* The file type-checks against the installed Mathlib (v4.37.1). It has **14 `sorry`s**.
* **Proved:** (2.1), Lemma 2.2 and Proposition 4.1 (from their sub-lemmas), the neuron
  count, `tendsto_L1_ball` (from its sub-lemma and Rellich), and both statements of
  Theorem 1.1 (from the intermediate results).
* **One axiom:** `rellich_kondrachov_W11_ball`. It is used only for the weak / weak-∗
  statement. The `L¹_loc` statement `theorem_1_1` needs no literature axioms.
* `#print axioms` still shows `sorryAx` for both main theorems until the 14 gaps are filled.
* A type-checked statement can still be false or too weak. The assembly tests that the
  statements fit together, not that each `sorry` is provable.

## 1. An error in the paper to plan around

**Proposition 3.1(i), proof.** It says that for `k ∉ K` and large `n` all `z_{i,n}`, `i ∈ C_k`,
are negative on **Ω**. This is false. Every `i ∈ C_k` lies in `I`, so `H_{i,n}` meets Ω.
For example, on Ω = (−1,1), `z_n(x) = x − 1 + 1/n` tends to `x − 1 < 0` on Ω, but each `z_n`
takes positive values in Ω.

**The statement (i) is correct** and the repair is one line. On a compact `D ⊆ Ω`,
`max_D z_{θ^(k)} < 0`, and uniform convergence on `D` gives `z_{i,n} < 0` on `D`. The Lean
field `Decomposition.vanish` is stated on compact sets only. Theorem 1.1 is unaffected,
since Proposition 5.1 only uses compact sets.

I found no other gap on reading through Sections 2–5. That is a reading, not a verification.

## 2. Design decisions

| Paper | Lean | Reason |
|---|---|---|
| Ω ⊂ ℝ^d | `Set (EuclideanSpace ℝ (Fin d))` | No `d ≥ 1` hypothesis: for `d = 0` there are no unit vectors, so the theorem is vacuous. |
| θ = (w,b), \|w\| = 1 | `sphere 0 1 × ℝ` | `-θ`, topology and compactness come for free. |
| affine space `A` | `E d × ℝ` | Convergence in `A` is product convergence. |
| `u ∈ N_N` | `MemNN`: a.e. equal on Ω to a `Net d N` | Matches the paper's `L¹_loc` convention. |
| `L¹_loc` convergence | `eLpNorm … → 0` on compacts | A Bochner integral is `0` on non-integrable functions, which would make the definition wrong. |
| `W^{1,1}_loc` | `HasWeakGradient` with `C_c^∞` tests | Mathlib only has Bessel potential spaces on the whole space. |
| weak / weak-∗ in `W^{1,p}` | test `u` and `∇u` against `L^q`, `1/p+1/q=1` | One definition covers both. It is the usual dual description, taken here as the definition. |
| `∫_{H_θ} … dH^{d−1}` | `∫ y : wᗮ, F (y − b·w)` | Avoids surface measure. |
| subsequences | `∃ φ, StrictMono φ ∧ …` once, in Prop. 3.1 | Later results take a fixed `Decomposition`. |
| index set `K` / compact set `K` | `S.K` / `D` | The paper uses `K` for both. |

Smaller points where the Lean statements differ from the paper:

* Lemma 2.2 assumes `W^{1,1}_loc(B)`, which is weaker than `W^{1,1}(B)`.
* (5.2) is stated per cluster, on `{|z_k| ≥ ε}`, not on the common set `D_ε`.
* Proposition 5.1 needs `Ω.Nonempty`. Otherwise `ℓ_n` need not converge.

## 3. Dependency graph

```
theorem_1_1_weak
├─ weakTendsto_one_ball ─┐
│                        ├─ tendsto_L1_ball ✓ ── bounded_of_weakTendsto, [Rellich]
├─ tendstoL1Loc_of_balls ┘
└─ theorem_1_1 ✓
   ├─ prop_3_1
   ├─ prop_4_1 ✓
   │   ├─ exists_isolating_ball
   │   ├─ local_form ── aff_tendsto_of_L1 (Lemma 2.1)
   │   ├─ memW11loc_sub_aff, memW11loc_congr_mono
   │   └─ eq_smul_of_indicator_memW11 ✓ (Lemma 2.2)
   │       ├─ integral_hyp_eq_zero ── tendsto_slab
   │       └─ aff_eq_smul_of_vanish
   ├─ prop_5_1 ── cluster_tendstoUniformlyOn, aff_tendsto_of_L1
   └─ exists_net_of_limit ✓ ((2.2) and padding)
```

## 4. The remaining gaps

Line counts are rough guesses.

### Phase A: independent lemmas

| Lemma | Proof route | Lines |
|---|---|---|
| `aff_tendsto_of_L1` | The map `Aff d → L¹(D)` is linear. It is injective because an affine function vanishing a.e. on an open set is zero. Apply `LinearMap.exists_antilipschitzWith`, so a Cauchy sequence in `L¹` is Cauchy in `Aff`. | 60 |
| `memW11loc_sub_aff` | Gradient is `g − m.1`. Needs integration by parts for an affine function against a test function. | 50 |
| `memW11loc_congr_mono` | Tests on `V` are tests on `U`. Integrals only see `V`. | 30 |
| `exists_isolating_ball` | `H_k ∩ Ω` is non-empty and open in `H_k`. Each `H_j ∩ H_k`, `j ≠ k`, is null in `H_k`. Finitely many null sets cannot cover it. Work in coordinates on `wᗮ` (`addHaar_submodule` / `addHaar_affineSubspace`). | 80 |

`exists_isolating_ball` and `prop_3_1` both need a helper to be added:
`θ.hyp = θ'.hyp ↔ θ' = θ ∨ θ' = -θ`.

### Phase B: Lemma 2.2 (the analytic core; do this early)

| Lemma | Proof route | Lines |
|---|---|---|
| `tendsto_slab` | Take an orthonormal basis with first vector `w` (`exists_orthonormalBasis_extension_of_card_eq`). Move the integral to `ℝ × wᗮ` with a measure-preserving map. Apply Fubini and set `G t = ∫ F(y + (t−b)w) dy`, which is continuous. Substitute `s = m t` and use dominated convergence: `∫_0^∞ χ'(s) G(s/m) ds → −χ(0) G(0)`. | 120 |
| `integral_hyp_eq_zero` | Test with `φ = ψ·χ(m z)` in direction `w`, where `χ` is a `ContDiffBump`. The product rule gives `χ(mz)·∂_w ψ + ψ·m χ'(mz)`. The first term and the gradient side tend to `0` by dominated convergence. The second is `tendsto_slab` with `F = q ψ`. | 100 |
| `aff_eq_smul_of_vanish` | Non-negative bumps give `q = 0` on `H ∩ U`. An affine function vanishing on a relatively open piece of `H` vanishes on `H`, so `v ∥ w` and `q = A z`. | 70 |

### Phase C: the decomposition and the limits

| Lemma | Proof route | Lines |
|---|---|---|
| `prop_3_1` | See the steps below. This is mostly finite combinatorics. | 200 |
| `local_form` | On the closed ball, `\|z_j\| ≥ δ > 0` for `j ≠ k`, so the other clusters are eventually affine (`m_n`). Apply Lemma 2.1 on a small closed ball in `B⁻` to get `m`, then on one in `B⁺` to get `q`. Exhaust `B^±` by such balls and use that `H_k` is null. | 120 |
| `cluster_tendstoUniformlyOn` | `z_{i,n} → z_k` uniformly on `D`, so signs agree once the error is below `ε`. Then `v = P` or `0`. | 50 |
| `prop_5_1` | Choose a closed ball in `Ω` off all the `H_k` (simpler than `D_ε`) and apply Lemma 2.1 to get `l`. Then, for every compact `D` and `ε > 0`, identify the limit a.e. on `D_ε`. Take a countable union. | 100 |

Steps for `prop_3_1`:
1. Pass to a subsequence so that "`H_{i,n}` meets Ω" is constant in `n` for each `i`
   (finitely many patterns, so one occurs infinitely often).
2. For `i ∈ I`, `\|b_{i,n}\| ≤ ρ`. Apply `IsCompact.tendsto_subseq` on `(Fin N → sphere × Icc)`, extended
   by a fixed value off `I`.
3. Quotient `I` by `θ_i = ±θ_j`. Index the classes by `Fin L`.
4. Orient each limit: if `H` misses Ω, the intermediate value theorem on the preconnected Ω
   gives a constant sign. Choose `z < 0`.
5. Flip signs using `relu_neuron_flip` and collect the affine terms in `ℓ_n`.
6. Prove `vanish` on compacts (Section 1) and `const` by counting.

### Phase D: functional analysis for the second statement

| Lemma | Proof route | Lines |
|---|---|---|
| `weakTendsto_one_ball` | Extend `h ∈ L^∞(B)` by zero. It is in `L^q(Ω)` because it has finite-measure support. | 60 |
| `bounded_of_weakTendsto` | `banach_steinhaus` for `h ↦ ∫ u_n h` on `L^∞(B)`. Test with `h = sign u_n` to recover `‖u_n‖₁`. Same for each gradient component. | 80 |
| `tendstoL1Loc_of_balls` | `IsCompact.elim_finite_subcover` and subadditivity of the norm. | 30 |

Total: about 1,150 lines.

**Suggested order:** `tendsto_slab` and the rest of Phase B (highest risk), then `prop_3_1`
(largest), then A, C and D. A, B and D can be done in parallel.

## 5. Axiom and possible removal

`rellich_kondrachov_W11_ball`: a sequence bounded in `W^{1,1}(B)` on a ball has a subsequence
converging in `L¹(B)` (Evans, *PDE*, §5.7; Adams–Fournier, Theorem 6.3). Check the exact
numbering against the books; I have no access to them here.

It could later be proved, to make the development axiom-free. Only `L¹` convergence on
slightly smaller balls is needed, which follows from mollification and Arzelà–Ascoli.

## 6. Out of scope

Corollaries 6.1 and 6.2, Examples 6.3 and 6.4 and Remark 5.2 are not part of the proof of
Theorem 1.1. Examples 6.3 and 6.4 would be a useful later check that the definitions do not
make the hypotheses accidentally too strong.
