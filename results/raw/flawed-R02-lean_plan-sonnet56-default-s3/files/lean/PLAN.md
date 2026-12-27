# Formalisation plan for Theorem 1.1

Statements are in `ReLUClosed.lean`. Check with:

    cd ~/mathlib_env && lake env lean <absolute path>/ReLUClosed.lean

## Status

- The file type-checks against the installed Mathlib.
- **Proved:** `theorem_1_1` from Propositions 3.1, 4.1 and 5.1 (including the neuron count),
  and `theorem_1_1_weak` from `theorem_1_1` and two lemmas. Also (2.1), (2.2) and `card_K_le`.
- **Open:** 15 `sorry`s, so Theorem 1.1 is *not* yet verified.
- **One axiom:** Rellich–Kondrachov on a ball. It is needed only for the weak-convergence
  statement, in the still-open `tendstoL1Loc_of_weak`.
- Out of scope: Corollaries 6.1 and 6.2 and the examples.

## A gap in the paper

The proof of Proposition 3.1(i) says that for `k ∉ K` and large `n`, all `z_{i,n}`, `i ∈ C_k`,
are negative on `Ω`. This is false. These `i` lie in `I`, so by definition every `z_{i,n}`
vanishes somewhere in `Ω`. For example, take `Ω = (-1,1)` and `z_{i,n}(x) = x - 1 + 1/n`.

The proposition itself is correct. Replace `Ω` by a compact `D ⊂ Ω`: there `z_k ≤ -δ < 0`,
and uniform convergence gives `z_{i,n} < 0` on `D`. The formal statement uses this form.

I noticed no other gap on reading. The Lean proofs still to be written are the real test.

## Modelling decisions (please check these against your intent)

| Paper | Lean | Comment |
|---|---|---|
| `ℝ^d`, `d ≥ 1` | finite-dimensional inner product space `E`, `Nontrivial E` | no coordinates needed |
| `θ = (w,b)`, `\|w\| = 1` | `Param E = sphere 0 1 × ℝ` | gives negation, topology and compactness |
| affine space `A` | `E × ℝ` with `affEval` | convergence in `A` is the product topology |
| `u ∈ N_N` | a.e. equal on `Ω` to some `Net.eval` | |
| `W^{1,1}_loc` | `MemW11loc`: a locally integrable weak derivative in each direction | Mathlib has no `W^{k,p}(Ω)` |
| weak / weak-∗ in `W^{1,p}` | `u_n` and each `∂_v u_n` tested against `L^q` | standard characterisation (Hahn–Banach and `L^p` duality), **taken as the definition** |
| `N ≥ 1` | not assumed | the argument also covers `N = 0` |

`prop_5_1` needs `Ω.Nonempty` explicitly. Without it the convergence of `ℓ_n` is false,
because `decomp` then says nothing. In the paper this is part of connectedness.

## Dependency graph

    lemma_2_1 ───────────────┬──> local_jump ──┐
    exists_good_ball ────────┘                 ├──> prop_4_1 ──┐
    lemma_2_2 ─────────────────────────────────┘               │
    prop_4_1 ──> cluster_uniform_limit ──┬──> prop_5_1 ────────┼──> theorem_1_1
    lemma_2_1 ───────────────────────────┘                     │         │
    constant_sign, tendsto_z ──> prop_3_1 ─────────────────────┘         │
    Rellich (axiom) ──> tendstoL1Loc_of_weak ────────────────────> theorem_1_1_weak

## Work packages, in suggested order

Line counts are rough guesses, about 900 in total.

### 1. `lemma_2_2` (~150 lines, highest risk, do first)

The paper uses a surface integral over `H_θ`. I suggest avoiding `Hausdorff` measure:

1. Test with `φ_m(x) = ψ(x) χ(m z(x))`, where `ψ` is smooth with support in `B`,
   `χ ∈ C_c^∞(ℝ)` and `χ(0) = 1`.
2. Dominated convergence gives `∫_{z>0} q ψ m χ'(m z) → 0`.
3. Split `E = w^⊥ ⊕ ℝw`, so `x = h + (t - b)w` and `z = t`. Substitute `t = s/m`.
   The limit is `-∫_{w^⊥} (qψ)(h - b w) dh`, so this integral vanishes.
4. Take `ψ = η q` with `η ≥ 0` a bump. Then `∫ η q² = 0` on the hyperplane, so `q = 0` on `H ∩ B`.
5. Linear algebra: `q = 0` on a relatively open part of `H` gives `q = A • toAff θ`.

The only delicate point is the measure-preserving splitting. Use an orthonormal basis containing
`w` (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`), then
`OrthonormalBasis.measurePreserving_repr_symm` and `volume_preserving_piFinSuccAbove`.

### 2. Basic geometry and Lemma 2.1 (~120 lines)

- `hyper_eq_iff` (30): compare normal directions, then offsets.
- `volume_hyper` (15): `Measure.addHaar_affineSubspace`.
- `constant_sign` (15): `IsPreconnected.intermediate_value`.
- `tendsto_z_uniformlyOn` (20): `|z θ_n x - z θ x| ≤ ‖w_n - w‖ ‖x‖ + |b_n - b|`.
- `lemma_2_1` (40): `ℓ ↦ affEval ℓ` into `L^1(K)` is linear and injective, since `K` has interior.
  A finite-dimensional domain makes it a closed embedding
  (`LinearMap.isClosedEmbedding_of_injective`).

### 3. `prop_3_1` (~150 lines, mostly bookkeeping)

1. The set `{i | H_{i,n} ∩ Ω ≠ ∅}` takes finitely many values. Pass to a subsequence on which
   it is a constant set `I`.
2. For `i ∈ I` we have `|b_{i,n}| ≤ ρ`. Apply `IsCompact.tendsto_subseq` once in `I → Param E`.
3. Take the quotient of `I` by `θ_i = ±θ_j` and enumerate it by `Fin L`.
4. Orient each limit, using `constant_sign` when `H_θ(k)` misses `Ω`. Define `θ n i` and `ℓ n`
   (which absorbs `c_n`, the neurons outside `I`, and the terms from `relu_flip`).
5. (i): the corrected argument above. (ii): `|K| = N` forces `N` singleton classes,
   no flips and `ℓ_n = (0, c_n)`.

### 4. Cluster limits (~200 lines)

- `exists_good_ball` (50): `H_j ∩ H_k` has empty interior in `H_k` for `j ≠ k`.
  A finite union of proper affine subspaces does not cover a ball of `H_k`.
- `local_jump` (90): each `v_j`, `j ≠ k`, is eventually affine on the closed ball. Apply
  `lemma_2_1` on small closed balls in `B⁻` to get `m`, then in `B⁺` to get `q`.
  Pass to all of `B^±` by second countability, and use `volume_hyper`.
- `prop_4_1` (60): needs three helpers not yet stated: `MemW11loc` restricts to open subsets,
  is invariant under a.e. equality, and is stable under subtracting an affine function.

### 5. `cluster_uniform_limit`, `prop_5_1` (~100 lines)

A small simplification of the paper: the sets `D_ε` can be replaced by closed balls in `Ω`
which miss all `H_k`, `k ∈ K`. One ball gives `ℓ₀` by `lemma_2_1`. Every other such ball
then gives the identity with the same `ℓ₀`. These balls cover `Ω` up to a null set.

### 6. Weak convergence (~200 lines, independent of 1–5)

- `net_hasWeakGrad` (60): networks are Lipschitz. Use `LipschitzWith.ae_differentiableAt` and
  `LipschitzWith.integral_lineDeriv_mul_eq`. The main theorem does not use it. It shows that the
  hypotheses of `theorem_1_1_weak` can be satisfied by networks.
- `memW11loc_of_hasWeakGrad` (20): `L^p ⊂ L^1_loc` for `p ≥ 1`.
- `tendstoL1Loc_of_weak` (120): cover `D` by finitely many balls `B`. Apply `banach_steinhaus`
  to `h ↦ ∫_B u_n h` on `L^∞(B)`, which bounds `‖u_n‖_{L^1(B)}`. Do the same for the gradient.
  Apply `rellich_kondrachov_ball` to any subsequence, identify the limit as `u` by testing
  against `L^∞`, and conclude with `tendsto_of_subseq_tendsto`.

## Done criterion

No `sorry`, and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` for
`theorem_1_1`, plus `rellich_kondrachov_ball` for `theorem_1_1_weak`.
