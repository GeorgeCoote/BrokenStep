# Lean 4 formalisation plan for Theorem 1.1

The Lean statements are in [`ReluClosed.lean`](ReluClosed.lean). The file type-checks with Lean 4 / Mathlib (v4.37.1).

## 0. A gap in the paper: claim (5.2) is false

The proof of Proposition 5.1 claims that `v_{k,n} → A_k σ(z_k)` uniformly on every compact `D ⊂ Ω`.
It argues that each neuron is monotone along a segment crossing `H_k`, so `v_{k,n}(x)` lies between
its values at the two ends. The weights `a_{i,n}` have mixed signs, so the sum need not be monotone.

**Counterexample** (`d = 1`, `Ω = (-1,1)`, `N = 3`):

    v_n(x) = n σ(x + 1/n) − 2n σ(x) + n σ(x − 1/n)

All three neurons form one cluster with `z_k(x) = x`, and `P_{k,n} = 0`, so `A_k = 0`.
But `v_n(0) = 1` for every `n ≥ 1`. The hypotheses of Theorem 1.1 hold, since `v_n → 0` in `L¹`.
Lean checks `P = 0`, `v_n(0) = 1`, the `L¹` limit and the failure of uniform convergence
(§8 of the file, no `sorry`). That these are the paper's clusters is read off by hand.

**Theorem 1.1 and Proposition 5.1 survive.** (5.2) is only needed away from the hyperplanes:

1. Let `G = Ω \ ⋃ₖ H_k`. It is open, non-empty, and of full measure in `Ω`.
2. Near each `x ∈ G`, each `v_{k,n}` is eventually `P_{k,n}` or `0`, so it converges uniformly to `A_k σ(z_k)`.
3. Hence `ℓ_n → u − Σ A_k σ(z_k)` in `L¹` of a small ball around `x`. Lemma 2.1 gives `ℓ_n → ℓ`.
4. Countably many such balls cover `G`, so (5.1) holds a.e. on `G`, hence a.e. on `Ω`.

This is shorter than the paper's argument, and the formalisation uses it.
I have not settled whether (5.2) holds in the weaker `L¹(D)` sense; the proof does not need it.

## 1. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| `θ = (w,b)`, `‖w‖ = 1` | `Param d := sphere 0 1 × ℝ` | `-θ` and compactness come from Mathlib |
| affine space `𝒜` | `Aff d := E d × ℝ` | "coefficientwise convergence" is the product topology |
| `u ∈ 𝒩_N` | a.e. equality on `Ω` with a network | matches the paper's `L¹_loc` convention |
| `L¹_loc` convergence | `eLpNorm … 1 → 0` on compacts | `eLpNorm` is `∞` for non-measurable functions, so there are no junk values |
| `W^{1,1}_loc`, `W^{1,p}` | own `HasWeakDirDeriv` | not in Mathlib for domains |
| test functions `C_c^1` | `C_c^∞` | the usual definition; Lemma 2.2 only needs smooth tests |
| weak / weak-∗ in `W^{1,p}` | test `u_n` and `∂_j u_n` against `L^q` | one definition covers `1 ≤ p ≤ ∞` |
| `d ≥ 1` | `[NeZero d]` | needed for a unit vector |
| clusters `C_k` | `κ : Fin N → Option (Fin L)` | disjointness is automatic; `none` means absorbed into `ℓ_n` |

**Axioms.** There is one: `rellich_kondrachov_ball`, the compactness of `W^{1,1}(B)` in `L¹(B)`.
It is used only for the "in particular" clause. Lemmas 2.1 and 2.2 are results of the paper,
so they are left as proof obligations and are not axioms.

## 2. Dependency structure

    H_eq_iff, volume_H, aff_eq_neuron
    aff_tendsto_of_L1 (L.2.1)          eq_smul_of_indicator_memW11 (L.2.2)
    exists_sorting (P.3.1)
          │
          ├── eventually_v_eq ✓ ── exists_generic_ball
          │                               │
          │                         tendsto_P (P.4.1)  ← L.2.1, L.2.2
          │
          └── tendstoUniformlyOn_sum_v ✓ ── tendsto_ℓ_and_limit ✓ (P.5.1)
                                                  │
                                  mem_NN_of_tendstoL1Loc ✓ (Thm 1.1, first part)
                                                  │
    rellich_kondrachov_ball ── tendstoL1Loc_of_weakW1p, memW11Loc_of_weakW1p
                                                  │
                                  mem_NN_of_weakW1p ✓ (Thm 1.1, second part)

✓ means the body is complete. It may still depend on unproved lemmas, and `#print axioms`
shows `sorryAx` for both halves of Theorem 1.1. **Section 5 and the neuron count are fully proved
from the earlier statements**, so those statements are known to fit together.

## 3. Remaining work

Ten `sorry`s. Line counts are rough guesses.

| # | Declaration | Proof route | Lines |
|---|---|---|---|
| 1 | `H_eq_iff` | Equal hyperplanes have equal direction `w^⊥`, so `w' = ±w`; compare one point to get `b'`. | 30 |
| 2 | `volume_H` | A proper affine subspace is Haar-null (`Measure.addHaar_affineSubspace`). | 20 |
| 3 | `aff_eq_neuron` | (2.2) with `ρ` from boundedness; take `a = 0` if `v = 0`. | 25 |
| 4 | `aff_tendsto_of_L1` | `m ↦ ‖aff m‖_{L¹(K)}` is a norm on `Aff d` (interior non-empty). Use equivalence of norms in finite dimension, Cauchy, completeness. | 60 |
| 5 | `eq_smul_of_indicator_memW11` | See §4. | 150 |
| 6 | `exists_sorting` | See §5. | 180 |
| 7 | `exists_generic_ball` | Each `H_j ∩ H_k` (`j ≠ k`) is closed with empty interior in `H_k`. Apply Baire inside `H_k ∩ Ω`, then shrink to a closed ball. | 60 |
| 8 | `tendsto_P` | See §6. | 130 |
| 9 | `tendstoL1Loc_of_weakW1p` | See §7. | 120 |
| 10 | `memW11Loc_of_weakW1p` | The weak derivatives are part of `WeakTendstoW1p`; `L^p` on bounded `Ω` is locally integrable. | 15 |

Suggested order: 1–4 and 10 (routine), then 6 and 7, then 5 (the main analytic step), then 8, then 9.

## 4. Lemma 2.2 without surface measure

The paper uses `dℋ^{d−1}` and a half-space divergence theorem. Both can be replaced by Fubini.

- Let `φ_m = ψ · χ(m z_θ)` with `ψ` smooth and supported in `B`, `χ ∈ C_c^∞(ℝ)` and `χ(0) = 1`.
- In `∫ g φ_m = −∫_{z>0} q ∂_w φ_m`, the left side tends to 0 by dominated convergence.
- On the right, the term containing `∂_w ψ` also tends to 0.
- What remains is `∫_{z>0} qψ · m χ'(m z)`. Write `x = y + (t − b) w` with `y ∈ w^⊥`, so that `z = t`,
  and substitute `s = m t`. The limit is `−∫_{w^⊥} (qψ)(y − b w) dy`.
- So `∫_{w^⊥} (qψ)(y − bw) dy = 0`. Take `ψ = q β` with a bump `β ≥ 0`. Then `q = 0` on an open piece of `H_θ`.
- An affine function vanishing on an open piece of `H_θ` is a multiple of `z_θ`.

The Lean work is mostly the measure-preserving splitting `E d ≃ (ℝ ∙ w) × (ℝ ∙ w)ᗮ`.

## 5. Proposition 3.1

1. Only finitely many sets `I_n = {i | (H_{i,n} ∩ Ω).Nonempty}` are possible. Pass to a subsequence on which `I_n = I`.
2. For `i ∈ I`, `|b_{i,n}| ≤ sup_Ω ‖x‖`. Apply `IsCompact.tendsto_subseq` in `I → sphere × Icc`.
3. Let the clusters be the quotient of `I` by `lim i = ±lim j`, and number them with `Fin L`.
4. Choose a representative for each class. If its hyperplane misses `Ω`, choose the sign with `z < 0` on `Ω`
   (`IsPreconnected.intermediate_value`).
5. Flip neurons with `sigma_flip` and collect the affine terms in `ℓ_n`. Neurons outside `I` are affine on `Ω`.
6. (i) follows from compactness of `D` and `tendsto_z`. (ii) holds because `N` meeting classes force every
   class to be a singleton, with no flips and no absorbed neurons.

## 6. Proposition 4.1

1. Take `x₀` and `B` from `exists_generic_ball`, and shrink `B` so that `eventually_v_eq` applies at `x₀` for all `j ≠ k`.
2. Then `u_n = v_{k,n} + m_n` on `B`, where `m_n ∈ Aff d`.
3. On a closed ball in `B⁻`, Lemma 2.1 gives `m_n → m`. On one in `B⁺`, it gives `P_{k,n} → q`.
4. A covering argument gives `u = m + q·1_{z_k>0}` a.e. on `B`. This is the same argument as in
   `tendsto_ℓ_and_limit`, so factor it into a shared lemma.
5. Show that `HasWeakDirDeriv` restricts to subsets, respects a.e. equality and subtracts smooth functions.
   Then `q·1_{z_k>0} ∈ W^{1,1}(B)`, and Lemma 2.2 applies.

## 7. From weak convergence to `L¹_loc`

1. Apply `banach_steinhaus` to `h ↦ ∫ u_n h` and `h ↦ ∫ ∂_j u_n h` on `L^q(Ω)`.
   Testing with `h = sign(u_n)` bounds the `L¹(Ω)` norms uniformly. No `L^p` duality theorem is needed.
2. On a ball `B` with closure in `Ω`, the axiom gives a subsequence converging in `L¹(B)` to some `v`.
3. Testing against bounded functions supported in `B` gives `v = u` a.e. on `B`.
4. The subsequence principle gives convergence of the whole sequence. Cover a compact set by finitely many balls.

## 8. Out of scope

Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4 are not needed for Theorem 1.1 and are not stated in Lean.
