# Formalisation plan: Theorem 1.1 (closedness of fixed-width shallow ReLU networks)

Lean statements are in `ReLUClosed.lean`. It checks under `lake env lean` with 16 `sorry`s and 3 axioms.

## 0. Fix the paper before formalising: (5.2) is false

**Claim (proof of Prop. 5.1).** `v_{k,n} → A_k σ(z_k)` uniformly on compact `D ⊂ Ω`.

**Failing step.** Within `δ_n` of `H_k` the paper says `v_{k,n}` is bounded by a constant times
`δ_n`. The only bound available is `2 δ_n Σ|a_{i,n}|`, and the weights are unbounded.

**Counterexample.** `d = 1`, `Ω = (-1,1)`, `N = 3`, `m = n+1`:

    u_n(x) = m^{3/2} (σ(x + 1/m) − 2σ(x) + σ(x − 1/m))

This is a hat of height `√m` and width `2/m`. So `u_n → 0` in L¹ and the limit is in W^{1,1}.
The three neurons form one cluster with `z_1 = x`, and `P_{1,n} = 0`, so `A_1 = 0`. But
`v_{1,n}(0) = u_n(0) = √m → ∞`.

Machine-checked in namespace `Counterexample`, without `sorry`: `eval_eq`, `tendsto_params`,
`P_eq_zero`, `value_at_zero`, `not_uniform`, `tendsto_L1`. The one thing not stated in Lean is
that these three neurons are what Prop. 3.1 outputs. That is immediate for `n ≥ 1`: all kinks
lie in Ω, all directions are equal, and no sign is changed.

**Theorem 1.1 is not affected.** Only the identification of `lim ℓ_n` uses (5.2), and that
needs no information near the hyperplanes:

1. Take compact `D ⊂ U := Ω \ ⋃_k H_k` with non-empty interior (all `k`, not only `k ∈ K`).
2. On `D`, for large `n`, `v_{k,n}` is `0` or `P_{k,n}` according to the sign of `z_k`.
   So `Σ_k v_{k,n} → Σ_{k∈K} A_k σ(z_k)` uniformly on `D`.
3. Hence `ℓ_n = u_n − Σ v_{k,n}` converges in L¹(D), and Lemma 2.1 gives `ℓ_n → ℓ`.
4. `ℓ` does not depend on `D`, because `ℓ_n` is one sequence of affine functions.
   So (5.1) holds a.e. on `U`, hence a.e. on Ω, since `⋃ H_k` is null.

The statement of Prop. 5.1 is unchanged. Its repaired proof is `limit_representation`, written
out in full on top of `volume_hyperplane`, `limit_on_compact` and
`cluster_sum_tendstoUniformlyOn`. The paper's author should be told. A note that presents
itself as self-contained needs this paragraph changed.

I found no other false step in Sections 2–6. That is from reading; the leaf lemmas are unproved.

## 1. Modelling choices

| Paper | Lean | Reason |
|---|---|---|
| `ℝ^d` | `EuclideanSpace ℝ (Fin d)` | `‖w‖ = 1` must be Euclidean |
| `θ = (w,b)` | `sphere 0 1 × ℝ` | `−θ`, compactness and limits are free |
| `A` (affine functions) | `E d × ℝ` | convergence "in A" is product convergence |
| `u ∈ NN_N` | `MemNN`: a.e. equal to `Net.eval` | matches the paper's convention |
| `L¹_loc` convergence | `eLpNorm` on every compact `K ⊆ Ω` | no junk values from non-integrability |
| `W^{1,1}_loc` | `HasWeakGradient` with `C_c^∞` tests | Mathlib has only Bessel-potential spaces on the whole space |
| weak / weak-∗ in `W^{1,p}` | `WeakTendstoW1p p q`: test `u_n` and `∇u_n` against `L^q` | one definition covers `1 ≤ p ≤ ∞` |
| subsequences, sign flips | fields of `Clustering` | chosen once, then fixed |

`[NeZero d]` is assumed where a unit vector is needed (the paper has `d ≥ 1`).

## 2. Axioms (standard, not in Mathlib)

| Axiom | Used by | Source |
|---|---|---|
| `rellich_kondrachov_W11_ball` | weak part of Thm 1.1 | Adams–Fournier 6.3 |
| `weak_seq_compact_W1p` | Cor. 6.1 | Brezis 3.18, 3.30 |
| `memW11Loc_mul_locallyLipschitz` | Cor. 6.2 | Sobolev product rule |

The L¹_loc statement of Theorem 1.1 uses none of them. After completion,
`#print axioms memNN_of_tendsto_L1Loc` should list only `propext`, `Classical.choice` and
`Quot.sound`. Add that as a CI check. The third axiom could be proved later by mollification.

## 3. Dependency graph

    affine_tendsto_of_L1 ─┬─> limit_on_compact ──────────────┐
                          └─> tendsto_P                      │
    volume_hyperplane ──────> limit_representation* <────────┤
    cluster_eventually_eq ─┬─> cluster_sum_tendstoUniformlyOn┘
                           └─> tendsto_P
    vanish_of_weakGradient_indicator ─┐
    affine_eq_smul_of_vanish ─────────┴─> affine_of_indicator_memW11* ─> tendsto_P
    exists_generic_ball, memW11Loc_sub_affine ─────────────────────────> tendsto_P

    exists_clustering, tendsto_P, limit_representation*, memNN_of_representation
        └─> memNN_of_tendsto_L1Loc*        (Thm 1.1, first statement)
    + tendstoL1Loc_of_weak
        └─> memNN_of_weak_tendsto*         (Thm 1.1, second statement)

`*` means the body is already written. It still depends on the `sorry`s above it.

## 4. Work packages, in suggested order

Line counts are rough guesses.

**A. Theorem 1.1, L¹_loc part**

| Lemma | Route | Lines |
|---|---|---|
| `volume_hyperplane` | `addHaar_affineSubspace`, or a translate of `addHaar_submodule` | 20 |
| `affine_eq_smul_of_vanish` | a point `p ∈ H ∩ ball`; test `p + εe` for `e ⊥ w` | 40 |
| `affine_tendsto_of_L1` | `A →ₗ L¹(K)` is injective (open set, continuity); `LinearMap.exists_antilipschitzWith`; completeness | 60 |
| `memNN_of_representation` | enumerate `s` into `Fin N`, pad with `a = 0`; (2.2) for the extra neuron | 80 |
| `cluster_eventually_eq` | `\|z_j\| ≥ c` on `D`; uniform convergence of `z_{θ_{i,n}}` | 40 |
| `cluster_sum_tendstoUniformlyOn` | previous lemma; `neg_of_not_meets` for `k ∉ K` | 50 |
| `limit_on_compact` | `F` continuous as a uniform limit; `ℓ_n → u − F` in L¹(D); Lemma 2.1 | 40 |
| `exists_clustering` | see below | 200 |
| `exists_generic_ball` | see below | 70 |
| `memW11Loc_sub_affine` | restrict test functions; integrate the affine part by parts | 60 |
| `vanish_of_weakGradient_indicator` | see below | 180 |
| `tendsto_P` | follows the paper's Prop. 4.1 | 150 |

*`exists_clustering`.* (i) For each `i`, pass to a subsequence on which "`H_{i,n}` meets Ω" is
constant. There are finitely many `i`, so this is one pigeonhole on `Fin N → Bool`.
(ii) The relevant `θ_{i,n}` lie in `sphere × Icc (-ρ) ρ`; use `IsCompact.tendsto_subseq` on the
product over `Fin N`, with dummy values for the other indices. (iii) Quotient by `θ_i = ±θ_j`.
(iv) Fix the sign of each representative by connectedness. (v) Absorb the remaining terms into
`ℓ_n` using `σ(t) = σ(−t) + t`. Splitting this into (i)–(ii) and (iii)–(v) is advisable.

*`exists_generic_ball`.* In `H_k ∩ ball` (non-empty, relatively open) avoid finitely many
`H_j`. Each `H_j ∩ H_k` is a proper affine subspace of `H_k`, so it is null for the Haar
measure of `H_k`. Transport along `w^⊥ ≃ H_k`. The case `d = 1` needs no separate argument.

*`vanish_of_weakGradient_indicator`.* This is the main analytic step. The paper integrates over
`H` with `dH^{d−1}`; avoid surface measure. Choose an orthonormal basis whose first vector is
`w` (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`), giving a measure-preserving
map `ℝ × ℝ^{d−1} → ℝ^d` with `z = t`. Test with `φ = ψ(x) χ(m z(x))`, where `χ` is a
`ContDiffBump` with `χ(0) = 1`. As `m → ∞` the terms with `χ(m z)` vanish by dominated
convergence. The term `ψ m χ'(mz)` becomes, after `s = mt` and Fubini, `−∫_H qψ`. Conclude
`q = 0` on `H ∩ B` with `ae_eq_zero_of_integral_contDiff_smul_eq_zero` in `d−1` variables.

**B. Weak convergence (`tendstoL1Loc_of_weak`, about 150 lines).** Cover `K` by finitely many
balls with closure in Ω. Extending `g ∈ L^∞(B)` by zero gives a test function in `L^q(Ω)`.
`banach_steinhaus` then bounds `‖u_n‖` and `‖∇u_n‖` in L¹(B). Apply Rellich–Kondrachov,
identify the limit by testing, and finish with `Filter.tendsto_of_subseq_tendsto`.

**C. Consequences** (outside Theorem 1.1): `net_memW1p` (Rademacher), `exists_minimiser`,
`memNN_hard_constraint`. About 200 lines.

Examples 6.3 and 6.4 and Remark 5.2 are not planned. They concern sharpness, not the proof.

## 5. Risks

* `vanish_of_weakGradient_indicator`: change of variables and Fubini bookkeeping.
* `exists_clustering`: long dependent bookkeeping, though mathematically easy.
* Statement errors in unproved leaves. They type-check and I believe them, but only a proof
  settles it. Proving A from the top of the table finds interface problems cheaply.
* `HasWeakGradient` is our own definition, so a reader must audit it, as with `MemNN` and
  `TendstoL1Loc`.
