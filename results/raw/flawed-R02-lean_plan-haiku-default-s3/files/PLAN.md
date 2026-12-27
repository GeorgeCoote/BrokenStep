# Lean 4 / Mathlib plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

Source: `paper.pdf` (Martinet–Bungert-style note: one-hidden-layer ReLU networks of width ≤ N on a bounded, open, connected Ω ⊂ ℝ^d are closed under L¹_loc convergence to a W^{1,1}_loc limit; hence under weak convergence in W^{1,p}).

Deliverable: `ShallowReLU.lean`. It compiles against the installed Mathlib (`lake env lean`, Lean v4.37.1) with **0 errors**, **26 declarations proved by `sorry`** (all intermediate results, with proof outlines in comments), and **4 axioms** for standard external facts. Nothing from the paper itself is assumed as an axiom.

## 1. Statement map (paper → Lean)

| Paper | Lean name | Status |
|---|---|---|
| (1.1) network, 𝒩_N | `netFun`, `InNet` | definition |
| `z_θ`, `H_θ`, `A` | `zf`, `hyp`, `IsAffine` | definition |
| `L¹_loc` convergence | `TendstoL1loc` | definition |
| `u ∈ W^{1,1}_loc`, `W^{1,p}`, `W^{1,1}(B)` | `HasWeakGrad`, `W11loc`, `W11`, `IsW1pWith` | definition |
| weak / weak-∗ convergence in W^{1,p} | `WeakW1pConv` | definition |
| (2.1) | `relu_sigma_identity` | sorry |
| hyperplane coincidence `H_θ=H_θ′ ⇔ θ′=±θ` | `hyp_eq_iff` | sorry |
| (2.2) affine = one neuron on bounded Ω | `affine_as_neuron` | sorry |
| Lemma 2.1 | `lemma_2_1` | sorry |
| Lemma 2.2 | `lemma_2_2` | sorry |
| Prop 3.1 (sorting neurons) | `SortedDecomp` (structure) + `sorting_neurons` | sorry |
| `P_{k,n}`, `v_{k,n}` | `clusterAff`, `clusterVal` | definition |
| `K` (active clusters) | `activeSet` | definition |
| (4.2) local form near a hyperplane | `local_ball_near_hyperplane`, `local_form_on_ball` | sorry |
| Prop 4.1 | `cluster_affine_limit` | sorry |
| (5.2) uniform convergence on D_ε | `cluster_uniform_conv` | sorry |
| interior not covered by hyperplanes | `hyp_volume_zero`, `exists_eps_interior` | sorry |
| Prop 5.1 | `limit_representation` | sorry |
| **Theorem 1.1 (a)** | `theorem_1_1_a` | sorry |
| **Theorem 1.1 (b)** (weak convergence) | `theorem_1_1_b` | sorry |
| Lemma-level transfer: weak ⇒ L¹(B) | `weak_to_strong_ball`, `tendstoL1loc_of_balls` | sorry |
| Cor 6.1 (minimisers) | `corollary_6_1` | sorry |
| Cor 6.2 (φ·𝒩_N) | `corollary_6_2` | sorry |
| Remark 5.2 (|x| ∈ 𝒩_2 \ 𝒩_1) | `remark_5_2` | sorry |
| Example 6.3 (W^{1,1}_loc needed) | `example_6_3` | sorry |
| Example 6.4 (connectedness needed) | `example_6_4` | sorry |

## 2. Axioms (standard results, not in Mathlib, not proved in the paper)

1. `rellich_ball`: bounded sequences in W^{1,1}(B) of a ball have L¹(B)-convergent subsequences (Rellich–Kondrachov).
2. `weak_compactness_W1p`: bounded sets in W^{1,p}(Ω), 1 < p ≤ ∞, Ω bounded open, are weakly (weak-∗) sequentially compact. Used only in Cor 6.1.
3. `lipschitz_hasWeakGrad`: a Lipschitz function on an open set has a weak gradient equal a.e. to the classical one, bounded by the Lipschitz constant. (Rademacher is in Mathlib as `LipschitzWith.ae_differentiableAt`; integration by parts is not.)
4. `weakgrad_mul_locLip`: product rule, W^{1,1}_loc × locally Lipschitz ⊂ W^{1,1}_loc. Used only in Cor 6.2.

Everything else (e.g. Lemma 2.1, the sorting, the closedness argument, the Lipschitz-to-network reduction) is stated as a `sorry` lemma, as the task requires.

## 3. Modelling decisions (please check)

1. **Ambient space.** ℝ^d = `EuclideanSpace ℝ (Fin d)`, Lebesgue measure `volume`. Networks are defined on all of ℝ^d; `InNet Ω N u` means `u =ᵐ[Ω] netFun …`, matching the paper's "agrees a.e. with a function of the form (1.1)".
2. **One parametrisation for neurons and affine maps.** Both are `ℝ^d × ℝ`: neurons as `(w,b)` with `‖w‖ = 1`, affine maps as `(v,q)`. Then `A`-convergence (Lemma 2.1, "coefficientwise") is convergence in the product topology, and `P_{k,n} = ∑ a_i θ_i` is a plain sum (`clusterAff`). The identity `zf` is linear in the parameter.
3. **Weak derivatives** are defined by test functions (`HasWeakGrad`), because Mathlib has no W^{1,p}(Ω) for L¹_loc functions. Mathlib does have distributions `𝓓'` and `Sobolev` (Bessel-potential) spaces, but they do not give the weak gradient of a function on an open subset.
4. **Weak convergence in W^{1,p}** is encoded by duality with `L^q × L^q`, `p⁻¹ + q⁻¹ = 1` (`ℝ≥0∞`), which covers p = 1 (q = ∞) and p = ∞ (q = 1, weak-∗). Boundedness is included as a hypothesis (it follows from Banach–Steinhaus anyway).
5. **L¹_loc convergence** is `∫⁻_K ‖un − u‖ₑ → 0` for compact K ⊆ Ω, so no integrability side-conditions are needed.
6. **Lemma 2.2 uses `W^{1,1}(B)`** (the `W11` predicate, with integrability on B), as in the paper. An earlier draft used `W^{1,1}_loc(B)`, which is weaker than the paper's hypothesis and could make the lemma false. I corrected that.
7. **Prop 3.1** is a structure `SortedDecomp` rather than a long existential. It records the subsequence `φ`, the clusters `C_k` (disjoint, non-empty), the limits `θs k` with pairwise distinct hyperplanes, the rewritten parameters `θ' = ±θ` with `a' = a`, the affine remainder `ℓ_n` (which absorbs the constant `c_n`, the sign-change linear terms, and every neuron whose hyperplane misses Ω), the representation (3.2) on Ω, and the properties (i) and (ii). The sign flip `σ(z) = σ(−z) + z` is handled by absorbing the linear term into `ℓ_n`.
8. **Representatives.** Theorem 1.1 is stated for `un n` that are only a.e. networks. The proof replaces them by pointwise representatives (`choose`) and uses `tendstoL1loc_congr`.
9. **Corollary 6.1.** The energy is `E : (ℝ^d → ℝ) → EReal`, assumed a.e.-invariant and never −∞, with coercivity and weak l.s.c. stated via `BoundedInW1p` and `WeakW1pConv`.
10. **Examples** use indices shifted so that Lean's `1/(n+1)` is always defined; the sequences are the paper's up to n ↦ n+1.

## 4. Proof dependency graph and suggested order

```
elementary (2.1),(2.2),hyp_eq_iff ─┐
lemma_2_1 (finite-dim) ───────────┤
lemma_2_2 (cutoff χ(m z)) ────────┼─► local_form_on_ball ─► cluster_affine_limit (4.1)
hyp_volume_zero, exists_eps_interior ┤                           │
sorting_neurons (3.1) ────────────┴───────────────► cluster_uniform_conv (5.2)
                                                                 │
                                    limit_representation (5.1) ◄─┘
                                          │
theorem_1_1_a ◄── replace representatives, 3.1, 5.1, counting neurons, affine_as_neuron
   │
weak_to_strong_ball (uses rellich_ball) ─► tendstoL1loc_of_balls ─► theorem_1_1_b
   │
corollary_6_1 (uses weak_compactness_W1p, theorem_1_1_b)
corollary_6_2 (uses weakgrad_mul_locLip, theorem_1_1_a)
examples 6.3, 6.4, remark 5.2 (self-contained)
```

Suggested order: (1) elementary lemmas and `hyp_eq_iff`; (2) Lemmas 2.1 and 2.2; (3) `local_form_on_ball`, then 4.1; (4) `sorting_neurons` (the most combinatorial part); (5) 5.2 and 5.1; (6) Theorem 1.1(a); (7) (b) and the transfer lemmas; (8) the corollaries and examples.

## 5. Risks and effort

* **Hardest pieces:** Lemma 2.2 and `local_form_on_ball`. They need weak-derivative manipulation with a cut-off `χ(m z)`, plus a half-space boundary term. Mathlib has no divergence theorem on half-spaces for weak derivatives, so these will take the most work.
* **Sorting (Prop 3.1):** bookkeeping of subsequences, signs and cluster indices. The structure is large, but each field corresponds to one sentence of the paper.
* **Lemma 2.1, `hyp_volume_zero`, `exists_eps_interior`:** reasonably routine with Mathlib (finite-dimensional norms, `addHaar_affineSubspace`, interiors).
* **Theorem 1.1(b):** routine once Rellich is an axiom. `weak_to_strong_ball` needs the subsequence principle and identification of the limit using `φ = 1_B`.
* **Corollary 6.2:** routine given the product-rule axiom; the only nontrivial step is `1/φ` bounded on compacts.

## 6. Points I checked in the paper's argument

These are consistent with the paper; I record them because the formalisation depends on them.

* Prop 3.1 (ii) (all clusters active ⇒ ℓ_n constant) needs that no neuron is affine on Ω. This is automatic when `|K| = N`.
* Prop 4.1: on the ball `B` the other clusters `v_{j,n}`, `j ≠ k`, are affine for large n. This needs `|z_j|` bounded below on `B`, which holds because `B` meets no other hyperplane.
* Lemma 2.2 uses χ with χ(0) = 1 and compact support, so χ(m t) → 0 for t ≠ 0. Dominated convergence applies because ψ has compact support in B.
* Theorem 1.1(a), case |K| ≤ N−1: one neuron for the affine part (2.2), so the total is ≤ N. Ω bounded is needed here.
* Connectedness is used in Prop 3.1 (affine-on-Ω neurons have constant sign). Example 6.4 shows it cannot be dropped.
