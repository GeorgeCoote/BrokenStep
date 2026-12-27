# Formalisation plan: Theorem 1.1 (closedness of shallow ReLU networks)

Source: `../paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).
Skeleton: `ReLUClosed.lean` (type-checks with Lean 4.37.1 / Mathlib; 21 `sorry`s = paper results still to prove,
20 axioms/opaque predicates = literature facts and Sobolev interface, 2 proved identities).

## 1. Statement layer (what the file fixes)

| Object | Lean | Notes |
|---|---|---|
| ℝ^d | `Rd d := EuclideanSpace ℝ (Fin d)` | Euclidean inner product, volume = Lebesgue |
| neuron θ=(w,b), \|w\|=1 | `structure Neuron` | `z`, `hyp`, `neg`, `coeff` |
| affine functions 𝒜 | `affFun : Rd d × ℝ → (Rd d → ℝ)` | "convergence in 𝒜" = convergence of coefficients |
| network (1.1) | `netFun a θ c` | width exactly N with a_i = 0 allowed, so "at most N" |
| 𝒩_N(Ω) | `NNset Ω N` | a.e. on Ω, i.e. a set of L¹_loc classes |
| L¹_loc convergence | `L1locConv` | L¹ on every compact K ⊆ Ω |
| weak gradient / W^{1,1} | `HasWeakDirDeriv`, `IsWeakGrad`, `IsW11`, `IsW11loc` | test functions C¹_c, compact support in Ω |
| admissible Ω | `Admissible Ω` | open, bounded, connected |
| W^{1,p}, weak convergence | `opaque MemW1p, WeakConvW1p, BoundedW1p, WeakConvW11` | abstract, see §4 |
| cluster data (Prop 3.1) | `structure SortedDecomp Ω N u` | fields: clusters C_k, limits θ^{(k)}, a_{i,n}, θ_{i,n}, ℓ_n; identity (3.2) *pointwise on Ω*; convergence θ_{i,n}→θ^{(k)} |
| K, P_{k,n}, D_ε | `SortedDecomp.K`, `.P`, `.Deps` | |

Design decisions (where I deviated from the paper's wording, for Lean):
* **Representatives.** The paper writes u_n = Σ… "on Ω". Lean elements of NN are a.e. classes, so
  `NNset_pointwise_rep` replaces u by a representative that equals the network *pointwise* on Ω.
  Convergence in L¹_loc is unaffected by this change on a null set.
* **Parameter space.** Affine functions are indexed by `Rd d × ℝ` rather than a subspace of functions.
  This makes Lemma 2.1 a statement about finite-dimensional coefficient vectors, and P_{k,n} is just a pair.
* **Hyperplane measure.** Hyperplane integrals in (2.3) use `μH[(d:ℝ)-1]` (Hausdorff measure, as in the paper).
  For d = 1 this is counting measure on a point.
* **Sign flips in Prop 3.1.** Absorbed into `SortedDecomp.θ` and `.ell`: after the flip, (3.2) holds with the
  new θ and an updated ℓ_n. The statement therefore says nothing about "which neurons were flipped".
* **Sobolev spaces.** W^{1,p}(Ω) for p ≥ 1 and weak convergence in it are *opaque*. Only Theorem 1.1(b) and
  Corollary 6.1 need them, through the axioms in §4. Nothing in the other results depends on them.

## 2. Proof architecture (dependency order)

Each arrow means "is used by". Items marked (M) are Mathlib-only work; (H) is hard.

```
relu_neg_identity (done) ─► neuron_neg_identity (done) ─► Prop 3.1 (sorting) ─┐
affine_as_one_neuron (M)  ─────────────────────────────────────────────────┐  │
relu_affine_of_no_zero (M) ────────────────────────────────────────────────┼─►│
exists_off_hyperplanes (M) ─────────────► Prop 5.1 (limit) ◄───────────────┤  │
exists_ball_on_hyperplane (M) ─────────► Prop 4.1 (cluster limit) ◄────────┤  │
affine_L1_limit (Lemma 2.1, M) ──────────────────┬───────────────────────┘  │
jump_forces_linear (Lemma 2.2, H) ◄── hyperplane_identity (2.3, H) ──────────┘
Prop 4.1 ─► cluster_uniform (5.2, M) ─► Prop 5.1 ─► Thm 1.1(a) ─► Thm 1.1(b) ─► Cor 6.1
                                                               └► Cor 6.2 (uses axiom W11loc_mul_lipschitz)
Examples: Remark 5.2, Ex 6.3, Ex 6.4 are independent checks, each uses only definitions.
```

### Per-result plan

1. **(2.1), (2.2)** `relu_neg_identity`, `neuron_neg_identity` are proved. `affine_as_one_neuron`:
   pick R with ‖x‖ ≤ R on Ω (`Bornology.IsBounded.exists_norm_le`), θ = (v/‖v‖, R), a = ‖v‖, c = q − ‖v‖R.
   Then `relu` is never active-sensitive on Ω since |v·x| ≤ ‖v‖R. Easy.
2. **Lemma 2.1** `affine_L1_limit`. On the finite-dimensional space Rd d × ℝ, ξ ↦ ‖affFun ξ‖_{L¹(K)} is a norm
   (an affine function vanishing a.e. on a set with interior vanishes identically). Cauchy in that norm, hence
   convergent (all norms equivalent: `LinearMap.continuous_of_finiteDimensional`, or `FiniteDimensional.complete`).
   Then L¹ limits are unique, which gives g = affFun ξlim a.e. on K. Mathlib-level, moderate.
3. **Lemma 2.2** `jump_forces_linear`, using `hyperplane_identity`. Mathematically checked: the paper's proof is correct.
   Formal route: (a) prove (2.3) for C¹_c φ; (b) test with φ_m = ψ·χ(m z) with χ ∈ C¹_c, χ(0)=1;
   the left side is independent of m and the right side → 0 by dominated convergence; (c) conclude q = 0 on H∩B,
   relatively open in H, so q ≡ 0 on H (affine), so q = A·z.
   **(H)** Mathlib has no divergence theorem for half-spaces and no slicing (ACL) theory. Two options:
   * Hausdorff route: H^{d−1}⌊H = Lebesgue on H (isometry + `Real.hausdorffMeasure_pi_real`), then Gauss–Green
     on {z>0} via Fubini in coordinates adapted to w (`MeasureTheory.measurePreserving_piFinSuccAbove`).
   * Cleaner route: avoid H^{d−1} entirely. After an orthogonal change of variables with w = e_1,
     Fubini in the first coordinate gives ∫_{s>0} q ψ m χ'(ms) ds → −q(H)ψ(H) for a.e. slice. This is the
     same content as (2.3). Recommended, since it needs only Fubini and 1-D FTC.
4. **Prop 3.1** `sorting` (combinatorics + subsequences). (a) Pass to a subsequence where each index i is either
   always "hyperplane meets Ω" or never (`tendsto_subseq` on finitely many 0/1 sequences). (b) For i with H_{i,n}
   missing Ω, `relu_affine_of_no_zero` puts σ(z_{i,n}) into ℓ_n. (c) For the rest, |b| ≤ ρ and |w| = 1, so θ_{i,n}
   is bounded in a compact set; take a further subsequence (`IsCompact.tendsto_subseq`). (d) Classes of the equivalence
   relation θ_i = ±θ_j on the index set; choose representatives θ^{(k)}; flip the sign of θ^{(k)} so that
   z < 0 on Ω when H_{θ(k)} misses Ω. (e) Flip signs of θ_{i,n} on the classes as needed and use
   `neuron_neg_identity` to move the leftover a_{i,n} z_{i,n} into ℓ_n. Moderate, bookkeeping-heavy.
   `sorting_vanish` (i) is uniform convergence on compact D plus z_{θ(k)} < 0 on D. `sorting_constant` (ii) is
   counting: |K| = N forces L = N and singleton clusters, so there are no affine-on-Ω neurons, hence ℓ_n = c_n.
5. **Prop 4.1** `cluster_affine_limit` (the key step, uses W^{1,1}). Use `exists_ball_on_hyperplane` to get x0, B.
   On B: other clusters are affine for large n (uniform sign), so u_n = v_{k,n} + m_n on B. On the negative half,
   v_{k,n} = 0, so m_n → m (Lemma 2.1), and u = m a.e. there. On the positive half, P_{k,n} = u_n − m_n → u − m
   in L¹, so P_{k,n} → q (Lemma 2.1) and u = m + q·1{z>0} a.e. on B. Then u ∈ W^{1,1}(B) and m is affine, so
   q·1{z>0} ∈ W^{1,1}(B). Lemma 2.2 gives q = A z. Moderate, once Lemmas 2.1, 2.2 exist.
6. **(5.2)** `cluster_uniform`. Mechanical: for |z_{i,n} − z_k| < ε on D, the sign of z_k is preserved on D_ε,
   and |v_{k,n} − A σ(z_k)| ≤ sup_D |P_{k,n} − A z_k|.
7. **Prop 5.1** `limit_representation`. On a closed ball D ⊆ Ω, use `exists_off_hyperplanes` to find an interior
   point off all H_k, then ε small so D_ε has interior. ℓ_n = u_n − Σ v_{k,n} → u − Σ A_k σ(z_k) in L¹(D_ε) by
   (5.2) and Prop 3.1(i). Lemma 2.1 on D_ε gives the limit ℓ, which is independent of D. Exhaust Ω by countably many
   balls (σ-compactness) and use the fact that ∪H_k is null (`Measure.addHaar_affineSubspace`). Moderate.
8. **Theorem 1.1(a)** `closedness_L1loc`. Steps: `NNset_pointwise_rep` on each u_n; `sorting` for a subsequence φ
   (convergence L¹_loc passes to subsequences); `cluster_affine_limit` for each k ∈ K; `limit_representation`
   gives U = Σ_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω. Count neurons: if |K| = N then ℓ is constant (`sorting_constant`), so
   width N. Otherwise |K| + 1 ≤ N after writing a non-constant ℓ with `affine_as_one_neuron`. Pad to exactly N neurons
   with a_i = 0. **Needs a width-monotonicity lemma** (𝒩_M ⊆ 𝒩_N for M ≤ N), which is not yet in the file.
9. **Theorem 1.1(b)** `closedness_weak`. For each ball B with closure ⊆ Ω, `weak_W1p_restrict_ball` gives weak
   convergence in W^{1,1}(B), then `rellich_ball` gives L¹(B) convergence. Cover any compact K ⊆ Ω by finitely many
   such balls (`IsCompact.elim_finite_subcover`) to get L¹_loc convergence. Then apply (a); `memW1p_imp_W11loc`
   gives u ∈ W^{1,1}_loc. Easy once the axioms are in place.
10. **Cor 6.1** `cor_6_1`. Choose a minimising sequence in 𝒩_N with E(v_n) → inf E (inf finite: hfin, hbot).
    Coercivity (`hcoer`) gives boundedness; `weak_subseq_W1p` gives a weakly convergent subsequence to some v.
    v ∈ 𝒩_N by (b); `hlsc` gives E(v) ≤ liminf E(v_n) = inf. Use `NNset_subset_W1p` for membership in W^{1,p}.
11. **Cor 6.2** `cor_6_2`. v_n := u_n/φ has L¹_loc limit u/φ. On compacts, 1/φ is Lipschitz (φ Lipschitz and
    bounded below by continuity and positivity), so u/φ ∈ W^{1,1}_loc by `W11loc_mul_lipschitz`. Apply (a) to v_n.
    Then u = φ·(u/φ) a.e. Easy.
12. **Examples** (concrete, but independent of the main chain):
    * Remark 5.2: |x| = σ(x) + σ(−x) ∈ 𝒩_2. For ∉ 𝒩_1: a one-neuron function is affine or constant on each side of
      its hyperplane, which |x| is not. Needs the structure of 1-neuron functions on (−1,1).
    * Ex 6.3: explicit sequence (n σ(x+1/n) − nσ(x)), computation of the limit, and 1{x>0} ∉ W^{1,1}_loc
      (via the characterisation (2.3) or by testing with a bump at 0).
    * Ex 6.4: `un64` and `u64` are defined. Convergence is a direct computation. The negative part is
      `ae` equal to a continuous function, so the one-sided limits at 0 must agree, which fails
      (`Continuous.ae_eq_iff_eq`).

## 3. Gaps and imprecisions found in the paper (checked while planning)

None of these breaks the theorem; each needs a line in the formal proof.

1. **Prop 4.1, ball choice.** The paper asks that B meets no H_j (j ≠ k). The Lipschitz lower bound on |z_j|
   needs the *closure* of B to avoid H_j, so pick B with closure ⊂ Ω avoiding them. Encoded in `exists_ball_on_hyperplane`.
2. **Prop 4.1, relative genericity.** Choosing x0 ∈ H_k ∩ Ω off all H_j ∩ H_k is a statement inside the hyperplane
   H_k (H_j ∩ H_k is a proper affine subspace of H_k). The paper argues it in one line. For d = 1, H_k is a point and
   the claim is trivial.
3. **Cor 6.2, product rule.** The paper says "u/φ ∈ W^{1,1}_loc" without proof. It follows from the product rule for
   W^{1,1}_loc times a locally Lipschitz function (Rademacher). Encoded as the axiom `W11loc_mul_lipschitz`.
4. **Thm 1.1(b), weak-* case.** "Weak-* convergence in W^{1,∞}(Ω) implies weak convergence in W^{1,1}(B)" is stated
   without justification. It follows by testing with L^∞ pairs (f, G) extended by zero, since the dual of W^{1,1}(B)
   embeds in L^∞ × L^∞. Encoded as `weak_W1p_restrict_ball`, which covers p = ∞.
5. **Cor 6.1, p = ∞.** Weak-* sequential compactness of bounded sets in W^{1,∞} needs separability of the predual
   W^{1,1}. The paper does not say this. Encoded in `weak_subseq_W1p`.
6. **Cor 6.1, values.** E takes values in (−∞, ∞], and the proof uses this (E(u) ≤ inf finite). Encoded as `hbot`
   and `hfin`. Without finiteness at some network the statement is vacuous.
7. **Prop 3.1, quantifiers.** "Passing to a subsequence" must be applied to the whole sequence of data (a_n, θ_n, c_n)
   simultaneously, and L¹_loc convergence must be inherited by the subsequence. Both are stated in the skeleton.
8. **Lemma 2.2, d = 1.** H^0 is counting measure, and the argument is fine. Worth noting in the formal proof.

No gap was found in the core logic of Props 3.1, 4.1, 5.1, Lemma 2.1, Lemma 2.2, or Thm 1.1(a). Remark 5.2,
Ex 6.3 and Ex 6.4 are correct as stated.

## 4. Literature axioms (allowed by the brief; none is a result proved in the paper)

* `rellich_ball`: W^{1,1}(B) ↪ L¹(B) compact on balls (weak ⇒ strong). Standard.
* `weak_W1p_restrict_ball`: restriction to a ball with closure in Ω is continuous W^{1,p}(Ω) → W^{1,1}(B).
* `memW1p_imp_W11loc`: W^{1,p}(Ω) ⊆ W^{1,1}_loc(Ω).
* `weak_subseq_W1p`: bounded sequences in W^{1,p}, 1 < p ≤ ∞, have weakly (weak-*) convergent subsequences.
* `netFun_memW1p`: networks are Lipschitz, hence in W^{1,p} on bounded Ω.
* `memW1p_congr`: membership in W^{1,p}(Ω) depends only on the a.e. class.
* `W11loc_mul_lipschitz`: product rule for W^{1,1}_loc times a locally Lipschitz function.

These are consistent with the real Sobolev spaces. The opaque predicates are not defined in Lean, so the axioms
are only as strong as their intended meaning.

## 5. Mathlib pointers (names to verify while proving; not checked against this Mathlib version)

`inner ℝ`, `μH[·]` (Hausdorff), `LocallyIntegrable`, `IntegrableOn`, `MeasureTheory.Measure.addHaar_affineSubspace`
(hyperplanes are null), `Real.hausdorffMeasure_pi_real`, `MeasureTheory.measurePreserving_piFinSuccAbove`,
`IsCompact.elim_finite_subcover`, `IsCompact.tendsto_subseq`, `Continuous.ae_eq_iff_eq`, `TendstoUniformlyOn`,
`Filter.liminf` on `EReal`, `EuclideanSpace.single`, `LipschitzOnWith`.

## 6. Suggested order of work

1. Finish the elementary helpers (`affine_as_one_neuron`, `relu_affine_of_no_zero`, `exists_off_hyperplanes`,
   `exists_ball_on_hyperplane`, `NNset_pointwise_rep`, width monotonicity). ~Mathlib-level, low risk.
2. Lemma 2.1 (`affine_L1_limit`), then (2.3) and Lemma 2.2. Highest risk: the surface-measure/slicing step.
3. Prop 3.1 (`sorting` and its (i), (ii)).
4. Prop 4.1, then (5.2), then Prop 5.1.
5. Theorem 1.1(a), then (b). Cor 6.1 and 6.2 follow.
6. Examples (independent; may be done in parallel).

Checking: after each block, run `cd ~/mathlib_env && lake env lean <file>`. A result counts as done only when its
`sorry` is gone and the file compiles with no errors.
