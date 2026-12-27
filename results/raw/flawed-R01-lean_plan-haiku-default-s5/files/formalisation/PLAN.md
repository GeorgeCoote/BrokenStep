# Lean 4 formalisation plan: Theorem 1.1 (closedness of shallow ReLU networks)

Source: `../paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).
Skeleton: `ReLUClosed.lean` (type-checks against Lean v4.37.1 / Mathlib; the only warnings are the
intended `sorry`s). Build check: `cd ~/mathlib_env && lake env lean <abs path>/ReLUClosed.lean`.

## 1. Summary

* The paper's proof is essentially sound, **but Proposition 5.1 as written is false in its
  uniform-convergence form (5.2)**. I found a repair that avoids the step entirely (§4).
  The formalisation follows the repaired argument, not the paper's.
* The skeleton fixes every definition and every intermediate statement, and the main theorem
  is assembled from them. All proofs are still `sorry`; nothing is proved yet in Lean.
* Standard results that Mathlib lacks are stated as 3 `axiom`s (§5). Nothing from the paper itself is axiomatised.

## 2. Definitions (in `ReLUClosed.lean`)

| Object | Lean | Notes |
|---|---|---|
| ambient space | `Rd d := EuclideanSpace ℝ (Fin d)` | |
| σ | `relu t := max t 0` | |
| θ = (w,b), \|w\|=1 | `structure Param d` with `w, b, unit`; `Param.z`, `Param.H`, `Param.neg` | (1.1) normalisation built in |
| affine functions A | `AffP d := Rd d × ℝ`, `affEval`, `IsAffine` | convergence in A = convergence in `Rd d × ℝ` |
| NN_N on Ω | `NNfun d N` (functions on all of Rd), `NN Ω N` = a.e.-on-Ω classes | matches "agrees a.e. with (1.1)" |
| weak gradient | `HasWeakGrad Ω u G` (test functions in C_c^∞(Ω)) | Mathlib has no Sobolev spaces |
| W^{1,1}_loc, W^{1,1}(B), W^{1,p} | `InW11loc`, `InW11`, `WeakConvW1p` | weak convergence tested against L^{p'} |
| L¹_loc convergence | `L1locConv` (∫⁻ over compacts K ⊂ Ω) | ENNReal avoids Bochner non-integrability issues |
| clusters | `Decomp Ω N un` (structure) | bundles Prop 3.1's output: subsequence, clusters, signs, ℓ_n, convergence, (i), (ii) |
| P_{k,n} | `clusterP` (in A) | (4.1) |

Design decisions (mine, flag if you disagree):
* Parameters are represented as `Param d` with a proof `‖w‖ = 1`, so the normalisation in (1.1) is part of the type.
* Clusters are indexed by `Fin L` with `L ≤ N`; affine neurons are absorbed in `aff n`, as in the paper.
* `Decomp` includes the original representation `orig_eq` and the sign relation `par_sign`, so the sign changes in Prop 3.1 are checkable.
* The Hausdorff measure on hyperplanes is `Measure.hausdorffMeasure ((d:ℝ)-1)`, which is unnormalised and so matches Lebesgue measure on the hyperplane.

## 3. Proof dependency graph (paper → Lean names)

```
relu_flip (2.1)         affine_is_one_neuron (2.2)        affine_L1_limit (L2.1)
        \                        |                              /
         sorting (Prop 3.1) ──► Decomp ──► clusterP
                                   |
        no_jump (L2.2) ◄── halfspace_gauss_green (AXIOM)
                |
        cluster_affine (Prop 4.1)
                |
        remainder_affine (Prop 5.1, repaired)        rellich_ball (AXIOM)
                |                                            |
        main_thm (Thm 1.1, part 1) ◄───────── weak_implies_L1loc (Thm 1.1, part 2)
                |
   minimiser_exists (Cor 6.1, uses weak_seq_compact_W1p AXIOM)
   mul_closed (Cor 6.2)
   example_6_3_jump, example_6_4_disconnected (Examples 6.3, 6.4)
```

Suggested proof order (smallest risk first):
1. `relu_flip`, `affine_L1_limit`  (finite-dimensional norm equivalence; Mathlib has what is needed).
2. `affine_is_one_neuron`  (needs ρ = sup_Ω|x| from boundedness).
3. `no_jump` (Lemma 2.2): test with ψ·χ(m z), dominated convergence, then `halfspace_gauss_green`.
4. `cluster_affine` (Prop 4.1): ball around x₀ ∈ H_k avoiding other hyperplanes (codim-2 argument);
   uses Lemma 2.1 on compact subsets of B^± and `no_jump`.
5. `sorting` (Prop 3.1): the most bookkeeping (subsequences, equivalence classes of limits, sign flips).
   Main analytic input: |b_{i,n}| ≤ ρ for neurons whose hyperplane meets Ω.
6. `remainder_affine` (repaired Prop 5.1, §4 below).
7. `main_thm` (counting: |K| ≤ L ≤ N, and the full-K case gives a constant ℓ).
8. `weak_implies_L1loc`: Hölder restriction to balls, then `rellich_ball`, then compactness.
9. Corollaries and examples.

Rough effort (my estimate, not measured): items 1–2 small, 3–4 medium, 5 large
(several hundred lines of subsequence bookkeeping), 6–9 medium. The whole thing is plausibly
2000+ lines of Lean. The bottleneck is `sorting`, not the analysis.

## 4. Gap in the paper (Proposition 5.1, equation (5.2)) and repair

### 4.1 The gap
Proposition 5.1 claims that for each k ∈ K, v_{k,n} → A_k σ(z_k) **uniformly on compact D**.
The estimate in the proof bounds the strip |z_k| ≤ δ_n by "a constant times δ_n", which needs
Σ_i |a_{i,n}| δ_n → 0. Nothing in the hypotheses gives this, since the parameters are unbounded.

**Counterexample to (5.2).** Ω = (−1,1), N = 3, d = 1, δ_n = 1/n,
  u_n(x) = (1/δ_n)·[σ(x+δ_n) − 2σ(x) + σ(x−δ_n)].
- u_n ∈ NN_3, with all three neurons in one cluster with limit hyperplane {x = 0}.
- P_n = Σ a_i z_i = 0 identically, so A = 0.
- u_n → 0 in L¹_loc: the function is a tent of height u_n(0)=1 and base 2δ_n, so ∫|u_n| = δ_n → 0.
- But sup_{(−1/2,1/2)} |u_n| = u_n(0) = 1 for every n, so (5.2) fails.

The theorem itself is not contradicted: u = 0 is a network. The paper's (5.2) is just not the right statement.

### 4.2 Repaired proof of Proposition 5.1 (checked by hand, not yet in Lean)
Let K = {k : H_k ∩ Ω ≠ ∅}, and let u_n = un (φ n).

(a) **Affine part converges (no bounds needed).** Ω ∖ ⋃_{k∈K} H_k is nonempty and open, because finitely many
hyperplanes have empty interior. Choose a ball B₀ whose closure lies in it. For k ∈ K, z_k has
constant sign on B̄₀ with |z_k| ≥ c > 0 there. Since z_{i,n} → z_k uniformly on B̄₀, for large n
every neuron in C_k has the same sign as z_k on B̄₀. So v_{k,n} = P_{k,n} if z_k > 0 on B₀, and v_{k,n} = 0 otherwise.
For k ∉ K, v_{k,n} = 0 on B̄₀ eventually (Prop 3.1(i)). Hence on B₀, for large n,
  ℓ_n = u_n − T_n,  T_n := Σ_{k∈K, z_k>0 on B₀} P_{k,n}.
By Prop 4.1, T_n converges in A. Since u_n → u in L¹(B̄₀), Lemma 2.1 gives ℓ_n → ℓ in A.

(b) **Identification of the limit.** For x ∈ Ω off ⋃_{k∈K}H_k:
- if z_k(x) > 0, then v_{k,n}(x) = P_{k,n}(x) → A_k z_k(x) for large n;
- if z_k(x) < 0, then v_{k,n}(x) = 0 for large n;
- for k ∉ K, z_k < 0 on Ω and v_{k,n}(x) → 0.

So u_n − ℓ_n = Σ_k v_{k,n} → G := Σ_{k∈K} A_k σ(z_k) pointwise a.e. on Ω. But u_n − ℓ_n → u − ℓ in L¹_loc.
Pointwise and L¹ limits agree a.e. on each compact, hence u = ℓ + Σ_{k∈K} A_k σ(z_k) a.e. on Ω.

This avoids the strip estimate and never needs L¹ bounds on individual clusters. The Lean statement is `remainder_affine`.

### 4.3 Other checks I made on the paper (no issues found)
- Lemma 2.1, Lemma 2.2 (the χ(m z) argument and the sign in (2.3)), (2.1), (2.2).
- Prop 3.1 (i), (ii), and the sign normalisation. Prop 4.1 (the codimension-2 choice of x₀, the B^± argument).
- Thm 1.1 counting: |K| ≤ L ≤ N. The case |K| = N forces constant ℓ (by (ii)). The case |K| < N adds at most one neuron via (2.2).
- Remark 5.2 (|x| ∈ NN_2 \ NN_1), Examples 6.3 and 6.4 (both check out).
- Cor 6.1 needs p > 1 for reflexivity. Cor 6.2 is fine.
- Second statement of Thm 1.1 (Rellich on balls) is fine.

## 5. Axioms (standard results not in Mathlib, not proved in the paper)

1. `halfspace_gauss_green`: ∫_{z>0} ∂_w F = −∫_H F dH^{d−1} for F ∈ C_c^∞. Standard: Fubini plus FTC in coordinates with w = e₁.
2. `rellich_ball`: weak convergence in W^{1,1}(B) implies strong L¹(B) convergence on a ball. This is the compact embedding W^{1,1}(B) ↪ L¹(B).
3. `weak_seq_compact_W1p`: bounded sequences in W^{1,p}(Ω), 1 < p ≤ ∞, have weakly (weak-∗) convergent subsequences. This is reflexivity or Banach–Alaoglu with separability.

Possible further axioms if needed: networks are in W^{1,p}(Ω) (Lipschitz), and Mathlib's
`LocallyLipschitzOn` and product rule for weak derivatives (only for Cor 6.2).

## 6. Known gaps and risks for the Lean work
- Mathlib has no Sobolev spaces or weak derivatives. They are defined by hand here; proofs of
  `InW11` manipulations will need the test-function calculus written out.
- Hausdorff measure on hyperplanes is in Mathlib (`Measure.hausdorffMeasure`), but I expect little API
  for integration over hyperplanes. The axiom is stated to avoid this.
- Codimension-2 arguments in `cluster_affine` need the fact that intersections of distinct hyperplanes are
  Lebesgue-null and proper affine subspaces (`MeasureTheory.Measure.addHaar_affineSubspace`, to confirm).
- `sorting` is the largest component. I suggest proving it on paper in full detail before starting Lean.

## 7. Status
| Item | Lean status |
|---|---|
| definitions (§2) | compile, no sorry |
| axioms (§5) | 3, stated, not proved (standard) |
| all lemmas and theorems | statements compile, proofs `sorry` |
| Prop 5.1 | statement uses the repaired form (4.2); the paper's (5.2) is not stated |
| counterexample to (5.2) | documented here (4.1); not formalised |
