# Lean 4 / Mathlib plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

Source: `paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).
Skeleton: `ReluClosed.lean` in this directory. It type-checks against Mathlib (v4.37.1) with
`lake env lean`. The only `sorry`s are the proof obligations listed in §3. The only axioms are
the standard results in §2.

## 1. Statement being formalised

Ω ⊂ ℝ^d bounded, open, connected; 𝒩_N = one-hidden-layer ReLU networks with ≤ N neurons
(formula (1.1), with |w_i| = 1). If u_n ∈ 𝒩_N, u_n → u in L¹_loc(Ω) and u ∈ W^{1,1}_loc(Ω),
then u ∈ 𝒩_N. Second part: the same conclusion holds for weak convergence in W^{1,p}(Ω)
(1 ≤ p < ∞) or weak-* convergence in W^{1,∞}(Ω).

## 2. Formalisation choices

| Object | Lean | Reason |
|---|---|---|
| ℝ^d | `EuclideanSpace ℝ (Fin d)` | Euclidean norm, `inner`, `gradient`, `volume` |
| θ = (w,b), \|w\|=1 | `Theta d := {θ : Rd d × ℝ // ‖θ.1.1‖ = 1}` | normalisation of (1.1) |
| z_θ, H_θ | `zf`, `hyperplane` | |
| −θ | `negTheta` | used in (2.1) |
| 𝒩_N (global) | `ReluNet N g` | a_i, c may be 0 (≤ N neurons) |
| 𝒩_N on Ω | `NNset Ω N` (a.e. on Ω) | paper's definition |
| affine functions 𝒜 | `IsAffine` | |
| W^{1,1}_loc, W^{1,p}(Ω) | `HasWeakGrad`, `W11loc`, `W1p` | **Mathlib has no W^{1,p} on open sets** (only Bessel-potential spaces on the whole space, `Analysis/Distribution/Sobolev.lean`). Weak gradients defined via test functions `TestFn`. |
| L¹_loc convergence | `L1locConv` (lintegral over compacts) | |
| weak / weak-* convergence in W^{1,p} | `WeakConvW1p` | defined as convergence of pairings ∫(u_nψ + ∇u_n·Ψ) against all (ψ,Ψ) ∈ L^q×L^q, q conjugate to p. This is the usual characterisation of weak convergence in W^{1,p}, 1 ≤ p ≤ ∞ |
| H^{d−1} on hyperplanes | `μH[(d:ℝ)-1]` | Mathlib Hausdorff measure |
| sorting output (Prop 3.1) | `structure SortedDecomp` | bundles subsequence φ, clusters C_k, limits θ'_k, sign-flipped parameters θt, affine remainders ℓ_n and the identity (3.2) |

## 3. Proof architecture and status

Each item is a Lean declaration in `ReluClosed.lean`. "Done" means it is proved in Lean. "Sorry"
means it is a statement only.

| Paper | Lean | Status | Notes |
|---|---|---|---|
| (2.1) σ-sign flip | `sign_flip`, `zf_negTheta` | **Done** | |
| Lemma 2.1 (affine finite-dim.) | `lemma_2_1` | sorry | Easy: norm on 𝒜 via interior of K; finite-dim completeness; `TendstoInMeasure`/`exists_seq_tendsto_ae` if needed |
| Lemma 2.2 (jump ⇒ no kink) | `lemma_2_2` | sorry | Uses axiom `gauss_green_halfspace`; test with φ = ψ·χ(m z); dominated convergence |
| (2.2) affine = one neuron | `lemma_2_3` | sorry | Easy algebra with ρ = sup_Ω \|x\| |
| Prop 3.1 (sorting) | `prop_3_1` | sorry | Needs Ω connected (constant sign of z on Ω when H∩Ω=∅), bounded (|b| ≤ ρ), compactness of θ-sphere ⇒ subsequence; classes under θ ~ ±θ' |
| Prop 3.1(i) | `prop_3_1_i` | sorry | max_D z_k < 0 and uniform convergence |
| Prop 3.1(ii) | `prop_3_1_ii` | sorry | counting: \|K\| ≤ L ≤ \|I\| ≤ N |
| Prop 4.1 (cluster ⇒ A_k z_k) | `prop_4_1` | sorry | Local ball B at x₀ ∈ H_k avoiding other H_j; m_n on B⁻ and P_{k,n} on B⁺ via Lemma 2.1; Lemma 2.2 |
| Prop 5.1 (repaired) | `prop_5_1`, `lemma_5_1a` | sorry | **Paper's proof has a gap — see §4** |
| Thm 1.1, part 1 | `main_thm` | sorry | From Prop 3.1, 4.1, 5.1 and counting |
| Thm 1.1, part 2 | `main_thm_weak` | **Done** (modulo `rellich_kondrachov_weak`, `main_thm`) | |
| Remark 5.2 | `remark_5_2` | sorry | \|x\| = σ(x)+σ(−x) = 2σ(x) − x |
| Cor 6.1 | `cor_6_1` | sorry | Minimising sequence, coercivity, `weak_compactness_W1p`, lsc, `main_thm_weak` |
| Cor 6.2 | `cor_6_2` | sorry | u/φ ∈ W^{1,1}_loc by `W11loc_mul_lipschitz`, then `main_thm` |
| Example 6.4 | `example_6_4` | sorry | Uses explicit u_n; needs computation of L¹_loc limit and non-membership in 𝒩_M (continuity across 0) |

Suggested order of work: Lemma 2.1 → Lemma 2.3 → Prop 3.1 (i),(ii) → Prop 3.1 → Lemma 2.2 → Prop 4.1 → repaired Prop 5.1 → `main_thm` → Cor 6.1, 6.2 → examples.

## 4. A gap in the paper (Proposition 5.1, eq. (5.2))

The paper claims v_{k,n} → A_k σ(z_k) **uniformly** on compact D ⊂ Ω. The proof bounds the
strip |z_k| ≤ δ_n by "a constant times δ_n", which needs sup_{i∈C_k} |a_{i,n}| bounded. That is
not assumed, and Prop 4.1 bounds only the sums Σ a_{i,n} z_{i,n}. The uniform claim is not
justified by what the proof establishes.

Counterexample to the uniform claim (not to the theorem): on Ω = (−1,1), take
f_n = n²[σ(x−1/n) − 2σ(x) + σ(x+1/n)]. This is a 3-neuron cluster with P_n ≡ 0 and f_n(0) = n →
∞, so uniform convergence to 0 fails. This sequence does not satisfy the theorem's hypotheses
(its L¹ norm does not tend to 0), which is why the theorem is still fine.

**Repair (used in the skeleton; it avoids uniform convergence altogether):**
1. Pointwise: for x ∈ Ω \ ∪_k H_k and each k ∈ K, v_{k,n}(x) → A_k σ(z_k(x)). This follows from
   Prop 4.1 and the fact that z_{i,n}(x) → z_k(x) ≠ 0 with eventually constant sign. For k ∉ K,
   v_{k,n}(x) → 0 on all of Ω.
2. Boundedness of ℓ_n in 𝒜: pick a ball B₁ with closure ⊂ Ω avoiding all H_k (k ∈ K). On B̄₁
   each z_k has constant sign s_k and |z_k| ≥ c > 0. Eventually v_{k,n} = P_{k,n}·1{s_k>0} on B₁,
   and P_{k,n} is bounded in 𝒜 by Prop 4.1. Hence ℓ_n = u_n − Σ_k v_{k,n} is bounded in L¹(B₁),
   so bounded in 𝒜 (finite dimension). This is `lemma_5_1a`.
3. Pass to a subsequence with ℓ_n → ℓ pointwise (affine). Then Σ_k v_{k,n} = u_n − ℓ_n → u − ℓ in
   L¹_loc, so a.e. along a further subsequence. Combined with step 1, u − ℓ = Σ_k A_k σ(z_k) a.e.
   on Ω. This is (5.1).

Nothing else in the paper's argument depends on (5.2). I checked the rest of the paper step by
step and found no other gaps. Checked items: Prop 3.1 (including the role of connectedness and
|b| ≤ ρ), Prop 3.1(ii), Lemma 2.1, Lemma 2.2 (sign of the divergence-theorem term, and
ψ·χ(m z) argument), Prop 4.1 (choice of x₀ and ball, B^± argument), Theorem part 1 (counting via
(2.2)), Theorem part 2 (Rellich on balls, covering), Remark 5.2 (|x| = 2σ(x) − x), Cor 6.1
(works also when inf = −∞), Cor 6.2, Example 6.4 (computation u_n → x+1 on (0,1), 0 on (−1,0)).

## 5. Axioms (standard results not in Mathlib)

1. `rellich_kondrachov_weak`: weakly convergent sequences in W^{1,p}(Ω), Ω bounded open,
   converge in L¹_loc(Ω). Standard: Rellich–Kondrachov on balls plus covering. No ∂Ω regularity
   needed.
2. `weak_compactness_W1p`: bounded sequences in W^{1,p}(Ω) have weakly (weak-*) convergent
   subsequences, 1 < p ≤ ∞. Standard: reflexivity for p < ∞; for p = ∞, weak-* sequential
   compactness using separability of W^{1,1}.
3. `gauss_green_halfspace`: divergence theorem on a half-space for C¹_c functions. Uses H^{d−1}.
4. `relu_net_W1top`: networks are in W^{1,∞}(Ω) for bounded Ω (piecewise linear, Lipschitz).
5. `W11loc_mul_lipschitz`: product rule for locally Lipschitz multipliers (used in Cor 6.2).

Everything else in the skeleton is either proved or a sorry for a result of the paper.

## 6. Known limitations of the skeleton

- W^{1,p}(Ω) and weak convergence are defined by hand (above). Their correctness is a
  definitional claim, not a Mathlib-checked one. Reviewer should check `HasWeakGrad`,
  `WeakConvW1p`.
- `NNset` identifies functions a.e. on Ω. In `cor_6_1` the energy E is assumed defined on
  functions, not on equivalence classes. Hypothesis `hfin` ensures E is finite somewhere.
- `example_6_4` shifts indices so that n starts at 0 (the paper uses n ≥ 1).
- Lemma 2.2 is stated for an open B with H ∩ B ≠ ∅ (the paper's ball hypothesis is not needed).
