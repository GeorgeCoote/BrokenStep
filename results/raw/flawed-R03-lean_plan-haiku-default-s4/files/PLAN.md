# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Source: `paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).
Skeleton: `ReluClosed.lean` in this directory. It compiles against Mathlib (Lean v4.37.1) with
0 errors, 0 axioms used beyond those listed in §3, and 19 `sorry`s, one per intermediate result.

## 1. Main finding: the proof has a gap in Section 5

Proposition 5.1 needs the claim (5.2): `v_{k,n} → A_k σ(z_k)` **uniformly** on compact D.
This is false, and the argument offered for it does not work.

* **Counterexample.** On Ω = (−1,1), d = 1, take the 3-neuron networks
  `f_h(x) = (1/h)[σ(x+h) − 2σ(x) + σ(x−h)]`. Then `f_h(0) = 1` for every h, and `f_h` vanishes
  for |x| ≥ h. So `f_h → 0` in L¹ (norm = h), but not uniformly. Numerically checked:
  sup|f_h| = 1.000000 for h = 0.1, 0.01, 0.001, with L¹ norms 0.1, 0.01, 0.001. Here `P_{1,n} = 0`,
  so the paper's hypotheses on this cluster hold.
* **Invalid step.** The paper argues that each neuron is monotone on the segment [x−, x+], so
  `v_{k,n}(x)` lies between `v_{k,n}(x±)`. A sum of monotone functions with mixed-sign
  coefficients need not be monotone, and the counterexample above is exactly such a sum.
* **What is actually needed.** Prop. 5.1 uses only the L¹ statement, encoded as `cluster_L1_gap`.
  I have **not** found a proof of it and the paper does not give one. A candidate route is to use
  the L¹ convergence of the whole sequence u_n. Since different clusters have different
  hyperplanes, their bumps should not cancel near a hyperplane, but I have not verified this.
  This is the one step the formalisation cannot close as things stand.

The other steps I checked by hand and they are correct:
Lemma 2.1, Lemma 2.2 (the trace identity (2.3) and the χ(mz) argument), (2.2), (2.1), Prop. 3.1
(with the extra hypothesis listed in §4), Prop. 4.1 and (4.2), the counting in Theorem 1.1, the
second statement of Theorem 1.1, Corollaries 6.1–6.2, Examples 6.3–6.4, and Remark 5.2.

## 2. Structure of the formalisation

Everything is over `Rd d := EuclideanSpace ℝ (Fin d)`, with Lebesgue measure `volume`.

| Object | Lean | Notes |
|---|---|---|
| σ | `relu t := max t 0` | |
| z_θ, H_θ | `zf θ x`, `hyper θ` | θ = (w,b) ∈ `Rd d × ℝ`, ‖w‖ = 1 |
| 𝒜 | `affFun p`, coefficients `Rd d × ℝ` | convergence in 𝒜 = convergence of pairs |
| NN | `NNfun d N` (everywhere), `NNae d N Ω` (a.e. on Ω) | a_i = 0 allowed |
| test functions | `IsTestFn Ω φ` | C^∞_c(Ω) |
| weak gradient | `WeakGrad d Ω u G` | G : Fin d → Rd d → ℝ, one function per partial |
| W^{1,1}_loc, W^{1,1}, W^{1,p} | `IsW11loc`, `IsW11`, `IsW1p` (+ `HasWeakGrad`) | |
| L¹_loc convergence | `TendstoL1loc Ω fn u` | integrals of ‖·‖ₑ over compact K ⊆ Ω |
| weak convergence in W^{1,p} | `WeakW1p Ω p fn u` | function + gradients converge weakly in L^p |
| bounded in W^{1,p} | `W1pBounded Ω p S` | |
| clustering data | `structure Sorting` | output of Prop. 3.1 |
| cluster sums, P_{k,n} | `clusterFun`, `Pcoef`, `activeSet` | |

Mathlib has no W^{1,p} on open sets (`Mathlib/Analysis/Distribution/Sobolev.lean` is about
Bessel-potential spaces on tempered distributions), so the weak-derivative definitions are ours.

**Dependency graph of the statements:**
`lemma2_1` → `prop5_1`;  `lemma2_3` → `lemma2_2` → `prop4_1_local` / `prop4_1`;
`prop3_1_exists` + `prop3_1_i` + `prop3_1_ii` + `prop4_1` + `cluster_L1_gap` → `prop5_1`;
`prop5_1` + `lemma2_2_one_neuron` + counting → `theorem1_1`;
`theorem1_1` + `rellich_kondrachov_ball` + `W1p_to_W11loc` → `theorem1_1_weak`;
`theorem1_1` + `network_in_W1p` + `W1p_weak_subsequence` → `corollary6_1`;
`theorem1_1` + `W11loc_mul_lipschitz` → `corollary6_2`.

## 3. Axioms (standard results not in Mathlib)

These are the only axioms. Nothing proved in the paper is an axiom.

1. `rellich_kondrachov_ball`: weak convergence in W^{1,1}(B) of a ball implies strong L¹(B)
   convergence (compact embedding).
2. `gauss_green_halfspace`: divergence theorem on a half-space for a C¹ function with compact support.
   Used in (2.3).
3. `W11loc_mul_lipschitz`: W^{1,1}_loc is a module over locally Lipschitz functions.
4. `network_in_W1p`: networks are Lipschitz on a bounded open set, hence in W^{1,p}.
5. `W1p_weak_subsequence`: bounded sets in W^{1,p}, 1 < p ≤ ∞, are weakly (weak-∗) sequentially
   compact (reflexivity / Eberlein–Šmulian, Banach–Alaoglu).

Possible Mathlib upgrades later: `lemma2_1` is provable from finite-dimensional norm equivalence,
and `lemma2_2_one_neuron` is elementary.

## 4. Choices I made that the paper leaves implicit

* **`Sorting.rep_choice`.** Each cluster has a member whose sign is never flipped. The paper says
  "θ(k) = θ_i for some i, and no sign has been changed" in the singleton case. This is needed for
  `prop3_1_ii` (that ℓ_n is constant when all N clusters are active).
* **`Sorting.noncluster`.** Neurons outside every cluster have hyperplanes missing Ω for all n.
  This is the paper's affine set I^c, and it is needed for `prop3_1_ii`.
* **`Sorting.sign_normal`.** If H_{θ(k)} misses Ω, then z_{θ(k)} < 0 on Ω. The paper's (i) needs it.
* **Corollary 6.1.** Added the hypothesis that E is a.e.-invariant (the minimiser is only
  determined up to a.e. equality), and that networks lie in W^{1,p}. Both are implicit in the paper.
* **Weak convergence in W^{1,p}** is defined by testing against L^{p'} for the function and each
  partial gradient. This is equivalent to weak convergence in the Banach space W^{1,p}.
* **Examples** are stated on ℝ (d = 1), with `NN1 M` defined directly.

## 5. Proof plan for each `sorry`

Rough difficulty: S = short, M = medium, L = long, ! = blocked.

* `lemma2_1` (M): finite-dimensional norm on 𝒜 (`∫_K |·|` is a norm because an affine function
  vanishing on an open set is zero); Cauchy in that norm, hence convergent. Then `g = ℓ` a.e.
* `lemma2_3` (M): take φ·χ(m z_θ) in `gauss_green_halfspace`, apply the weak derivative relation,
  and send m → ∞ by dominated convergence.
* `lemma2_2` (M): apply `lemma2_3` with φ = ψ·χ(m z) for ψ ∈ C_c^1(B). Get `q = 0` on H ∩ B, hence
  q vanishes on the whole hyperplane, hence q is a multiple of z_θ.
* `lemma2_2_one_neuron` (S): algebra, using the sign of the argument from ‖x‖ ≤ ρ.
* `W1p_to_W11loc` (S): Ω bounded, so Lp ⊆ L¹ and the gradient is integrable.
* `prop3_1_exists` (L): choose a subsequence along which each neuron's hyperplane either always
  meets Ω or never does; biases are bounded by ρ, so extract convergent θ_{i,n}; equivalence classes
  θ_i = ±θ_j; flip signs and absorb linear terms by (2.1).
* `prop3_1_i` (S): `zf` converges uniformly on compact sets, and `zθ(k) < 0` on D.
* `prop3_1_ii` (S): with K = N, every class is a singleton and there are no affine neurons.
  Then ℓ_n − c_n vanishes on an open set, so its linear part is zero.
* `prop4_1` (M): the ball argument with `x0` on no other hyperplane; L¹ limits on K ⊂ B⁻ and K ⊂ B⁺;
  `lemma2_1` twice; `lemma2_2` to finish.
* `prop4_1_local` (M): the (4.2) part of `prop4_1`.
* `cluster_L1_gap` (!): see §1. Do not formalise the paper's proof as written.
* `prop5_1` (M): uses `cluster_L1_gap`, then `lemma2_1` on the remainder ℓ_n = u_n − Σ v_{k,n}.
* `theorem1_1` (M): the counting argument. Note K ⊆ Fin L with L ≤ N, so |K| ≤ N.
  If |K| = N, `prop3_1_ii` gives constant ℓ, else use `lemma2_2_one_neuron`.
* `theorem1_1_weak` (M): restrict weak convergence to balls, use `rellich_kondrachov_ball`,
  cover compacts by balls, then apply `theorem1_1`.
* `corollary6_1` (M): minimising sequence, `W1p_weak_subsequence`, `hlsc`, then `theorem1_1`.
* `corollary6_2` (S/M): `1/φ` is locally Lipschitz and bounded on compacts, so `un/φ → u/φ` in L¹_loc.
* `example6_4`, `example6_3` (M): networks are continuous on ℝ, so a.e. equality on each component
  of Ω forces incompatible one-sided limits at 0.
* `tent_counterexample` (S): direct computation (see §1). The L¹ bound h is not included in the
  statement, so the file only records the pointwise part.

## 6. Open points for you

1. **The gap in §1.** Decide whether you want me to look for a proof of `cluster_L1_gap`, or whether
   to treat it as an open issue. I could not check the Martinet–Bungert paper (arXiv:2611.09887),
   since there is no network access. It may contain the correct argument.
2. Whether to keep the Sobolev definitions as they are, or switch to a richer Mathlib-based
   version once one exists.
