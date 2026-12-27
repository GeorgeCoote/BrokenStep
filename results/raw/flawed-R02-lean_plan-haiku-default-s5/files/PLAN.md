# Lean 4 / Mathlib plan: Theorem 1.1 (closedness of shallow ReLU networks in L¹_loc ∩ W^{1,1}_loc)

File: `ReLUClosed.lean` (compiles on Lean v4.37.1 / this Mathlib; 16 `sorry`, 4 `axiom`, 0 errors).

## 1. Status

| Item | Lean name | Status |
|---|---|---|
| Definitions: ReLU, ℝ^d, affine pairs, NN_N(Ω), φ·NN, W^{1,1}, W^{1,1}_loc, W^{1,p} bounds, L¹_loc and weak W^{1,p} convergence | §1 | stated |
| Standard results (not in Mathlib) | `rellich_ball`, `gauss_green_halfspace`, `W11loc_mul_locLip`, `W1p_weak_compact` | axioms |
| Lemma 2.1 (affine limits) | `lemma21` | sorry |
| Lemma 2.2 (q·1_{z>0} ∈ W^{1,1} ⇒ q ∝ z) | `lemma22` | sorry |
| Eq. (2.2) (affine = one neuron on bounded Ω) | `affine_one_neuron` | sorry |
| Prop 3.1 (sorting), with the structure `SortedDecomp` | `prop31` | sorry |
| Prop 3.1(i) | `prop31_i` | sorry |
| Prop 3.1(ii) | `prop31_ii` | sorry |
| Prop 4.1 (cluster limit) | `prop41` | sorry |
| Prop 5.1 (limit decomposition) | `prop51` | sorry |
| Neuron count | `assemble` | sorry |
| **Theorem 1.1, L¹_loc form** | `main` | **proved from the above** |
| **Theorem 1.1, Sobolev weak form** | `main_weak` | **proved from `main`** + sorry'd bridges |
| **Corollary 6.2** | `cor62` | **proved from `main`** + sorry'd bridges |
| Corollary 6.1 | `cor61` | sorry |
| Bridges: a.e.-replacement, multiplication by loc. bounded fns, weak W^{1,p} ⇒ L¹_loc, W^{1,p} ⇒ W^{1,1}_loc, NN ⊂ W^{1,p}, 1/φ loc. Lipschitz | `L1locConv_congr`, `L1locConv_mul`, `weak_to_L1loc`, `weakW1p_to_W11loc`, `NN_W1pBdd`, `locLip_inv` | sorry |

`#print axioms main` shows `sorryAx` (through the sorry'd lemmas), `propext`, `Classical.choice`,
`Quot.sound`. `main`, `main_weak` and `cor62` contain no sorry of their own. They are complete
modulo the lemmas listed above.

## 2. Formalisation choices

* ℝ^d is `EuclideanSpace ℝ (Fin d)`. Affine functions are pairs `(v, q)` with `ev (v,q) x = ⟪v,x⟫ + q`.
  Then `z_θ = ev θ`, `H_θ = hyp θ`, and θ = (w, b) with |w| = 1 is the neuron parameter.
* `Net d N`: N neurons (a_i, θ_i, unit w_i) plus constant c. `a_i = 0` allowed, which gives "at most N".
  `NN Ω N` = functions agreeing a.e. on Ω with such a net (paper's convention).
* L¹_loc convergence uses `lintegral` over compact K ⊆ Ω, to avoid integrability side conditions.
* Weak gradients: `WeakGradOf Ω u g` tests against `TestFun Ω` (C^∞_c, support in Ω).
* Weak W^{1,p}(Ω) convergence: `WeakConvW1p` tests values and weak gradients against L^{p'}(Ω)
  (p' = `ENNReal.conjExponent p`, L¹ for p = ∞, i.e. weak-*). This is the weak topology of W^{1,p}.
* H^{d−1} is `Measure.hausdorffMeasure (d−1)` (the Mathlib normalisation, which is the standard one).
* Cluster data (`SortedDecomp`) bundles the subsequence σ, the clusters C_k, the signs s_i, the
  limit parameters θ(k), the affine remainder ℓ_n, and the pointwise identity on Ω. The paper's
  proof of Prop 3.1 gives exactly this data.
* `d ≥ 1` is a hypothesis of `main` and `affine_one_neuron`. For d = 0 there are no unit vectors,
  so NN_N(Ω) (N ≥ 1) would be empty and the theorem false. The paper assumes d ≥ 1 implicitly.

## 3. External results used as axioms (permitted; none of the paper's own lemmas are axioms)

1. `rellich_ball`: weak convergence in W^{1,1}(B) of a ball B gives strong L¹(B) convergence
   (Rellich–Kondrachov).
2. `gauss_green_halfspace`: ∫_{z>0} ∂_w F = −∫_H F dH^{d−1} for F ∈ C¹_c, |w| = 1 (divergence theorem).
3. `W11loc_mul_locLip`: product rule, W^{1,1}_loc × locally Lipschitz ⊂ W^{1,1}_loc.
4. `W1p_weak_compact`: bounded sets in W^{1,p}(Ω), 1 < p ≤ ∞, Ω bounded open, have weakly
   (weak-*) convergent subsequences (reflexivity; Banach–Alaoglu + separability of L¹ for p = ∞).

Possible addition (not yet made): "a Lipschitz function on Ω has weak gradient equal to its a.e.
gradient" (Rademacher + Lipschitz ⇒ W^{1,∞}). It is needed for `NN_W1pBdd`. It is a standard
result, so it could be an axiom.

## 4. Proof work remaining, with suggested route and rough difficulty

Order: `affine_one_neuron` and the bridges, then `lemma21`, `lemma22`, `prop31_i`, `prop31_ii`,
`prop41`, `prop51`, `prop31`, `assemble`, then `cor61`.

* **`affine_one_neuron`** (easy). Pick ρ with ‖x‖ ≤ ρ on Ω (bounded). If v ≠ 0 use
  a = |v|, w = v/|v|, b = ρ, c = q − |v|ρ, since the argument of σ is ≥ 0 on Ω. If v = 0 use a = 0 with
  any unit w (d ≥ 1).
* **`lemma21`** (medium). ‖·‖_{L¹(K)} is a norm on the finite-dim space ℝ^d × ℝ, because an
  affine function vanishing a.e. on K vanishes on an open set. Use `Cauchy ⇒ convergent`
  in finite dimension, then uniqueness of L¹ limits.
* **`lemma22`** (hardest analysis). Take φ = ψ·χ(m·z) in `WeakGradOf` and use `gauss_green_halfspace`
  to get ∫_H qψ dH^{d−1} = ∫_B (g − 1_{z>0}∂_w q) ψ χ(mz) dx. The right side → 0 by dominated
  convergence, since χ(mz) → 0 off H and χ(0) = 1. Then q = 0 on H∩B, so q = 0 on H, so q ∝ z.
  Careful: the lemma is stated for open B, which the paper does not need to be a ball.
* **`prop31_i`** (easy–medium). Uniform convergence z_{i,n} → z_{θ(k)} on D (via |w_n − w| and
  |b_n − b|, using compactness of D and the bound ‖x‖ ≤ ρ), and z_{θ(k)} < 0 on D (continuous, D compact).
* **`prop31_ii`** (medium). From `hK`, L ≥ ncard K = N ≥ L. So the N disjoint nonempty clusters
  are singletons covering Fin N. By `rep` every s_i = 1. Then `decomp` gives ev(ℓ_n) = c on Ω.
  An affine function constant on a nonempty open set has zero linear part.
* **`prop41`** (hardest). Choose x₀ ∈ H_k ∩ Ω outside the finitely many lower-dimensional sets
  H_j ∩ H_k (j ≠ k). Choose a ball B around x₀ whose closure misses all H_j (j ≠ k) and lies in Ω.
  On B: v_{j,n} is affine for j ≠ k (sign constant), so u_n = v_{k,n} + m_n. Use `lemma21`
  on compacts of B⁻ (where v_{k,n} = 0) to get u = m on B⁻. Use `lemma21` on compacts of B⁺
  (where v_{k,n} = P_{k,n}) to get P_{k,n} → q with u = m + q on B⁺. So q·1_{z>0} = u − m ∈ W^{1,1}(B),
  and `lemma22` gives q = A z.
* **`prop51`** (medium). Set δ_n = max over D and i ∈ C_k of |z_{i,n} − z_k| → 0. On
  D_ε = {x ∈ D : |z_k| ≥ ε ∀k ∈ K}, v_{k,n} → A_k σ(z_k) uniformly (case split on sign of z_k).
  Then ℓ_n = u_n − Σ v_{k,n} → u − Σ A_k σ(z_k) in L¹(D_ε), and `lemma21` applies.
  Exhaust Ω by countably many such D_ε up to null sets (interior of D is not covered by finitely many hyperplanes).
* **`prop31`** (hard, most combinatorics). Steps: (a) finite pattern of {H_{i,n} ∩ Ω ≠ ∅},
  extract a subsequence; (b) neurons with H ∩ Ω = ∅ are affine on Ω (connectedness), absorb into ℓ;
  (c) |b| ≤ ρ for the others, so take limits; (d) cluster by θ_i = ±θ_j; (e) sign flips as in the paper,
  with the remainder a·z absorbed into ℓ. Add the `rep` convention to match (ii).
* **`assemble`** (medium, bookkeeping). Put the K-neurons at slots k ∈ K with weight A_k, and use
  a free slot (k ∉ K, or index L..N−1) for the affine part via `affine_one_neuron`.
  If |K| = N then ℓ.1 = 0 is assumed and ℓ is a constant c.
* **Bridges** (`L1locConv_congr`, `L1locConv_mul`: easy–medium; `weakW1p_to_W11loc`: easy;
  `weak_to_L1loc`: medium, covering argument with `rellich_ball`; `locLip_inv`: easy;
  `NN_W1pBdd`: medium, needs the Lipschitz/weak-gradient fact above).
* **`cor61`** (medium). Minimising sequence in NN_N; coercivity gives a uniform W^{1,p} bound;
  `W1p_weak_compact` gives a weakly convergent subsequence; `main_weak` gives the limit in NN_N;
  `hlsc` gives E(u) ≤ liminf E(u_n) = inf. Only EReal bookkeeping (inf may be ±⊤/⊥).

## 5. Points in the paper to note (found while planning)

1. **Prop 3.1(i) proof, sentence "all z_{i,n} negative on Ω".** Not justified in general: H_θ(k)
   can touch the closure of Ω. Uniform convergence on Ω is correct, but negativity on Ω needs
   sup_Ω z_{θ(k)} < 0. The statement is about compact D, and the argument works on compact D
   (`prop31_i`). Only the wording needs fixing.
2. **Prop 3.1 (ii)** needs an implicit sign convention: a cluster meeting Ω has an unflipped
   representative (`rep`). Without it, the claim "ℓ_n constant" can fail (the flips' affine
   remainders a·z go into ℓ). The paper's construction gives this, but it should be stated.
3. **Prop 3.1**: C_k ⊂ {1..N} are subsets of the index set I (neurons whose hyperplane meets Ω
   for all n), not of all neurons. The other neurons are absorbed into ℓ_n. The statement is correct, but
   this is easy to misread. Also, "K has N elements ⇒ N classes" needs L ≥ |K| together with L ≤ N.
4. **Prop 4.1**: the ball B must have closure disjoint from H_j for j ≠ k (the paper says "meets",
   which should read "its closure misses").
5. **Lemma 2.2, d = 1**: H is a point, so "q vanishes on all of H" just means q(p) = 0, which is
   enough, since affine functions vanishing at p are multiples of z. The lemma also holds for any
   open set B with H ∩ B ≠ ∅, not only balls.
6. **d ≥ 1** is needed (unit weight vectors), and it is implicit in the paper. **N ≥ 1** is not
   used in the proof (N = 0 gives constants and is also fine).
7. **Cor 6.1, p = ∞**: weak-* sequential compactness of bounded sets in W^{1,∞}(Ω) is used but
   not justified in the paper. It is standard (separability of L¹), and it is the axiom `W1p_weak_compact`.
8. **Cor 6.2**: "locally Lipschitz ⇒ 1/φ Lipschitz on compacts" is fine. The paper's
   product-rule step is `W11loc_mul_locLip`, which is a standard fact.

No mathematical error affecting Theorem 1.1 was found. The main gaps are the wording issues in 1 and 4, and
the implicit convention in 2.
