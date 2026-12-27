# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Paper: *Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces* (paper.pdf).
Skeleton: `ReLUClosedness.lean` (typechecks with Lean 4.37.1 / Mathlib; every proof is `sorry`
except `relu_neg_identity` and `relu_param_neg`, which are proved).

## 1. Statement to formalise

Ω ⊂ ℝ^d bounded, open, connected; N ≥ 1; u_n ∈ 𝒩_N, u_n → u in L¹_loc(Ω), u ∈ W^{1,1}_loc(Ω).
Then u ∈ 𝒩_N. Part 2: weak convergence in W^{1,p}(Ω), 1 ≤ p ≤ ∞ (weak-* for p = ∞), gives the same.

## 2. Design decisions in the skeleton

| Object | Lean encoding | Note |
|---|---|---|
| ℝ^d | `EuclideanSpace ℝ (Fin d)` | |
| θ = (w,b), \|w\| = 1 | `structure Param` with `norm_w` | unit normalisation is built in |
| z_θ, H_θ, −θ | `Param.z`, `Param.H`, `Param.neg` | |
| 𝔸 (affine functions) | `AffFn d` (fields `v`, `q`) | convergence in 𝔸 = `AffTendsto` (coefficientwise) |
| 𝒩_N on ℝ^d | `NNglobal d N`: exactly N neurons, zero weights allowed | "at most N" in the paper |
| 𝒩_N on Ω | `NN Ω N`: a.e. on Ω equal to a global network | matches (1.1) |
| C_c^∞(Ω) | `TestFns Ω` | |
| weak ∂_j on Ω | `HasWeakPartial Ω u g j` | |
| W^{1,1}, W^{1,1}_loc | `W11`, `W11loc` | Mathlib has only Bessel-potential spaces on all of ℝ^d, so these are written by hand |
| L¹_loc convergence | `ConvL1loc` via `lintegral` over compacts | avoids integrability side conditions |
| weak convergence in W^{1,p} | `WeakConvW1p p Ω un Gn u Gu` | tests against L^{p'}(Ω) (p' = conjExponent p, so L¹ when p = ∞); gradients are explicit |

Things Mathlib gives for free and that the proofs will use: `Measure.addHaar_affineSubspace`
(hyperplanes are Lebesgue-null), `Measure.hausdorffMeasure`, finite-dimensional norm equivalence
(`LinearMap.continuous_of_finiteDimensional`), `Metric.ball`, compactness of closed balls in ℝ^d.

## 3. Axioms (standard results not in Mathlib; NOT proved in the paper)

1. `gauss_green_halfspace`: divergence theorem on a half-space. Used only in Lemma 2.2.
2. `rellich_W11_ball`: Rellich–Kondrachov, weak W^{1,1}(B) convergence on a ball ⇒ strong L¹(B).
   Used only in part 2 of Theorem 1.1.
3. `weak_compact_W1p`: bounded sequences in W^{1,p}(Ω), 1 < p ≤ ∞, have weakly (weak-*) convergent
   subsequences with limit in W^{1,p}. Used in Corollary 6.1.

Hand-off note: `weak_W1p_implies_L1loc` is a lemma with `sorry`, not an axiom. Its proof is
the paper's covering argument plus `rellich_W11_ball`; restricting to balls B ⊂⊂ Ω needs an
L^∞(B) test function extended by zero to lie in L^{p'}(Ω), which holds because Ω is bounded.

## 4. Lemma-by-lemma plan (with difficulty)

| Paper | Lean name | Plan | Difficulty |
|---|---|---|---|
| (2.1) | `relu_neg_identity`, `relu_param_neg` | **done** | — |
| (2.2) | `affine_one_neuron` | ℓ = v·x+q; if v ≠ 0 take w = v/‖v‖, a = ‖v‖, shift by ρ = sup_Ω ‖x‖; if v = 0, use any unit w with a = 0 (needs d ≥ 1) | easy |
| Lemma 2.1 | `lemma2_1_affine_L1` | norms on 𝔸 are equivalent (finite dim); an affine function vanishing a.e. on K vanishes on int K; limit by completeness of 𝔸 | medium |
| Lemma 2.2 | `lemma2_2_halfspace` | uses `gauss_green_halfspace` and a cut-off χ(m z_θ); the paper's test functions are C¹_c, the skeleton's are C^∞_c; equal by mollification (standard, add a small lemma) | hard (boundary term, cut-off limit) |
| Prop 3.1 | `prop3_1_sorting` | finite pigeonhole on subsequences; bounded parameters for neurons meeting Ω (|b| ≤ ρ); sign classes; (i) by uniform convergence of z on compacts; (ii) by counting | hard (bookkeeping) |
| Prop 4.1 | `prop4_1_cluster_limit` | choose x₀ ∈ H_k ∩ Ω off all other hyperplanes; ball B; m_n from other clusters; Lemma 2.1 on B⁻ and B⁺; Lemma 2.2 gives q = A z_k | medium–hard. Logic checked; no gap found. |
| Prop 5.1 | `prop5_1_limit` | **the paper's (5.2) is wrong as written; see §5** | blocked |
| Thm 1.1 part 1 | `main_theorem` | Prop 5.1 + count neurons: \|K\| ≤ N−1 ⇒ (2.2) absorbs ℓ; \|K\| = N ⇒ ℓ constant | easy once 5.1 holds |
| Thm 1.1 part 2 | `main_theorem_weak` | `weak_W1p_implies_L1loc` + part 1 | medium |
| Cor 6.1 | `corollary6_1_minimiser` | minimising sequence, `weak_compact_W1p`, part 2, lsc | medium |
| Cor 6.2 | `corollary6_2` | v_n = u_n/φ; 1/φ locally Lipschitz; apply Thm 1.1 | easy |

Recommended order: (2.2) → Lemma 2.1 → Lemma 2.2 → Prop 4.1 → fix Prop 5.1 → Prop 3.1
(bookkeeping, can be done in parallel) → Theorem 1.1 → Section 6.

## 5. Gap in the paper: proof of Proposition 5.1 (claim (5.2))

The paper argues that, in the strip |z_k| ≤ δ_n, each neuron of v_{k,n} is monotone along the
segment from x⁻ to x⁺, so v_{k,n}(x) lies between v_{k,n}(x⁻) and v_{k,n}(x⁺). That needs all
coefficients a_{i,n}, i ∈ C_k, to have the same sign. They do not, so the sandwich fails.

The claim is also false for a single cluster with unbounded coefficients. Take d = 1, Ω = (−1,1),
θ_i = (1, −s_i) with s = (0, h, 2h), a = (M, −2M, M) and h = M^{−1/2}. Then:

- the affine part is Σ a_i z_i = 0;
- v(x) = M·relu(x) − 2M·relu(x−h) + M·relu(x−2h) is a tent on [0, 2h] with height Mh = √M;
- so sup|v| → ∞ and ‖v‖_{L¹} = 1 for every M (checked numerically: sup = 10, 100, 1000; L¹ = 1.0000).

Hence v_{k,n} does not converge to Aσ(z_k) in L¹ or uniformly near H_k for cluster sums alone. The
sequence u_n = v_n does converge to 0 pointwise, but not in L¹, so it is excluded by the hypothesis
u_n → u in L¹_loc. This means (5.2) can only be proved by using the global L¹_loc convergence of
u_n, not cluster by cluster. I have not found a repair.

What the proof of Prop 5.1 needs is only: for each compact D ⊂ Ω,
∫_D |v_{k,n} − A_k σ(z_k)| dx → 0. Two possible routes:

1. Show that the L¹ mass of v_{k,n} on the strip is controlled by the total L¹ convergence
   of u_n, which would need a new "no concentration on hyperplanes" lemma.
2. Replace the sign-monotonicity argument with a one-dimensional argument along lines parallel to w,
   using that the 1-D restriction is a finite sum of ReLUs with breakpoints in a window of width δ_n
   and that the total first moment is bounded by P_{k,n}. I did not check this through.

The skeleton's `prop5_1_limit` keeps the intended statement and has a warning. Everything else in
Sections 3–6 uses (5.1) only as a black box, so the rest of the formalisation can proceed by taking
`prop5_1_limit` as a hypothesis while the repair is found.

## 6. Other remarks on the paper (minor)

- Notation clash in Proposition 4.1: `K` is both a compact set and the index set K ⊂ {1,…,L}.
- Proposition 3.1 uses connectedness of Ω essentially (sign of z on Ω when H ∩ Ω = ∅); Example 6.4
  shows the hypothesis cannot be dropped, consistent with this.
- Lemma 2.2 uses C¹_c test functions and boundary integrals; the definition of W^{1,1}_loc with C^∞_c
  test functions is equivalent, but the equivalence is a small extra lemma.
- The paper's "Networks are Lipschitz" in Cor 6.1 is only needed to put 𝒩_N in W^{1,p}(Ω); it holds
  since Ω is bounded.
- Examples 6.3 and 6.4 check out (computed by hand). In 6.4 every network is the restriction of a
  continuous function on ℝ, but u has one-sided limits 0 and 1 at 0, so u ∉ 𝒩_M for every M. Here Ω is
  disconnected, and this is why the hypothesis is needed.
