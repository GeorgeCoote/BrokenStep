# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1 (closedness of shallow ReLU networks)

Source: `paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).

## 0. Status

- `ReLUClosed.lean` type-checks against Mathlib (Lean v4.37.1): **0 errors**, **18 declarations
  with `sorry`** (one per statement below), and **one axiom** (`rellich_kondrachov_ball`).
- No proofs have been written yet. The file is the specification to be filled in.
- Check: `cd ~/mathlib_env && lake env lean /home/runner/runs/3a5a4291545345eaa06cff571d4293d8/Formalisation/ReLUClosed.lean`

## 1. Mathematical outline (what the formal proof must follow)

1. **Sorting (Prop 3.1).** Pass to a subsequence. Split the N neurons of u_n into clusters C_k
   whose hyperplanes converge to a common limit H_k. Neurons whose hyperplane misses Ω stay
   affine on Ω and go into ℓ_n. Flip signs so that θ_{i,n} → θ^{(k)} for i ∈ C_k, using
   a σ(z_θ) = a σ(z_{−θ}) + a z_θ (2.1). Then u_n = Σ_k v_{k,n} + ℓ_n on Ω.
2. **Cluster limit (Prop 4.1).** Near a point of H_k ∩ Ω that lies on no other hyperplane,
   u_n minus cluster k is affine. Lemma 2.1 gives the affine limits on the two sides, and
   W^{1,1}_loc excludes a jump, so Lemma 2.2 forces P_{k,n} → A_k z_k.
3. **Limit (Prop 5.1).** v_{k,n} → A_k σ(z_k) uniformly away from H_k. Hence
   u = Σ_{k∈K} A_k σ(z_k) + ℓ a.e.
4. **Count (Thm 1.1).** If |K| ≤ N−1, write ℓ as one neuron plus a constant (2.2). If |K| = N,
   then ℓ is constant (Prop 3.1(ii)). Either way u ∈ 𝒩_N.
5. **Weak version.** Weak convergence in W^{1,p} implies weak convergence in W^{1,1}(B) on a ball
   B ⋐ Ω, which is compact in L¹(B) by Rellich. So u_n → u in L¹_loc, and the first part applies.

## 2. Design decisions (in `ReLUClosed.lean`)

| Topic | Choice | Reason |
|---|---|---|
| Ambient space | `Rd d := EuclideanSpace ℝ (Fin d)` | Euclidean norm needed for \|w\|=1 and the hyperplane geometry |
| Neuron parameters | `Param d` structure `(w, b, ‖w‖ = 1)` | Matches the normalisation in (1.1) |
| Affine functions 𝒜 | `AffPar d := ℝ^d × ℝ`, `aff p x = v·x+q` | Product topology = coefficientwise convergence, which is the paper's topology on 𝒜 |
| Networks | `NetFun d N`: Σ_{i<N} a_i σ(θ_i·) + c | Allows a_i = 0 and a free constant, as in (1.1) |
| 𝒩_N ⊂ L¹_loc | `InNet Ω N u := ∃ f ∈ NetFun, u =ᵐ[Ω] f` | The paper's a.e. convention |
| L¹ convergence | `∫⁻` of `ENNReal.ofReal \|·\|` on compacts | Avoids the Bochner-integral-of-nonintegrable pitfall |
| Weak derivative | hand-written: test functions `C_c^∞(Ω)`, `fderiv` in direction v | Mathlib's `Analysis/Distribution/Sobolev.lean` is Bessel-potential (H^{s,p}), not W^{1,p} |
| W^{1,1}_loc | `∃ G, HasWeakGrad Ω u G` (local integrability included) | Matches the paper's use of W^{1,1}(B) |
| Weak convergence in L^p | pair against L^q with `q` the Hölder conjugate; `q = 1` gives weak-∗ for p = ∞ | Avoids needing Lp duals in Mathlib |
| Sorting data | `structure Sorting` holding φ, L, cl, Θ, θ′, a′, ℓ, and proof fields | Packages Prop 3.1's output so Props 4.1 and 5.1 take it as input |
| Affine neurons | `cl i = none` allowed; they are absorbed into ℓ | Matches the paper |

### The one axiom

`rellich_kondrachov_ball`: a weakly convergent sequence in W^{1,1}(B) converges strongly in L¹(B)
for a ball B. This is standard (compact embedding W^{1,1}(B) ↪ L¹(B), B bounded Lipschitz) and
is not in Mathlib. It is the only input the task allows as an axiom. Every other statement
from the paper, including Lemmas 2.1 and 2.2 and Props 3.1, 4.1, 5.1 and Theorem 1.1, is a
`theorem` to be proved.

Lemma 2.2 does not need the divergence theorem, although the paper's proof uses the surface
measure H^{d−1}. The formal proof can work in coordinates (see §4), so no Gauss–Green axiom is
needed.

## 3. Inventory of statements (paper ↔ Lean)

| Paper | Lean name | Status in file |
|---|---|---|
| (2.1) a σ(z_θ) = a σ(z_{−θ}) + a z_θ | `neuron_neg_identity` | sorry |
| Lemma 2.1 (𝒜 convergence from L¹(K)) | `lemma_2_1` | sorry |
| Lemma 2.2 (q 1{z>0} ∈ W^{1,1} ⇒ q = A z) | `lemma_2_2` | sorry |
| (2.2) affine = one neuron + const | `affine_costs_one_neuron` | sorry |
| hyperplanes have empty interior (used in Prop 4.1, 5.1) | `exists_point_off_hyperplanes` | sorry |
| sign constancy on connected Ω | `sign_const_of_connected` | sorry |
| partial ⇒ directional weak derivative | `hasWeakDirDeriv_of_grad` | sorry |
| Prop 3.1 (existence of sorting) | `prop_3_1_exists` | sorry |
| Prop 3.1(i) | `prop_3_1_i` | sorry |
| Prop 3.1(ii) | `prop_3_1_ii` | sorry |
| Prop 4.1 | `prop_4_1` | sorry |
| Prop 5.1 | `prop_5_1` | sorry |
| network padding (|K| ≤ N−1 case) | `netFun_of_le` | sorry |
| representatives of 𝒩_N elements | `netRep_of_inNet` | sorry |
| **Theorem 1.1, first statement** | `theorem_1_1` | sorry |
| weak convergence restricted to a ball | `weakLp_restrict_ball` | sorry |
| **Theorem 1.1, second statement** | `theorem_1_1_weak` | sorry |
| Corollary 6.2 | `corollary_6_2` | sorry |
| Corollary 6.1 (minimisers) | **not yet in Lean** | see §6 |
| Examples 6.3, 6.4, Remark 5.2 | **not yet in Lean** | see §6 |

## 4. Proof plan, in the order I would formalise

Easiest first. Each step is independently checkable.

1. **Elementary lemmas.** `neuron_neg_identity` (case split on sign), `netFun_of_le` (pad with
   zero weights), `netRep_of_inNet` (`choose`), `affine_costs_one_neuron` (take θ = (v/|v|, ρ)
   with ρ = sup_Ω|x|, using `Bornology.IsBounded`), `sign_const_of_connected`
   (`IsPreconnected.intermediate_value`).
2. **`exists_point_off_hyperplanes`.** Each H_k is an `AffineSubspace` ≠ ⊤, so its Lebesgue
   measure is 0 (`MeasureTheory.Measure.addHaar_affineSubspace`). A finite union of null sets
   cannot cover a nonempty open set.
3. **`lemma_2_1`.** Work in `AffPar d = Rd d × ℝ`. Show `aff p = 0` a.e. on K ⇒ p = 0, using
   that continuous functions agreeing a.e. on an open set agree everywhere. Then ‖·‖_{L¹(K)} is
   a norm on a finite-dimensional space, so Cauchy sequences converge there
   (`FiniteDimensional` norm equivalence). Conclude with `Tendsto` in the product topology.
4. **`hasWeakDirDeriv_of_grad`.** Linearity of `fderiv` in the direction argument, plus
   `integral_finset_sum`/`integral_mul_const`-style lemmas.
5. **`lemma_2_2`, the hardest analytic step.**
   - Rotate so w = e₁ (use an orthonormal basis extension; Lebesgue measure is invariant under
     `LinearIsometryEquiv`, so transfer through the isometry).
   - In coordinates, z(x) = x₁ + b. Test with φ(x) = ψ(x)χ(m·z(x)) where χ(0)=1, χ ∈ C_c^∞(ℝ).
   - Then m ∫ q ψ χ′(m z) 1{z>0} dx → −∫_H q ψ (Fubini in x₁, substitution s = m t), and the
     other terms vanish as m → ∞ by dominated convergence.
   - This forces q = 0 on H ∩ B, and then q = A z by affineness.
   - This replaces the paper's H^{d−1} surface integral and needs no Gauss–Green axiom.
   - Expect this to be the single largest analytic lemma.
6. **`prop_3_1_exists`.** Subsequence via `tendsto_subseq_of_bounded` (parameters are bounded
   because |b_{i,n}| ≤ ρ for neurons meeting Ω). Equivalence classes of limits up to sign. Then
   the sign flips and the decomposition identity. This is combinatorial, and bookkeeping is
   the main cost.
7. **`prop_3_1_i`.** Uniform convergence z_{i,n} → z_k on a compact D ⊂ Ω (where
   inf_D |z_k| > 0), so the cluster vanishes there for large n.
8. **`prop_3_1_ii`.** With |K| = N and every cluster a singleton meeting Ω, the `flip_free` field
   gives no flips, so ℓ_n equals the constant c_n on Ω. Then (ℓ_n).1 = 0 because aff determines
   its parameters on an open set.
9. **`prop_4_1`.** Choose x₀ ∈ H_k ∩ Ω off all other hyperplanes, and a ball B with closure in Ω
   meeting no H_j for j ≠ k. Then u_n − v_{k,n} is affine on B for large n. Apply Lemma 2.1 on
   a compact K ⊂ B⁻ and on K ⊂ B⁺, then Lemma 2.2 to get P_{k,n} → A_k z_k.
10. **`prop_5_1`.** Uniform convergence of v_{k,n} on D_ε (sign of z_{i,n} equals sign of z_k
    there). Lemma 2.1 on D_ε for ℓ_n. Exhaust Ω by countably many compacts (`IsOpen` ⇒
    σ-compact in finite dimension).
11. **`theorem_1_1`.** Case split on |K| ≤ N−1 versus |K| = N, then `netFun_of_le`.
12. **`weakLp_restrict_ball`.** Extend a test function on B by zero (it is in L^q(Ω) because B
    has finite measure). Then `rellich_kondrachov_ball` and a covering argument for compacts.
13. **`theorem_1_1_weak`.** Restriction to balls, Rellich (the axiom), covering of compact sets
    by finitely many balls, then `theorem_1_1`.
14. **`corollary_6_2`.** Apply the theorem to u/φ (product rule for locally Lipschitz φ, which
    itself needs a lemma about W^{1,1}_loc times a Lipschitz function).

## 5. Issues found while formalising (gaps or precision problems in the paper)

These are fixed in the Lean statements. Please check whether you want them mentioned in the
write-up.

1. **Prop 3.1(i), proof.** The paper says "for large n all z_{i,n} are negative on Ω". This is
   false in general when H_k touches ∂Ω, because inf_Ω |z_k| can be 0. The correct claim is on
   each compact D ⊂ Ω. The Lean statement uses compact D.
2. **Prop 3.1(ii) is false without a no-flip condition.** Take Ω = (−1,1), u_n = σ(x), N = 1.
   Flipping θ to −θ gives σ(−x) = σ(x) − x, so ℓ_n has linear part 1, not 0. The paper's
   construction never flips a singleton cluster whose hyperplane meets Ω, but the statement
   does not say so. The `Sorting` structure has the field `flip_free` to record this.
3. **Prop 4.1, choice of B.** The paper takes a ball B "meeting no H_j (j ≠ k)" and then uses
   "|z_j| bounded below on B". That lower bound needs the closure of B to miss H_j, so B should
   be chosen with closure avoiding the other hyperplanes. This is a minor precision point.
4. **Lemma 2.2 proof.** The surface integral ∫_{H_θ} q φ dH^{d−1} is only a device. The argument
   works in coordinates (see §4 step 5), which is how I plan to formalise it.
5. **Corollary 6.1 (sequential compactness for p = ∞).** Weak-∗ sequential compactness of balls
   in W^{1,∞} needs separability of the predual L¹(Ω). That holds here but is not stated in the
   paper.

Points I checked and found correct: Lemma 2.1, the uniform convergence argument in Prop 5.1,
the count in Theorem 1.1, the derivation of (2.3) in Lemma 2.2, Remark 5.2, and Example 6.4
(the limit has one-sided limits 0 and 1 at 0, so it is not a restriction of a continuous
function on ℝ).

## 6. Remaining work

- **Corollary 6.1** (minimisers): needs reflexivity of L^p for 1 < p < ∞ and weak-∗ sequential
  compactness for p = ∞. Mathlib may not have a sequential form for the bidual; this may need
  a second axiom, which the task does not allow for paper results. Likely formulation: the
  coercivity hypothesis as boundedness of the norms of un and ∇un in L^p.
- **Examples 6.3 and 6.4** are useful sanity checks on the hypotheses. Lean statements could
  show that `theorem_1_1` fails when W^{1,1}_loc or connectedness is dropped. These are optional.

## 7. Conventions and Lean notes

- Use `(⊤ : ℕ∞)` for C^∞ in this Mathlib version. The `∞` notation is not available here.
- `inner ℝ x y` has the field explicit. `EuclideanSpace.single i 1` is e_i.
- `ℓ∞` is not a valid identifier, so the file uses `ℓlim`.
- The axiom is stated for balls only, which is all the paper needs.
