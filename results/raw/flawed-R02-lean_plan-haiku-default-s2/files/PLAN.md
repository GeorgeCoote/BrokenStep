# Lean 4 / Mathlib plan: Theorem 1.1 (closedness of shallow ReLU networks)

Source: `paper.pdf` ("Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces").
Skeleton: `ShallowReLU.lean` (compiles on Lean 4.37.1 / Mathlib with 12 `sorry`s and 3 axioms).

## 1. What Theorem 1.1 says

Let `Ω ⊂ ℝ^d` be bounded, open, connected, and `N ≥ 1`. If `u_n ∈ NN_N(Ω)` and `u_n → u` in `L¹_loc(Ω)`
with `u ∈ W^{1,1}_loc(Ω)`, then `u ∈ NN_N(Ω)`. The same holds if `u_n ⇀ u` weakly in `W^{1,p}(Ω)`
(`1 ≤ p < ∞`) or weakly-* in `W^{1,∞}(Ω)`.

## 2. Formalisation choices

| Issue | Choice |
|---|---|
| Functions on `Ω` | Functions `Ed d → ℝ` on all of `ℝ^d`; equalities on `Ω` are `∀ᵐ x ∂ volume.restrict Ω`. Avoids subtypes. |
| `NN_N(Ω)` | `InNN Ω N u`: `∃ R : NetRep d N` with `u = R.fn` a.e. on `Ω`. Exactly `N` slots, zero output weights allowed (so "at most N"). |
| Unit weights `\|w\| = 1` | Field `unit` of `NetRep`; `Par d = Ed d × ℝ` for `(w,b)`. |
| Affine functions `A` | Same type `Par d` (coefficients `(v,q)`, evaluation `zPar`). Convergence "in A" is convergence in the product topology, i.e. coefficientwise. |
| `L¹_loc` | `TendstoL1loc`: `∫⁻_K |u_n-u| → 0` for each compact `K ⊆ Ω`, using `lintegral` so no integrability side-conditions. |
| `W^{1,1}_loc`, `W^{1,p}` | Mathlib has Sobolev spaces on all of `ℝ^d` only (`Analysis/Distribution/Sobolev.lean`, Bessel potentials). So weak gradients are defined directly by test functions `φ ∈ C_c^∞(Ω)`: `IsWeakGrad`, `IsW1ploc`, `IsW1p`. |
| Weak convergence in `W^{1,p}` | `WeakConvW1p`: test `(u_n, ∇u_n)` against all `(f, g) ∈ L^q × L^q(ℝ^d)`, `q = p.conjExponent`. This is the dual of `L^p × L^p(ℝ^d)`, so it is exactly weak (weak-*) convergence in `W^{1,p}`. |
| Subsequences | `StrictMono φ` and `R ∘ φ`. Every "after passing to a subsequence" in the paper becomes an explicit `∃ φ`. The limit `u` is unchanged. |
| The output of Prop 3.1 | `structure SortedDecomp`: cluster labels `cls : Fin N → Option (Fin L)` (`none` = affine neuron), signed parameters `θ'`, affine part `ℓ`, cluster limits `θl`, and the decomposition identity (3.2) pointwise on `Ω`. |
| Cluster sums | `clusterSum` (`v_{k,n}`) and `clusterCoef` (`P_{k,n}`, as an element of `Par d`). |

## 3. Standard results taken as axioms (not in Mathlib, not proved in the paper)

1. `rellich_L1_ball`: a weakly convergent sequence in `W^{1,1}(B)`, `B` a ball, converges strongly in `L¹(B)`
   (Rellich–Kondrachov compactness).
2. `gauss_green_halfspace`: `∫_{z>0} ∂_w G = -∫_H G dH^{d-1}` for `G ∈ C¹_c`. This is the divergence theorem on a half-space.
   It is used only inside Lemma 2.2. Hausdorff measure `μH[d-1]` is in Mathlib.
3. `weak_compactness_W1p`: bounded sequences in `W^{1,p}(Ω)`, `1 < p ≤ ∞`, have weakly (weak-*) convergent
   subsequences with limit in `W^{1,p}(Ω)`. Needed only for Corollary 6.1.

Nothing from the paper's own argument is axiomatised. The paper's Lemma 2.1, Lemma 2.2, Propositions 3.1, 4.1, 5.1,
and Theorem 1.1 are all stated as lemmas to be proved.

## 4. Proof map (what each Lean lemma needs)

Lemma numbering follows the paper.

| Lean name | Paper | Depends on | Difficulty / notes |
|---|---|---|---|
| `relu_neg_identity` | (2.1) | — | **proved** |
| `affine_is_one_neuron` | (2.2) | `ρ = sup_Ω |x|` (bounded) | easy: take `θ = (v/|v|, ρ)`, `a = |v|`, `c = q-|v|ρ`; argument of σ is `≥ 0` on `Ω` |
| `affine_conv_of_L1` | Lemma 2.1 | finite-dim norm equivalence; identity theorem for affine functions on a set with interior | medium. Mathlib: `LinearMap.continuous_of_finiteDimensional`, norm equivalence on finite-dim spaces. |
| `halfspace_affine_is_multiple` | Lemma 2.2 | `gauss_green_halfspace`, test functions `ψ·χ(m z)`, dominated convergence | **hardest analytic step**. Plan: take `φ = ψ·χ(m z)` in `IsWeakGrad`; compute the limit `m → ∞` with `MeasureTheory.tendsto_integral_of_dominated_convergence`; conclude `q = 0` on `H∩B` and then `q = A z` (affine vanishing on a hyperplane). |
| `sort_neurons` | Prop 3.1 | Ω connected (sign constancy); bounded `\|b\| ≤ ρ`; Bolzano–Weierstrass on `Fin N`-indexed sequences; sign flips via `relu_neg_identity` | **large**. Split into (a) subsequence selection, (b) class construction, (c) sign flips, (d) the two vanishing/constancy claims (i),(ii). Counting argument for (ii): `L ≥ \|K\| = N ≥ \|I\| ≥ L`. |
| `cluster_limit` | Prop 4.1 | `Lemma 2.1`, `Lemma 2.2`, existence of a point `x0 ∈ H_k ∩ Ω` off other hyperplanes (Baire-type argument in `H_k`, or measure of finitely many lower-dim affine subspaces) | large. Uses `u ∈ W^{1,1}_loc` on a ball whose closure is in `Ω`. |
| `affine_part_limit` | Prop 5.1 | `cluster_limit`, Prop 3.1(i), Lemma 2.1; exhaustion of `Ω` by `D_ε` | medium-large. Key steps: uniform convergence `v_{k,n} → A_k σ(z_k)` on `D_ε` (5.2) and `ℓ_n → ℓ` in `L¹(D_ε)`. |
| `thm_1_1_L1loc` | Thm 1.1, first part | Prop 3.1, 5.1, `affine_is_one_neuron`, padding with zero-weight neurons | medium. Case `\|K\| ≤ N-1`: `1 + \|K\| ≤ N` neurons. Case `\|K\| = N`: `ℓ` constant (Prop 3.1(ii)), so no extra neuron. |
| `weak_W1p_to_L1loc` | Thm 1.1, second part | `rellich_L1_ball`, restriction of weak convergence to balls, finite cover of compacts | medium. Note: weak-* in `L^∞(B)` implies weak in `L¹(B)` on bounded `B`, because `L^∞(B) ⊂ L¹(B)`. |
| `thm_1_1` | Thm 1.1 (full) | the two above, `IsW1p ⇒ IsW1ploc` | easy once the above are done. The `sorry` here is `MemLp.locallyIntegrable` plus restriction of the weak gradient. |
| `network_is_W1p` | used in Cor 6.1 | networks are Lipschitz on bounded `Ω`; weak gradient is `Σ a_i 1_{z_i>0} w_i` | medium. Needs a product-rule / Lipschitz ⇒ `W^{1,∞}` argument. |
| `minimiser_exists` | Cor 6.1 | `weak_compactness_W1p`, `thm_1_1`, lsc | easy-medium. Minimising sequence, bounded by coercivity, weakly convergent subsequence, limit in `NN` by `thm_1_1`, lsc gives `E u ≤ inf`. |
| `weighted_closed` | Cor 6.2 | `thm_1_1`; `1/φ` locally Lipschitz so `u/φ ∈ W^{1,1}_loc` | medium. The product rule for `locally Lipschitz × W^{1,1}_loc` is needed. Not in Mathlib in this form. |

Recommended order: `relu_neg_identity` (done) → `affine_is_one_neuron` → `affine_conv_of_L1` →
`halfspace_affine_is_multiple` → `cluster_limit` → `affine_part_limit` → `sort_neurons` →
`thm_1_1_L1loc` → `weak_W1p_to_L1loc` → `thm_1_1` → corollaries.

## 5. Issues found in the paper while planning

These do not break the theorem, but the formalisation has to handle them.

1. **Gap in the proof of Prop 3.1(i).** The text says "for large n all `z_{i,n}`, `i ∈ C_k`, are negative on `Ω`".
   Uniform convergence `z_{i,n} → z_{θ(k)}` on `Ω` does not give this. `z_{θ(k)} < 0` on `Ω` only, and it may tend to `0`
   at `∂Ω` (the limit hyperplane can touch `closure(Ω)`). The statement (i) is about compact `D ⊂ Ω`, and the proof
   works there: `z_{θ(k)} ≤ -δ_D < 0` on `D`. The Lean field `vanish_outside` uses compact `D`. Repair the text by
   replacing "on Ω" with "on every compact D ⊂ Ω".
2. **Lemma 2.2 uses surface measure.** Its proof uses `∫_H … dH^{d-1}`. The formalisation takes the half-space divergence theorem as an axiom
   (`gauss_green_halfspace`). An alternative is to phrase Lemma 2.2 as "the distributional derivative of `q·1_{z>0}` has a
   singular part `-q δ_H`", which would need Mathlib distribution theory and is harder.
3. **Prop 3.1(ii) is terse.** The fact that `|I| ≤ N` and `L ≥ |K| = N` together force every class to be a singleton, with no affine neurons and no sign flips, should be written out.
4. **Connectedness is used exactly once**, in Prop 3.1, to get a constant sign of `z` on `Ω` when `H ∩ Ω = ∅`. Example 6.4 shows this is needed:
   on `Ω = (-1,0) ∪ (0,1)`, `u_n = (n+1)σ(x+1/n) - nσ(x)` converges in `L¹_loc` to a `W^{1,∞}` function with a jump at `0 ∉ Ω`.
   I checked this by hand. It is a good unit test for `sort_neurons`, but I did not write it as a Lean statement.
5. **Remark 5.2 and Example 6.3** check out by hand: `|x| = σ(x)+σ(-x) ∈ NN_2((-1,1))` and `|x| ∉ NN_1`;
   `nσ(x+1/n) - nσ(x) → 1_{x>0}`, and the limit is not in `W^{1,1}_loc`.

## 6. Risks / what is hardest

- Lemma 2.2 (weak-derivative calculus with a Heaviside factor) and Prop 4.1 (choosing a good point `x0` and
  balls) are the most technical analysis steps.
- `sort_neurons` is combinatorially heavy because of the `Fin N`-indexed sequences, classes, subsequences
  and sign flips. The `SortedDecomp` structure is designed to make the later results independent of how it was built.
- `weak_W1p_to_L1loc` depends on the choice of weak-convergence definition. The one used here is the standard
  explicit description of the dual of `L^p × L^p(ℝ^d)`. Any other choice needs a separate lemma identifying it with the dual.

## 7. Status of the skeleton

- `ShallowReLU.lean` compiles (`lake env lean`, exit 0). The only warnings are "declaration uses `sorry`".
- Proved: `relu_neg_identity` (identity (2.1)).
- Axioms: `rellich_L1_ball`, `gauss_green_halfspace`, `weak_compactness_W1p`.
- Remaining `sorry`s: 11 lemma/theorem bodies plus one `by sorry` side goal inside `thm_1_1` (12 in total).
  The 13th match in `grep` is the header comment at line 6. Nothing else is unproved.
