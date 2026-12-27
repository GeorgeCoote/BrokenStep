# Plan: Lean 4 formalisation of Theorem 1.1

Paper: *Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces* (`paper.pdf`).
Statements: `ReLUClosedPlan.lean` (type-checks against Lean v4.37.1 / Mathlib; the only warnings are `sorry`).

## 1. Problems in the paper to fix before formalising

### 1.1 Proposition 5.1, claim (5.2): the argument is invalid

(5.2) says `v_{k,n} → A_k σ(z_k)` **uniformly** on compact `D`. The proof uses monotonicity:
"each neuron in `v_{k,n}` is monotone along the segment, so `v_{k,n}(x)` lies between
`v_{k,n}(x^-)` and `v_{k,n}(x^+)`". Each neuron is monotone, but the signs of `a_{i,n}` differ,
so the sum need not be monotone. The claim is false in general.

Counterexample (d = 1, Ω = (−1,1), one cluster with limit hyperplane {x = 0}):

    u_n = δ_n^{-2} ( σ(x+δ_n) − 2σ(x) + σ(x−δ_n) ),     δ_n → 0.

- `P_n = Σ a_i z_i ≡ 0`, so `A = 0` and Prop 4.1 holds.
- `sup_Ω |u_n| = 1/δ_n → ∞`, so (5.2) fails.
- `∫|u_n| = 1` for all n, so `u_n` does not converge in `L¹`. Theorem 1.1 is not contradicted, since `u_n` has no `L¹` limit.
- I checked these numerically (sup = 10, 100, 1000 for δ = 0.1, 0.01, 0.001; max|P| ≈ 1e-10; L¹ = 1).

Consequence: the individual cluster sums do **not** converge uniformly. The `L¹_loc` convergence
of `u_n` must be used. The paper's final step ("ℓ_n = u_n − Σ v_{k,n} → u − Σ A_k σ(z_k)") is therefore
unjustified. The Lean file isolates this as `prop_5_1_gap`, left as `sorry`. It is **not** an
axiom, because it is a claim of the paper. I have not found a valid proof, and I have not established
whether the stated conclusion holds.

Possible repair directions (for discussion; none verified):
- Work along lines parallel to `w` (transversal to `H_k`). Each `z_{i,n}` has slope `w_{i,n}·w → 1` there,
  so the cluster becomes a 1-D problem `Σ a_i σ(t + s_i)` with `s_i → 0`. Study the cumulative
  coefficient function and its `L¹` norm, and then use Fubini.
- Use the representation `σ(z) = (z + |z|)/2`, so the cluster is governed by `Σ a_i |z_i|`.
- Use the `L¹` hypothesis directly on `D`, to bound the `L¹` norm of `Σ_k v_{k,n}` modulo affine functions.

### 1.2 Other points (minor, the proofs are otherwise sound on reading)
- **Lemma 2.2**: the constant is `χ(m z)` with `χ(0)=1`, so the boundary term at `z=0` is correct. The argument is fine.
- **Prop 3.1**: the proof is fine. `|b| ≤ ρ` uses a point of Ω on the hyperplane, and connectedness gives constant sign off `H` for `k ∉ K`.
- **Prop 4.1**: the proof is fine.
- **Remark 5.2 and Examples 6.3, 6.4**: checked; correct. In Example 6.4 the limit `u` is in `W^{1,∞}(Ω)` and has one-sided limits 0 and 1 at the point `0 ∉ Ω`.
- **Corollary 6.1**: the proof is fine. The Lean version takes `E` on pairs `(u, G)`, and so needs `E` to depend only on the class. See the caveat in the file.
- The notation `q` is used for both a scalar and an affine function in Section 4. Harmless, but worth fixing.

## 2. Lean architecture

Defined by hand (Mathlib v4.37.1 has Bessel-potential Sobolev spaces only, with no weak-derivative `W^{1,p}`):

| Object | Lean | Notes |
|---|---|---|
| `ℝ^d` | `Rd d := EuclideanSpace ℝ (Fin d)` | Lebesgue measure `volume` |
| `Param d` | structure `(w, b, ‖w‖=1)` | `Param.z`, `Param.H`, `Param.neg` |
| `IsAffine` | `∃ v q, ∀ x, f x = ⟪v,x⟫ + q` | the space 𝔄 |
| `IsNetOn Ω N u` | `Fin N`-indexed sum, a.e. on Ω | `NN_N` of eq. (1.1) |
| `TestFn`, `HasWeakDirDeriv`, `IsWeakGrad` | weak derivatives via `fderiv` | |
| `InW11`, `InW11loc` | local integrability + weak gradient | |
| `TendstoL1loc` | `∫⁻ over K of ofReal|u_n−u| → 0` | |
| `WeakW1pConv` | weak convergence of `u_n` and `G_n` against `L^{p'}` | `p' = ENNReal.conjExponent p`; covers weak-* at `p=∞` |
| `BoundedW1p` | `eLpNorm` bound on `u_n` and `G_n` | |

Axioms `[AX]` (not in Mathlib, standard):
1. `ax_rellich_ball`: Rellich–Kondrachov on balls, i.e. weak `W^{1,1}(B)` ⇒ strong `L¹(B)`.
2. `ax_bounded_weak_compact`: weak sequential compactness of bounded sets in `W^{1,p}`, `1<p<∞` (reflexivity).
3. `ax_bounded_weak_star_compact`: weak-* sequential compactness in `W^{1,∞}`.

Possible additional axioms (not yet added, since the plan avoids them):
- Divergence theorem for half-spaces (used in Lemma 2.2). Preferred: avoid it with Fubini in the coordinates `x = t w + y`.
- Hausdorff measure `ℋ^{d-1}` (not needed with the Fubini route).

## 3. Statement list and status

| # | Item (paper) | Lean name | Status |
|---|---|---|---|
| 1 | Lemma 2.1 (affine ⇒ 𝔄-convergence) | `lemma_2_1` | sorry. Easy: finite-dim norm argument. |
| 2 | Lemma 2.2 (`q·1{z>0} ∈ W^{1,1}` ⇒ `q = A z`) | `lemma_2_2` | sorry. Medium: Fubini route. |
| 3 | Prop 3.1 (sorting, clusters, (i), (ii)) | `prop_3_1` | sorry. Hard, bookkeeping-heavy. |
| 4 | Prop 4.1 (cluster limit `P_{k,n} → A z_k`) | `prop_4_1` | sorry. Medium. Uses Lemmas 2.1, 2.2. |
| 5 | Prop 5.1 / (5.2) | `prop_5_1_gap` | **GAP**, see §1.1. Blocked. |
| 6 | Theorem 1.1, part 1 | `theorem_1_1` | sorry. Assembly, depends on 3–5. |
| 7 | Theorem 1.1, part 2 (weak / weak-*) | `theorem_1_1_weak` | sorry. Uses `ax_rellich_ball` and the restriction lemma. |
| 8 | Cor 6.1 (minimisers) | `corollary_6_1` | sorry. Uses `ax_bounded_weak_compact`. |
| 9 | Cor 6.2 (multiplicative weight) | `corollary_6_2` | sorry. Needs the product rule for `W^{1,1}_loc`. |
| 10 | Example 6.4 | `example_6_4_convergence`, `example_6_4_not_network` | sorry. Medium. |

Not yet stated: Remark 5.2 (|x| ∈ N_2 ∖ N_1), Example 6.3 (weak-limit not W^{1,1}), and the
"restriction lemma" (weak `W^{1,p}(Ω)` ⇒ weak `W^{1,1}(B)`). Add these after the main items.

## 4. Order of work

1. Resolve §1.1 on paper, or decide how to handle it. Nothing downstream is trustworthy until then.
   This is the blocker; everything else in the plan is valid.
2. Prove `lemma_2_1`, then `lemma_2_2` (Fubini route).
3. Prove `prop_4_1` given the cluster hypotheses.
4. Prove `prop_3_1` (bookkeeping).
5. Close `prop_5_1_gap` (once §1.1 is settled), then `theorem_1_1`.
6. Weak version, corollaries, examples.

Estimated size: `prop_3_1` is the largest piece (roughly 40% of the work); the sign-flip and
subsequence bookkeeping is the risky part. The 1-D reduction in §1.1 is the main mathematical risk.

## 5. What I did not do
- No proofs. All statements are checked to type-check, but every theorem except the axioms is `sorry`.
- I did not verify Theorem 1.1 itself. The counterexample shows only that one step of the written proof fails.
- I did not consult the arXiv version of Martinet–Bungert (no internet access here).
