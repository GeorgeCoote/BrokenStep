# Lean 4 / Mathlib formalisation plan: Theorem 1.1

Source: `paper.pdf` ("Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class").
Skeleton: `NormalDilation.lean`. It compiles against the local Mathlib (Lean v4.37.1) with
0 errors, 19 declarations proved by `sorry`, and 3 axioms. Nothing has been proved yet.

## 1. Design decisions

| Object | Formal choice | Why |
|---|---|---|
| ‖X‖₂² | `hsSq X : ℝ≥0∞` = sup over finite orthonormal families of ∑‖X eᵢ‖² | Basis-free, values in `ℝ≥0∞` so off-S₂ gives ⊤. Mathlib has no HS class. |
| ‖X‖₁ | `traceNorm X` = sup over finite orthonormal pairs of ∑\|⟨X eᵢ, fᵢ⟩\| | Standard duality description of the trace norm. |
| Parseval frame | `IsParsevalFrame ψ : Fin n → E`, finite families only | Paper's finite-dimensional setting; only moduli appear, so the ⟨·,·⟩ convention does not matter. |
| d(A,B) | `frameError A B : ℝ≥0∞` = ⨅ over n, frames, labels of `frameCost` | Direct transcription of (1.2). |
| Block decomposition | `BlockDecomp H E`: isometries `J j : E j → H`, orthogonal ranges, `HasSum` of projections to u | Hilbert direct sum without building ℓ²-sums of operators. |
| Dilation T ⊕ S − M | `Dilation T`: a Hilbert space `G` with isometry `V : H → G`, `N` with `N V = V T` and `N* V = V T*`, normal `M` | Equivalent to the paper's "S on K, M normal on H ⊕ K": N reduces H and its complement, so N = T ⊕ S, and G ≅ H ⊕ K unitarily. The paper's construction takes G = K₀ with V = J. |
| Cost | `dilationCost T = ⨅ D, hsSq (D.N − D.M)` | The infimum in Theorem 1.1(a). |
| Re, Im | `reOp T = ½(T+T*)`, `imOp T = −(i/2)(T−T*)` | Paper's definitions. |
| Torus | `Torus L = ZMod L × ZMod L`; `Uop`, `Vop` as `Matrix.toEuclideanCLM` | Concrete, so Lemmas 4.1–4.2 can be stated for every L. |
| f(U) | Mathlib `cfc f (Uop L)` | Continuous functional calculus for normal elements of the C*-algebra `E →L[ℂ] E`. |
| Fourier data | `IsFourierData f c`: ∑\|k\|\|cₖ\| < ∞ and f(z) = ∑ cₖ zᵏ on ‖z‖ = 1 | Avoids integrals and Fourier analysis on the circle. |

## 2. Axioms (the only assumed facts)

1. `joint_spectral_approx`: a commuting pair of bounded self-adjoint operators is approximated, within δ, by a finite orthogonal resolution of the identity with real labels. Standard spectral theorem: Borel partition of the joint spectrum.
2. `smooth_has_fourier_data`: a C^∞ function on the circle has absolutely summable weighted Fourier series. Standard.
3. `isHS_mul_isHS`: ‖XY‖₁ ≤ ‖X‖₂‖Y‖₂ (Hölder for Schatten classes). Standard, not in Mathlib.

Everything else in the paper is to be proved. The elementary Hilbert–Schmidt facts (ideal property, unitary invariance, orthogonal additivity, Pythagoras for Re/Im) are listed as proof obligations in §4, not as axioms.

## 3. Gaps and issues found in the paper

**Gap 1 (real, fixable): boundedness of C in the upper bound of Thm 1.1(a).**
Section 3 claims `‖Cⱼ‖ ≤ ‖Jⱼ Aⱼ‖ + ‖CⱼJⱼ − JⱼAⱼ‖`. This is false. Cⱼ acts on ℂ^{nⱼ}, and the isometry Jⱼ need not be onto, so ‖Cⱼ‖ ≠ ‖CⱼJⱼ‖. Counterexample: H = ℂ, A = B = 0, frame ψ₁ = √(1−δ²), ψ₂ = δ, labels x₁ = 0, x₂ = 1/δ, y = 0. The cost is 1 for every δ, but the label 1/δ is unbounded.
*Fix:* clip the labels to [−‖A‖, ‖A‖] (resp. [−‖B‖, ‖B‖]). The argument is the one the paper already uses in Prop 5.1 Step 1: for self-adjoint A, the spectral theorem gives ‖(A−x′)ψ‖ ≤ ‖(A−x)ψ‖ when x′ is the nearest point of [−‖A‖, ‖A‖] to x. Clipping does not increase the frame cost, so the rest of the argument is unchanged. Then ‖Cⱼ‖ ≤ ‖Aⱼ‖ ≤ ‖T‖ uniformly, and the compactness argument is also repaired. This is stated as `lemma_clip`.

**Issue 2 (typesetting): L_j in Section 6.** The PDF text reads `Lⱼ = 8 · 2^{8j}` with superscript ambiguity. I read it as `L_j = 8·2^{8^j}`. With `2^{8j}` the final estimate `4^{-j}(c log L_j − C₀) ≥ c2^j log 2 − …` fails, since it needs log L_j ≥ 8^j log 2. The formal file uses `Lseq j = 8 * 2^(8^j)`. Please confirm against the rendered page.

**Checked and found correct** (no change needed): Lemma 2.1; the matrix identity (3.4) and the HS identity ‖T⊕S−M‖₂² = ‖F+iG‖₂² + ‖F−iG‖₂²; the trace-class argument for [S*,S]; Lemma 4.1 (the commutator identities, the two singular values 2, and ‖[A,B]‖₁ ≤ 4); the holonomy −1 in Lemma 4.2 (both horizontal edges between columns 0 and 1 are on the loop, with signs −1 and +1 when r ≥ 0, and the other horizontal edges have sign +1); (4.3); Step 1 (the identity 2z(Re z − x) = (z−ζ)(z−ζ̄) and the bound |z−ζ̄| ≥ 1/2); Step 2 (commutator bounds and ‖[A_L,V]‖₂² ≤ 8); Step 3 (the diagonal bound g₀²/4); Example 6.1 (d(A,B) = 2, ‖[A,B]‖₁ = 4).

## 4. Proof obligations, by layer

Each item is a `sorry` in `NormalDilation.lean`. Estimates are my guesses.

**L0. Hilbert–Schmidt and trace-class calculus** (elementary, prove from the definitions; roughly 300 lines):
- Unitary invariance of `hsSq`; ideal property `hsSq (X*Y) ≤ ‖Y‖² hsSq X`.
- Orthogonal additivity: ∑ⱼ hsSq(X Jⱼ) ≤ hsSq X for isometries with orthogonal ranges, with equality when the ranges span.
- Pythagoras: hsSq(E) = hsSq(reOp E) + hsSq(imOp E).
- Trace identity for Parseval frames: ∑ ⟨Xψ,ψ⟩ = Tr X.
- For normal M, Re M and Im M commute. This is algebra: [M+M*, M−M*] = 0.
- Trace norm of a block-diagonal operator is the sum of the block trace norms.

**L1. Lemmas 2.1(i), 2.1(ii)** (`lemma_2_1_i`, `lemma_2_1_ii`).
- (ii): the frame gives J with J*J = 1; compute both sides; the diagonal labels give the cost. Moderate.
- (i): special case of finite resolutions, then approximation with `joint_spectral_approx` and δ → 0. Moderate.

**L2. Section 3** (`lemma_3_lower`, `lemma_3_upper`, `lemma_3_dilation`, `lemma_3_props`, `cor_1_1_a_iff`, `thm_1_1_a`).
- Lower bound: Lemma 2.1(i) with C, D from Re M, Im M of the dilation, plus L0 orthogonal additivity.
- Upper bound: near-optimal frames per block, with clipped labels (Gap 1). Then C = ⊕Cⱼ and D = ⊕Dⱼ are bounded and commute. Then `lemma_3_dilation` with G = K₀, V = J, N = JTJ* + QM₀Q, M = M₀. The cost identity follows from (3.4) and the parallelogram law.
- Compact and almost normal: the identity M₀*M₀ = M₀M₀* compressed to QK₀; `isHS_mul_isHS` gives [S*,S] ∈ S₁.
- `cor_1_1_a_iff` and `thm_1_1_a` follow from the two inequalities, with `iInf_lt_iff` for the "exists" direction.

**L3. Section 4**
- `lemma_4_1`: [U,V] e₀,₀ = −2 e₁,₁ and [U,V] e₀,L/2 = 2 e₁,L/2+1, and [U,V] kills all other basis vectors. Show hsSq = 8 and traceNorm = 4 (a rank-2 operator with singular values 2, 2). Hard part: the traceNorm sup. Bound the sup from above by 4 via the two-term structure, and attain 4. The commutator identities in the paper give the bound ≤ 4 for [A,B].
- `lemma_4_3`: direct computation. ∑ₓ loopWeight = ∑ᵣ 4/ℓᵣ (each loop has ℓᵣ vertices, and the rings are disjoint). Then the integral comparison ∑_{r<m} 1/(2r+1) ≥ ∫₀^m dt/(2t+1). Medium; needs a lemma about ∑ vs ∫ for decreasing functions (or a direct induction on log).
- `lemma_4_2`: the key lower bound. Hard combinatorics: the holonomy argument on each loop γᵣ, the operator R with R^ℓ = −I, and the bound 2‖v‖ ≤ ℓ‖(I−R)v‖. This is the most delicate formalisation task, because it needs the edge-sum decomposition of (4.4) and the sign count on the loop.

**L4. Section 5**
- `lemma_5_1_test`: sum over a Parseval frame; ∑ ⟨Yψ,ψ⟩ = Tr Y.
- `lemma_5_1_step1`: the pointwise bound |(z−ζ)f(z)| ≤ 4|Re z − x| on supp f, transferred to the functional calculus with `cfc_mono` and the bound for h(U) by g(U). Then Lemma 4.2 applied to Fu. Medium–hard.
- `lemma_5_2_commutator`: from Fourier data, [X, f(R)] = ∑ cₖ[X, Rᵏ], then ‖[X,Rᵏ]‖₂ ≤ |k|‖[X,R]‖₂ using the telescoping identity. Medium.
- `lemma_5_3_diag`: the Fourier coefficients of ⟨g(U)e,e⟩, the rows and columns of U^k and V^k, and the orthogonality of the column spans. Medium.
- `prop_5_1`: combine the pieces. Tr Y_L ≥ (g₀²/256) log(L/4) − (17/2) N_f². Existence of f (smooth, 0 ≤ f ≤ 1 on T, supported on Im z ≥ 1/2, not identically zero) is elementary; a bump function will do.

**L5. Section 6** (`thm_1_1_b`, `example_6_1`).
- Construct the block operator T on `HH = lp (fun j => ℓ²(Torus (Lseq j))) 2` with `BlockDecomp`. This is a construction step, not paper content. Needs `lp.single`-style isometries and a bounded block-diagonal operator on lp. Not yet attempted.
- Compactness: block norms ≤ 2λⱼ → 0.
- [T*,T] = 2i[A,B] blockwise with coefficient λⱼ²; then ∑ ‖·‖₁ ≤ 8∑4^{−j} < ∞.
- Non-existence: the blocks have ∑ d(λⱼA, λⱼB) = ∑ 4^{−j} d(A_{Lⱼ}, B_{Lⱼ}) = ∞, so `thm_1_1_a` gives no S₂-dilation.
- Example 6.1: the frame error d(A,B) = 2 (equality via the explicit frame) and ‖[A,B]‖₁ = 4.

## 5. Suggested order of work

1. L0 (HS calculus). It is needed everywhere and each piece is small.
2. Example 6.1 and `lemma_4_1`. These are concrete finite-dimensional checks and will test the `traceNorm` definition.
3. `lemma_clip`, `lemma_2_1_i/ii`, the lower bound. These give the first nontrivial part of Thm 1.1(a).
4. `lemma_4_2`, the hardest combinatorial lemma. Start it early, since everything in Section 5 depends on it.
5. Section 5, then `prop_5_1`, then Section 6.

## 6. How to re-check

```
cd ~/mathlib_env && lake env lean /home/runner/runs/15fa1811fd151889d1d5966533efb823/NormalDilation.lean
```
The expected output is 19 "declaration uses 'sorry'" warnings and no errors. Each `sorry` marks a proof obligation from §4.
