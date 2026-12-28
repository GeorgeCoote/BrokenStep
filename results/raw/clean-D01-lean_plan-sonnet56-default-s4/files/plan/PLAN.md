# Formalisation plan for Theorem 1.1

The Lean statements are in [`NormalDilation.lean`](NormalDilation.lean).

## 1. Status

- The file elaborates against the installed Mathlib with no errors.
- It declares **no axioms**. Every standard fact needed is in Mathlib or is elementary enough to prove.
- It has 54 `sorry`s, all in proofs. No definition has `sorry` as its data.
- The top-level results are proved *from* the sorried lemmas: `lower_bound`, `exists_extension`,
  `theorem_1_1a`, `theorem_1_1a_iff` and `theorem_1_1b`. So is the divergence step
  `tsum_frameError_ex`. This shows that the intermediate statements fit together. It does not verify
  the theorem.
- Sanity checks on the statements:
  - Lean `#eval` for m = 1..12: loop cardinality, adjacency of consecutive vertices, disjointness,
    and an odd number of negative edges on each loop.
  - NumPy re-implementation for m = 1, 2, 3: Lemma 4.1, the trace bound (4.3), and Lemma 4.2 and
    (5.1) at sampled parameters. All held.

I read the whole argument while planning and found no error in it. Example 6.1 is not part of
Theorem 1.1 and is left out.

## 2. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| ‖X‖₂², ‖X‖₁ | `hsSq`, `traceNorm : ℝ≥0∞`, suprema over finite orthonormal families | Mathlib has neither ideal. This needs no basis, and `⊤` means "not in the ideal". |
| d(A,B) | `frameError : ℝ≥0∞` | No side conditions for `⨅`, and `∑'` always makes sense. |
| "all K, S, M" | structure `Extension H`; `dilationDefect` is the infimum over it | K is separable, and its universe is free in the lower bound. |
| H = ⊕ H_j | `lp E 2`, operators via `lp.mapCLM` (`blockDiag`) | Already in Mathlib. |
| H ⊕ K | `WithLp 2 (H × K)` | Hilbert direct sum. |
| ⟨u, ψ⟩ | `⟪ψ, u⟫_ℂ` | Mathlib is linear in the second argument. |
| ℓ²((ℤ/L)²) | `EuclideanSpace ℂ (ZMod L × ZMod L)`, L = 8m | |
| j ≥ 1 | `j : ℕ` from 0, with `mj j = 2^(8^(j+1))`, `lam j = 2^-(j+1)` | |

## 3. Where the plan departs from the paper

**(a) No joint spectral measure (Lemma 2.1(i)).** This is the main change. Put N = C + iD and take
continuous φ_k with Σφ_k² = 1 on σ(N), each supported within δ of a point z_k = x_k + i y_k
(`exists_sq_partition`).

- For each k, let (v_kl) be an orthonormal basis of the range of φ_k(N)J, and set ψ_kl = J* φ_k(N) v_kl.
- The family is Parseval, since Σ_kl |⟨u, ψ_kl⟩|² = Σ_k ‖φ_k(N)Ju‖² = ‖u‖².
- The A-part of the frame cost is Σ_k ‖φ_k(N)(JA − x_k J)‖₂².
- Split JA − x_k J = (JA − CJ) + (C − x_k)J. Minkowski then bounds the cost by
  (‖CJ − JA‖₂ + δ·√dim H)².
- Treat B the same way and let δ → 0.

This uses only Mathlib's continuous functional calculus for normal operators.

**(b) Explicit cut-off.** f(z) = max(Im z − ½, 0)⁴ replaces the unspecified C^∞ function. It is C³ on
the circle, so three integrations by parts give |c_k| = O(|k|⁻³). That is enough for Σ|k c_k| < ∞.

**(c) Cycle inequality stated without the operator R** (`cycle_poincare`). It is a finite-sum
statement on `ZMod n`, independent of the torus.

**(d) The dilation construction is abstracted** (`compression`). From any isometry J and normal M₀ it
produces S and M, with the error bound, almost normality and compactness. The block structure enters
only through `exists_block_intertwiner`.

## 4. Dependency graph

```
§0 ideals ─┬─> Lemma 2.1(i) ──────────────> lower_bound ───────────┬─> theorem_1_1a, _iff
           ├─> exists_frame_clipped ─┐                             │
           ├─> Lemma 2.1(ii) ────────┴─> exists_block_intertwiner ─┤
           └─> compression ────────────> exists_extension ─────────┘

cycle_poincare + loop combinatorics ──> Lemma 4.2 ──> testOp_le ──> trace_le_frameError ─┐
CFC and Fourier lemmas ───────────────> testOp_le, hsSq_K_le, diag_lower_bound ──────────┤
sum_loopWeight_ge ────────────────────> trace_testOp_ge ─────────────────────────────────┴─> Prop 5.1

Prop 5.1 + Lemma 4.1 + lower_bound ──> theorem_1_1b
```

The two branches are independent apart from §0. Part (b) uses only the lower bound of part (a).

## 5. Work packages, in suggested order

Sizes are rough judgements in lines of Lean proof, not measurements.

| # | File | Contents | Lines | Difficulty |
|---|---|---|---|---|
| 1 | `Ideals.lean` | §0: basis formula, adjoint, ideal bounds, parallelogram, orthogonal pieces, trace ≤ HS·HS | 300–500 | medium |
| 2 | `Frame.lean` | `frameError` API, Lemma 2.1, clipping | 250–350 | medium |
| 3 | `BlockDiag.lean` | adjoint and product of `blockDiag`, compactness, trace norm, separability | 200–300 | low to medium |
| 4 | `Dilation.lean` | `compression`, `exists_block_intertwiner` | 300–450 | medium to high |
| 5 | `Torus.lean` | unitarity, Lemma 4.1 | 150–250 | low |
| 6 | `Loops.lean` | cycle inequality, loop geometry, Lemma 4.2, weight sum | 250–400 | medium to high |
| 7 | `Growth.lean` | CFC and Fourier lemmas, Proposition 5.1 | 350–500 | high |
| 8 | `Main.lean` | already written; add the remaining facts about `Tex` | 50–100 | low |

Package 1 comes first because nearly everything depends on it. Its definitions are the main design
risk, so `hsSq_eq_tsum` should be proved before building on them.

## 6. Notes on the individual obligations

**§0.** For `hsSq_eq_tsum`, first show that a finite orthonormal family has sum at most the sum over
a Hilbert basis, using Parseval in the completion of the codomain. `hsSq_adjoint` is then a swap of
two nonnegative sums.

**Clipping (`exists_frame_clipped`).** Use `LinearMap.IsSymmetric.eigenvectorBasis`: each
‖(A − x)ψ‖² is Σ_i |λ_i − x|²·|⟨e_i, ψ⟩|², and |λ_i| ≤ ‖A‖.

**`compression`.** Take K = (range J)ᗮ, W(u,v) = Ju + v as a `LinearIsometryEquiv`, M = W* M₀ W and
S = Q M₀|_K.
- Error bound: split into the first column (‖M₀J − JT‖₂²) and the adjoint of the corner
  (at most ‖M₀*J − JT*‖₂²).
- Almost normality: [S*,S] = (QM₀P)(QM₀P)* − (QM₀*P)(QM₀*P)*.

**`exists_block_intertwiner`.** Choose clipped frames with error δ·2^-(j+2). M₀ is `blockDiag` of
diag(x + iy). The identity `hsSq X = ∑' j, hsSq (X ∘L single j)` is needed here as an equality, not
only the inequality `tsum_hsSq_comp_le`. It follows from `hsSq_eq_tsum` with the combined basis.

**Loops.** Injectivity of `loopVertex` needs `ZMod` casts of integers in [−m+1, m] to be distinct.
For the holonomy, only the bottom and top sides have horizontal edges. Exactly one edge, on the top
side, is negative. Define the phases side by side so that ζ and η cancel visibly.

**Growth.**
- `hasSum_cfc_unitary`: uniform convergence of the Fourier series (`hasSum_fourier_series_of_summable`),
  then continuity of `cfcHom`.
- `cutoff_resolvent_bound`: prove the scalar inequality on the circle, then use `cfc_mono` on g*g.
- `hsSq_comm_cfc_cutoff_le`: induction for [X, R^k], then pass the norm through the series. This needs
  lower semicontinuity of `hsSq`, which is immediate from the supremum definition.
- `diag_lower_bound`: the most computational step. First prove formulas for U^k e_{p,q} and V^k e_{p,q},
  including U^L e = ±e.

## 7. Risks

1. **CFC elaboration** on `TorusSpace →L[ℂ] TorusSpace`: instance search and `cfc` junk values when a
   continuity or normality side goal fails.
2. **Coercions** between `unitary`, its `zpow`, and the underlying operator in the Fourier lemmas.
3. **Huge numerals:** `mj j` is a tower. Keep it opaque (`irreducible_def` if needed) so that `decide`
   or `whnf` never evaluates it.
4. **Upstreaming:** if Mathlib gains Schatten classes, replace §0 with bridging lemmas.

## 8. Completion criterion

`#print axioms theorem_1_1a`, `theorem_1_1a_iff`, `exists_extension` and `theorem_1_1b` should list
only `propext`, `Classical.choice` and `Quot.sound`.
