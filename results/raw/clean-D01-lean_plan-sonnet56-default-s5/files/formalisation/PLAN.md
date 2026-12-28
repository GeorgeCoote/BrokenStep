# Lean 4 formalisation plan for Theorem 1.1

Lean statements are in [`NormalDilation.lean`](NormalDilation.lean) (Lean/Mathlib v4.37.1).

## 1. Status

* The file elaborates. The only warnings are the 54 declarations that use `sorry`.
* It declares **no axioms**. Nothing from the paper is assumed; every gap is a visible `sorry`.
* `theorem_1_1_a` is derived from `lower_bound`, `exists_normal_model` and
  `compression_dilation`. `theorem_1_1_b` is derived from `lower_bound` and the `Tex_*` /
  `frameErrors_not_summable` statements. So these pieces fit together, but the results are
  not yet proved (`#print axioms` still shows `sorryAx`).
* `blockDiag` is fully constructed. No definition contains a `sorry` (one instance,
  `SeparableSpace Hex`, is a proposition still to be proved).

## 2. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| `‖·‖₂²`, `‖·‖₁` | `ℝ≥0∞`-valued suprema over finite **Bessel** families (`hsSq`, `traceNorm`) | Basis-free and total (`∞` off the class). Compressing a Bessel family to a block leaves it Bessel, which makes the block lemmas easy. `hsSq_eq_tsum` and `traceNorm_eq_tsum_abs` state that these are the textbook norms. |
| `𝔡(A,B)` | `ℝ≥0∞`-valued `⨅` | No junk value from `sInf` on `ℝ`; `∑' j` needs no side conditions. |
| Blocks | arbitrary finite-dimensional `E j`, `H = lp E 2`, `j : ℕ` | The torus blocks are used directly. Finitely many blocks are covered by zero spaces. |
| `T ⊕ S` | `opSum` on `WithLp 2 (H × K)` | Uses Mathlib's inner product on `L²` products. |
| "All `K`, `S`, `M`" | structure `Dilation H` (`K : Type`, separable) | Lets (1.4) be written as `⨅ d, d.defect T`. The lower bound is stated for every `K`, in any universe. |
| `f ∈ C^∞(𝕋)` | `f z = expNegInvGlue (z.im - 1/2)` | Explicit; smoothness comes from Mathlib. |
| `f(U)`, `f(V)` | Mathlib's continuous functional calculus | |
| Loops | `loop m r : ZMod (4(2r+1)) → Torus m` | Cyclic indexing matches the cycle lemma. |

### Axioms
You allowed axioms for standard literature results. I recommend using none. The missing
background (M1, M3) is elementary for the definitions above, and one false `axiom` would
silently invalidate everything. If M1/M3 must be postponed, their `sorry`s already isolate them.

## 3. Departures from the paper's proof

1. **No joint spectral measure (Lemma 2.1(i)).** Mathlib has no Borel functional calculus.
   Replace the projections `E(Q_k)` by `E_k = h_k(M)`, where `M = C + iD` and `(h_k)` is a
   continuous partition of unity on `σ(M)` with supports of diameter `≤ δ`. Put
   `T_k = J* E_k J` and `ψ_{k,l} = √T_k e_l`. Then:
   * `Σ_{k,l} |⟨u, ψ_{k,l}⟩|² = Σ_k ⟨E_k Ju, Ju⟩ = ‖u‖²`;
   * `Σ_l ‖(A − x_k) ψ_{k,l}‖² = Σ_l ‖√E_k J (A − x_k) e_l‖²` (by `‖X‖₂ = ‖X*‖₂`);
   * `J(A − x_k) = (JA − CJ) + (C − x_k)J`, so Minkowski in `ℓ²` gives
     `cost_A^{1/2} ≤ ‖CJ − JA‖₂ + δ (dim H)^{1/2}`. Likewise for `B`. Let `δ → 0`.

   This merges the paper's special and general cases
   (`frame_of_positive_resolution`, `exists_fine_resolution`).
2. **Abstract compression lemma.** (3.4), the norm estimate, `[S*,S] ∈ S₁` and compactness
   are one statement about an isometry `J` and a normal `M₀` (`compression_dilation`).
3. **Cycle lemma.** The operator `R` of Lemma 4.2 becomes `frustrated_cycle`, a statement about
   sequences on `ZMod l`. The geometry is isolated in `loop_phases`.
4. **Index shift.** Lean's `j = 0, 1, …` is the paper's `j + 1`.

## 4. Modules, in dependency order

```
M1 Ideals ─┬─> M2 Frames ──┐
           ├─> M3 Block ───┴─> M4 Theorem 1.1(a) ──┐
           └─> M5 Torus ─────> M6 Prop 5.1 ────────┴─> M7 Theorem 1.1(b)
                M2 ─────────────^
```

Sizes are rough guesses in lines of Lean proof.

### M1. Hilbert–Schmidt and trace norms (250–400)
* First prove `hsSq X = ∑' i, ‖X (b i)‖ₑ²`. Bessel `≤` basis sum is Parseval applied to `X*`.
  Without completeness, work on finite-dimensional subspaces.
* Adjoint invariance, ideal inequalities and the parallelogram law follow.
* `traceNorm_adjoint_comp_le` is Cauchy–Schwarz. `traceNorm_add_le` is immediate.
* `traceNorm_eq_tsum_abs` needs a polar decomposition argument. It is a faithfulness check
  only; no later proof uses it.

### M2. Frame errors (250–350)
* `frameError_ne_top`: an orthonormal basis is a Parseval frame.
* `frameError_smul`: rescale labels; treat `c = 0` separately.
* `exists_clamped_frame`: near-infimum choice, then clamp. Use
  `‖(A − clamp x)ψ‖ ≤ ‖(A − x)ψ‖` (diagonalise `A`).
* `lemma_2_1_ii`: coordinate computation. `lemma_2_1_i`: see §3.1, plus reindexing
  `κ × Fin d ≃ Fin n`.

### M3. Block diagonal operators (250–350)
* `hsSq_blockDiag`, `tsum_hsSq_comp_single`: glue Hilbert bases of the blocks.
* `traceNorm_blockDiag_le`: compress the Bessel families to each block.
* `isCompactOperator_blockDiag`: forward via norm limits of finite-rank truncations; converse
  via orthogonal images of unit vectors.

### M4. Theorem 1.1(a) (300–450)
| Statement | Paper | Notes |
|---|---|---|
| `lower_bound` | §3 | `lemma_2_1_i` with `J = J_j`, `C = Re M`, `D = Im M`; then `tsum_hsSq_comp_single`. If `E ∉ S₂` there is nothing to prove. |
| `exists_normal_model` | (3.1)–(3.3) | errors `δ 2^{-j}` via `ENNReal.exists_pos_sum_of_countable`; `lemma_2_1_ii` blockwise. |
| `compression_dilation` | (3.4) and after | `K = (range J)ᗮ`; the unitary `H ⊕ K ≃ K₀`. |
| `theorem_1_1_a` | | assembly **written** |

### M5. Signed shifts (350–500)
* `lemma_4_1_*`: `[U,V]` has rank two.
* `loop_injective`, `loop_disjoint`: case analysis on the four sides, then lift from `ℤ` to
  `ZMod (8m)` using `|coordinate| ≤ m`. This is fiddly.
* `loop_phases`: the hardest combinatorial step (wrap-around, `ZMod.val`).
* `frustrated_cycle`: telescope `v(i+l) = ∏θ · v(i) + errors`, then Cauchy–Schwarz.
* `lemma_4_2`: reindex the edge sum and use disjointness of the loops.
* `trace_weight`: compare the odd harmonic sum with `log`.

### M6. Proposition 5.1 (350–500)
| Statement | Notes |
|---|---|
| `summable_fourier_fT`, `_gT` | three integrations by parts give `O(|k|⁻³)`. Check early what Mathlib supplies. |
| `g0_pos` | `f(i) > 0` and continuity. |
| `scalar_bound` | elementary. |
| `hsSq_comm_cfc_le` | `f(R) = ∑' k, c_k R^k` (uniform convergence plus `cfc` continuity), then the commutator of `R^k`. |
| `trace_le_frameError` | `tr Y = ∑ ⟨ψ_ν, Y ψ_ν⟩` for Parseval frames. |
| `testOp_le` | `scalar_bound` through `cfc`, then `lemma_4_2` at `F u`; clamp `x, y`. |
| `hsSq_K_le`, `diag_FFstar_ge` | Steps 2 and 3. |
| `trace_testOp_ge`, `prop_5_1` | assembly; `c = g0²/256`. |

### M7. Compact example (100–150)
`block_norm_le`, compactness (M3), almost normality (M3, `lemma_4_1_trace`, (1.1)), and
non-summability (`frameError_smul`, `prop_5_1`). Never let `simp` or `decide` evaluate
`mj j = 2^8^(j+1)`.

## 5. Order of work

1. **Risk first:** `exists_fine_resolution` + `lemma_2_1_i`, `loop_phases`, and
   `hsSq_comm_cfc_le` with the Fourier decay.
2. M1, then M3.
3. M4, which completes part (a).
4. M5, M6, M7.

Split the file into one module per section once a lake project is set up. M5 is nearly
independent of M2–M4 and can be done in parallel.

## 6. Checks already made

* **Loop definitions** (`#eval` on the Lean definitions, `m = 1, 2, 3, 6`): vertices are
  distinct within and across loops, steps are unit steps, and each loop crosses an odd number
  of negative edges.
* **Numerics** (Python re-implementation, `m = 1, 2, 3`): `‖[U,V]‖₂² = 8`;
  `‖[A,B]‖₁ = 4`; the trace bound for `W`; Lemma 4.2 at sampled phases; (5.1) at sampled
  labels; the `K₁, K₂` bounds; `diag FF* ≥ g0²/4`; the final lower bound on `tr Y`.
  These are spot checks, not proofs. `g0 ≈ 0.00226`, `Nf ≈ 0.356` for this `f`.
* **The paper:** I read the argument for Theorem 1.1 step by step and found no gap or error.
  One redundancy: in the compactness step, `ε_j → 0` is not needed, since (3.2) already gives
  `‖C_j + iD_j‖ → 0`.

## 7. Out of scope

Example 6.1 is not used in the proof of Theorem 1.1. The historical claim about Voiculescu's
problem in the introduction is not formalised beyond `theorem_1_1_b`.
