# Formalisation plan for Theorem 1.1

Lean statements are in [`Dilation.lean`](Dilation.lean). Check with

    cd ~/mathlib_env && lake env lean <absolute path>/Dilation.lean

**Status.** The file compiles (Lean/Mathlib 4.37.1) with 48 `sorry`s and 2 axioms. It is a
blueprint, not a proof. The headline theorems (`theorem_1_1a_bounds`, `_extra`, `_iff`,
`theorem_1_1b`) are derived in Lean from the intermediate statements, so those statements
are sufficient. Their truth rests on review of the mathematics, except where noted in §6.

## 1. A gap in the paper: estimate (3.2)

The paper claims `‖C_j‖ ≤ ‖J_j A_j‖ + ‖C_j J_j − J_j A_j‖` "as `J_j` is an isometry".
This is false. The right side only controls `C_j` on the range of `J_j`, and `C_j` is a
diagonal operator on the larger space `ℂ^{n_j}`. A frame vector equal to `0` (or very small)
can carry an arbitrarily large label. `labels_unbounded` proves this in Lean, without `sorry`.
So, as written, `⊕ C_j` need not be bounded, and boundedness of `M₀` and compactness of
`S, M` are not established.

**Repair** (`exists_frame_bounded_labels`): replace each label `x_ν` by its nearest point in
`[−‖A‖, ‖A‖]`, and likewise `y_ν`. The spectrum of `A` lies in that interval, so
`‖(A − x')ψ‖ ≤ ‖(A − x)ψ‖` and the cost does not increase. Then `‖C_j‖ ≤ ‖A_j‖` directly,
which also gives `‖C_j‖ → 0` when `T` is compact. Theorem 1.1 stands as stated, and (3.2)
is no longer needed. The paper uses the same clamping idea in §5.

I found no other error that affects Theorem 1.1. Example 6.1 is not part of it and is
not formalised.

## 2. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| `‖X‖₂²` | `ℝ≥0∞` sum over a chosen Hilbert basis | Mathlib has no Hilbert–Schmidt class. `∞` matches the paper's convention. |
| `‖X‖₁` | `∑ ⟨e_i, CFC.abs X e_i⟩` | This is the paper's `Tr|X|`. |
| `𝔡(A,B)` | real `⨅` over `LFrame H` | Nonempty and bounded below in finite dimension. |
| `∑_j 𝔡` | `ℝ≥0∞` `tsum`, `j : ℕ` | Zero-dimensional blocks cover finite sums. |
| `⊕ H_j`, `⊕ T_j` | `lp E 2`, `lp.mapCLM` (`dsum`) | Already in Mathlib. |
| `H ⊕ K` | `WithLp 2 (H × K)` (`opSum`) | Hilbert direct sum. |
| "infimum over `K, S, M`" | structure `Ext`, then `defect = ⨅` | `K : Type`, separable. The lower bound holds for any `K`. |
| Spectral measure in Lemma 2.1(i) | not used, see §3 | Mathlib has no projection-valued measures. |
| Inner product | `⟨u,v⟩_paper = ⟪v,u⟫_ℂ` | Mathlib is linear in the second slot. |

**Axioms** (standard, Reed–Simon I, after Thm. VI.19): the triangle inequality
`traceNorm_add_le` and `traceNorm_adjoint`. Both could later be proved from a polar
decomposition. They are used only for almost normality: of `S` in (a), of `T` in (b), and in
Lemma 4.1. The bounds (1.4) and the non-existence of `S, M` do not need them. No result of
the paper is assumed.

## 3. Changes to the paper's proofs

**Lemma 2.1(i).** Instead of the joint spectral measure, apply the continuous functional
calculus to the normal operator `M = C + iD`.
1. Take continuous `g_k` with `∑ g_k² = 1` on `σ(M)`, where `g_k` is supported within `δ` of
   `z_k` (`exists_sq_partition`).
2. Let `(v_kl)_l` be an orthonormal basis of `range(g_k(M) J)` and set `ψ_kl = J† g_k(M) v_kl`,
   with labels `re z_k`, `im z_k`.
3. Parseval: `∑_l |⟨u,ψ_kl⟩|² = ‖g_k(M) J u‖²`, and these sum to `‖u‖²`.
4. With `X_k = g_k(M) J (A − x_k)`, the range of `X_k` lies in that of `g_k(M) J`, so
   `∑_l ‖(A − x_k)ψ_kl‖² = ‖X_k‖₂²`.
5. Write `X_k u = g_k(M)(JA − CJ)u + g_k(M)(C − x_k)Ju`. Minkowski in `ℓ²_k` gives
   `∑_k ‖X_k u‖² ≤ (‖(CJ − JA)u‖ + δ‖u‖)²`. Then let `δ → 0`.

This handles the general case in one pass, with no separate finite-spectrum case.

**§3.** The compression step is isolated as `exists_ext_of_intertwiner`: from any isometry `J`
and normal `M₀` it produces `K, S, M`, the error bound, almost normality and compactness.
The blocks only enter in `exists_block_intertwiner`.

**§4.** The holonomy argument is split into a purely scalar `cycle_inequality` on `ZMod ℓ`
and the geometry of the loops (`loop_injective`, `loop_disjoint`, `loop_step`,
`prod_edgePhase`).

**§5.** `f(z) = smoothTransition(im z − 1/2)` is an explicit choice of the paper's `f`.

## 4. Work packages, in order

Difficulty: E = routine, M = some care, H = main effort.

| # | Package | Statements | Method | Diff. |
|---|---|---|---|---|
| 1 | Hilbert–Schmidt calculus | `hsNormSq_eq_tsum`, `_adjoint`, `traceNorm_mul_adjoint` | Parseval (`HilbertBasis.tsum_inner_mul_inner`), swap `ℝ≥0∞` sums. Also add ideal bounds `‖AXB‖₂ ≤ ‖A‖‖X‖₂‖B‖` and `‖X+Y‖₂`. | M |
| 2 | Frames | `frameError_smul`, `exists_frame_bounded_labels`, `hsNormSq_analysis` | Eigenbasis of `A` for clamping. | E |
| 3 | Lemma 2.1(i) | `exists_sq_partition`, `exists_frame_of_intertwiner`, `frameError_le` | §3. Hat functions on a finite `δ`-net, normalised, square root. | M/H |
| 4 | Direct sums | `hsNormSq_eq_tsum_blocks`, `traceNorm_dsum`, `isCompactOperator_dsum_iff`, separability | Collected Hilbert basis of `lp`. `CFC.abs` commutes with `dsum`. Compactness: norm limit of finite-rank truncations (`isCompactOperator_of_tendsto`); conversely use orthogonal unit vectors. | **H** |
| 5 | Theorem (a) | `lower_bound`, `exists_block_intertwiner`, `exists_ext_of_intertwiner` | Paper §3 with the repair. `2^{-j}` becomes `2^{-(j+1)}` for `j : ℕ`. The unitary `H ⊕ range(1−JJ†) ≃ K₀` is the fiddly part. | **H** |
| 6 | Torus, Lemma 4.1 | unitarity, norms, `comm_UV`, `comm_AB` | Basis computations; `[U,V]` has rank 2. | M |
| 7 | Loops, Lemma 4.2 | `loop_*`, `prod_edgePhase`, `cycle_inequality`, `weight_le`, `sum_weight_ge` | Case split on the four sides, `ZMod.val` and `omega`. `AntitoneOn.integral_le_sum` for (4.3). | M/H |
| 8 | Fourier facts | `summable_Nf`, `summable_g`, `g0_pos`, `hsNormSq_comm_cutoff_le` | `fourierCoeffOn_of_hasDerivAt` three times gives `O(k⁻³)`. `hasSum_fourier_series_of_summable`, then continuity of the functional calculus. | M |
| 9 | Prop. 5.1 | `trace_le_frameError`, `cutoff_scalar_bound`, `norm_cutoff_bound`, `YL_le`, `diag_FL_ge`, `frameError_torus_explicit`, `prop_5_1` | `LinearMap.trace_eq_sum_inner`, `norm_cfc_le`. `diag_FL_ge` is the delicate one: `U^{8m} = ±1` on each row. | **H** |
| 10 | §6 | `tendsto_block_norm`, `block_bounded`, `Tex_almostNormal`, `totalError_Tex` | `c·4^{-(j+1)}·8^{j+1}·log 2 → ∞`. Never evaluate `2^(8^(j+1))`. | E |

```
1 ─┬─> 3 ──> 5(lower) ──> (a)
2 ─┘         5(upper) ──> (a)
4 ───────────^      └───> (b)
6 ──> 7 ──> 9 ──> 10 ───> (b)
      8 ────^
```

Packages 1, 2, 6, 7 and 8 can proceed independently. A sensible first milestone is (a)'s
lower bound (1, 3, part of 4), because both (a) and (b) depend on it.

When done, split the file into `Schatten`, `FrameError`, `DirectSum`, `Dilation`, `Torus`,
`LogGrowth`, `Example`, and check that `#print axioms` shows only the standard three plus
the two above.

## 5. Risks and fallbacks

- **Instances on `lp` and `WithLp`.** `CFC.abs` and `star` on these operator algebras may be
  slow to elaborate. Keep definitions such as `U` and `dsum` opaque behind API lemmas.
- **Package 4, trace norm.** If `CFC.abs (dsum X) = dsum (abs ∘ X)` is awkward, prove it by
  uniqueness of positive square roots.
- **Package 8.** In finite dimensions one could replace `N_f` by a Lipschitz constant of `f`
  (compare matrix entries in an eigenbasis of `R`). This avoids commutator series, but
  `summable_g` is still needed for Step 3.

## 6. What has been checked

- Proved outright: `labels_unbounded` and a few small facts (nonnegativity of the cost and
  frame error, self-adjointness of `A_L`, `B_L` and the blocks).
- Proved from statements that are still `sorry`: the four headline theorems, `Tex_compact`
  and `Tex_no_dilation`.
- The loop step condition, the `−1` holonomy (by parity of signed crossings) and
  vertex-disjointness were evaluated with `#eval` for `m = 1..12`, on a copy of `loopPt`.
- Numerically (a NumPy transcription, `m = 1, 2, 3`, sampled `ζ, η`): Lemma 4.2,
  `‖[U,V]‖₂² = 8`, `‖[U,V]‖₁ = 4`, `‖[A,B]‖₁ = 4` (so `≤ 4` holds) and (4.3).
