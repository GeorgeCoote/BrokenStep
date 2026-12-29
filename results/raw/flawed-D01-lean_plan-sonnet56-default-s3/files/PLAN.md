# Lean 4 formalisation plan for Theorem 1.1

All statements are in [`NormalDilation.lean`](NormalDilation.lean).
Check it with `cd ~/mathlib_env && lake env lean <absolute path>/NormalDilation.lean`.

## 0. Status

- The file elaborates with no errors (Lean/Mathlib v4.37.1).
- It declares **no axioms**. Everything outside Mathlib that is needed looks cheap enough to prove.
- 60 declarations still contain `sorry`. These are unproved, so some statements may need adjusting.
- Proved *from those intermediates*: `upper_bound`, `theorem_1_1a`, `theorem_1_1a_iff`, `theorem_1_1b`.
  So the pieces fit together at the top level. `#print axioms` shows `sorryAx` plus the standard three.
- Also proved: `frameError_nonneg` and `padded_frame` (see §1).
- Lemmas 4.1 and 4.2 were checked numerically for m = 1, 2, 3 (4.2 on sampled phases).

## 1. A gap in the paper: estimate (3.2)

The paper claims `‖C_j‖ ≤ ‖J_j A_j‖ + ‖C_j J_j − J_j A_j‖` "as `J_j` is an isometry". This is false
in general. `J_j : H_j → ℂ^{n_j}` is not surjective, so `C_j J_j` does not control `C_j`.

For example, append the vector `ψ = 0` with label `R` to a frame. It is still a Parseval frame with
the same cost, but `‖C_j‖ ≥ |R|` (`padded_frame` proves the first two facts). So the frames chosen
in the paper need not give a bounded `C = ⊕ C_j`.

**Repair** (`exists_frame_bounded_labels`): replace each label by the nearest point of
`[−‖A_j‖, ‖A_j‖]`. Since `A_j` is self-adjoint, this does not increase `‖(A_j − x)ψ‖`. Then
`‖C_j‖ ≤ ‖A_j‖`, which gives both boundedness and compactness directly. The theorem is unaffected.

I found no other gap on reading through the proof.

## 2. Design decisions

| Topic | Paper | Formalisation | Reason |
|---|---|---|---|
| `‖X‖₂²`, `‖X‖₁` | Schatten classes | suprema over finite orthonormal families, valued in `ℝ≥0∞` | Not in Mathlib. No basis choice, and `∞` means "not in the class". |
| Lemma 2.1(i) | joint spectral measure | `φ_k(M)` by continuous functional calculus, `∑ φ_k² = 1` | Mathlib has no spectral measure. |
| Blocks `H_j` | abstract finite dim. | `EuclideanSpace ℂ (κ j)`, `H = lp … 2` | Loses no generality and can use `lp.mapCLM`. |
| (3.4) | inline | abstract lemma `compression` | Separates operator algebra from frames. |
| `f` | some smooth bump | `Real.smoothTransition (2·Im z − 1)` | Explicit and already smooth. |
| `‖[A_L,B_L]‖₁ ≤ 4` | singular values | explicit sum of 8 rank-one operators | No SVD needed, and it sums over blocks. |
| Indices | `L = 8m`, `j ≥ 1` | parameter `m`, `j` from 0 | `λ_j = 2^-(j+1)`, `m_j = 2^(8^(j+1))`. |

Mathlib's `⟪x, y⟫` is conjugate linear in `x`, so the paper's `⟨u, ψ⟩` is `⟪ψ, u⟫`.

## 3. Key definitions

```lean
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → E) (_ : Orthonormal ℂ v), ∑ i, ‖X (v i)‖ₑ ^ 2

def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → E) (w : Fin n → F) (_ : Orthonormal ℂ v) (_ : Orthonormal ℂ w),
    ∑ i, ‖⟪w i, X (v i)⟫_ℂ‖ₑ

def AlmostNormal (T : E →L[ℂ] E) : Prop := traceNorm (adjoint T ∘L T - T ∘L adjoint T) ≠ ⊤

def IsParseval (ψ : Fin N → E) : Prop := ∀ u : E, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost (A B : E →L[ℂ] E) (ψ : Fin N → E) (x y : Fin N → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

def frameError (A B : E →L[ℂ] E) : ℝ :=
  sInf {c | ∃ N ψ x y, IsParseval (N := N) ψ ∧ frameCost A B ψ x y = c}
```

Also: `BlockData` (the `A_j, B_j` with `T` bounded), `BlockData.total = ∑' j, ofReal (𝔡_j)`,
`oplus T S`, `blockOp`, and `dilationCost` (the infimum in (1.4)).

Two checks that the definitions match the paper are stated and should be proved early:
`traceNorm_eq_hsSq_sqrt_abs` (it is `Tr|X|`) and `example_6_1` (`𝔡 = 2` for the 2×2 pair).

## 4. Main results

```lean
theorem theorem_1_1a (D : BlockData) :
    D.total ≤ dilationCost D ∧ dilationCost D ≤ 2 * D.total

theorem theorem_1_1a_iff (D : BlockData) :
    (∃ K …, ∃ S M, IsStarNormal M ∧ hsSq (oplus D.T S - M) ≠ ⊤) ↔ D.total ≠ ⊤

theorem upper_bound (D : BlockData) (h : D.total ≠ ⊤) (hε : ε ≠ 0) :
    ∃ K …, ∃ S M, IsStarNormal M ∧ hsSq (oplus D.T S - M) ≤ 2 * D.total + ε ∧ AlmostNormal S ∧
      (IsCompactOperator D.T → IsCompactOperator S ∧ IsCompactOperator M)

theorem theorem_1_1b :
    ∃ H …, ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ K …, ∀ S M, IsStarNormal M → hsSq (oplus T S - M) = ⊤
```

## 5. Work packages

```
WP0 Schatten ─┬─ WP1 Frames ──┬─ WP3 Part (a) ───────────┐
              ├─ WP2 Blocks ──┘                          ├─ WP6 Part (b)
              └─ WP4 Torus ──── WP5 Log growth ──────────┘
```

Line counts are rough guesses.

### WP0. Hilbert–Schmidt and trace norm (~300 lines)

1. `hsSq_eq_tsum`: Parseval in both directions, using `HilbertBasis`. Do this first.
2. `hsSq_adjoint`: swap the double sum `∑ᵢ∑ₖ |⟪c k, X (b i)⟫|²`.
3. `hsSq_comp_left/right`, `hsSq_parallelogram`, `hsSq_add_I_smul` follow from 1 and 2.
4. `traceNorm_sub_le`, `traceNorm_sq_comp_le`, `traceNorm_le_of_hasSum`: Cauchy–Schwarz and Bessel.

This package is self-contained and could later go to Mathlib.

### WP1. Frames and Lemma 2.1 (~300 lines)

- `frameError_smul`, `exists_frame_bounded_labels`, `norm_analysis`, `lemma_2_1_ii` are direct.
- `exists_sq_partition`: take a finite cover of `s` by δ-balls and a `PartitionOfUnity`
  subordinate to it, then take square roots.
- `lemma_2_1_i`: this argument replaces the paper's, so here it is in full.
  - Put `M = C + iD`, `P_k = φ_k(M)`, `z_k = x_k + i y_k`, `F = CJ − JA`, `G = DJ − JB`.
  - Let `v_{kl}` be an orthonormal basis of `V_k = P_k (J E)`, and set `ψ_{kl} = J* P_k v_{kl}`.
  - *Parseval:* `∑_{k,l} |⟪ψ_{kl}, u⟫|² = ∑_k ‖P_k J u‖² = ‖u‖²`.
  - *Identity:* `(x_k − A) ψ_{kl} = F* P_k v_{kl} + J* (x_k − C) P_k v_{kl}`.
  - *Main term:* `∑_{k,l} ‖F* P_k v_{kl}‖² ≤ ∑_k ‖P_k F‖₂² = ‖F‖₂²`. Similarly for `G`.
  - *Error term:* `∑_l ‖J* (x_k − C) P_k v_{kl}‖² ≤ ‖(x_k − C) P_k J‖₂² ≤ δ² ‖P_k J‖₂²`.
    The sum over `k` is at most `δ² dim E`. Keep the `J*` here: without it the bound grows
    with the number of pieces.
  - Apply the triangle inequality in ℓ² and let `δ → 0`.

### WP2. Block operators (~200 lines)

`blockOp` apply, composition, subtraction and adjoint lemmas; `hsSq_blockOp`;
`tsum_hsSq_single_le`; both compactness lemmas (norm limit of finite rank, and conversely an
orthogonal sequence argument); separability of `D.Space`.

### WP3. Part (a) (~300 lines)

- `lower_bound`: apply `lemma_2_1_i` to `J_j = inl ∘ single j`, with `C, D` the real and imaginary
  parts of `M`. Then use `tsum_hsSq_single_le` and `hsSq_add_I_smul`.
- `exists_intertwiner`: choose frames with error `𝔡_j + ε 2^-j / 4` and clamped labels. Let
  `J = blockOp (analysis ψ_j)` and `M₀ = blockOp (diagOp (x_j + i y_j))`. Then
  `M₀J − JT = F + iG` and `M₀*J − JT* = F − iG`; finish with `hsSq_parallelogram` and `hsSq_blockOp`.
- `compression`: `K' = (range J)ᗮ`, the unitary `W(u,v) = Ju + v`, `S` = compression of `M₀`,
  `M = W* M₀ W`. The first column is controlled by `M₀J − JT`. The adjoint of the top right entry
  is controlled by `M₀*J − JT*`. Normality of `M₀` gives
  `[S*,S] = (QM₀P)(QM₀P)* − (QM₀*P)(QM₀*P)*`.

### WP4. Torus and Lemmas 4.1, 4.2 (~400 lines)

- Basic facts on `U, V, A_L, B_L`, then `lemma_4_1_hs` and `commutator_decomposition`.
  `lemma_4_1_trace` follows from the latter.
- `vert_injective`: casework on the four sides after lifting to `ℤ` (all coordinates lie in
  `[−m+1, m]`). Probably the most tedious step.
- `holonomy`: split the product into four sides. Only the top side crosses the string of signs.
- `cycle_gap`: iterate `R`, show `R^ℓ = −1`, telescope `2v`.
- `sum_loop_energy_le`: inject (loop, step) into (vertex, horizontal or vertical) edges.
- `lemma_4_2` = `cycle_gap` + `holonomy` + `sum_loop_energy_le`.
- `sum_weight_ge`: compare with the harmonic-type sum `∑ 1/(2r+1)`.

### WP5. Proposition 5.1 (~400 lines)

- `trace_le_frameError`: `∑_ν ⟪ψ_ν, Y ψ_ν⟫ = Tr Y`.
- `summable_mul_coeff_f`: integrate by parts three times (`fourierCoeffOn_of_hasDerivAt`) to get
  `|c_k| ≤ C/|k|³`. Same for `f²`.
- `spectral_bound`: `scalar_bound` plus monotonicity of the functional calculus.
- `commutator_bound`: show `f(R) = ∑ c_k R^k` in norm, then expand `[X, R^k]`.
- `diag_FFstar_ge`: use `U^{8m} e_{p,q} = ±e_{p,q}`, `V^{8m} = 1`, and the row/column orthogonality.
- Then `YL_admissible` → `trace_YL_ge` → `prop_5_1`.

### WP6. Part (b) (~120 lines)

- `example_compact`: block norms are at most `2 λ_j`.
- `example_almostNormal`: glue `commutator_decomposition` over `ℕ × Fin 8` with `lp.single`,
  then apply `traceNorm_le_of_hasSum`.
- `example_total`: `frameError_smul` and `prop_5_1` show the terms tend to infinity.

## 6. Suggested order

1. WP0 items 1–2, then `example_6_1`, to test the definitions.
2. `lemma_2_1_i`, the one place where the proof differs from the paper.
3. The rest of part (a): WP1–WP3.
4. WP4 and WP5, which are independent of part (a) apart from WP0.
5. WP6.

## 7. Practical cautions

- `msize j = 2^(8^(j+1))` is astronomically large. Keep it from being evaluated (no `decide`;
  make it `irreducible` if elaboration slows).
- Name instances obtained from existentials. Using `‹_›` for them caused a timeout in `upper_bound`.
- Keep universes explicit in statements that return a new Hilbert space, as in `compression`.
- The file is one module for now. Split it along the work packages once proofs start.

Out of scope: the second half of Example 6.1, which is not part of Theorem 1.1.
