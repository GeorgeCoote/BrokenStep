# Formalisation plan: Theorem 1.1 (normal dilations modulo Hilbert–Schmidt)

Source: `paper.pdf` (Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class).
Skeleton: `NormalDilation.lean` (Lean 4.37.1, Mathlib as installed in `~/mathlib_env`).

Status of the skeleton: it **typechecks** with `lake env lean`. There are no errors. There are
21 declarations with `sorry` (proof targets) and 8 `axiom`s (literature inputs, listed in §3).
Nothing from the paper is assumed as an axiom.

---

## 1. What Theorem 1.1 says

Let `A_j, B_j` be self-adjoint on finite-dimensional `H_j`, and `T = ⊕_j (A_j + iB_j)` bounded on `H = ⊕_j H_j`.

**(a)** `Σ_j d(A_j,B_j) ≤ inf_{K,S,M} ‖T ⊕ S − M‖₂² ≤ 2 Σ_j d(A_j,B_j)`, where `S` is bounded on `K`
and `M` is bounded normal on `H ⊕ K`. Hence an HS normal dilation exists iff `Σ_j d < ∞`.
If `T` is compact, `S, M` can be compact. If `Σ_j d < ∞`, `S` can be almost normal.

**(b)** There is a compact `T` with `[T*,T] ∈ S₁` and no HS normal dilation.

Proof chain (paper section → Lean):

| Paper | Content | Lean name (in `NormalDilation.lean`) | Status |
|---|---|---|---|
| §1 (1.1) | `[T*,T] = 2i[A,B]` | `comm_star_eq` | sorry (algebra) |
| §1 (1.2) | frame error `d(A,B)` | `frameError`, `IsParsevalFrame` | definition |
| §1 (1.3) | `d(λA,λB) = λ² d(A,B)` | `frameError_smul` | sorry |
| Lemma 2.1(i) | intertwiner ⇒ frame-error upper bound | `frameError_le_of_intertwiner` | sorry (uses `joint_spectral_approx`) |
| Lemma 2.1(ii) | Parseval frame ⇔ isometry + diagonal | `frame_sum_eq_hs` | sorry |
| §3 label clipping | labels may be taken in `[-‖A‖,‖A‖]` | `frameError_clip_labels` | sorry |
| §3 normal `M = C+iD` | `C,D` commuting self-adjoint | `normal_decomp` | sorry |
| §3 (3.4) | dilation construction, parallelogram law | `dilation_from_intertwiner` | sorry |
| Thm 1.1(a) | two-sided bound + extras | `thm_1_1_a` | sorry |
| §4 (4.1)–(4.2) | signed shifts `U, V`, weight `W_L` | `opU`, `opV`, `loopSet`, `loopProj`, `weightW` | definitions |
| Lemma 4.1 | `‖[U,V]‖₂² = 8`, `‖[A_L,B_L]‖₁ ≤ 4` | `lemma_4_1_hs`, `lemma_4_1_tr` | sorry |
| (4.3) | `Tr W_L = Σ 4/ℓ_r ≥ ½ log(L/4)` | `trace_weightW`, `lemma_4_3_trace` | sorry |
| Lemma 4.2 | `‖(U−ζ)u‖²+‖(V−η)u‖² ≥ ⟨W_L u,u⟩` | `lemma_4_2` | sorry (needs loop-sign fact) |
| §5 (5.1) | test operator `Tr Y ≤ d` | `trace_le_frameError` | sorry |
| §5 (5.2) | `Y_L` | `testY` | definition |
| §5 Step 2 | `‖[X,f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` | `commutator_fn_bound` | sorry |
| §5 Step 3 | `Tr(F*WF) ≥ (g₀²/4) Tr W` for large L | `step3_trace_lower_bound` | sorry |
| Prop 5.1 | `d(A_L,B_L) ≥ c log L − C₀` | `prop_5_1` | sorry |
| Thm 1.1(b) | compact counterexample | `thm_1_1_b` | sorry |
| Ex. 6.1 | `d(A,B)=2`; iff `Σλ²<∞` | `example_6_1_frameError`, `example_6_1` | sorry |

---

## 2. Design decisions (what the Lean objects mean)

1. **Universe.** Everything lives in `Type`. Separability is never used, so it is dropped.
2. **Schatten norms by variational formulas.** `hsNormSq X` is the supremum of `Σ‖X eᵢ‖²`
   over finite orthonormal families, and `traceNorm X` is the supremum of `Σ|⟨X eᵢ,fᵢ⟩|` over
   pairs of finite orthonormal families. Both live in `ℝ≥0∞`, so `IsHS` and `IsTraceClass`
   are finiteness. This avoids choosing bases, and the value `∞` is handled for free.
   Mathlib has no Schatten classes, so this is the main missing infrastructure.
3. **Frame error.** `frameError` is the infimum over `n : ℕ`, `ψ : Fin n → E` Parseval,
   and real labels `x, y : Fin n → ℝ`. The paper's index set is any finite set, and `Fin n` is WLOG.
4. **Direct sums with an ambient space.** The statement quantifies over all Hilbert spaces `Ω`
   with an `OrthSplit Ω H K` (isometries `iH, iK` with orthogonal, complementary ranges).
   `dsum σ T S := iH T iH* + iK S iK*` is then `T ⊕ S` on `Ω`. Every such realisation is
   unitarily equivalent to the canonical `H ⊕ K`, so quantifying over all of them is equivalent to the
   paper's infimum over `K`. This avoids constructing `WithLp 2 (H × K)` operators.
5. **Block decomposition.** `BlockDecomp H ι Hj` is given by isometries `J_j : H_j → H` with
   orthogonal ranges that sum to `H` (`HasSum`, unconditional). `IsBlockDiag bd T Tj` means
   `T J_j = J_j T_j`. This avoids building `lp` operators.
6. **`IsHSDilation T`** is `∃` realisation with `M` normal and `T ⊕ S − M ∈ 𝒮₂`.
7. **Torus.** `HL L = EuclideanSpace ℂ (ZMod L × ZMod L)`. Residues `0..L−1` come from `ZMod.val`.
   `opU`, `opV` are built from `Matrix.toEuclideanCLM` applied to explicit 0/1-matrices.
   `loopSet r` is the lattice boundary of `[−r, r+1]²`. The projections `loopProj` are
   diagonal matrices, and `weightW L m = Σ_{r<m} (4/ℓ_r²) P_r`.
8. **Functional calculus.** `f(U) = cfc f U` (Mathlib, normal elements). `f` is a complex function
   with `ContDiff ℝ ∞`. The Fourier data is an explicit `c : ℤ → ℂ` with `IsFourierOf f c`.
9. **Trace.** On finite-dimensional spaces `trFin Y = Re Tr Y`.

---

## 3. Axioms (literature results not in Mathlib)

| Axiom | Justification |
|---|---|
| `hsNormSq_mul_le`, `hsNormSq_mul_le'` | Ideal property: `‖XY‖₂ ≤ ‖X‖‖Y‖₂`, `≤ ‖X‖₂‖Y‖` (Simon, *Trace Ideals*). |
| `traceNorm_mul_le`, `traceNorm_mul_le'` | Hölder for `𝒮₁`: `‖XY‖₁ ≤ ‖X‖‖Y‖₁`, `≤ ‖X‖₁‖Y‖`. |
| `hsNormSq_star`, `traceNorm_star` | `‖X*‖ = ‖X‖` for both norms. |
| `joint_spectral_approx` | Spectral theorem for commuting self-adjoint pairs: finite resolutions approximate both operators in norm. Used in Lemma 2.1(i). |
| `smooth_fourier_summable` | Fourier coefficients of a smooth function on the circle decay rapidly. |
| `cfc_unitary_fourier` | `f(R) = Σ_k c_k R^k` for unitary `R`, norm-convergent. Follows from uniform convergence of the Fourier series plus continuity of `cfc`. Could be proved, so it is a candidate to replace with a lemma. |
| `traceNorm_blockdiag` | Trace norm of a block-diagonal operator is the sum of the block trace norms. Used in Thm 1.1(b). |

The paper's own results are **not** axioms. The "Schatten" facts above are only needed for the
trace-class and Hölder steps. If the Schatten facts are proved, the axioms can be removed.

---

## 4. Proof plan (in order)

Each item is a sorry target. The order is the dependency order.

**Stage A: infrastructure (not in the paper).**
- A1. Prove `comm_star_eq` (algebra, `simp` + `noncomm_ring`).
- A2. Prove `frameError_smul` (substitute `λ`, use `frameError` monotonicity).
- A3. Trace-norm/HS facts via axioms (done) and the Parseval identity `Tr` on finite dimension.

**Stage B: Section 2 (finite-dim algebra).**
- B1. `frame_sum_eq_hs`. Unfold `hsNormSq` on a finite-rank operator `CJ − JA: E → ℂⁿ`. With `J u = (⟨u,ψ_ν⟩)`, the coordinate `ν` of `(CJ−JA)u` is `⟨u,(x_ν−A)ψ_ν⟩`. The ONB of `ℂⁿ` gives the sum.
- B2. `frameError_le_of_intertwiner` (Lemma 2.1(i)). The special case `C = Σ x_k E_k` is a direct frame construction. The general case uses `joint_spectral_approx` and `δ → 0` with `dim H` finite.
- B3. `frameError_clip_labels`. Clipping a label to `[−‖A‖,‖A‖]` does not increase `|t−x|` for `t ∈ σ(A)`. Use the spectral theorem for self-adjoint `A` on finite dimension.

**Stage C: Section 3, Theorem 1.1(a).**
- C1. `normal_decomp`. `C = Re M`, `D = Im M`, commuting because `M` is normal. Algebra.
- C2. `dilation_from_intertwiner` (3.4). Build `Ω = H ⊕ K` with `K = Q K₀`, `Q = 1 − JJ*`, `S = QM₀|_K`, and `M = W* M₀ W`. The identity `‖T⊕S−M‖₂² ≤ ‖F+iG‖² + ‖F−iG‖²` is by (3.4) plus the parallelogram law. Here `F+iG = M₀J − JT`.
- C3. `thm_1_1_a` lower bound: Lemma 2.1(i) applied to each `J_j` with `C = Re M`, `D = Im M`. The ranges are orthogonal, so the blocks sum.
- C4. `thm_1_1_a` upper bound: choose frames for each `d_j + δ2^{-j}`, clip labels, build `C_j, D_j`, and apply C2.
- C5. Extras: almost normal (`[S*,S]` trace class from `QM₀*J`, `QM₀J` HS) and compactness (`‖A_j‖, ‖B_j‖ → 0`).
- C6. The `↔` in `thm_1_1_a` follows from the two bounds.

**Stage D: Section 4, signed shifts.**
- D1. `lemma_4_1_hs`. `[U,V]e_{p,q} = (s(p,q+1)−s(p,q)) e_{p+1,q+1}`, which is nonzero only at `(0,0)` and `(0,L/2)`. Direct computation.
- D2. `lemma_4_1_tr`. Use `[U,V*] = −V*[U,V]V*` etc., unitary invariance of `‖·‖₁`, and `4[A,B] = Σ` of four terms.
- D3. `trace_weightW` and `lemma_4_3_trace`. `Tr(4ℓ_r⁻²P_r) = 4/ℓ_r`. Compare `Σ 1/(2r+1)` with `∫₀^m dt/(2t+1)`.
- D4. Loop-sign fact (needs its own sub-lemma). The loop `γ_r` has `∏θ_i = −1` because the only edges from column 0 to column 1 are the top side (height `r+1 ∈ [1,m]`, sign −1) and the bottom side (height `0` if `r=0` or `L−r > L/2`, sign +1 in both cases). Formally this is a finite combinatorial computation on `ZMod L`.
- D5. `lemma_4_2`. Use the edge-sum identity (4.4) and the cycle bound `2‖v‖ ≤ ℓ‖(I−R)v‖`. Disjointness of the loops `γ_r` is by Chebyshev distance from `(½,½)`.

**Stage E: Section 5, Proposition 5.1.**
- E1. `trace_le_frameError` (5.1). For each frame, sum the inequality over `u = ψ_ν`, using `Σ⟨Yψ_ν,ψ_ν⟩ = Tr Y` (Parseval).
- E2. `commutator_fn_bound`. From `cfc_unitary_fourier`: `[X, R^k] = Σ_i R^i[X,R]R^{k−1−i}`, and `[X,R^{−k}] = −R^{−k}[X,R^k]R^{−k}`.
- E3. Step 1: `Y_L` satisfies (5.1). This needs the bound `|(z−ζ)f(z)| ≤ 4|Re z − x|` on the support of `f`, plus `Lemma 4.2` applied to `Fu`. Work in the order given in the paper.
- E4. `step3_trace_lower_bound`. Use `‖F*e_{p,q}‖² ≥ (g₀−τ_L)² ≥ g₀²/4` for `L ≥ L₀`, where `τ_L = Σ_{|k|≥L}|ĝ_k|`. Then `Tr(F*WF) = Σ_e w_e ‖F*e‖²`.
- E5. `prop_5_1`. Combine E1, E3, E4, and `lemma_4_3_trace`.

**Stage F: Section 6, Theorem 1.1(b) and Example 6.1.**
- F1. `blocks_frameError_growth`. From `frameError_smul` and `prop_5_1`, using `log L_j ≥ 8^{j+1} log 2`.
- F2. `thm_1_1_b`. Build `H = ⊕_j HL(L_j)` as a `BlockDecomp`, `T` with `Tj j = 2^{−(j+1)}(A+iB)`. Compactness from `‖T_j‖ → 0`. `[T*,T] ∈ 𝒮₁` from `traceNorm_blockdiag` with `Σ 8·4^{−(j+1)} < ∞`. No HS dilation by `thm_1_1_a` lower bound and `Σ d_j = ∞`.
- F3. `example_6_1_frameError`. Parseval frame in `ℂ²` with labels `0, 0, 1, −1`. The lower bound uses `a² + b² ≤ 1` from `(aA+bB)² = (a²+b²)I`.
- F4. `example_6_1`. Apply `thm_1_1_a` and `frameError_smul` with `d = 2`, plus `traceNorm` of block sums.

**Suggested order of work:** A1–A2, then B1 (the most mechanical), then D1–D3, then C1–C3, then E2, then the rest. The hardest items are C2 (dilation construction, with `Ω`, `K`, and quotient/complement algebra), D4 (loop combinatorics on `ZMod L`), E3 (Step 1 estimates with `cfc`), and B2 (joint spectral approximation, which is an axiom here but the special case is in the paper).

---

## 5. Issues found in the paper

1. **`L_j` is garbled.** §6 reads "`L_j = 8 · 28`". The inequality chain
   `d(λ_jA,λ_jB) ≥ 4^{-j}(c log L_j − C₀) ≥ c2^j log 2 − 4^{-j}C₀` needs `log L_j ≥ 8^j log 2`,
   i.e. `L_j ≥ 2^{8^j}`. So the intended value is `L_j = 8 · 2^{8^j}`. The skeleton uses
   `Lseq j = 8 · 2^(8^(j+1))` (indexing from `j = 0`, so `λ_j = 2^{-(j+1)}`). Please confirm this reading.
2. **Step 3 of §5 is a little loose.** The displayed chain `∥F*e∥² ≥ (g₀−τ)Σ|b_i|² ≥ (g₀−τ)²` is
   correct, but the first `≥` uses `∥f(V)*e_{i,q}∥² ≥ g₀−τ_L` for each `i`, and this should be stated.
3. **Lemma 4.1 is stated for `L = 8m`.** The loop-sign and edge calculations use `L/2` and the
   columns `0,1`, so `8 ∣ L` is a hypothesis in the skeleton. The paper never uses other `L`.
Nothing else looked wrong on checking. I re-derived Lemma 2.1, Lemma 4.1, Lemma 4.2 (including the
sign product `∏θ_i = −1`), (4.3), the `Example 6.1` bounds, and the Step 1 and Step 3 inequalities.

---

## 6. Next steps (not done yet)

- Fill the sorries, starting from Stage A/B.
- Decide whether to replace the Schatten axioms (§3) with proofs. That is a larger
  investment, since the variational definitions must be connected to `Tr|X|` to use singular-value facts.
- Confirm the `L_j` reading (issue 1 in §5).
