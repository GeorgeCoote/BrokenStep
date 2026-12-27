# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Source: `paper.pdf` ("Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class").
Skeleton: `NormalDilation.lean` (compiles against the installed Mathlib with **0 errors**; 32 declarations
still `sorry`, 8 `axiom`s). Check with `cd ~/mathlib_env && lake env lean <path>/NormalDilation.lean`.

## 1. Scope

* **Theorem 1.1(a)**: for block-diagonal `T = ⊕ⱼ (Aⱼ + iBⱼ)` on a Hilbert sum `H = ⊕ⱼ Hⱼ` (finite-dimensional
  `Hⱼ`), the minimal `‖T ⊕ S − M‖₂²` over all `(K, S, M)` is within a factor 2 of `∑ⱼ d(Aⱼ, Bⱼ)`. Consequences:
  HS-normal dilation exists iff `∑ⱼ d(Aⱼ,Bⱼ) < ∞`; `S` can be almost normal; compact `T` gives compact `S, M`.
* **Theorem 1.1(b)**: an explicit compact almost normal `T` with no admissible `(S, M)`.
* **Example 6.1** (blocks of size 2): `d(A,B) = 2`, plus the summability criterion for weighted sums.

## 2. Formal objects (all in `NormalDilation.lean`)

| Paper object | Lean |
|---|---|
| HS class, `‖X‖₂` | `hsSq X : ℝ≥0∞` (sup over finite orthonormal families), `hsNorm`, `IsHS` |
| trace class, `‖X‖₁` | `traceNorm X` (sup over finite orthonormal pairs), `IsTraceClass` |
| almost normal | `IsAlmostNormal T := IsTraceClass (T* T − T T*)` |
| `Re`, `Im` | `reOp`, `imOp` |
| Parseval frame | `IsParseval ψ` (finite family `Fin n → H`, paper's convention for ⟨·,·⟩ noted) |
| frame error (1.2) | `frameError A B : ℝ≥0∞` (`⨅` over frames and labels) |
| `T ⊕ S` on `H ⊕ K` | `dsumOp T S` on `WithLp 2 (H × K)` (construction still `sorry`) |
| block sum `⊕ⱼ Hⱼ` | Mathlib `IsHilbertSum ℂ Hj V` with isometries `V j : Hj j →ₗᵢ H`; `lp Hj 2` for the concrete case |
| block operator | `blockOp` (construction `sorry`, spec `blockOp_apply`) |
| `(Z/LZ)²`, `ℓ²` | `Torus L := ZMod L × ZMod L`, `HL L := EuclideanSpace ℂ (Torus L)` |
| `s(p,q)`, `U`, `V`, `A_L`, `B_L` | `sgn`, `Umat`/`Vmat` → `Uop`/`Vop` (via `matCLM`), `AL`, `BL` |
| `γ_r`, `P_r`, `W_L` | `ringSet` (`sorry`), `Pr`, `WL` |
| test function `f` | `TestFun f` (smooth; values in [0,1] on 𝕋; supported in `Im ≥ 1/2`; not 0) |
| Fourier coeffs, `N_f` | `fourierCoeff`, `Nf` ; unitary powers `uzpow` |
| `f(R)` | `cfc f R` (Mathlib continuous functional calculus) |
| block data of T | `BlockData V hV T Aj Bj` |
| `Lⱼ = 8·2^{8^j}`, `λⱼ = 2^{−j}` | `Lseq`, `lamseq` (indices shifted by one: block index `j` ↔ paper's `j+1`) |

## 3. Statements to prove (the paper's results), with dependencies

Status key: **Mathlib** = available, **new** = to write, **ax** = standard-result axiom.

### Section 2 — frame errors and intertwiners
1. `lemma_2_1_i_finite` (finite spectral decomposition case). Uses Parseval frame `ψ_{k,l} = J* v_{k,l}`
   and the HS identity from `axiom_hsSq_split`. *new*, moderate.
2. `lemma_2_1_i` (general). Uses `axiom_joint_spectral_approx`, Hilbert–Schmidt bound `‖(C_δ−C)J‖₂ ≤ δ√dim H`, and δ→0. *new*, moderate.
3. `lemma_2_1_ii` (frame ⇒ isometry `J` and diagonal `C, D`). Analysis operator `u ↦ (⟨ψ_ν, u⟩)_ν` (use `LinearMap.toContinuousLinearMap`), isometry from Parseval. *new*, easy–moderate.
4. `parseval_trace` (`∑ ⟨Xψ_ν,ψ_ν⟩ = Tr X`): polarisation. *new*, moderate.
5. `frameError_smul` (1.3). *new*, easy.

### Section 3 — Theorem 1.1(a)
6. `thm_1_1_a_lower`: from `Re E J_j = −(CJ_j − J_jA_j)` (block structure; `Re(T⊕S) J_j = J_j A_j`), Lemma 2.1(i) with `C = Re M`, `D = Im M` (commuting because `M` is normal), orthogonality of ranges, and `‖E‖₂² = ‖Re E‖₂² + ‖Im E‖₂²` (`axiom_hsSq_re_im`). *new*.
7. `thm_1_1_a_upper`: choose frames with error `≤ dⱼ + δ2^{−j}`, **clamp the labels** (see §5 issue 1), build `M₀ = ⊕(Cⱼ + iDⱼ)`, `J = ⊕Jⱼ`, `Q = 1 − JJ*`, `K = QK₀`, `S = QM₀|_K`, `M = W*M₀W` with `W(u,v) = Ju + v`. Block identity (3.4) and the bound `‖E‖₂² ≤ ‖F+iG‖² + ‖F−iG‖² = 2‖F‖²+2‖G‖²` (parallelogram). *new*, hard (infinite Hilbert sums).
8. `thm_1_1_a_iff`: from 6 and 7. *new*, easy once 6–7 done.
9. `thm_1_1_a_extra`: almost normality of `S` from `M₀M₀* = M₀*M₀` compressed to `QH`; trace class of `[S*,S] = QM₀PM₀*Q − QM₀*PM₀Q` via `axiom_hs_mul_hs_trace`; compactness from `‖Cⱼ+iDⱼ‖ ≤ ‖Aⱼ‖+‖Bⱼ‖ → 0`. *new*, moderate.
10. `clamp_labels_do_not_increase` (used in 7): 1-D inequality `|t−x'| ≤ |t−x|` for `t ∈ [−a,a]` and clamp `x'`, plus the spectral theorem for self-adjoint `A` (`σ(A) ⊆ [−‖A‖, ‖A‖]`). *new*, easy–moderate.

### Section 4 — signed shifts
11. `Uop_unitary`, `Vop_unitary`: signed permutation matrices. *new*, easy.
12. `lemma_4_1_a`: `‖[U,V]‖₂² = 8`. Direct computation `[U,V] e_{p,q} = (s(p,q+1) − s(p,q)) e_{p+1,q+1}`. *new*, moderate (finite sums over `ZMod L`).
13. `lemma_4_1_b`: `‖[A_L,B_L]‖₁ ≤ 4` from the identities `[U,V*] = −V*[U,V]V*`, etc. *new*, moderate (needs `traceNorm` triangle inequality; finite-dim).
14. `ringSet`, `Pr`, `WL`: define `γ_r` concretely (ℤ-coordinates `max(|2p−1|,|2q−1|) = 2r+1`, reduced mod L); prove `|γ_r| = 4(2r+1)`, disjointness for different `r`, injectivity on `[−m+1, m]²`. *new*, moderate–hard (ZMod bookkeeping).
15. `lemma_4_2` (phase argument). Steps: (a) rewrite `‖(U−ζ)u‖²+‖(V−η)u‖²` as a sum over torus edges `|u(b) − θ u(a)|²`; (b) the phase product around `γ_r` equals `−1`; (c) operator `R` on `ℓ²(γ_r)` with `R^ℓ = −1` and `2‖v‖ ≤ ℓ‖(1−R)v‖`; (d) sum over disjoint loops. *new*, **hardest combinatorial part**.
16. `lemma_4_3_trace`: `Tr W_L = ∑_{r<m}(2r+1)⁻¹ ≥ ½ log(2m+1) ≥ ½ log(L/4)`. Integral comparison, Mathlib has `Real.log` and integrals. *new*, easy–moderate.

### Section 5 — logarithmic growth
17. `step1_frameError_ge_trace`: Parseval sum and `Tr Y`. Uses `parseval_trace`. *new*, easy.
18. `step1_YL_satisfies_51`: the chain of inequalities: 1-D reduction to `x,y ∈ [−1,1]`; `|(z−ζ)f(z)| ≤ 4|Re z − x|` on 𝕋; spectral calculus (`cfc_mono`, `cfc_mul`, `cfc_star`); commutator decomposition `(V−η)F = f(U)(V−η)f(V) + K₂`; Lemma 4.2 applied to `Fu`. *new*, hard (lots of functional calculus bookkeeping).
19. `step2_commutator_bound`: `[X, R^k] = ∑ R^i[X,R]R^{k−1−i}`, `[X,R^{−k}] = −R^{−k}[X,R^k]R^{−k}`, summation with `N_f`. Needs `cfc_unitary_eq_fourier`. *new*, moderate.
20. `cfc_unitary_eq_fourier`: `cfc f R = ∑ cₖ R^k` for unitary `R` (absolutely convergent series; `cfc` is continuous in `f` in sup norm on `σ(R)`). *new*, moderate.
21. `step3_diagonal_bound`: `‖F*e_{p,q}‖² = ∑ᵢ|bᵢ|²‖f(V)*e_{i,q}‖² ≥ (g₀−τ_L)²`, using `⟨g(U)e,e⟩ = ∑_i g_{iL}σ_qⁱ` (since `U^L e_{p,q} = σ_q e_{p,q}`). *new*, moderate–hard.
22. `prop_5_1`: `Y_L` bound with `c = g₀²/256`, `C₀` absorbing finitely many `L < L₀`. *new*, easy once 17–21 done.

### Section 6 — compact example
23. `Tblock_bounded`, `Tcompact` (via `blockOp`), `Tcompact_compact` (norm-limit of finite-rank truncations, `λⱼ → 0`), `Tcompact_almost_normal` (`[T*,T] = ⊕ 2iλⱼ²[A,B]`, `∑ 2λⱼ²·4 < ∞`). *new*, easy–moderate.
24. `thm_1_1_b`: `d(λⱼA_{Lⱼ}, λⱼB_{Lⱼ}) = λⱼ²d(…) ≥ 4^{−j}(c log Lⱼ − C₀) ≥ c2^j log 2 − 4^{−j}C₀ → ∞`, so `∑ = ∞`, and Theorem 1.1(a)-lower excludes HS-normal dilations. Needs `axiom_lp_isHilbertSum`. *new*, easy once 22 done.
25. `example_6_1_frameError`: `d(A,B) = 2` (computation with `A² = B² = 1`, `AB = −BA`). *new*, easy–moderate. `example_6_1_iff` is the weighted version via `frameError_smul`.

## 4. Standard results taken as axioms (not in Mathlib, textbook-standard)

| Axiom | Used in | Notes |
|---|---|---|
| `axiom_hsSq_adjoint` | HS bookkeeping | `‖X*‖₂ = ‖X‖₂` |
| `axiom_hsSq_re_im` | `thm_1_1_a_lower` | `‖X‖₂² = ‖Re X‖₂² + ‖Im X‖₂²` (`Tr[Re X, Im X] = 0`) |
| `axiom_hs_mul_hs_trace` | `thm_1_1_a_extra` | product of two HS operators is trace class |
| `axiom_hsSq_comp_le` | Step 2 and §3 | `‖XY‖₂ ≤ ‖X‖‖Y‖₂` |
| `axiom_hsSq_split` | `lemma_2_1_i_finite`, §3 | `‖PY‖₂² + ‖(1−P)Y‖₂² = ‖Y‖₂²` |
| `axiom_joint_spectral_approx` | `lemma_2_1_i` | joint spectral theorem for commuting self-adjoint pairs |
| `axiom_fourier_decay` | `Nf` finite | smooth ⇒ `∑|k||cₖ| < ∞` |
| `axiom_lp_isHilbertSum` | part (b) | `ℓ²`-sum is a Hilbert sum of its summands |

Everything else in the paper (including Lemma 4.1, Lemma 4.2, Prop. 5.1, Example 6.1) is stated as a theorem
with `sorry` and must be proved. Several of the axioms can later be replaced by proofs if desired
(e.g. `axiom_hsSq_split`, `axiom_hsSq_comp_le`, `axiom_hsSq_adjoint` should follow from the sup-definition with moderate effort; not checked).

## 5. Issues found in the paper while planning

1. **Gap in (3.2).** The paper claims `‖C_j‖ ≤ ‖J_jA_j‖ + ‖C_jJ_j − J_jA_j‖` (and the same for `D_j`). This is
   false for arbitrary labels. Counterexample: `H = ℂ`, `A = 0`, frame `ψ₁ = √δ`, `ψ₂ = √(1−δ)` with labels
   `x₁ = M`, `x₂ = 0`, `δ = M⁻²`. Then the frame error is `M²δ = 1`, `‖CJ − JA‖ = 1`, but `‖C‖ = M`.
   **Fix (used in the skeleton):** replace each label by its clamp to `[−‖Aⱼ‖, ‖Aⱼ‖]` (resp. `[−‖Bⱼ‖, ‖Bⱼ‖]`).
   Clamping does not increase the frame error (the same 1-D argument as in Step 1 of Prop. 5.1), and then
   `‖Cⱼ‖ ≤ ‖Aⱼ‖ ≤ ‖T‖` holds trivially. Boundedness of `M₀` and compactness (`‖Cⱼ+iDⱼ‖ ≤ ‖Aⱼ‖+‖Bⱼ‖ → 0`)
   then follow without using `εⱼ → 0`. The statement `clamp_labels_do_not_increase` records this.
2. **Reading of `Lⱼ`.** `pdftotext` renders `Lⱼ = 8 · 2^{8^j}`. I take this reading: it is the only one consistent
   with the displayed estimate `4^{−j}·c·log Lⱼ ≥ c2^j log 2`.
3. **Indexing.** The paper's blocks are `j ≥ 1`; `Lseq`, `lamseq` use `j+1` for a 0-based `ℕ`-index.
4. All other steps I checked by hand are correct: Lemma 2.1, the Parseval/trace identity, the proof of
   (1.4) (including the parallelogram bound), Lemma 4.1 (`‖[U,V]‖₂² = 8`, `‖[A,B]‖₁ ≤ 4`), the phase
   computation in Lemma 4.2 (`θ₁⋯θ_ℓ = −1`, which uses `r < m ≤ L/8`), the harmonic-sum bound (4.3), the
   algebra giving `17/2` and `1/256` in Prop. 5.1, and Example 6.1.

## 6. Recommended order of work

1. Frame-error layer: `frameError_smul`, `lemma_2_1_ii`, `parseval_trace`, `lemma_2_1_i_finite`, `lemma_2_1_i`.
2. Theorem 1.1(a) lower bound (needs only `lemma_2_1_i` and HS facts). Then the upper bound with the clamp fix.
3. Finite-dimensional torus computations: `Uop_unitary`, `lemma_4_1_a/b`, `lemma_4_3_trace`.
4. Loop geometry and `lemma_4_2` (largest risk; consider first proving a version for a single loop).
5. Functional calculus: `cfc_unitary_eq_fourier`, `step2_commutator_bound`, `step1_YL_satisfies_51`.
6. `step3_diagonal_bound`, `prop_5_1`, then part (b) and Example 6.1.

## 7. Known limitations of the skeleton

* `dsumOp`, `blockOp`, `ringSet` are `sorry`-defined; their specifications (`blockOp_apply`, and to be added
  `dsumOp_apply`) must be proved against the chosen constructions.
* HS and trace norms are defined by suprema over finite orthonormal families. This is the standard
  definition, and `traceNorm X = Tr|X|` is not yet proved.
* `K : Type` in the infima (universe-0 Hilbert spaces). This is a restriction I have not yet checked to be
  harmless; the paper allows any Hilbert space `K`.
* `TestFun` is a hypothesis on `f`; the existence of such an `f` (bump function on the circle) still needs a
  short proof (`ContDiffBump`).
