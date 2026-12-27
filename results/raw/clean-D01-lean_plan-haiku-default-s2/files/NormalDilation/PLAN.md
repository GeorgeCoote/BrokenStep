# Plan: Lean 4 formalisation of Theorem 1.1

Source: `paper.pdf` — *Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class*.
Target: Theorem 1.1 (a) (summability criterion) and (b) (compact counterexample), with all intermediate
results of Sections 2–6 that the proofs use.

Statements: `NormalDilation/Statements.lean`. It compiles against Lean 4.37.1 / Mathlib with
`cd ~/mathlib_env && lake env lean <path>`. The only warnings are the intended `sorry`s. The
proofs of Theorem 1.1 currently depend on `sorryAx` and nothing else.

## 1. Mathematical check of the paper

I went through every step of Sections 2–6. I found no gap that blocks formalisation. Points that
need care in the formal proof:

* **Lemma 2.1(i)** uses a joint spectral approximation of commuting self-adjoint `C, D` by
  `Σ x_k E_k`, `Σ y_k E_k` with `(E_k)` a finite resolution of the identity. Only this consequence of
  the joint spectral theorem is used, so it is stated as the axiom `joint_spectral_approx`. The
  paper's `δ`-partition argument then gives the rest.
* **Theorem 1.1(a), lower bound:** `‖Re E‖₂² + ‖Im E‖₂² = ‖E‖₂²` (parallelogram law, using
  `‖E*‖₂ = ‖E‖₂`). The identity `CJ_j − J_jA_j = −(Re E)J_j` needs `(T⊕S)*J_j = J_j T_j*`, which holds
  because `T` is block diagonal.
* **Upper bound (3.4):** I rechecked the block matrix of `T ⊕ S − M` and the HS estimate. The first
  column has squared HS norm `‖F+iG‖₂²`. The second column has norm `‖Q(F−iG)‖₂`, and the parallelogram
  law gives the factor 2.
* **"S almost normal" and "compact ⇒ S, M compact":** both follow from the corner identity of
  `M0*M0 = M0M0*` on `K = QK0`. Its trace-class part uses that `QM0J`, `QM0*J` are HS.
* **Lemma 4.1:** `[U,V]` has exactly two nonzero entries, `−2` at `(0,0)` and `2` at `(0,L/2)`, so
  `‖[U,V]‖₂² = 8` and `‖[U,V]‖₁ = 4`.
* **Lemma 4.2:** the sign product around each loop is `−1`. The loop `γ_r` crosses from column 0 to
  column 1 exactly twice, at heights `r+1` (sign `−1`) and `−r` (sign `+1`). Hence `R^ℓ = −I` and
  `2‖v‖ ≤ ℓ‖(I−R)v‖`.
* **Prop 5.1, Step 1:** the scalar inequality `|(z−ζ)f(z)| ≤ 4|Re z − x|` on `{Im z ≥ 1/2}` is correct,
  since `|z − ζ̄| ≥ 1/2` there. The constants 32, 2, 1/16 are correct.
* **Prop 5.1, Step 3:** `g₀ = Σ_k |c_k|²` needs `f` real, which holds. The bound
  `‖F*e‖² ≥ (g₀ − τ_L)² ≥ g₀²/4` is correct.
* **Section 6:** `L_j = 8 · 2^{8^j}` (I checked the rendered page image). This is essential: it gives
  `log L_j ≈ 8^j`, so `4^{-j}(c log L_j − C₀) ≈ c 2^j log 2`. With a shorter sequence, such as
  `L_j = 8·2^{8j}`, the blocks would have summable frame errors and the argument would fail.

## 2. Formal design decisions

| Object | Formal choice | Why |
|---|---|---|
| Hilbert spaces | `Type`, complete `InnerProductSpace ℂ` | Mathlib standard |
| `⊕_j H_j` (countable) | `lp (fun j => H j) 2` | `PiLp` needs a `Fintype` index |
| `H ⊕ K` | `WithLp 2 (H × K)` | Mathlib standard |
| `T ⊕ S` | `prodMap` conjugated by `WithLp.prodContinuousLinearEquiv` | exists in Mathlib |
| `T = ⊕ T_j` | predicate `IsBlockDiag` (`T` acts on each `lp.single` summand as `T_j`) | avoids building `T` from blocks |
| HS norm `‖X‖₂²` | `⨆` over finite orthonormal families of `Σ‖Xv‖²` in `ℝ≥0∞` | basis-free, value `∞` off `S₂`, no Schatten classes in Mathlib |
| Trace norm `‖X‖₁` | `⨆` over finite orthonormal families of `Σ Re⟨v, \|X\|v⟩`, `\|X\| = CFC.sqrt (X*X)` | same reason |
| Frame error `d(A,B)` | `⨅` over `n`, Parseval frames, labels `x, y` in `ℝ≥0∞` | literal transcription of (1.2) |
| `inf_{K,S,M}` | `dilationCost T := ⨅ K S M, hsNorm2 (dsum T S − M)` | literal transcription of (1.4) |
| Torus `(Z/LZ)²` | `ZMod L × ZMod L` with `[NeZero L]`; operators via `Matrix.toEuclideanCLM` | `ZMod` gives wrap-around for free |
| `f(R)` | `fourierOp c R = Σ c_k R^k` | matches the paper's definition |

Universe note: `K` ranges over `Type`. The lower bound holds for every `K`, and the upper bound
constructs a separable `K`, so this does not change the statement.

Indexing note: blocks are indexed by `j : ℕ` from 0, with `λ_j = 2^{-(j+1)}` and
`L_j = 8·2^{8^{j+1}}`. This is the paper's `j ≥ 1` shifted by one.

## 3. Axioms (standard facts not in Mathlib)

Only two, both in §0 of `Statements.lean`:

1. `joint_spectral_approx`: finite-resolution approximation of commuting self-adjoint pairs
   (joint spectral theorem). Used in Lemma 2.1(i).
2. `exists_test_function`: the smooth real bump `f` of Section 5. It has `0 ≤ f ≤ 1` on the circle,
   support in `{Im z ≥ 1/2}`, is not identically zero, and has absolutely summable Hermitian
   Fourier coefficients.

Everything else is either proved or stated as a `sorry` to be proved.

## 4. Statement inventory (all in `Statements.lean`)

| Paper | Lean name | Status |
|---|---|---|
| Defs (1.2), (1.4), HS/trace | `frameError`, `dilationCost`, `hsNorm2`, `traceNorm` | defined |
| (1.1) | `commutator_formula` | stated |
| Re/Im of normal ops | `normal_re_im_commute` | stated |
| (1.3) | `frameError_smul` | stated |
| Parseval isometry | `frameMap_isometry` | stated |
| Lemma 2.1(ii) | `frame_identity` | stated |
| Lemma 2.1(i) | `frameError_le_of_intertwiner` | stated |
| (3.1) label clipping | `clip_labels_lemma` | stated |
| (3.3) lower bound | `lower_bound` | stated |
| (3.3)–(3.4) upper bound | `upper_bound` | stated |
| **Thm 1.1(a)** | `theorem_1_1_a` | stated |
| Lemma 4.1 | `lemma_4_1_hs`, `lemma_4_1_trace` | stated |
| (4.3) | `trace_WL_lower` | stated |
| Lemma 4.2 | `lemma_4_2` | stated |
| Prop 5.1 Step 1 | `frameError_ge_trace` | stated |
| Prop 5.1 Step 2 | `commutator_fourier_bound` | stated |
| Prop 5.1 Step 3 | `diagonal_lower_bound` | stated |
| **Prop 5.1** | `proposition_5_1` | stated |
| **Thm 1.1(b)** | `theorem_1_1_b` | stated |
| Example 6.1 | `example_6_1`, `example_6_1_almost_normal` | stated |

## 5. Proof roadmap

The order is the dependency order. Stages 5 and 6 are independent of Stages 2–4.

**Stage 0 — infrastructure (largest hidden cost).** Mathlib has no Schatten classes.
Needed lemmas about `hsNorm2` and `traceNorm`:
* independence from the orthonormal family (equivalently, expansion over a Hilbert basis);
* `hsNorm2` invariant under adjoint and under composition with unitaries;
* `‖XY‖₂ ≤ ‖X‖·‖Y‖₂` and `‖X‖₂ ≤ √(dim H)·‖X‖` for `X : H → K` with `dim H` finite;
* additivity over an orthogonal decomposition of the domain or range;
* `hsNorm2 (X) = hsNorm2 (X*)`, and the parallelogram identity for `‖Re E‖²+‖Im E‖²`;
* trace norm: `‖X‖₁ = ‖X*‖₁`, `‖UX‖₁ = ‖X‖₁` for unitary `U`, `‖XY‖₁ ≤ ‖X‖₂‖Y‖₂`,
  and `‖Σ X_j‖₁ ≤ Σ ‖X_j‖₁`.

**Stage 1 — Lemma 2.1.** (ii) is finite-dimensional algebra. (i) reduces to the case where `C` and `D`
are finite sums of projections, then uses `joint_spectral_approx`, then `δ → 0`.

**Stage 2 — Thm 1.1(a), lower bound (`lower_bound`).** Restrict `E = T⊕S−M` to each summand,
apply Lemma 2.1(i) with `J_j = blockIncl`, and sum over the orthogonal ranges.

**Stage 3 — upper bound (`upper_bound`).** Choose near-optimal frames per block. Clip labels (3.1),
build `K0 = ⊕ K_j`, `J`, `C`, `D`, `M0`, `Q`, `K = QK0`, `S = QM0|_K`, and `M = W*M0W`. Verify the block
matrix (3.4), then the HS estimate.

**Stage 4 — additional properties.** Almost normality of `S` from the corner identity. Compactness of
`S`, `M` when `T` is compact (using block norms → 0).

**Stage 5 — torus combinatorics (independent).**
* Lemma 4.1: compute `U V − V U` on basis vectors, then the trace norm.
* Lemma 4.2: formalise the loop `γ_r` as an explicit cyclic sequence of vertices. Prove the phase
  product is `−1`, then `R^ℓ = −1` and `2‖v‖ ≤ ℓ‖(I−R)v‖`. This is the fiddliest combinatorial
  step, so keep the loop parametrisation explicit.
* (4.3): `Σ 1/(2r+1) ≥ ∫_0^m dt/(2t+1)`, via `AntitoneOn.sum_le_integral` in Mathlib.

**Stage 6 — Prop 5.1 (analysis).**
* Step 1: use `cfc` for `f(U)`, `f(V)`. The pointwise bound `|(z−ζ)f(z)| ≤ 4|Re z−x|` on the circle
  transfers to operators by the functional calculus. Then the algebra giving `Y_L`.
* Step 2: `commutator_fourier_bound` from `[X, R^k]` telescoping and `[X, R^{−k}] = −R^{−k}[X,R^k]R^{−k}`.
* Step 3: `U^L e_{p,q} = σ_q e_{p,q}` with `σ_q = ±1`, so `⟨g(U)e,e⟩ = Σ_i g_{iL}σ_q^i`. Then bound
  `‖F*e‖²` and sum against `W_L`.
* Constants: `c = g₀²/256`. Take `C₀` large enough to cover `L < L₀`, where the bound is trivial because
  `d ≥ 0`.

**Stage 7 — Thm 1.1(b) and Example 6.1.** Block norms are `≤ 2λ_j`, so `T` is compact. Trace norm of
`[T*,T]` is `≤ 8 Σ 4^{−(j+1)} < ∞`. Scaling (1.3) and Prop 5.1 give `Σ d(λ_jA_j, λ_jB_j) = ∞`, so
Thm 1.1(a) rules out `T⊕S−M ∈ S₂`. For Example 6.1, `d(A,B) = 2` from `A² = B² = I`, `AB = −BA`.

## 6. Suggested next steps

1. Build Stage 0 (HS/trace API). Everything else depends on it.
2. Do Stage 5 in parallel, starting with Lemma 4.1 (smallest, sanity-checks the torus definitions).
3. Then Stages 1–4, and Stage 6 last, since its analysis is the heaviest.
4. Before proving, decide whether Stage 0 should keep the basis-free definitions or switch to
   `Matrix.frobenius` on finite blocks plus a limit argument. I recommend the basis-free definitions.
