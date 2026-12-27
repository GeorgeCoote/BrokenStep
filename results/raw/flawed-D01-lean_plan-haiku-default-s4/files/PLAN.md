# Lean 4 / Mathlib plan: normal dilations of block diagonal operators mod HS

Companion to `NormalDilation.lean` (compiles against Lean 4.37.1 / the installed Mathlib with
20 `sorry`s and no errors). Source: `paper.pdf` (Theorem 1.1 and its proof, §§2–6).

## 1. Proof architecture (what depends on what)

```
Lemma 2.1 (intertwining)  ──►  Thm 1.1(a) lower bound  Σd ≤ ‖T⊕S−M‖₂²        (§3)
                          ──►  Thm 1.1(a) upper bound  inf ≤ 2Σd             (§3)
                          ──►  almost normal / compact extras                  (§3)
Lemma 4.1 (commutator)    ──┐
Lemma 4.2 (loop bound)    ──┼─► Prop 5.1 (d(A_L,B_L) ≥ c log L − C0)          (§§4–5)
Lemma 4.3 (Tr W_L)        ──┘
Prop 5.1 + Thm 1.1(a)     ──►  Thm 1.1(b) (compact counterexample)           (§6)
Example 6.1               ──►  blocks of size 2; d(A,B)=2                    (§6)
```

## 2. Encoding decisions

* **Inner product convention.** Mathlib's `⟪x,y⟫` is conjugate-linear in `x`. The paper's
  `⟨u,ψ⟩` is written `⟪ψ, u⟫_ℂ`.
* **Extended reals.** Frame errors, HS norms and trace norms are `ℝ≥0∞`. Infinite sums and
  "non-HS" need no side conditions.
* **Frame error.** `IsParseval`, `frameSum`, `frameError` follow (1.2) literally. The infimum runs
  over `n : ℕ`, `ψ : Fin n → E`, Parseval, and real labels.
* **"Inf over all K, S, M".** Paper's `H ⊕ K` is encoded as an ambient Hilbert space `X` with an
  isometry `J : H → X`. `Q = 1 − JJ*` projects onto `K`, and `T ⊕ S` becomes
  `bigT = J T J* + Q S Q`. The cost is `hsSq (bigT − M)`. This is unitarily equivalent to the
  paper's formulation via `(u,v) ↦ Ju + v`, which is the unitary used in §3 (3.4).
  Structure: `Dilation T`.
* **Direct sums.** `H = lp Hj 2` (ℓ²-sum of finite-dimensional `Hj j`). `dsumOp F hF` is the block
  operator `⊕F_j` (opaque, action axiomatised by `dsumOp_apply`). `blockT A B` is
  `⊕A_j + i ⊕B_j`.
* **Concrete torus.** `Tor L = EuclideanSpace ℂ (ZMod L × ZMod L)`. `Ushift`, `Vshift` are
  `Matrix.toEuclideanCLM` of explicit matrices. `AL`, `BL` are `Re U`, `Re V`.
  `torusSize j = 8·2^{8^j}` (this is `L_j`; the text extraction of the PDF garbled the exponent,
  and the rendered page 7 confirms `8·2^{8^j}`). The block family of §6 is concrete (`Aex`, `Bex`).
* **Functional calculus.** `f(R)` for unitary `R` is `fourierCalc c R = ∑_k c_k R^k`
  (`zpowU` handles negative powers). The axiom `cfc_eq_fourier` links this to Mathlib's `cfc`.
* **Trace.** Finite-dimensional traces use Mathlib's `LinearMap.trace`. Trace-class norms
  on the infinite-dimensional `X`, `lp` need `traceNorm`.

## 3. Axioms (standard facts not in Mathlib)

| Axiom | Content | Standard reference |
|---|---|---|
| `hsSq_eq_tsum` | HS norm via any Hilbert basis | definition of S₂ |
| `hsSq_adjoint`, `hsSq_unitary_mul`, `hsSq_mul_unitary` | HS is adjoint-invariant and unitarily invariant | S₂ ideal property |
| `traceNorm_of_hsSq_mul` | S₂·S₂ ⊂ S₁ | Hölder for Schatten classes |
| `traceNorm_add_le`, `traceNorm_unitary_mul`, `traceNorm_mul_unitary` | S₁ norm facts | Schatten classes |
| `cfc_eq_fourier` | functional calculus of a unitary via Fourier series | spectral theorem + absolute convergence |
| `cfc_vec_norm_le` | `|g| ≤ |h|` on spectrum ⇒ `‖g(R)v‖ ≤ ‖h(R)v‖` | spectral theorem for normal operators |
| `dsumOp_apply` | action of `⊕F_j` on `lp` | construction of ℓ² direct sums |

`hsSq`, `traceNorm`, `dsumOp` are declared `opaque`. A finished version should define them
concretely and prove the axioms. The axioms are not needed for the statements to typecheck.

## 4. Result-by-result plan

Difficulty: **E** easy (finite algebra), **M** medium, **H** hard (needs analysis infrastructure).

| Lean name | Paper | Plan | Diff. |
|---|---|---|---|
| `frameSum_clip` | added (gap 1) | Spectral theorem: clipping `x` to `[-‖A‖,‖A‖]` decreases `‖(A−x)ψ‖` | M |
| `lemma21_i` | Lemma 2.1(i) | Special case with `C=Σx_kE_k` (orthogonal `E_k`) gives a Parseval frame `ψ_{k,l}=J*v_{k,l}`. General case by spectral approximation `C_δ`, `δ→0`, using `dim H < ∞` | H |
| `lemma21_ii` | Lemma 2.1(ii) | Direct computation with `frameAnalysis`; Parseval gives `J` isometric | M |
| `thm11a_bounds` | (1.4) | Lower: `Re E J_j`, `CJ_j−J_jA_j = −(ReE)J_j`, block orthogonality, `‖ReE‖²+‖ImE‖²=‖E‖²`. Upper: §3 (3.4) block computation, parallelogram law | H |
| `thm11a_iff` | (1.4) "in particular" | Immediate from `thm11a_bounds` | E |
| `thm11a_extras` | §3 last paragraph | `[S*,S] = QM0PM0*Q − QM0*PM0Q`, HS·HS ⊂ S₁; compactness of `M0` from `‖C_j‖,‖D_j‖→0` | H |
| `lemma41_hs` | Lemma 4.1 | Explicit computation: `[U,V]` has two nonzero entries `∓2` | M |
| `lemma41_tn` | Lemma 4.1 | Two-point singular values give `‖[U,V]‖₁=4`; the four-term expansion of `4[A,B]` gives ≤ 16 | M |
| `lemma42` | Lemma 4.2 | Edge sum = `‖(I−R)v‖²`; `R^ℓ = −I` from the sign product `θ₁⋯θ_ℓ = −1`; `2‖v‖ ≤ ℓ‖(I−R)v‖` | H |
| `lemma43` | Lemma 4.3 | Diagonal trace `Σ 4/ℓ_r`; integral comparison `Σ1/(2r+1) ≥ ∫₀^m` | E |
| `frameError_ge_trace` | §5 Step 1 | Parseval sum `Σ⟨Yψ_ν,ψ_ν⟩ = Tr Y` | M |
| `comm_fourier_bound` | §5 Step 2 | `[X,R^k]` telescopes; `[X,R^{-k}] = −R^{-k}[X,R^k]R^{-k}`; triangle inequality | M |
| `diagonal_lower` | §5 Step 3 | `‖F*e‖² = Σ_i|b_i|²‖f(V)e_{i,q}‖²` (orthogonal columns); `⟨g(U)e,e⟩` uses `U^L e = σ_q e`; `τ_L → 0` | H |
| `testOp_admissible` | §5 Step 1 | Spectral bound `‖(U−ζ)f(U)v‖ ≤ 4‖(A−x)v‖`; Lemma 4.2 applied to `Fu`; `(a+b)² ≤ 2a²+2b²` | H |
| `prop51` | Prop 5.1 | Combine: `Tr Y_L ≥ (g0²/256)log(L/4) − (17/2)N²`; finitely many small `L` absorbed into `C0` | M |
| `thm11b` | Thm 1.1(b) | `λ_j = 2^{-j}`; `[T*,T]=2i⊕λ_j²[A,B]`, `Σ 4^{-j}<∞`; frame errors `≥ 2^j log2 − 4^{-j}C0 → ∞`; apply `thm11a_iff` | M |
| `example61_frameError` | Example 6.1 | Parseval frame in ℂ² has `Σ‖ψ_ν‖² = 2`; `(aA+bB)²=(a²+b²)I` gives `a²+b²≤1`; standard basis attains equality | M |
| `example61_blocks` | Example 6.1 | `d(λA,λB)=2λ²`, then `thm11a_iff`; `‖[A,B]‖₁=4` | M |

## 5. Gaps and issues found in the paper

1. **§3, upper bound: `‖C_j‖ ≤ ‖A_j‖ + ε_j^{1/2}` is not justified.** The argument uses
   `‖C_j‖ = ‖C_jJ_j‖`, which needs `J_j` onto. But `J_j : H_j → ℂ^{n_j}` with `n_j` the frame size
   and typically `n_j > dim H_j`, so `‖C_j‖` can be large (the labels `x_ν` are not bounded by
   the frame sum when `‖ψ_ν‖` is small). **Fix:** clip the labels to the spectral box `[−‖A_j‖,‖A_j‖]`
   (and similarly `B_j`). Clipping does not increase `‖(A−x)ψ‖` (spectral theorem, as in
   Prop 5.1 Step 1). After clipping, `‖C_j‖ ≤ ‖A_j‖` and `‖D_j‖ ≤ ‖B_j‖` directly. This also
   gives `M0` bounded without ε, and compactness from `‖A_j‖,‖B_j‖→0`. Formalised as
   `frameSum_clip`.
2. **Step 3 of Prop 5.1 conflates `f(U)` and `f(U)*`.** Since `f` is real, `f(U)` is
   self-adjoint, so the argument is correct. The notation should say so.
3. **Lemma 2.1(i) general case** is correct. The bound `‖(C_δ−C)J‖₂ ≤ δ(dim H)^{1/2}` holds
   because `J` is an isometry on a finite-dimensional space.
4. **Checked and correct:** Lemma 4.1 (signs, `‖[U,V]‖₂²=8`), Lemma 4.2 (`θ₁⋯θ_ℓ=−1`, disjoint
   loops, `2‖v‖ ≤ ℓ‖(I−R)v‖`), Lemma 4.3 (`Tr W = Σ1/(2r+1)`), the constant `17/2` in Step 3,
   Example 6.1 (`d(A,B)=2`), and the identities (3.4), `‖E‖₂² = ‖ReE‖²+‖ImE‖²`.

## 6. Suggested order of work

1. Prove `lemma43`, `example61_frameError` (elementary; pins down the conventions).
2. `lemma41_hs`, `lemma41_tn` (finite matrices).
3. `lemma21_ii`, `lemma21_i`, `frameSum_clip`, then `thm11a_bounds` / `thm11a_iff`.
4. `lemma42` (the only delicate combinatorial step), then `frameError_ge_trace`, `testOp_admissible`.
5. `comm_fourier_bound`, `diagonal_lower`, `prop51`, `thm11b`, `example61_blocks`.
