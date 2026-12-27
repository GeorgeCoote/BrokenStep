# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Source: `paper.pdf` — *Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class*.
Skeleton: `NormalDilation.lean` (536 lines). It typechecks with `lake env lean` (exit 0, no errors),
with 35 declarations proved by `sorry`. Those `sorry`s are the proof obligations below.

## 1. What is assumed, what is proved

**Axioms (2), standard results absent from Mathlib:**

| Axiom | Used in | Justification |
|---|---|---|
| `joint_spectral_approx` | Lemma 2.1(i), general case | Spectral theorem for commuting bounded self-adjoint pairs (joint spectral measure, finite Borel partition of a rectangle into sets of diameter ≤ δ). |
| `fourier_abs_summable_of_smooth` | Prop 5.1 (Fourier coefficients of f, |f|²) | C^∞ periodic functions have rapidly decaying Fourier coefficients. Mathlib has Fourier series on `AddCircle` but not this decay. |

Nothing proved in the paper is an axiom. Lemma 2.1, Lemma 4.1, Lemma 4.2, Prop 5.1, and the
constructions in §3 are all stated as theorems to be proved.

**Routine facts (sorry, not axioms):** basic Hilbert–Schmidt and trace-class calculus (`hsSq_*`,
`isTraceClass_mul_star`), the normal-operator decomposition, the torus combinatorics, the existence of a test function
and a block operator. These are elementary and need only Mathlib work.

## 2. Encoding decisions (please review)

1. **Hilbert–Schmidt norm** `hsSq X := ⨆ finite orthonormal s, ∑ ‖X x‖²` ∈ [0,∞]. This equals ∑‖Xeᵢ‖² over any ONB. `IsHS X := hsSq X < ⊤`. Mathlib has no HS or trace-class ideal, so these are defined here.
2. **Trace norm** `traceNorm X := ⨆ finite orthonormal pairs (e,f), ∑ |⟨Xeᵢ,fᵢ⟩|`. This is the standard variational formula.
3. **Frame error** `frameError A B` is the infimum over `ParsevalFrame H` (finite `Fin n`-indexed families with ∑|⟨u,ψ⟩|²=‖u‖²) and real labels, exactly as in (1.2).
4. **Inner product convention.** The paper is linear in the first slot. Mathlib is conjugate-linear in the first slot. `frameJ` writes the paper's ⟨u,ψ⟩ as `⟪ψ, u⟫`. Real parts and norms are convention-independent, so nothing else changes.
5. **Direct sums.** H = ℓ²-sum `lp H 2` with `H : ℕ → Type`. Block operators are CLMs with `IsBlockDiagonal T Tj`. H ⊕ K is `WithLp 2 (H × K)`. K ranges over the bundled structure `HSpace` (quantifying over Types in an ⨅ is awkward, so a structure is used). `IsDirectSum T S P` says `P(x,y) = (Tx, Sy)`.
6. **dilationCost T** = ⨅ over K, S, P (with `IsDirectSum`), and M (with `IsStarNormal M`), of `hsSq (P − M)`. This is exactly the inf in (1.4).
7. **Torus** `Torus L := EuclideanSpace ℂ (ZMod L × ZMod L)` with `[NeZero L]`. U, V are `Matrix.toEuclideanCLM` of explicit matrices. `reOp X = ½(X+X*)`, `imOp X = (2i)⁻¹(X−X*)`.
8. **Indices.** The paper has j ≥ 1, λ_j = 2^{−j}, L_j = 8·2^{8^j}. Lean uses j ≥ 0 with `lam j = 1/2^(j+1)` and `Lseq j = 8·2^(8^(j+1))`, so the values are unchanged. I read L_j from the rendered page 7, not the garbled text layer.
9. **Functional calculus.** f(U) is Mathlib's `cfc f U`. The Fourier form `f(z)=∑ c_k z^k` on 𝕋 is `cfc_eq_fourier`. `upow` handles negative powers of unitaries.
10. **Test function.** `IsTestFunction f` encodes: smoothness of θ ↦ f(e^{iθ}), 0 ≤ f ≤ 1 on 𝕋 and real-valued, f(z)=0 when Im z < 1/2, and f ≢ 0 on 𝕋.

## 3. Gap found in the paper (must be fixed in the formal proof)

**G1, §3 upper bound, bound (3.2).** The paper claims ‖C_j‖ ≤ ‖A_j‖ + ε_j^{1/2}, from ‖C_jJ_j − J_jA_j‖. That controls C_j only on ran J_j, not on all of K_j. The label of a frame vector with tiny ψ_ν can be huge, so ‖C_j‖ is unbounded in general.

**Fix (formalised as `clamp_label`):** replace each label x_ν by its projection onto [−‖A_j‖, ‖A_j‖]. This does not increase ‖(A−x)ψ‖. The paper uses the same argument in Prop 5.1 Step 1. Then ‖C_j‖ ≤ ‖A_j‖ and ‖D_j‖ ≤ ‖B_j‖ hold directly, with no ε_j. The compactness argument also simplifies: ‖C_j + iD_j‖ ≤ ‖A_j‖+‖B_j‖ → 0 when T is compact.

Other steps I checked and found correct: Lemma 2.1 (both parts), the §3 block identity (3.4) and HS bound, almost normality of S via trace-class products, Lemma 4.1 (signs, commutators), the sign product −1 for loops (Lemma 4.2), the bound (4.3), Step 1–3 of Prop 5.1 (constants), and the conclusion of Thm 1.1(b) from (a).

## 4. Proof architecture (dependency order)

```
hsSq/traceNorm calculus (routine)
 ├─ Lemma 2.1(ii)  frame identity ──────────────┐
 ├─ joint_spectral_approx (axiom)               │
 │   └─ Lemma 2.1(i) simple → general          │
 │        └─ lower_bound_abstract (§3 lower)     │
 ├─ clamp_label (G1 fix)                         │
 ├─ upper_construction (§3 block identity (3.4)) │
 │   └─ compact part; almost normality           │
 │        └─ block sums (blockDiag_compact,      │
 │            exists_blockDiag)                   │
 └─ theorem_1_1_a  ◄─────────────────────────────┘
Torus: Lemma 4.1 → Lemma 4.2 (loops, card/disjointness, sign product) → (4.3)
Growth: frameError_ge_trace → pointwise_bound → functional_calculus_bound
        → commutator_fourier_bound → main_term_lower_bound → prop_5_1
theorem_1_1_b  ← prop_5_1 + Lemma 4.1 + theorem_1_1_a (lower bound) + blockDiag_compact
```

## 5. Proof sketches for the non-routine `sorry`s

- **lemma_2_1_ii:** ‖CJ−JA‖₂² = ∑_ν‖(A−x_ν)ψ_ν‖² because the ν-th coordinate is ⟨u,(x_ν−A)ψ_ν⟩. Use the Parseval identity for isometry.
- **lemma_2_1_i_simple:** E_k(CJ−JA) = E_k J(x_k−A). Take an ONB v_{k,l} of E_kJH and ψ_{k,l} = J*v_{k,l}. This is a Parseval frame with labels x_k, y_k, and it reproduces the right-hand side of (1.2).
- **lemma_2_1_i:** Apply `joint_spectral_approx` with δ, then the simple case, then δ → 0. Use ‖(C_δ−C)J‖₂ ≤ δ√(dim H).
- **frameError_ge_trace:** Sum the hypothesis over a Parseval frame. Then use `parseval_trace`.
- **upper_construction:** Take K = (ran J)^⊥ and S = compression of M₀. Define W(u,v)=Ju+v (unitary). Then M = W*M₀W. The entry computation is (3.4). Use ‖F+iG‖₂² + ‖F−iG‖₂² = 2‖F‖₂²+2‖G‖₂² (`hsSq_F_iG`).
- **Almost normality:** [S*,S] = QM₀PM₀*Q − QM₀*PM₀Q, and both terms are XX*-type products of HS operators, so trace class.
- **lower_bound_abstract:** Set C=Re M, D=Im M and J_j = Jj. Use CJ_j − J_jA_j = −(Re E)J_j (from hP). Sum with `hsSq_orthogonal_sum` and `hsSq_re_im`.
- **functional_calculus_bound:** |(z−ζ)f(z)| ≤ 4|Re z−x| on 𝕋 (from 2z(Re z−x) = (z−ζ)(z−ζ̄) and |z−ζ̄| ≥ 1/2 when f(z) ≠ 0). Then transfer to the operator via `cfc_mono` / positivity of |g|².
- **commutator_fourier_bound:** [X,R^k] = ∑_{i<k} R^i[X,R]R^{k−1−i}, plus [X,R^{−k}] = −R^{−k}[X,R^k]R^{−k}. Sum over the Fourier series.
- **main_term_lower_bound:** ‖f(U)*e‖² = ∑_i g_{iL}σ_q^i (only multiples of L survive), which is within τ_L of g₀. ‖F*e‖² ≥ (g₀−τ_L)² ≥ g₀²/4 for L ≥ L₀.
- **prop_5_1:** Tr Y_L ≥ (g₀²/256) log(L/4) − (17/2)N_f². Take c = g₀²/256 and C₀ large.
- **lemma_4_2:** Sum over edges. Each loop γ_r has phase product −1, so with R the loop shift, 2‖v‖ ≤ ℓ_r‖(I−R)v‖.
- **theorem_1_1_b:** T is compact (blocks of norm ≤ 2λ_j → 0). [T*,T] has trace norm ≤ 8∑4^{−j}. The frame errors of the blocks grow like 2^j log 2, so they are not summable. Apply the lower bound of (a).

## 6. Scope and what is not included

- **Example 6.1** (blocks of size two) is not part of Theorem 1.1 and is not formalised.
- **The S₁/S₂ theory** is kept to the minimal calculus listed above. Full trace-class theory is not needed.
- **Mathlib gaps** to watch: no HS/trace-class ideals (defined here), no Fourier decay of smooth functions (axiom), no joint spectral measure (axiom). `cfc` handles the single-operator calculus.

## 7. Suggested order of work

1. Discharge the routine HS/trace calculus (`hsSq_*`, `isTraceClass_mul_star`, `hsSq_F_iG`).
2. Lemma 2.1 (ii), then (i) simple, then (i) general (uses the axiom).
3. Lower bound (`lower_bound_abstract`), upper construction with the clamp fix, then Theorem 1.1(a).
4. Torus: Lemma 4.1, loop combinatorics, Lemma 4.2, (4.3).
5. Growth: pointwise bound → functional calculus → commutator estimate → main term → Prop 5.1.
6. Theorem 1.1(b) assembly.

Each step is a lemma that can be compiled separately. The statements are stable, so proofs can be filled in without changing the file's interface.
