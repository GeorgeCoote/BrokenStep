# Lean 4 / Mathlib plan: Theorem 1.1 of "Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class"

Companion file: `NormalDilation.lean` (compiles against Mathlib v4.37.1 with `lake env lean`; 0 errors;
25 declarations contain `sorry`; the only axioms are the two standard results listed in §2).

## 1. What the skeleton contains

Definitions (all compile, all carry the paper's meaning):

| Lean name | Paper | Notes |
|---|---|---|
| `IsParseval ψ` | Parseval frame | `∑ ν ‖⟪ψ ν, u⟫‖² = ‖u‖²` |
| `frameError A B : ℝ` | (1.2) `d(A,B)` | `sInf` over frames and real labels |
| `hsSq X : ℝ≥0∞` | `‖X‖₂²` | basis-free: sup over finite orthonormal families |
| `trNorm X : ℝ≥0∞` | `‖X‖₁` | basis-free: sup of `∑ |⟨X eᵢ, fᵢ⟩|` over pairs of finite ONS |
| `IsHS`, `IsTC`, `IsAlmostNormal` | `S₂`, `S₁`, almost normal | `IsAlmostNormal T := IsTC (T*T − TT*)` |
| `IsBlockDiag Hj Tj T` | `T = ⊕ Tⱼ` | `(T x) j = Tj j (x j)`; `H = lp Hj 2` |
| `dsum T S` | `T ⊕ S` on `H ⊕ K` | on `WithLp 2 (E × F)` |
| `dilDefect Hj T : ℝ≥0∞` | `inf ‖T ⊕ S − M‖₂²` in (1.4) | `sInf` over Hilbert spaces `K`, `S`, normal `M` |
| `laurentOp c R` | `f(R) = ∑ cₖ Rᵏ` for unitary `R` | used in place of `cfc` in §5 |
| `Torus L`, `opU`, `opV`, `opA`, `opB`, `signs`, `matU`, `matV` | §4 | `Torus L = ℓ²(Fin L × Fin L)`, shifts via `finRotate` |
| `loopSet L r`, `loopLen r`, `WL L m` | (4.2) | `WL = ∑ᵣ 4ℓᵣ⁻² Pᵣ` |
| `Lseq j = 8·2^{8^j}`, `lam j = 2^{-j}` | §6 | indexed from `j = 0` (paper: `j ≥ 1`) |
| `exA`, `exB` | Example 6.1 | `[[0,1],[1,0]]`, `[[1,0],[0,−1]]` |

Statements (all `sorry`), in paper order:

* Lemma 2.1(ii): `lem_2_1_ii`; Lemma 2.1(i): `lem_2_1_i_simple` (finite resolution), `lem_2_1_i` (general, via the axiom).
* Eq. (1.1): `comm_identity`. Parallelogram law: `hsSq_parallelogram`. Adjoint invariance: `hsSq_adjoint`. Pythagoras along `P + Q = 1`: `hsSq_split`.
* Label clamping (new, see §3): `frameError_clamp`.
* Theorem 1.1(a): `thm_1_1_a_lower` (the `∑ d ≤ inf` half), `thm_1_1_a_upper` (the `inf ≤ 2∑ d` half), `thm_1_1_a` (both), `thm_1_1_a_iff` (summability criterion), `thm_1_1_a_almostNormal_compact` (S almost normal, S and M compact when T is).
* §4: `lem_4_1_hs` (‖[U,V]‖₂² = 8), `lem_4_1_tr` (‖[A_L,B_L]‖₁ ≤ 4), `lem_4_2` (the loop inequality), `lem_4_3_trace` (Tr W_L ≥ ½ log(L/4)).
* §5: `frameError_ge_trace` (Step 1, `d ≥ Tr Y`), `frameError_smul` (1.3), `comm_fun_HS_bound` (Step 2), `prop_5_1` (log growth).
* Theorem 1.1(b): `exists_blockDiag` (construction of `⊕Tⱼ` from uniformly bounded blocks), `thm_1_1_b` (the compact counterexample, `dilDefect = ⊤`).
* Example 6.1: `example_6_1_frameError` (`d = 2`), `example_6_1_iff` (block form: dilation iff `∑λⱼ² < ∞` iff almost normal).

Proofs of all of these are to be supplied; see §4 for the order.

## 2. Axioms (standard results not in Mathlib)

1. `joint_spectral_partition`: joint spectral theorem for commuting bounded self-adjoint `C, D` on `K`,
   in finite-resolution form (`‖C − ∑xₖPₖ‖ ≤ δ`, `‖D − ∑yₖPₖ‖ ≤ δ` for some finite resolution of the identity).
   The paper's own proof of Lemma 2.1(i) derives exactly this from the joint spectral measure by a partition
   argument. For maximal fidelity you could instead axiomatise the projection-valued measure and prove the
   partition step (about 1–2 pages of Lean).
2. `fourier_abs_summable`: a smooth 2π-periodic function has `F θ = ∑ cₖ e^{ikθ}` with `∑ |k||cₖ| < ∞`.

Nothing from the paper is axiomatised. The Lemma 4.2 sign argument, Step 3, and Lemma 4.1 are all to be proved.

## 3. A gap in the paper (and the fix)

Section 3, eq. (3.2), claims `‖C_j‖ ≤ ‖A_j‖ + ε_j^{1/2}`, from `‖C_jJ_j‖ ≤ ‖J_jA_j‖ + ‖C_jJ_j − J_jA_j‖`.
This bounds `C_j` only on the range of `J_j`, not on all of `ℂ^{n_j}`. A near-optimal frame element `ψ_ν`
with tiny norm can carry an arbitrarily large label `x_ν` at tiny cost (its cost is about `x_ν²‖ψ_ν‖²`).
So the unclamped frame does not give a bounded `M₀ = ⊕(C_j + iD_j)`.

Fix: clamp the labels to `[−‖A_j‖, ‖A_j‖]` and `[−‖B_j‖, ‖B_j‖]`. For self-adjoint `A` and `t ∈ σ(A)`, the projection `x'` of `x` onto
`[−a, a] ⊇ σ(A)` satisfies `|t − x'| ≤ |t − x|`, so `‖(A − x')ψ‖ ≤ ‖(A − x)ψ‖`. The paper uses exactly this in §5 Step 1.
With clamped labels, `‖C_j‖ ≤ ‖A_j‖ ≤ ‖T‖` and (3.2) holds without the ε term; compactness (`‖C_j + iD_j‖ → 0`) follows
directly from `‖A_j‖, ‖B_j‖ → 0`. This is encoded as `frameError_clamp`. The rest of §3 is unchanged.

## 4. Proof architecture (suggested order)

Each arrow means "is used by". Difficulty is my estimate for a Lean proof.

**Layer 0: infrastructure (medium-hard, Mathlib-heavy)**
* `hsSq` / `trNorm` basics: `hsSq_parallelogram`, `hsSq_adjoint`, `hsSq_split`, `hsSq` finite-dim formula
  (`hsSq X = ofReal (∑ bᵢ ‖X bᵢ‖²)` for an orthonormal basis; needed to pass between `hsSq` and finite sums).
  Medium. Expect the ONS-sup to be the most fiddly part; use the ONB characterisation from `Mathlib/Analysis/InnerProductSpace/l2Space.lean`.
* `dsum` linearity and bound (bound is a `sorry` in the def; routine: `‖(Tx,Sy)‖² = ‖Tx‖²+‖Sy‖²`).
* `exists_blockDiag`: `lp` closure under coordinatewise bounded operators (`memℓp_gen`). Routine.
* `comm_identity` (1.1): ring algebra with `star` and `I`. Easy.

**Layer 1: Lemma 2.1 (medium)**
* `lem_2_1_ii`: Parseval ⇒ analysis map is isometric; identity by expanding `⟨A u, ψ_ν⟩`. Medium.
* `lem_2_1_i_simple`: rank-one/projection decomposition `Ek J H`, orthonormal basis `vₖ,ₗ`, `ψₖ,ₗ = J*vₖ,ₗ` is a Parseval frame. Medium–hard.
* `lem_2_1_i`: approximate with `joint_spectral_partition` and let `δ → 0` (uses `dim H < ∞`). Medium.
* `frameError_clamp` (see §3). Medium: spectral theorem for self-adjoint `A` in finite dimension, then monotonicity.

**Layer 2: Theorem 1.1(a) (hard)**
* `thm_1_1_a_lower`: decompose `M = C + iD` for normal `M` (`re_im_commute`, Mathlib's `IsSelfAdjoint` / `star` API); each block `J_j` gives `CJ_j − J_jA_j = −(Re E)J_j`; apply `lem_2_1_i`; sum over `j` using orthogonality of the `J_j` ranges. Medium–hard.
* `thm_1_1_a_upper`: choose clamped near-optimal frames per block (`frameError_clamp`, `ε = δ 2^{-j}`), build `C_j, D_j`, `M₀`, `J`, `Q = 1 − JJ*`, `K = Q K₀`, `S = QM₀|_K`, `M = W*M₀W` with `W(u,v) = Ju + v`. Then the block identity (3.4) and `hsSq_parallelogram` give the bound. Hard (lots of bookkeeping with `WithLp` and the complement subspace).
* `thm_1_1_a_almostNormal_compact`: `[S*,S] = QM₀PM₀*Q − QM₀*PM₀Q`, trace class since `QM₀J` is HS (from `hsSq_split` and the finite `F, G`). Medium.
* `thm_1_1_a_iff`: from the two bounds and `ENNReal` arithmetic. Easy once the halves are done.

**Layer 3: §4 torus (medium–hard, mostly finite combinatorics)**
* `lem_4_1_hs`: two nonzero entries `±2` of `[U,V]`, computed from the sign formula `s(p,q+1) − s(p,q)`. Easy–medium with `Matrix` API.
* `lem_4_1_tr`: `[U,V*] = −V*[U,V]V*` etc. (identities are direct), then the trace-norm triangle inequality. Medium.
* `lem_4_2` (Lemma 4.2): the hardest finite argument. Plan: rewrite as an edge sum (4.4); on each loop `γ_r` the holonomy `θ₁⋯θ_ℓ = −1`
  (the two columns-0/1 edges have signs `−1` at height `r+1` and `+1` at height `0` or `L−r`); then `2‖v‖ ≤ ℓ‖(I−R)v‖`
  on `ℓ²(γ_r)`; loops are edge-disjoint. Hard to formalise cleanly; isolate the holonomy and the `R^ℓ = −I` step as separate lemmas.
* `lem_4_3_trace`: `∑ 1/(2r+1) ≥ ∫₀^m dt/(2t+1) = ½ log(2m+1) ≥ ½ log(L/4)`. Easy–medium (`integral_inv`, comparison).

**Layer 4: §5 log growth (hard, analytic)**
* `frameError_ge_trace`: sum (5.1) over a Parseval frame; `∑⟨Yψν,ψν⟩ = Tr Y`. Medium.
* `frameError_smul` (1.3): scale frames by `1/λ`. Easy.
* `comm_fun_HS_bound` (Step 2): `‖[X,Rᵏ]‖₂ ≤ |k|‖[X,R]‖₂` by telescoping and HS ideal property; sum with `Nf`. Medium.
* Step 1 pointwise bound `|(z−ζ)f(z)| ≤ 4|Re z − x|` on `𝕋` (algebra with `2z(Re z − x) = (z−ζ)(z−ζ̄)`), then the operator version via a common eigenbasis of the unitary `U` (finite dimension). Medium. Note `f(U)` is `laurentOp c U`; the spectral-theorem step is the only place functional calculus is needed.
* Step 3 (`g₀²/4` bound): `⟨g(U)e,e⟩ = ∑ᵢ g_{iL}σ_qⁱ` (since `U^L e_{p,q} = σ_q e_{p,q}`), so the error is `≤ τ_L`. Medium.
* `prop_5_1`: assemble; constants `c = g₀²/256`, `C₀` from `(17/2)Nf²` and `L₀`. Easy once the pieces exist.

**Layer 5: Theorem 1.1(b) and Example 6.1**
* `thm_1_1_b`: `T` from `exists_blockDiag`; compactness from `‖block‖ → 0` (`isCompactOperator_of_tendsto` in `Mathlib/Analysis/Normed/Operator/Compact/Basic.lean`); `IsAlmostNormal T` from the block-diagonal trace-norm identity `‖⊕Xⱼ‖₁ = ∑‖Xⱼ‖₁` (new lemma, not yet stated; the statement is standard and easy); `dilDefect = ⊤` from `prop_5_1` and `frameError_smul` via `thm_1_1_a_lower`. Medium.
* `example_6_1_frameError`: the 2×2 computation `a²+b² ≤ 1` via `(aA+bB)² = (a²+b²)I`, then the frame sum and the standard basis. Medium.
* `example_6_1_iff`: `‖[A,B]‖₁ = 4` and `thm_1_1_a_iff`. Easy–medium.

## 5. Choices I made (please say if you want different ones)

1. **Hilbert–Schmidt and trace norms are basis-free sups over finite orthonormal families**, not `Matrix`-based. This avoids choosing bases in infinite dimensions and matches the paper's `Tr|X|`.
2. **`frameError` is a real `sInf`; `dilDefect` is an `ℝ≥0∞` `sInf`.** Both are fine: the frame set is nonempty and bounded below by 0; `dilDefect` is `⊤` when no dilation has finite HS norm.
3. **Hilbert spaces `K` are quantified as `Type`** (sufficient: the paper's spaces are separable).
4. **Blocks are indexed by `ℕ` from `0`**, with `λⱼ = 2^{-j}` and `Lⱼ = 8·2^{8^j}`. This is a shift of the paper's `j ≥ 1` and changes nothing.
5. **`T` is taken as an arbitrary CLM on `lp` with the block property `IsBlockDiag`** rather than constructed from blocks. Boundedness of `T` is then automatic, and the statement quantifies over exactly the operators the paper means. The existence of `T` in (b) is `exists_blockDiag`.
6. **`Torus L = ℓ²(Fin L × Fin L)`** with cyclic shifts `finRotate`, to avoid `NeZero` instances. The statements are for all `L`, and `Lemma 4.2` etc. assume `L = 8m`.
7. **Spectral/Fourier inputs are axioms** (§2). Everything else is a theorem with a plan.
8. **`lem_2_1_ii` is stated existentially in `J`** (the analysis operator is not built). Adequate, but building `J` explicitly would make later use easier.
9. **Paper's (3.2) corrected** via `frameError_clamp` (§3). Flagging this because it changes the paper's argument at one step.

## 6. Known risks and open items

* `dsum` is a `def` whose boundedness proof is a `sorry`. This is routine but should be filled before the rest relies on it.
* The block trace-norm identity `‖⊕Xⱼ‖₁ = ∑‖Xⱼ‖₁` and `re_im_commute` are used but not yet stated; add them when working on Layers 2 and 5.
* Finite-dimensional `hsSq` formula (ONB) is needed in many places; once proven, `lem_2_1_ii` and `lem_4_1_hs` become direct.
* Universe and instance issues: `CompleteSpace (Hj j)` was added to the block section (needed for `IsStarNormal` on `WithLp 2 (lp Hj 2 × K)`). Finite-dimensionality of `Hj j` is assumed in Part (a), as in the paper.
* Lemma 4.2 and Step 3 are the bulk of the finite combinatorics and will be the longest proofs. Consider stating the holonomy and the edge-sum identities as separate lemmas.

## 7. Suggested next steps

1. Fill Layer 0 (`hsSq` basics, ONB formula, `dsum` bound).
2. Prove `lem_4_1_hs`, `lem_4_1_tr`, `lem_4_3_trace` (small, self-contained, gives early confidence).
3. Prove `lem_2_1_ii` and the special case `lem_2_1_i_simple`.
4. Then Theorem 1.1(a) (`lower`, `upper`), since everything in §5 depends on it.
5. Finally §5 Steps 1–3 and Part (b).
