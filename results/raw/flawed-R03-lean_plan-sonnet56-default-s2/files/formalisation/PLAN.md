# Lean 4 formalisation plan for Theorem 1.1

Statements are in `ShallowReLU.lean` (Lean 4 and Mathlib v4.37.1). Check it with

    cd ~/mathlib_env && lake env lean <absolute path>/ShallowReLU.lean

It compiles. The remaining warnings about `sorry` are the work listed in section 4.

## 1. A gap in the paper (read first)

**Where.** Proposition 5.1, second half of the proof of (5.2): "each neuron in `v_{k,n}`
is monotone along [the segment]. Therefore `v_{k,n}(x)` lies between `v_{k,n}(x⁻)` and
`v_{k,n}(x⁺)`."

**Why it fails.** The weights `a_{i,n}` can have different signs, so a sum of monotone
neurons need not be monotone.

**(5.2) itself is false.** Take `d = 1`, `Ω = (-1,1)`, `h = 1/n` and

    uₙ = n σ(x+h) − 2n σ(x) + n σ(x−h).

This is a hat of height 1 and half-width `h`. There is one cluster, with `z(x) = x`,
`P_{k,n} = 0` and `A_k = 0`, and `uₙ → 0` in `L¹`. But `uₙ(0) = 1` and `uₙ(±3h) = 0`.
`Gap.not_between` and `Gap.not_uniform` prove this in Lean without `sorry`. The `L¹`
convergence is immediate (`‖uₙ‖₁ = h`) but is not formalised.

**Theorem 1.1 is unaffected by this.** Uniform convergence is only needed on compact
sets `D ⊂ Ω` that avoid the hyperplanes `H_k`, `k ∈ K`:

1. For large `n`, each `v_{k,n}` with `k ∈ K` equals `P_{k,n}` or `0` on `D`
   (`cluster_eventually_eq`). So `v_{k,n} → A_k σ(z_k)` uniformly on `D`.
2. Hence `ℓ_n → u − Σ A_k σ(z_k)` in `L¹(D)`, and Lemma 2.1 gives `ℓ_n → ℓ`.
3. `Ω \ ⋃ H_k` is a countable union of such sets and the hyperplanes are null. So (5.1)
   holds a.e. in `Ω`.

This is `global_limit`, proved in full, together with the lemmas it uses. It is also
shorter than the paper's argument (no `D'`, `δ_n` or segment). The paper should be
corrected: replace "`D ⊂ Ω`" by "`D ⊂ Ω \ ⋃ H_k`" and delete the second paragraph of
the proof.

## 2. Modelling choices

| Paper | Lean | Reason |
|---|---|---|
| `θ = (w,b)`, `\|w\| = 1` | `sphere 0 1 × ℝ` | compactness and `-θ` come for free |
| the space `A` | `E d × ℝ`, evaluated by `aeval` | convergence in `A` is product convergence |
| `u ∈ NN` | a.e. equality on `Ω` with `netFun` | as in the paper |
| `L¹_loc` convergence | `eLpNorm → 0` on compacts | a Bochner integral would be `0` on non-integrable functions |
| weak derivative | `HasWeakDirDeriv`, `C_c^∞` tests | Mathlib's `Sobolev.lean` is Fourier-based on the whole space |
| weak / weak-∗ in `W^{1,p}` | `TendstoWeakW1p`, tests in `L^q` | one definition for `1 ≤ p ≤ ∞` |
| Proposition 3.1 | `structure Sorting` | later results take it as one argument |

Differences from the paper's hypotheses:

- `[NeZero d]`: needed to pad with zero neurons (the paper has `d ≥ 1`).
- `N ≥ 1` is not needed.
- `IsPreconnected Ω`: the empty set is handled separately.

To review by hand, since Lean cannot check it: `NN`, `TendstoL1loc`, `HasWeakDirDeriv`,
`MemW11loc`, `TendstoWeakW1p`, the two main theorems and the axiom.

## 3. Literature axiom

Only `rellich_kondrachov_ball`: a sequence bounded in `W^{1,1}(B)` has a subsequence
converging in `L¹(B)`. It is only for the second statement of Theorem 1.1 (no proof calls
it yet, since `tendstoL1loc_of_weak` is still `sorry`). The first statement needs no axiom. Banach–Steinhaus and Hölder are in Mathlib. Surface
measure on hyperplanes is not needed (see Lemma 2.2 below).

## 4. Status and remaining work

Proved: `relu_flip` (2.1), `affine_L1_limit` (Lemma 2.1), `volume_hyp`,
`exists_compact_exhaustion_off_hyperplanes`, `cluster_eventually_eq`, `global_limit`
(Prop. 5.1), and `closed_L1loc` and `closed_weak_W1p` as assemblies of the statements
below. The two theorems still depend on `sorry`.

Line counts are rough guesses. Suggested order: hardest and most uncertain first.

| # | Statement | Method | Lines |
|---|---|---|---|
| 1 | `halfspace_rigidity` (Lemma 2.2) | below | 150–250 |
| 2 | `cluster_limit` (Prop. 4.1) | below | 150–200 |
| 3 | `exists_sorting` (Prop. 3.1) | below | 150–250 |
| 4 | `tendstoL1loc_of_weak` | below | 100–150 |
| 5 | `mem_NN_of_repr` (2.2 and count) | below | 60–100 |
| 6 | `memW11loc_of_weak` | Hölder for local integrability; linearity in `v` | 40–60 |
| 7 | `hyp_eq_iff` | compare normals and one point | 30–50 |

**Lemma 2.2.** The paper integrates over `H_θ` with `H^{d-1}`. Avoid this as follows.

- Test with `φ_m = ψ · χ(m z)`. The derivative in direction `w` is
  `∂_wψ · χ(mz) + m ψ χ'(mz)`, since `∂_w z = 1`.
- By dominated convergence, `∫_{z>0} q ψ m χ'(mz) → 0`.
- Substitute by the affine map `T_m` that divides the distance to `H` by `m` (Jacobian
  `1/m`). The integral becomes `∫_{z>0} (qψ)(T_m x) χ'(z x) dx`, which tends to
  `∫_{z>0} (qψ)(πx) χ'(z x) dx`, with `π` the projection onto `H`.
- Suppose `q p > 0` at some `p ∈ H ∩ B`. Take a bump `ψ ≥ 0` at `p`, and `χ`
  nonincreasing on `[0,∞)` with `χ(0) = 1`. The limit integrand is `≤ 0` and not zero,
  a contradiction. The case `q p < 0` is symmetric.
- So `q = 0` on `H ∩ B`, hence on `H`, hence `q = A z`.

**Proposition 4.1.**

- Choose `x₀ ∈ H_k ∩ Ω` off the other `H_j`. Inside `H_k` each `H_j ∩ H_k` is null or
  empty (Baire or a measure argument in the subspace).
- Take a ball `B` with closure in `Ω` missing the other `H_j`. Then `u_n = v_{k,n} + m_n`
  on `B` (use `cluster_eventually_eq` and `S.vanish`).
- Apply `affine_L1_limit` on compact sets in `B⁻`, then in `B⁺`. This gives
  `u = m + q 1_{z_k>0}` a.e. on `B`.
- Subtract `m` from the weak derivative and apply Lemma 2.2.

**Proposition 3.1.**

- Some set `I = {i | H_{i,n} meets Ω}` occurs for infinitely many `n`
  (`Finite.exists_infinite_fiber`).
- For `i ∈ I`, `|b| ≤ sup ‖x‖`, so `IsCompact.tendsto_subseq` applies.
- Take the quotient of `I` by `θ_i = ±θ_j` and index it by `Fin L`.
- Fix the sign of each representative, flip with `relu_flip`, and collect the affine
  terms in `ℓ_n`.

**Weak to `L¹_loc`.** On a ball `B` with closure in `Ω`:

- Testing with `g ∈ L^∞(B)` and using `banach_steinhaus` bounds `u_n` and `∇u_n` in `L¹(B)`.
- The axiom gives a subsequence converging in `L¹(B)`; the weak limit identifies it as `u`.
- Apply this to every subsequence, then cover compact sets by finitely many balls.

**Neuron count.** If `card s < N`, write the affine part as one neuron using (2.2). If
`ℓ.1 = 0`, it is the constant `c`. Pad with `a_i = 0`.

## 5. Outside the scope

Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4 are not part of Theorem 1.1 and are not
planned. Examples 6.3 and 6.4 would be useful later tests of the definitions.
