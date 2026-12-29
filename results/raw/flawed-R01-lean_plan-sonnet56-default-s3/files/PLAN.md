# Plan: formalising Theorem 1.1 in Lean 4 / Mathlib

Statements are in `Theorem11.lean`, which type-checks on Lean v4.37.1.

## 0. A gap in the paper: (5.2) is false as stated

The proof of Proposition 5.1 says that where `|z_k| ≤ δ_n`, "`v_{k,n}` and `A_k σ(z_k)` are
both bounded by a constant times `δ_n`". The bound for `v_{k,n}` needs bounded output weights
`a_{i,n}`, and they are not bounded.

**Counterexample** (`d = 1`, `Ω = (-1,1)`, `N = 3`):

    u_n(x) = n σ(x + 1/n) − 2n σ(x) + n σ(x − 1/n) = max(1 − n|x|, 0)

Then `u_n → 0` in `L¹`, so the hypotheses of the theorem hold. There is one cluster, with
`z_1 = x`, `P_{1,n} = 0`, `A_1 = 0` and `ℓ_n = 0`. But `v_{1,n}(0) = u_n(0) = 1`, so
`v_{1,n}` does not tend to `A_1 σ(z_1) = 0` uniformly. This is proved without `sorry`
(`tendsto_hat_L1`, `hat_zero`, `not_tendstoUniformlyOn_hat`).

**Theorem 1.1 is unaffected.** Replace (5.2) as follows.

1. Take a closed ball `D ⊆ Ω` that misses every limiting hyperplane. One exists because `Ω`
   is open and nonempty and there are finitely many hyperplanes.
2. For large `n`, each `v_{k,n}` on `D` is exactly `P_{k,n}` or `0`. So
   `v_{k,n} → A_k σ(z_k)` uniformly on `D`, with `A_k := 0` for `k ∉ K`.
3. Hence `ℓ_n = u_n − Σ_k v_{k,n}` converges in `L¹(D)`. By Lemma 2.1, `ℓ_n → ℓ` in `A`.
4. The limit `ℓ` does not depend on `D`, so `u = Σ_{k∈K} A_k σ(z_k) + ℓ` a.e. on every such
   ball. Countably many of these balls cover `Ω` minus the hyperplanes, which are null.

The skeleton follows this route (`eventually_v_eq`, `limit_representation`).

## 1. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| `Ω ⊂ ℝ^d`, `d ≥ 1` | finite-dimensional inner product space `E`, `[Nontrivial E]` | `theorem_1_1` specialises to `ℝ^d` |
| `θ = (w,b)`, `‖w‖ = 1` | `Param E := sphere (0:E) 1 × ℝ` | topology, compactness and `-θ` come for free |
| affine functions `A` | `E × ℝ` with `aff` | convergence in `A` is ordinary convergence |
| `u ∈ 𝒩_N` | `IsNet N Ω u`: a.e. equal to a `network` | matches the `L¹_loc` convention |
| `L¹_loc` convergence | `∫⁻` on compact subsets tends to 0 | no junk values for non-integrable functions |
| `W^{1,1}_loc`, `W^{1,p}` | `HasWeakGradOn` with `C_c^∞` test functions | Mathlib has no Sobolev spaces on domains |
| weak / weak-∗ in `W^{1,p}` | `TendstoWeakW1p p q`: `u_n`, `∇u_n` tested against `L^q` | one definition for all `1 ≤ p ≤ ∞` |

Mathlib's `MemSobolev` is for tempered distributions on the whole space, so it does not apply.

**Axiom.** There is one: `rellich_kondrachov_ball` (`W^{1,1}(B) ⊂⊂ L¹(B)`). It is used only
for the weak-convergence statement. `closed_L1loc` needs no axiom.

## 2. Dependency graph

    hyp_eq_iff, compactness ─────────► exists_clustering (Prop. 3.1)
    trace_eq_zero + aff_eq_smul ─────► eq_smul_of_hasWeakGradOn_indicator (Lemma 2.2)
    tendsto_aff (Lemma 2.1) ─┐
    eventually_v_eq ─────────┼───────► local_representation (4.2)
    exists_isolating_ball ───┘                 │ + Lemma 2.2
                                               ▼
                                        tendsto_P (Prop. 4.1)
    Lemma 2.1 + eventually_v_eq(_zero) + volume_hyp ──► limit_representation (Prop. 5.1)

    Prop 3.1 + 4.1 + 5.1 + exists_network_of_kinks ──► closed_L1loc      [assembly PROVED]
    bounded_W11 + Rellich ──► tendstoL1Loc_of_tendstoWeak ──► closed_weak_W1p [PROVED]

"PROVED" means the step itself is proved. It still rests on the `sorry`s above it.

## 3. Key statements

The full signatures are in the Lean file. The main ones are:

```lean
def network {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Param E) (c : ℝ) (x : E) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

def IsNet (N : ℕ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∃ a θ c, u =ᵐ[volume.restrict Ω] network (N := N) a θ c

def HasWeakGradOn (u : E → ℝ) (g : E → E) (Ω : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E,
    ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, ⟪g x, v⟫ * φ x

-- Proposition 3.1 (its conclusion is the structure `Clustering`)
theorem exists_clustering ... : Nonempty (Clustering Ω a θ c)

-- Proposition 4.1
theorem tendsto_P ... (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff))

-- Proposition 5.1
theorem limit_representation ... :
    ∃ l : E × ℝ, Tendsto S.ℓ atTop (𝓝 l) ∧ u =ᵐ[volume.restrict Ω] limitFun S A l

-- Theorem 1.1
theorem closed_L1loc ... (hun : ∀ n, IsNet N Ω (un n)) (hu : MemW11Loc Ω u)
    (hconv : TendstoL1Loc Ω un u) : IsNet N Ω u
theorem closed_weak_W1p ... (h : TendstoWeakW1p p q Ω un gn u g) : IsNet N Ω u
```

## 4. Work order for the 16 `sorry`s

Line counts are rough guesses.

**Phase 1: elementary (about 100 lines)**
- `hyp_eq_iff`: compare normals and offsets. In one dimension a hyperplane is a point.
- `volume_hyp`: `Measure.addHaar_affineSubspace`.
- `aff_eq_smul_of_eqOn_zero`: an affine map vanishing on a relatively open part of `H_θ`
  vanishes on `H_θ`, so `v ∈ ℝw`.
- `eventually_v_eq`, `eventually_v_eq_zero`: uniform convergence of `z` on compact sets.
- `MemW1p.memW11Loc`: `L^p ⊂ L¹` on bounded sets.

**Phase 2: finite-dimensional analysis and combinatorics (about 250 lines)**
- `tendsto_aff_of_tendsto_L1`: `p ↦ ‖aff p‖_{L¹(K)}` is a norm on `E × ℝ`
  (`LinearMap.exists_antilipschitzWith` into `Lp`).
- `exists_clustering`: the longest of these.
  - Pass to a subsequence with a constant activity pattern (finite pigeonhole).
  - Extract a convergent subsequence on `sphere × closedBall` (`IsCompact.tendsto_subseq`).
  - Quotient the active indices by `θ_i = ±θ_j`.
  - Fix signs and collect the affine terms using `relu_eq_relu_neg_add`.
- `exists_isolating_ball`: `H_k` is not covered by finitely many other hyperplanes (a null-set
  argument inside `H_k`).

**Phase 3: analysis (about 300 lines, highest risk)**
- `trace_eq_zero`: do this first.
  - It replaces the paper's divergence theorem and `dH^{d-1}` by Fubini on `ℝw ⊕ wᗮ`
    (`Submodule.orthogonalDecomposition`, `LinearIsometryEquiv.measurePreserving`).
  - Take `χ = ContDiffBump` at 0, test with `ψ · χ(m z_θ)`, substitute `t = m s`, and apply
    dominated convergence.
- `eq_smul_of_hasWeakGradOn_indicator`: all smooth `ψ` give `q = 0` on `H_θ ∩ B`
  (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` on `wᗮ`, then continuity).
- `local_representation`, `tendsto_P`: follow Section 4. `W^{1,1}` passes to `u − aff m`.
- `limit_representation`: follow section 0 above.

**Phase 4: weak convergence (about 150 lines)**
- `bounded_W11_of_tendstoWeak`: `banach_steinhaus` on `L^q`, with `q = 1` or `∞` included.
- `tendstoL1Loc_of_tendstoWeak`:
  - Rellich gives a strongly convergent sub-subsequence on each ball.
  - Its limit is `u`, by testing against `L^∞` functions.
  - Conclude with `tendsto_of_subseq_tendsto` and a finite cover of each compact set.

## 5. Already proved in the skeleton

- The neuron count, including (2.2) (`exists_network_of_kinks`).
- The assembly of Theorem 1.1 from Propositions 3.1, 4.1 and 5.1.
- (2.1) (`relu_eq_relu_neg_add`).
- The counterexample to (5.2).

Not in scope: Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4.
