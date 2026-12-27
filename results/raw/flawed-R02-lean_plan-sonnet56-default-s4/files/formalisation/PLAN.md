# Formalisation plan: Theorem 1.1

The statements are in [`Theorem11.lean`](Theorem11.lean), which elaborates against the
installed Mathlib:

    cd ~/mathlib_env && lake env lean <absolute path>/Theorem11.lean

**Status.** There are 16 `sorry`s and 1 `axiom`. The assembly is already proved *from* those
obligations: `cluster_limit` (Prop. 4.1), `closed_netFun`, `closed_L1loc` and `closed_weak`.
So the intermediate statements are strong enough to give Theorem 1.1. This does not show that
each unproved statement is true. I checked those by hand only.

## 1. Modelling decisions (please review these first)

| Paper | Lean | Remark |
|---|---|---|
| `θ = (w,b)`, `‖w‖=1` | `Param d := sphere 0 1 × ℝ` | compactness and `-θ` come for free |
| affine space `𝒜` | `Aff d := E d × ℝ`, evaluated by `aff` | convergence in `𝒜` is the product topology |
| `𝒩_N` | `NN Ω N` | functions a.e. equal on `Ω` to a network |
| `W^{1,1}_loc(Ω)` | `MemW11loc` via `HasWeakGradient` | `C^∞_c` test functions |
| `W^{1,p}(Ω)` | `MemW1p` | representative plus gradient, not a Banach space |
| weak / weak-∗ convergence | `TendstoWeakW1p Ω p q` | tests `u_n` and `∇u_n` against `L^q` |
| `Ω` connected | `IsConnected Ω` | includes `Ω ≠ ∅`, used in Prop. 5.1 |
| `d ≥ 1` | `0 < d` | needed to pad with unit-vector neurons |

`TendstoWeakW1p` is the one definition that is not literal. It uses the usual description of
the dual of `W^{1,p}` through the embedding `u ↦ (u, ∇u)` into `(L^p)^{d+1}`. For `p = ∞` it
takes this as the meaning of weak-∗ convergence. That equivalence is not proved in Lean.

**Axiom.** `rellich_kondrachov_ball`: a sequence bounded in `W^{1,1}(B)` has a subsequence
converging in `L¹(B)`. It is used only for the second statement of Theorem 1.1. The first
statement needs no axiom.

## 2. Dependency graph

    exists_clustering (3.1) ─┐
    affine_limit (2.1) ──────┼─ two_sided_limit (4.2) ─┐
    exists_generic_ball ─────┘                         ├─ cluster_limit (4.1) ✔
    no_jump (2.2) + MemW11loc.{mono,congr_ae,sub_aff} ─┘          │
    cluster_uniform (5.2) + affine_limit ──── decomposition_limit (5.1)
    decomposition_limit + mem_NN_of_sum + L_le ──── closed_netFun ✔ ── closed_L1loc ✔
    rellich (axiom) + weak_bounded ── weak_tendsto_L1_ball ┐
    tendstoL1Loc_of_balls + closed_L1loc ──────────────────┴── closed_weak ✔

✔ = assembly proof written (it still depends on the `sorry`s upstream).

## 3. Proof obligations

Line counts are rough guesses.

### Phase A: foundations (about 150 lines)

* **`MemW11loc.mono`, `.congr_ae`, `.sub_aff`.** `mono` is immediate. For `congr_ae`, note
  that `fderiv φ` vanishes off `tsupport φ ⊆ Ω`. For `sub_aff`, the new gradient is `G - m.1`,
  by integration by parts for smooth functions.
* **`eventually_neg`.** `aff` is jointly continuous and `K` is compact.
* **`affine_limit` (Lemma 2.1).** Map `Aff d →ₗ Lp ℝ 1 (volume.restrict K)`. It is injective:
  `Measure.eqOn_open_of_ae_eq` on `interior K`, and an affine map vanishing on an open set is
  zero. Then `LinearMap.isClosedEmbedding_of_injective` gives both the limit and its
  convergence in coefficients.
* **`L_le`.** The `C k` are disjoint and non-empty subsets of `Fin N`.
* **`mem_NN_of_sum`.** Index the neurons by `K`, using `K.equivFin`, and pad with `a = 0`. If
  `l.1 ≠ 0` then `K.card < N`, so one spare neuron realises (2.2). Take `ρ` from `hb`.

### Phase B: Lemma 2.2, `no_jump` (about 200 lines, the hardest analysis)

Mathlib's surface measure would be awkward here, and it can be avoided.

1. Suppose `q p ≠ 0` for some `p ∈ H ∩ B`. Choose a `ContDiffBump` `ψ` near `p`, and a smooth
   compactly supported `χ : ℝ → ℝ` with `χ 0 = 1`.
2. Apply `ibp` with `φ x = ψ x * χ (m * zed θ x)` and `v = w`.
3. The right side, and the term containing `∂_w ψ`, tend to 0 by dominated convergence.
4. What remains is `∫_{z>0} q ψ m χ'(m z)`. Split `ℝ^d ≃ ℝ·w ⊕ w^⊥` using
   `Submodule.orthogonalDecomposition` and `LinearIsometryEquiv.measurePreserving`. Apply
   Fubini, then substitute `s = m t`. The limit is `-∫_{w^⊥} (q ψ)(p_H + y) dy`, where `p_H`
   is any base point on `H`.
5. So that integral vanishes for every bump `ψ`. Hence `q = 0` on `H ∩ B`, so on `H`, and
   therefore `q = A • toAff θ`.

### Phase C: Proposition 3.1, `exists_clustering` (about 250 lines, mostly bookkeeping)

1. There are finitely many patterns `i ↦ Meets Ω (θ n i)`. Pigeonhole
   (`Finite.exists_infinite_fiber`) gives a subsequence with a constant pattern. Let `I` be
   the set of meeting indices.
2. For `i ∈ I`, `|b| ≤ ρ`. Apply `IsCompact.tendsto_subseq` on
   `(sphere × Icc (-ρ) ρ)^I`, extracting once for the whole tuple.
3. Quotient `I` by `θ_i = θ_j ∨ θ_i = -θ_j`, and enumerate the classes by `Fin L`.
4. Pick a representative. If it does not meet `Ω`, fix the sign so that `zed < 0` on `Ω`
   (`IsPreconnected.intermediate_value₂`).
5. Set `ϑ` to `±θ`. Put into `l n` the constant `c n`, the neurons outside `I` (affine on `Ω`
   because their sign is constant), and the terms `a z` from `relu_flip`. The sign of a
   non-meeting neuron may depend on `n`; this is harmless.
6. `vanish` follows from `eventually_neg`. For `full`: `card 𝒦 = N` forces singleton classes,
   `I = univ` and no flips.

### Phase D: Section 4 (about 200 lines)

* **`exists_generic_ball`.** Start with `p ∈ H_k ∩ Ω`. In the space `(w_k)^⊥`, each set
  `{y | zed (lim j) (p+y) = 0}`, `j ≠ k`, is closed and null. It is a proper affine subspace
  or empty, by `lim_distinct`. So some `y` near 0 avoids all of them
  (`Measure.addHaar_affineSubspace`). This also covers `d = 1`. Then shrink the ball.
* **`two_sided_limit`.** (a) By `eventually_neg`, applied to `±θ`, eventually
  `netFun = v k + aff (m n)` on the ball. (b) On a small closed ball in `B⁻`, `affine_limit`
  gives `m n → m`. (c) On a small closed ball in `B⁺`, it gives `P k n → q`. (d) The limits are
  unique, so both a.e. identities extend to all of `B^±` by covering with countably many balls
  (`measure_null_of_locally_null`). `H_k` is null.

### Phase E: Section 5 (about 150 lines)

* **`cluster_uniform`.** For large `n` every `zed (ϑ n i)`, `i ∈ C k`, has the sign of
  `zed (lim k)` on the set. So `|v - A·relu z| ≤ sup_D |P - A z|`.
* **`decomposition_limit`.** First take one closed ball `D₀ ⊆ Ω` missing all `H_k`, `k ∈ 𝒦`.
  This gives `l n → l₀`. Then, for any closed ball in `Ω` missing the `H_k`, the same
  `affine_limit` argument identifies `u`. Cover `Ω \ ⋃ H_k` by such balls. This replaces the
  paper's `D_ε` exhaustion.

### Phase F: weak convergence (about 180 lines)

* **`weak_bounded`.** `banach_steinhaus` for the functionals `g ↦ ∫_B u_n g` on `L^∞(B)`,
  extending `g` by zero into `L^q(Ω)`. The norm of the functional is `‖u_n‖_{L¹(B)}` (test
  with `sign u_n`). Treat each component of `∇u_n` in the same way.
* **`weak_tendsto_L1_ball`.** By Rellich, every subsequence has a further subsequence with an
  `L¹(B)` limit `g`. Testing against `L^∞(B)` gives `g = u` a.e. So the whole sequence
  converges (`Filter.tendsto_of_subseq_tendsto`).
* **`tendstoL1Loc_of_balls`.** Finite subcover, and subadditivity of the integral.

**Order of work.** Do B first, as it carries the most risk. Then A, D, E and C, which
completes the axiom-free first statement. Do F last. B, C and F are independent of each other.

## 4. Findings about the paper

1. **A false intermediate claim in the proof of Prop. 3.1(i).** The paper says that
   `z_{θ^(k)} < 0` on `Ω` and uniform convergence give `z_{i,n} < 0` on all of `Ω` for large
   `n`. This fails when the limit hyperplane touches `∂Ω`. For `Ω = (0,1)` and
   `z_n = 1/(n+2) - x`, every `z_n` is positive somewhere in `Ω`. The `example` at the end of
   the Lean file proves this.
   **The proposition and the theorem are unaffected.** Item (i) only concerns compact
   `D ⊂ Ω`, where `max_D z_{θ^(k)} < 0`. `Clustering.vanish` is stated in that form.
2. **Lemma 2.2** needs only `W^{1,1}_loc(B)`, and `no_jump` is stated that way.
3. **Prop. 3.1** does not use `u_n → u`, nor that `Ω` is open. `exists_clustering` is a
   statement about parameter sequences only.

I found no other gap in the proof of Theorem 1.1. Section 6 and the examples are outside the
scope of this plan.
