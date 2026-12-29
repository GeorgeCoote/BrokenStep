# Lean 4 formalisation plan: Theorem 1.1

Companion file: `lean/Theorem11.lean` (Lean 4 + Mathlib).
Check with `cd ~/mathlib_env && lake env lean <absolute path to lean/Theorem11.lean>`.

It type-checks with **no `axiom`** and **four `sorry`s**. So Theorem 1.1 is *not yet* fully
machine-checked. What is checked is that these four statements imply it.

## 0. The paper's proof has an error in Proposition 5.1

**Claim (5.2):** `v_{k,n} → A_k σ(z_k)` uniformly on compact `D ⊂ Ω`. **This is false.**

On `Ω = (-1,1)`, with `N = 3`, take

    u_n = n σ(x + 1/n) − 2n σ(x) + n σ(x − 1/n).

* This is a hat of height 1 and width `2/n`, so `u_n → 0` in `L¹`, and `0 ∈ W^{1,1}`.
* All three kinks tend to `0`, so there is one cluster, with `z(x) = x`.
* `P_n = 0`, so `A = 0`.
* But `v_n(0) = u_n(0) = 1` for every `n`.

**Faulty step:** "each neuron in `v_{k,n}` is monotone along [the segment]. Therefore `v_{k,n}(x)`
lies between `v_{k,n}(x−)` and `v_{k,n}(x+)`." The weights `a_{i,n}` have mixed signs, so a sum of
monotone neurons need not be monotone.

Checked in Lean, without `sorry`: `Counterexample.not_uniform`, `Counterexample.tendsto_hat_L1`,
`Counterexample.hat_zero`, and the identity `Counterexample.P_eq_zero`.

**Theorem 1.1 survives.** Uniform convergence near `H_k` is never needed, because
`Z = ⋃ H_k` is a null set:

1. On a closed ball in `Ω \ Z`, every `z_{i,n}` eventually has the sign of its limit. So
   `∑_k v_{k,n} → S := ∑_{k∈𝒦} A_k σ(z_k)` uniformly there.
2. Hence `ℓ_n = u_n − ∑_k v_{k,n}` converges to `u − S` on that ball. Lemma 2.1 gives `ℓ_n → ℓ`.
3. On every other such ball `u_n → S + ℓ`, so `u = S + ℓ` a.e. on `Ω \ Z`, and therefore on `Ω`.

This replaces the whole `D ⊂ D′`, `δ_n`, `x±` argument. It is proved in Lean as
`proposition_5_1`, using only the proved results `lemma_2_1` and `Sorting.eventually_cluster`.
**The paper should be corrected in the same way**: delete (5.2) and use the argument above.

## 1. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| `θ = (w,b)`, `|w| = 1` | `θ : E d × ℝ` with `‖θ.1‖ = 1` | `−θ` and limits come for free |
| space `𝒜` of affine functions | the same type `E d × ℝ`, evaluated by `aff` | `z_θ = aff θ`; convergence in `𝒜` is product convergence |
| `u ∈ 𝒩_N` | `MemNN`: a.e. equal on `Ω` to an `IsNet` | as in the paper |
| `W^{1,1}_loc` | `HasWeakGrad`, `MemW11loc` | Mathlib has no Sobolev spaces on domains |
| `L¹_loc` convergence | core theorem assumes only **weak** `L¹_loc` | see below |
| weak / weak-∗ `W^{1,p}` | `WeakTendstoW1p`: test `u_n`, `∇u_n` against `L^q` | standard characterisation, taken here as the definition |
| connected | `IsPreconnected` | also covers `Ω = ∅` |
| `d ≥ 1` | not assumed | for `d = 0` the hypotheses cannot hold when `N ≥ 1` |

**No Rellich–Kondrachov axiom.** The proof only uses convergence in Lemma 2.1 and in step 2 above,
and weak `L¹` convergence is enough for both. Weak `W^{1,p}` convergence implies it directly. So
both statements of Theorem 1.1 follow from one core theorem, and no axiom is needed.

## 2. Key definitions

```lean
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def σ (t : ℝ) : ℝ := max t 0
def aff (p : E d × ℝ) (x : E d) : ℝ := ⟪p.1, x⟫ + p.2
def hyp (θ : E d × ℝ) : Set (E d) := {x | aff θ x = 0}

def network (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * σ (aff (θ i) x) + c

def IsNet (N : ℕ) (f : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ), (∀ i, ‖(θ i).1‖ = 1) ∧ f = network a θ c

def MemNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ f, IsNet N f ∧ u =ᵐ[volume.restrict Ω] f

structure HasWeakGrad (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop where
  locInt : LocallyIntegrableOn u U
  locInt_grad : LocallyIntegrableOn g U
  ibp : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x

def MemW11loc (U : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad U u g
```

The file also defines `TendstoL1loc`, `WeakTendstoL1loc`, `WeakTendstoW1p`, `cluster` (`v_{k,n}`),
`clusterAff` (`P_{k,n}`) and the structure `Sorting`. `Sorting` packages the whole conclusion of
Proposition 3.1: subsequence, clusters, limit hyperplanes, re-oriented parameters, `ℓ_n`, (3.2),
(i) and (ii). Part (i) is stored in the stronger form `neg_of_miss` (`z_k < 0` on `Ω`).

## 3. Results and dependencies

```
lemma_2_1 ───────────────┬──────────────► formula_4_2* ──┐
                         │                                │
proposition_3_1* ──► Sorting ──► exists_generic_ball* ────┤
                         │       lemma_2_2* ──────────────┼─► proposition_4_1 ─┐
                         │       memW11loc_sub_aff ───────┘                    │
                         └─► eventually_cluster ─► proposition_5_1 ◄───────────┘
                                                        │
                     isNet_of_finset ─► closed_of_weakL1loc ─► theorem_1_1
                                                            └► theorem_1_1_sobolev
                                                   (* = still sorry)
```

| Lean name | Paper | Status |
|---|---|---|
| `volume_hyp` | used implicitly | proved |
| `lemma_2_1` | Lemma 2.1, weak form | proved |
| `lemma_2_2` | Lemma 2.2 | **sorry** |
| `memW11loc_sub_aff` | used in Prop 4.1 | proved |
| `proposition_3_1` | Prop 3.1 | **sorry** |
| `Sorting.eventually_cluster` | sign argument in §4, §5 | proved |
| `exists_generic_ball` | start of proof of Prop 4.1 | **sorry** |
| `formula_4_2` | (4.2) | **sorry** |
| `proposition_4_1` | Prop 4.1 | proved from the three above |
| `proposition_5_1` | Prop 5.1 (**new proof**) | proved |
| `isNet_of_finset` | neuron count, padding | proved |
| `closed_of_weakL1loc` | Theorem 1.1, core | proved from the above |
| `theorem_1_1`, `theorem_1_1_sobolev` | Theorem 1.1 | proved from the core |

The central statements:

```lean
theorem proposition_3_1 {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ) (c : ℕ → ℝ)
    (hθ : ∀ n i, ‖(θ n i).1‖ = 1) : Nonempty (Sorting Ω a θ c)

lemma lemma_2_2 {θ : E d × ℝ} (hθ : ‖θ.1‖ = 1) {x0 : E d} {r : ℝ}
    (hmeet : (hyp θ ∩ ball x0 r).Nonempty) (q : E d × ℝ)
    (hw : MemW11loc (ball x0 r) ({y | 0 < aff θ y}.indicator (aff q))) :
    ∃ A : ℝ, q = A • θ

-- with S : Sorting Ω a θ c, and hlim : weak L¹_loc convergence along S.φ
theorem proposition_4_1 (ho : IsOpen Ω) (hlim : …) (hu : MemW11loc Ω u)
    {k : Fin S.L} (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • S.lim k))

theorem proposition_5_1 … (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • S.lim k))) :
    ∃ ℓ, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ S.active, A k * σ (aff (S.lim k) x) + aff ℓ x

theorem theorem_1_1 {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ} (hun : ∀ n, MemNN N Ω (un n))
    (hlim : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) : MemNN N Ω u
```

## 4. Remaining work, in suggested order

### 4.1 `exists_generic_ball` (easy)
Work in the hyperplane `H_k`, a translate of `(ℝ ∙ w_k)ᗮ`, which is a complete space. For each
`j ≠ k` the set `H_k \ H_j` is open and dense in `H_k`, because `H_j ≠ H_k`. Apply
`dense_iInter_of_isOpen` to get `x0 ∈ H_k ∩ Ω` off all the other `H_j`. Then take a small closed
ball inside the open set `Ω \ ⋃_{j≠k} H_j`.

### 4.2 `proposition_3_1` (routine, mostly bookkeeping)
1. For each `n` record which neurons meet `Ω` (a map `Fin N → Bool`). One pattern occurs
   frequently; extract it with `Filter.extraction_of_frequently_atTop`.
2. For `i ∈ I`, `|b_{i,n}| ≤ ρ`. Apply `IsCompact.tendsto_subseq` once, to the whole tuple in
   (sphere × interval)^`I`.
3. Quotient `I` by `θ_i = θ_j ∨ θ_i = −θ_j`, and number the classes with `Fintype.equivFin`.
4. Orient each representative using preconnectedness and the intermediate value theorem.
5. Flip signs using `σ t = σ (−t) + t`, and collect the affine terms in `ℓ_n`.
6. For (ii): `N` classes force `I` to be everything, with singleton classes and no flips.

### 4.3 `formula_4_2` (moderate)
For large `n`, `eventually_cluster` makes each `v_{j,n}`, `j ≠ k`, affine on the closed ball, so
`u_n = v_{k,n} + m_n`. Choose small closed balls `K⁻ ⊂ B⁻` and `K⁺ ⊂ B⁺`. Apply `lemma_2_1` on
`K⁻` to get `m_n → m`, and on `K⁺` to get `P_{k,n} → q`. To obtain `u = m` on all of `B⁻`, cover
it by such balls; the limit `m` is the same for all of them. Do the same on `B⁺`, and discard the
null set `H_k`.

### 4.4 `lemma_2_2` (the main analytic step)
The paper integrates over `H_θ` with `dℋ^{d−1}`. In Lean it is easier to avoid surface measure:

* Test `hw.ibp` in direction `w` with `φ_m(x) = ψ(x) χ(m z(x))`, where `ψ` is supported in `B`,
  and `χ(t) = Real.smoothTransition (2 − t²)`.
* By dominated convergence every term tends to 0 except `∫_{z>0} q ψ m χ′(m z)`. So that term
  tends to 0 too.
* Substitute `x = S_m y := y − (1 − 1/m) z(y) w`. Here `det = 1/m`
  (`Matrix.det_one_add_replicateCol_mul_replicateRow`) and `z(S_m y) = z(y)/m`. The term becomes
  `∫_{z>0} (qψ)(S_m y) χ′(z y) dy`. It converges to `∫_{z>0} (qψ)(Π y) χ′(z y) dy`, where
  `Π y = y − z(y) w`. The supports give a bounded domination region.
* Take `ψ = q·η` with `η ≥ 0` a bump. The integrand has one sign, since `χ′ ≤ 0` on `[0,∞)`.
  Hence `q = 0` on `H ∩ B`.
* An affine function vanishing on a relatively open subset of `H` is a multiple of `z_θ`.

This step is a sketch that I have not checked in Lean.

## 5. Out of scope
Section 6 (Corollaries 6.1 and 6.2, Examples 6.3 and 6.4) is not part of the proof of Theorem 1.1.
Corollary 6.1 would additionally need weak sequential compactness in `W^{1,p}(Ω)`.
