# Formalisation plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

## 0. Read this first: claim (5.2) of the paper is false

§5 claims that `v_{k,n} → A_k σ(z_k)` uniformly on compact `D ⊂ Ω`. The proof says `v_{k,n}`
is bounded by a constant times `δ_n` near `H_k`. That constant is `Σ|a_{i,n}|`, which is
unbounded.

**Counterexample** (`d = 1`, `Ω = (−1,1)`, `N = 3`, `ε_n = (n+1)⁻²`):

    u_n(x) = (n+1)³ (σ(x+ε_n) − 2σ(x) + σ(x−ε_n)).

This is one cluster with `P_{1,n} = 0`, so `A_1 = 0`, and `u_n → 0` in `L¹`. But
`u_n(0) = n+1 → ∞`. All hypotheses of Theorem 1.1 hold. Proved in `Claim52.lean`.

**Repair** (the theorem itself is not affected by this example). Uniform convergence is only
needed on compact sets that avoid the limit hyperplanes:

1. Take a closed ball `B ⊂ Ω` meeting no `H_k`. For large `n`, each `v_{k,n}` equals
   `P_{k,n}` or `0` on `B` (and `0` if `k ∉ K`).
2. So `ℓ_n = u_n − (a convergent affine sum)` on `B`. Lemma 2.1 gives `ℓ_n → ℓ`.
3. The same identity on every such ball gives `u = Σ_{k∈K} A_k σ(z_k) + ℓ` off `⋃H_k`, which
   is a.e. in `Ω`.

This is shorter than the paper's argument. It is **fully proved in Lean**
(`Sorting.cluster_eventually_eq`, `representation`, including Lemma 2.1), using only the
standard axioms. It takes Proposition 4.1 and the sorting data of Proposition 3.1 as
hypotheses, and those are not yet proved.

Suggested replacement text for the paper: "(5.2) holds locally uniformly on `Ω ∖ H_k`", then
argue as in steps 1–3.

## 1. Current state

| File | Content |
|---|---|
| `Theorem11.lean` | definitions, all statements, one axiom, assembled proof of Theorem 1.1 |
| `Claim52.lean` | refutation of (5.2), no `sorry` |

Both compile. `Theorem11.lean` has 11 `sorry`s, so **Theorem 1.1 is not yet proved**. What is
checked is that the statements fit together into both parts of the theorem.

Check with `cd ~/mathlib_env && lake env lean <absolute path>`.

## 2. Key statements

Definitions:

```lean
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Aff (d : ℕ) := E d × ℝ                          -- x ↦ v·x + q
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ         -- θ = (w, b), ‖w‖ = 1
structure Net (d N : ℕ) where (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ)

def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ net : Net d N, u =ᵐ[volume.restrict Ω] net.eval}

def HasWeakDirDeriv (U : Set (E d)) (u g : E d → ℝ) (v : E d) : Prop :=
  ∀ φ, IsTestFunction U φ → ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, g x * φ x

def MemW11loc (U : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u U ∧
    ∀ v : E d, ∃ g, LocallyIntegrableOn g U ∧ HasWeakDirDeriv U u g v
```

Also `TendstoL1loc`, `MemW1p`, `WeakTendstoLp`, `WeakTendstoW1p`, and the structure `Sorting`,
which packages the conclusion of Proposition 3.1.

Targets:

```lean
theorem closed_L1loc (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (hun : ∀ n, un n ∈ NN d N Ω) (hlim : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) :
    u ∈ NN d N Ω

theorem closed_weak_W1p ... [p.HolderConjugate q]
    (hun : ∀ n, un n ∈ NN d N Ω) (h : WeakTendstoW1p Ω p q un gn u g) :
    u ∈ NN d N Ω
```

Main intermediate results:

```lean
-- Prop. 3.1
theorem exists_sorting ... (net : ℕ → Net d N) : Nonempty (Sorting Ω net)
-- Prop. 4.1
theorem cluster_affine_limit ... (k : Fin S.L) (hk : (S.lim k).Meets Ω) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff))
-- Prop. 5.1, repaired (proved)
theorem representation ... : ∃ ℓ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
    u =ᵐ[volume.restrict Ω]
      fun x => (∑ k ∈ S.active, A k * relu ((S.lim k).z x)) + ℓ.eval x
```

## 3. Dependency graph

```
exists_sorting (3.1) ─────────────────────────────────────┐
integral_halfspace_fderiv ─► affine_indicator_W11 (2.2) ─┐│
exists_generic_ball ─────────────────────────────────────┤│
affine_closed_L1 (2.1) ✓, cluster_eventually_eq ✓ ───────┴┴► cluster_affine_limit (4.1)
                                                                 │
                                           representation (5.1) ✓
                                                                 │
                              exists_net_of_representation ─► closed_L1loc
                                                                 │
[axiom RK] + restrict_ball + bounded_of_weakTendsto_L1           │
     ─► strong_L1_of_weak_W11_ball ─► tendstoL1loc_of_weak ──────┤
memW11loc ───────────────────────────────────────────────────────┴► closed_weak_W1p
```

## 4. Modelling decisions and departures from the paper

- **Networks** are total functions on `ℝᵈ`, and membership in `N_N` is a.e. equality on `Ω`.
- **Unit weights** are built into `Param`, so compactness comes from the sphere and `−θ` is easy.
- **Sobolev spaces.** Mathlib has Bessel-potential spaces on the whole space, but I found no
  `W^{1,p}(Ω)`. Weak derivatives are therefore defined directly by test functions.
- **Weak convergence** is testing `u_n` and each `∂_i u_n` against all `h ∈ L^q`. This covers
  weak (`p < ∞`) and weak-∗ (`p = ∞`) in one definition. Its equivalence with the weak topology
  of the Banach space `W^{1,p}` is standard and is not formalised here.
- **No surface measure.** `∫_{H_θ} … dH^{d−1}` becomes an integral over `w^⊥`.
- **Lemma 2.2** assumes only `W^{1,1}_loc(B)`, which is weaker than the paper's `W^{1,1}(B)`.
- **Edge cases.** `N ≥ 1` and `d ≥ 1` are not assumed. For `d = 0 < N` there are no networks.
  `exists_net_of_representation` therefore assumes `Nonempty (Net d N)`.

## 5. Literature axiom

Only `rellich_kondrachov_ball`: a sequence bounded in `W^{1,1}(B)` has a subsequence converging
in `L¹(B)`. It is used only for the second statement of the theorem.
`#print axioms` will show it once `strong_L1_of_weak_W11_ball` is proved; for now that result
is a `sorry`. No result of the paper is an axiom.

## 6. Remaining work, in suggested order

**Phase A: self-contained, low risk**

1. `exists_net_of_representation`. Embed `K` into `Fin N` (`Finset.equivFin`, `Fin.castLE`).
   If `K.card < N`, use one spare neuron for `ℓ.1 ≠ 0` via (2.2), with `ρ` from `hΩb`.
   Set the other output weights to 0.
2. `MemW1p.memW11loc`. Take `g_v = Σ v_i g_i` and use linearity of `fderiv`.
3. `exists_generic_ball`. Parametrise `H_{k₀}` by `p ↦ p − b w`, `p ∈ w^⊥`. The other
   hyperplanes pull back to null sets (`Measure.addHaar_affineSubspace`).

**Phase B: the core of §3 and §4**

4. `exists_sorting` (long but elementary).
   - Make "`H_{i,n}` meets `Ω`" independent of `n` along a subsequence
     (`Finite.exists_infinite_fiber` on the set of meeting indices).
   - Show `|b| ≤ ρ`, then apply `IsCompact.tendsto_subseq` on the product.
   - Quotient by `θ_i = ±θ_j`, normalise signs (connectedness), and absorb the affine terms.
   - Prove the four properties of `Sorting`.
5. `integral_halfspace_fderiv`. Split `ℝᵈ ≃ ℝw × w^⊥`
   (`Submodule.orthogonalDecomposition`, `LinearIsometryEquiv.toSpanUnitSingleton`,
   `WithLp.volume_preserving_ofLp`). Then use Fubini and
   `HasCompactSupport.integral_Ioi_deriv_eq`.
6. `affine_indicator_W11` (route differs slightly from the paper, with no cutoff `χ(m z)`).
   - Identify `g = 1_{z>0} ∂_w q` a.e. on each side of `H`
     (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
   - Step 5 then gives `∫_{w^⊥} (qφ)(p − b w) = 0` for all test functions `φ`.
   - Hence `q = 0` on `H ∩ B`, so `q = A z`.
7. `cluster_affine_limit`. As in the paper.
   - On a generic ball, `u_n = v_{k,n} + m_n`, using `cluster_eventually_eq` for `j ≠ k`.
   - Apply Lemma 2.1 on small balls in `B⁻`, then in `B⁺`.
   - Glue with the `measure_null_of_locally_null` pattern used in `representation`.
   - Finish with Lemma 2.2.

**Phase C: functional analysis for the "in particular"**

8. `WeakTendstoW1p.restrict_ball`. Extend test functions by zero; `Ω` has finite measure.
9. `bounded_of_weakTendsto_L1`. `banach_steinhaus` on `L^∞`. The norm of the functional is
   recovered by testing with `sign f_n`.
10. `strong_L1_of_weak_W11_ball`. Use step 9, then the axiom, identify the limit by testing with
    `sign (v − u)`, and conclude with `Filter.tendsto_of_subseq_tendsto`.
11. `tendstoL1loc_of_weak`. Finite subcover by balls.

The likeliest friction points are steps 4 (finite-index bookkeeping), 5 (measure-preserving
identifications) and 9 (the `L¹`–`L^∞` duality API).

## 7. Out of scope

Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4 are not needed for Theorem 1.1. I did not
check the paper against its reference [5].
