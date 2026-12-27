# Lean 4 formalisation plan: Theorem 1.1

Companion file: `Theorem11.lean` (Lean 4 / Mathlib v4.37.1).
Check it with `cd ~/mathlib_env && lake env lean <absolute path>/Theorem11.lean`.

## 1. State of the skeleton

It type-checks, with 13 `sorry`s and one declared axiom (Rellich–Kondrachov on a ball).

**Proved already:**
- the final assembly of both statements of Theorem 1.1 (`theorem_1_1`, `theorem_1_1_weak`), from the `sorry`d intermediate results;
- the neuron count, including the padding lemma `memNN_of_sum`;
- (2.1), (2.2), `L ≤ N`, and two small API lemmas;
- the fact that a jump is not in `W^{1,1}_loc` (conditional on Lemma 2.2).

So the interfaces between Propositions 3.1, 4.1, 5.1 and the theorem fit together. It does **not** show that the `sorry`d statements are provable. I checked those by hand only.

`#print axioms` currently lists `sorryAx` and not the Rellich axiom, because the lemma that will use it is still `sorry`.

On the mathematics: I found no gap in the paper's proof of Theorem 1.1.

## 2. Key definitions

```lean
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Aff (d : ℕ) := E d × ℝ                         -- (v,q) ↦ ⟪v,x⟫ + q
def aff (θ : Aff d) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2

structure Net (d N : ℕ) where  a : Fin N → ℝ;  θ : Fin N → Aff d;  c : ℝ
def MemNN (N) (Ω) (u) : Prop :=
  ∃ p : Net d N, p.Normalised ∧ u =ᵐ[volume.restrict Ω] p.eval

structure HasWeakDirDeriv (U) (v) (f g : E d → ℝ) : Prop where
  locInt : LocallyIntegrableOn f U
  locInt_deriv : LocallyIntegrableOn g U
  integral_eq : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x in U, f x * fderiv ℝ φ x v = -∫ x in U, g x * φ x

def MemW11loc (Ω) (u) : Prop := ∀ v, ∃ g, HasWeakDirDeriv Ω v u g
def TendstoL1loc (Ω) (un) (u) : Prop := ∀ K ⊆ Ω, IsCompact K →
  Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)
```

Design choices:
- **One type `Aff d`** serves for affine functions and for neuron parameters. So `−θ` is the product negation, `P_{k,n}` is `∑ aᵢ • θᵢ`, and "converges in A" is ordinary convergence in a product.
- **Weak derivatives are defined by hand.** I found no Sobolev spaces on domains in Mathlib. Mathlib does have distributions (`Distribution.ofFun`, `lineDerivCLM`). A bridge lemma to these would be a worthwhile optional check.
- **`eLpNorm` is `∞` on non-measurable functions**, so `TendstoL1loc` cannot hold vacuously through non-measurability.

**Please review `WeaklyTendstoW1p`.** It says that `uₙ` and each `∂ⱼuₙ` converge against every `g ∈ L^q`. For `p = ∞` this is weak-∗ convergence. For `p < ∞` it equals weak convergence in `W^{1,p}` by Riesz representation and Hahn–Banach. That equivalence is a modelling choice and is not proved in the file.

## 3. The one axiom

`rellich_kondrachov_ball`: a sequence bounded in `W^{1,1}(B)` has a subsequence converging in `L¹(B)`. It is a standard result, not found in Mathlib, and is used only for the "in particular" statement. The first statement of Theorem 1.1 needs no axiom beyond Lean's usual three.

Nothing proved in the paper is assumed.

## 4. Important intermediate results

```lean
lemma lemma_2_1 : IsCompact K → (interior K).Nonempty →
  Tendsto (fun n => eLpNorm (aff (l n) - g) 1 (volume.restrict K)) atTop (𝓝 0) →
  ∃ l₀, Tendsto l atTop (𝓝 l₀) ∧ g =ᵐ[volume.restrict K] aff l₀

lemma lemma_2_2 : ‖θ.1‖ = 1 → Meets (ball x₀ r) θ →
  HasWeakDirDeriv (ball x₀ r) θ.1 ({x | 0 < aff θ x}.indicator (aff q)) g →
  ∃ A : ℝ, q = A • θ

theorem prop_3_1 : IsPreconnected Ω → Bornology.IsBounded Ω →
  (∀ n, (p n).Normalised) → Nonempty (Clustering Ω p)
  -- `Clustering` bundles the subsequence, clusters, θ^(k), ℓₙ, (3.2), (i), (ii)

theorem prop_4_1 (C : Clustering Ω p) : IsOpen Ω →
  TendstoL1loc Ω (fun n => (p n).eval) u → MemW11loc Ω u →
  ∀ k ∈ C.K, ∃ A : ℝ, Tendsto (fun n => C.P n k) atTop (𝓝 (A • C.θlim k))

theorem prop_5_1 (C) : IsOpen Ω → Ω.Nonempty → … →
  ∃ l, Tendsto C.ℓ atTop (𝓝 l) ∧
    u =ᵐ[volume.restrict Ω] fun x => (∑ k ∈ C.K, A k * relu (aff (C.θlim k) x)) + aff l x

theorem theorem_1_1 : 0 < d → IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
  (∀ n, MemNN N Ω (un n)) → TendstoL1loc Ω un u → MemW11loc Ω u → MemNN N Ω u
```

## 5. Dependency graph

```
(2.2) ─────────────────────────────────────────────┐
(2.1) ─► Prop 3.1 ─┬─► isolating ball ─┐           │
                   ├─► local affine ───┤           │
Lemma 2.1 ─────────┼─► local_limit (4.2)┴─► Prop 4.1 ─► Prop 5.1 ─► Thm 1.1 (L¹loc)
Lemma 2.2 ─────────┼──────────────────────┘   ▲                        │
                   └─► (5.2) uniform conv. ───┘ (into 5.1)             ▼
RK axiom + Banach–Steinhaus ─► weak ⇒ L¹loc ─────────────────► Thm 1.1 (weak)
```

## 6. Work packages

Sizes are rough guesses in lines of Lean.

| # | Target | Lean route | Size | Risk |
|---|---|---|---|---|
| 1 | `lemma_2_2` | §6.1 | 150–250 | **high** |
| 2 | `prop_3_1` | §6.2 | 150–200 | medium (bookkeeping) |
| 3 | `tendstoL1loc_of_weaklyTendsto` | §6.3 | 100–150 | medium |
| 4 | `exists_isolating_ball` | §6.4 | 50–80 | medium |
| 5 | `eventually_eq_cluster_add_aff` | Uniform convergence on the closed ball; `\|z_j\|` has a positive minimum; constant sign by `IsPreconnected.intermediate_value`. Absorb the positive neurons into `m`. | 50–70 | low |
| 6 | `local_limit` | On a compact `K` in the negative half-ball `uₙ = mₙ`, so apply Lemma 2.1. On the positive side `Pₖₙ = uₙ − mₙ`, apply it again. Get a.e. on the open half-balls by covering them with countably many closed balls. `H_k` is null. | 80–120 | low |
| 7 | `prop_4_1` | Combine 4, 6 and Lemma 2.2. Subtracting the smooth `aff m` preserves the weak derivative. Uniqueness of limits. | 30–50 | low |
| 8 | `tendstoUniformlyOn_cluster` | Sign matching on `{ε ≤ \|z_k\|}` once `sup_D \|z_{i,n} − z_k\| < ε`. | 40 | low |
| 9 | `prop_5_1` | Lemma 2.1 on one `D_ε` with non-empty interior gives `l`. Then exhaust `Ω` by countably many closed balls and `ε = 1/m`. Hyperplanes are null (`Measure.addHaar_affineSubspace`). | 80–120 | low |
| 10 | `lemma_2_1` | `Aff d → L¹(K)` is linear and injective on a finite-dimensional space, so `LinearMap.exists_antilipschitzWith` applies. | 40–60 | low |
| 11 | `hyp_eq_iff`, `hasWeakDirDeriv_of_contDiff`, `memW11loc_of_weaklyTendsto` | Linear algebra; `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`; linearity in `v` over the basis. | 60–90 | low |

### 6.1 Lemma 2.2: a deliberate change from the paper

The paper integrates over `H_θ` against `dH^{d−1}`. Avoid surface measure as follows.

1. Take `φ_m(x) = ψ(x) χ(m·z(x))` with `ψ, χ` smooth, compactly supported, `χ(0) = 1`. Then `∂_w φ_m = χ(mz) ∂_wψ + m χ'(mz) ψ`, since `‖w‖ = 1`.
2. In the weak-derivative identity, `∫ g φ_m → 0` and `∫ f χ(mz) ∂_wψ → 0` by dominated convergence. Hence `∫_{z>0} q ψ · m χ'(mz) dx → 0`.
3. Choose coordinates with `w` as first basis vector (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, `LinearIsometryEquiv.measurePreserving`, `volume_preserving_piFinSuccAbove`) and apply Fubini.
4. Substitute `s = mt`. Since `∫_0^∞ χ' = −1`, the limit is `−∫_{H} q ψ` over the `(d−1)`-dimensional coordinates.
5. Take `ψ = q·ρ` with `ρ ≥ 0` a `ContDiffBump`. Then `∫_H q² ρ = 0`, so `q = 0` on an open piece of `H`.
6. Linear algebra: `q` vanishes on all of `H`, hence `q = A • θ`.

Do this first. It is the only real analysis in the proof, and `d = 1` (a zero-dimensional hyperplane) must go through the same code.

### 6.2 Proposition 3.1

1. `Finite.exists_infinite_fiber` on `n ↦ {i | Meets Ω (θ i n)}` gives a subsequence with a fixed active set `I`.
2. For `i ∈ I`, `|bᵢ| ≤ ρ`. Apply `IsCompact.tendsto_subseq` once, to the whole tuple in `I → Aff d`.
3. Quotient `I` by `θᵢ = ±θⱼ`; index the classes by `Fin L`.
4. Pick a representative. Flip its sign if its hyperplane misses `Ω`, so that `z < 0` there. Flip the other members to match, putting `aᵢ zᵢ` into `ℓₙ` by (2.1). Inactive neurons and `c` also go into `ℓₙ`.
5. For (ii): `N` active clusters forces singleton classes and no sign change.

Treat `Ω = ∅` separately (`L = 0`).

### 6.3 Weak convergence implies `L¹_loc` convergence

1. On a ball `B` with closure in `Ω`, the maps `g ↦ ∫_B uₙ g` on `L^∞(B)` are pointwise bounded. `banach_steinhaus` then bounds `‖uₙ‖_{L¹(B)}`; do the same for each `∂ⱼuₙ`.
2. Apply the axiom to every subsequence.
3. Identify the `L¹` limit with `u` by testing against bounded functions.
4. Conclude with `Filter.tendsto_of_subseq_tendsto`, then cover `K` by finitely many balls.

### 6.4 Isolating ball

In the direction space `w_k^⊥`, each set `{y | z_j(x₁ + y) = 0}`, `j ≠ k`, is closed with empty interior, because distinct hyperplanes cannot contain one another. A finite union of such sets cannot cover a neighbourhood of `0`.

## 7. Order and file layout

1. Lemma 2.2 (risk retirement).
2. Proposition 3.1.
3. Lemma 2.1, then work packages 4–9.
4. The weak-convergence part (packages 3 and 11).

Once proofs grow, split into `Defs`, `Sobolev` (§2), `Clusters` (§3), `LocalLimit` (§4), `Main` (§5) and `Weak`. It is one file now so that it checks without a Lake project.

**Acceptance test:** no `sorry`; `#print axioms theorem_1_1` shows only `propext`, `Classical.choice`, `Quot.sound`; `theorem_1_1_weak` shows those plus `rellich_kondrachov_ball`.

## 8. Differences from the paper's statement

- `N ≥ 1` is dropped, since the argument also covers `N = 0`.
- `0 < d` is explicit.
- "Connected" includes non-empty (`IsConnected`). Proposition 5.1 needs this, or `ℓ` is not determined.
- Test functions are `C^∞`, where the paper's Lemma 2.2 uses `C¹_c`.
- Lemma 2.2 assumes only the weak derivative in the normal direction.

## 9. Out of scope

Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4 are not needed for Theorem 1.1. Example 6.4 (connectedness is necessary) would be a good later test of the definitions. `heaviside_not_memW11loc` already covers the core of Example 6.3.
