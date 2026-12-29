# Formalising Theorem 1.1 in Lean 4 / Mathlib

Companion file: `ReluClosedness.lean`. It type-checks against the installed Mathlib.

## 0. Read first: (5.2) in the paper is false

Proposition 5.1 claims `v_{k,n} → A_k σ(z_k)` uniformly on every compact `D ⊂ Ω`.
The proof bounds `v_{k,n}` near the kink by a constant times `δ_n`. That needs bounded weights
`a_{i,n}`, and they are not bounded.

**Counterexample** (`Ω = (-1,1)`, `N = 3`):
`u_n = n σ(x+1/n) − 2n σ(x) + n σ(x−1/n)`.
This is a hat of height 1 and half-width `1/n`, so `u_n → 0` in `L¹`. It is one cluster with
`z = x`, `P_n = 0` and `A = 0`, but `u_n(0) = 1`. Proved in Lean as `paper_claim_5_2_false`
(with `n+1` in place of `n`).

**Theorem 1.1 survives.** Uniform convergence is only needed away from the kinks:

1. Let `U = Ω \ ⋃_{k∈K} H_k`. It is open, non-empty, and of full measure in `Ω`.
2. On compact `D ⊂ U`, for large `n` each `v_{k,n}` equals `P_{k,n}` or `0` on each sign region.
   So `v_{k,n} → A_k σ(z_k)` uniformly on `D`.
3. Hence `ℓ_n → u − Σ A_k σ(z_k)` in `L¹(D)`. Lemma 2.1 on one ball in `U` gives `ℓ_n → ℓ`.
4. Lemma 2.1 on the other balls gives (5.1) a.e. on `U`, hence a.e. on `Ω`.

This is shorter than the original argument and is **fully proved in Lean**
(`tendstoUniformlyOn_v`, `representation`). The same replacement can be made in the paper.

## 1. Current state

| Part | Lean name | Status |
|---|---|---|
| (2.1), null hyperplanes | `relu_eq_relu_neg_add`, `volume_hyp` | proved |
| Lemma 2.1 | `tendsto_aff_of_L1` | proved |
| Lemma 2.2, integral identity | `integral_hyp_eq_zero` | **sorry** |
| Lemma 2.2, conclusion | `eq_smul_toAff_of_weakDeriv` | proved from the line above |
| Prop. 3.1 | `exists_clustering` | **sorry** |
| Choice of `x₀` and `B` | `exists_generic_ball` | **sorry** |
| (4.2) | `local_representation` | **sorry** |
| Prop. 4.1 | `tendsto_P` | proved from the lines above |
| Prop. 5.1 (repaired) | `representation` | proved |
| Neuron count, incl. (2.2) | `isNet_of_representation` | proved |
| Theorem 1.1, first statement | `isNet_of_tendsto_L1Loc` | assembled; depends on the sorries |
| Rellich–Kondrachov | `rellich_kondrachov_W11_ball` | axiom (literature) |
| Weak convergence ⇒ `L¹_loc` | `tendstoL1Loc_of_weakTendsto` | **sorry** |
| Theorem 1.1, second statement | `isNet_of_weakTendsto_W1p` | assembled; depends on the sorries |

Five `sorry`s remain. The axiom is not yet used, because its only consumer is still a `sorry`.

## 2. Key definitions

```lean
def relu (t : ℝ) : ℝ := max t 0
abbrev Param (E) := sphere (0 : E) 1 × ℝ                 -- θ = (w, b), ‖w‖ = 1
def zed (θ : Param E) (x : E) : ℝ := ⟪(θ.1 : E), x⟫ + θ.2
def hyp (θ : Param E) : Set E := {x | zed θ x = 0}
abbrev Aff (E) := E × ℝ                                  -- coefficients of x ↦ v·x + q

def netFun (a : Fin N → ℝ) (θ : Fin N → Param E) (c : ℝ) (x : E) : ℝ :=
  ∑ i, a i * relu (zed (θ i) x) + c

def IsNet (Ω : Set E) (N : ℕ) (u : E → ℝ) : Prop :=
  ∃ a θ c, u =ᵐ[volume.restrict Ω] netFun (N := N) a θ c

def TendstoL1Loc (Ω) (f : ℕ → E → ℝ) (g : E → ℝ) : Prop :=
  ∀ D ⊆ Ω, IsCompact D →
    Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict D)) atTop (𝓝 0)

structure HasWeakDirDeriv (Ω) (f g : E → ℝ) (e : E) : Prop where
  locInt : LocallyIntegrableOn f Ω
  locInt_deriv : LocallyIntegrableOn g Ω
  integral_eq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x e = -∫ x, g x * φ x

def MemW11Loc (Ω) (u : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ e : E, ∃ g, HasWeakDirDeriv Ω u g e
```

`IsW1p` and `WeakTendstoW1p` are in the file. Weak convergence is tested against `L^q` with
`q` conjugate to `p`, on both the function and the gradient. This covers weak (`p < ∞`) and
weak-* (`p = ∞`) convergence in one definition.

## 3. Main statements

```lean
theorem isNet_of_tendsto_L1Loc {Ω : Set E} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} {un : ℕ → E → ℝ} {u : E → ℝ}
    (hun : ∀ n, IsNet Ω N (un n)) (hconv : TendstoL1Loc Ω un u) (hu : MemW11Loc Ω u) :
    IsNet Ω N u

theorem isNet_of_weakTendsto_W1p ... {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hun : ∀ n, IsNet Ω N (un n)) (h : WeakTendstoW1p Ω p q un Gn u G) : IsNet Ω N u

theorem exists_clustering (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω) (a θ c) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Clustering Ω N (a ∘ s) (θ ∘ s) (c ∘ s))

theorem tendsto_P ... (hu : MemW11Loc Ω u) (hconv : ...) (k : Fin S.L) (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff))

theorem representation ... (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ l : Aff E, Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ S.active, A k * relu (zed (S.lim k) x) + l.eval x
```

`Clustering` is a structure holding the output of Proposition 3.1: the clusters `C`, limits
`lim`, sign-corrected parameters `θ'`, remainders `ℓ`, the decomposition, and properties (i), (ii).

Dependencies:

```
exists_clustering ───────────────────────────────┐
exists_generic_ball ─┐                           │
local_representation ┼─> tendsto_P ─> representation ─> isNet_of_representation ─> Thm (L¹_loc)
integral_hyp_eq_zero ─> Lemma 2.2 ┘                                                    │
Rellich (axiom) ─> tendstoL1Loc_of_weakTendsto ───────────────────────────────> Thm (weak W^{1,p})
```

## 4. Remaining work, in suggested order

### 4.1 `exists_generic_ball` (easy)
- Parametrise `H_k` by `y ∈ w_kᗮ ↦ y − b_k w_k`.
- For `j ≠ k`, the preimage of `H_j` is a proper affine subspace or empty. If it were everything,
  `H_k ⊆ H_j`, and then `H_k = H_j`.
- So it is closed and null in `w_kᗮ`. A finite union of such sets cannot cover the non-empty open
  preimage of `Ω`. Take a small closed ball around a remaining point.
- This also handles `d = 1` without a separate case.

### 4.2 `local_representation` (moderate)
- For `j ≠ k`, `z_j` has constant sign on the closed ball (connectedness). So eventually
  `v_{j,n}` is `P_{j,n}` or `0` there (`eventually_v_eq_P`, `eventually_v_eq_zero`).
- Put `m_n = ℓ_n + Σ P_{j,n}` over the positive `j`. Then `u_n = v_{k,n} + m_n` on the ball.
- Apply `tendsto_aff_of_L1` to `m_n` on closed balls in `B⁻`, and to `m_n + P_{k,n}` on closed
  balls in `B⁺`. Uniqueness of limits shows the limits do not depend on the ball.
- Upgrade to a.e. on `B^±` with `measure_null_of_locally_null`, as in `representation`. It is
  worth factoring this out as a shared lemma. `volume_hyp` then handles `H_k`.

### 4.3 `integral_hyp_eq_zero` (moderate to hard)
The paper uses `dH^{d−1}`. The statement here integrates over the subspace `wᗮ` instead, so no
Hausdorff measure or divergence theorem is needed.
- Take smooth `χ` with compact support and `χ 0 = 1`, and test with `φ_m = ψ · χ(m z)`.
  Then `∂_w φ_m = χ(m z) ∂_w ψ + m χ'(m z) ψ`, since `∂_w z = 1`.
- By dominated convergence, `∫ g φ_m → 0` and `∫_{z>0} q χ(m z) ∂_w ψ → 0`.
  Hence `∫_{z>0} m χ'(m z) q ψ → 0`.
- Split `E ≅ wᗮ × ℝ` using `Submodule.orthogonalDecomposition` (measure preserving) and
  `LinearIsometryEquiv.toSpanUnitSingleton`.
- Substitute `s = m t` (`integral_comp_mul_left_Ioi`). The limit is
  `(∫_0^∞ χ') · ∫_{wᗮ} (q ψ)(y − b w) = −∫_{wᗮ} (q ψ)(y − b w)`
  (`HasCompactSupport.integral_Ioi_deriv_eq`).
- The main risk is bookkeeping around `WithLp 2` and the product measure.

### 4.4 `exists_clustering` (conceptually easy, long)
- Pass to a subsequence on which "`H_{i,n}` meets `Ω`" is independent of `n`, for every `i`.
- Those `i` have `|b_{i,n}| ≤ sup_Ω ‖x‖`. Use `IsCompact.tendsto_subseq` on the finite product.
- Quotient by `θ_i = ±θ_j` (a `Setoid`), and enumerate the classes with `Fintype.equivFin`.
- Choose representative signs, using `IsPreconnected.intermediate_value` when `H` misses `Ω`.
- Absorb the other neurons and the `a z` terms from (2.1) into `ℓ_n`.
- For (ii): if `N` classes are active then every class is a singleton and nothing was flipped.

### 4.5 `tendstoL1Loc_of_weakTendsto` (moderate)
- Cover the compact set by finitely many balls `B` with closure in `Ω`.
- Test functions in `L^∞(B)`, extended by zero, lie in `L^q(Ω)`.
- `banach_steinhaus` on `L^∞(B)` bounds `‖u_n‖_{L¹(B)}` and `‖G_n‖_{L¹(B)}`.
- Every subsequence has a further subsequence converging in `L¹(B)` by the axiom. Testing
  identifies the limit as `u`. Conclude with `tendsto_of_subseq_tendsto`.

## 5. Literature axiom

Only one: compactness of `W^{1,1}(B) ↪ L¹(B)` for a ball (`rellich_kondrachov_W11_ball`).
It is used only for the second statement of Theorem 1.1. The first statement needs no axiom.

To check at the end: `#print axioms` on both theorems should show only `propext`,
`Classical.choice`, `Quot.sound`, plus this axiom for the second.

## 6. Differences from the paper

- (5.2) is replaced as described in Section 0.
- `ℝ^d` becomes a finite-dimensional real inner product space, `Nontrivial` for `d ≥ 1`.
- `N ≥ 1` is not assumed.
- Lemma 2.2 is stated for any open set meeting `H_θ`, not only balls, and only needs a locally
  integrable weak derivative in the direction `w`.
- All `1 ≤ p ≤ ∞` are handled by one statement.
- Corollaries 6.1, 6.2 and Examples 6.3, 6.4 are out of scope.
