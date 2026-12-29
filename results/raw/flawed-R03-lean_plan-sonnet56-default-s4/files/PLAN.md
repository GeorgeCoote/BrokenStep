# Formalisation plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

## 0. Summary

* **The theorem survives, but one step of the paper's proof is false** (Proposition 5.1,
  claim (5.2)). The fix is short and is built into the plan (§1).
* Files:
  * `lean/Statements.lean`: definitions, statements, and the assembly of Theorem 1.1.
  * `lean/Counterexample.lean`: machine-checked counterexample to (5.2), no `sorry`.
* Both files compile. Three `sorry`s remain: **Lemma 2.2, Proposition 3.1, Proposition 4.1**.
  Everything else, including Theorem 1.1 *from those three*, is proved.
* One literature axiom (Rellich–Kondrachov on a ball), used only for the weak-convergence
  statement. The `L¹_loc` statement needs no axiom.

## 1. The gap in Proposition 5.1

The paper says: each neuron of `v_{k,n}` is monotone along the segment `[x₋, x₊]`, therefore
`v_{k,n}(x)` lies between `v_{k,n}(x₋)` and `v_{k,n}(x₊)`. The weights `a_{i,n}` have mixed
signs, so the sum need not be monotone.

Counterexample, with `d = 1`, `Ω = (-1,1)`, `N = 3` and `m = n+1`:

    u_n(t) = m³ [σ(t + m⁻²) − 2σ(t) + σ(t − m⁻²)]

This is a spike of height `m` supported in `[-m⁻², m⁻²]`.

* `‖u_n‖_{L¹} ≤ 2/m → 0`, so the hypotheses hold with `u = 0`.
* There is one cluster, `P_{1,n} = 0` and `A_1 = 0`.
* `v_{1,n}(0) = m → ∞`, so (5.2) fails on `D = [-1/2, 1/2]`.

```lean
theorem not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) t => spike (n + 1) t) (fun _ => 0) atTop
      (Icc (-(1/2)) (1/2))
theorem not_between {m δ : ℝ} (hm : 0 < m) (hδ : (m ^ 2)⁻¹ ≤ δ) :
    spike m 0 ∉ uIcc (spike m (-δ)) (spike m δ)
```

**Repair** (proved in `Statements.lean`). Uniform convergence across `H_k` is not needed.

1. Let `U = Ω \ ⋃_{k∈K} H_k`. It is open, nonempty, and of full measure in `Ω`.
2. On a compact `D ⊆ U`, `|z_k|` is bounded below. So eventually all `z_{i,n}`, `i ∈ C_k`,
   have the sign of `z_k`, and `v_{k,n}` equals `P_{k,n}` or `0`. Hence
   `v_{k,n} → A_k σ(z_k)` uniformly on `D`.
3. So `ℓ_n → u − Σ A_k σ(z_k)` in `L¹(D)`. Lemma 2.1 on closed balls in `U` gives `ℓ_n → ℓ`,
   and the formula a.e. on `U`, hence a.e. on `Ω`.

The statements of Proposition 5.1 and Theorem 1.1 are unchanged. The paper should be corrected
in the same way.

## 2. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| `θ = (w,b)`, `‖w‖=1` | `sphere 0 1 × ℝ` | compactness and `-θ` come from Mathlib |
| affine space `A` | `E d × ℝ` (coefficients) | convergence in `A` is product convergence |
| `u ∈ NN` | a.e. equality on `Ω` with a network | as in the paper |
| `W^{1,1}_loc` | own `HasWeakGrad` | Mathlib has no Sobolev spaces on domains |
| weak / weak-∗ in `W^{1,p}` | one structure, testing against `L^q`, `1/p+1/q=1` | covers `1 ≤ p ≤ ∞` |
| "after passing to a subsequence" | `structure Clustering` with field `sub` | carries all of Prop. 3.1 |
| clusters `C_k` | `cl : Fin N → Option (Fin L)` | disjointness is automatic; `none` goes into `ℓ` |

`IsConnected` includes `Ω ≠ ∅`. `1 ≤ d` is needed so that unit vectors exist. `N ≥ 1` is not
needed.

## 3. Key definitions

```lean
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ
abbrev Aff (d : ℕ) := E d × ℝ

def relu (t : ℝ) : ℝ := max t 0
def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫_ℝ + ℓ.2
def Param.aff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)
def z (θ : Param d) (x : E d) : ℝ := θ.aff.eval x
def Meets (Ω : Set (E d)) (θ : Param d) : Prop := ∃ x ∈ Ω, z θ x = 0

def net (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

def IsNet (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ), u =ᵐ[volume.restrict Ω] net a θ c

def TendstoL1Loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - f) 1 (volume.restrict K)) atTop (𝓝 0)

structure HasWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop where
  int_fun : LocallyIntegrableOn u Ω
  int_grad : LocallyIntegrableOn g Ω
  ibp : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫_ℝ * φ x

def MemW11Loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g
```

`MemW1p`, `WeakTendstoW1p`, `clusterSum` (`v_{k}`), `clusterAff` (`P_{k}`) and `Clustering`
are in the file.

## 4. Intermediate results

Dependencies:

    L2.1 ─────────────┐
    L2.2 ──> P4.1 ────┼──> P5.1 (repaired) ──> Thm 1.1 ──> weak version (+ Rellich)
    P3.1 ──> P4.1 ────┘            P3.1(ii) + neuron count ──┘

| Result | Lean name | Status |
|---|---|---|
| (2.1), (2.2) | `relu_eq_relu_neg_add`, `affine_as_neuron` | proved |
| Lemma 2.1 | `lemma_2_1` | proved |
| Lemma 2.2 | `lemma_2_2` | **sorry** |
| Prop. 3.1 | `prop_3_1` | **sorry** |
| Prop. 4.1 | `prop_4_1` | **sorry** |
| replaces (5.2) | `cluster_tendsto_off_hyperplanes` | proved |
| hyperplanes are null | `volume_hyperplane` | proved |
| Prop. 5.1 | `prop_5_1` | proved |
| neuron count | `exists_net_of_card_le` | proved |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_weak` | proved from the above |

```lean
theorem lemma_2_1 (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ m : Aff d, Tendsto ℓ atTop (𝓝 m) ∧ g =ᵐ[volume.restrict K] m.eval

theorem lemma_2_2 (x₀ : E d) (r : ℝ) (θ : Param d) (hmeet : Meets (ball x₀ r) θ) (q : Aff d)
    (hW : MemW11Loc (ball x₀ r) (fun x => if 0 < z θ x then q.eval x else 0)) :
    ∃ A : ℝ, q = A • θ.aff

theorem prop_3_1 (Ω : Set (E d)) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    Nonempty (Clustering Ω a θ c)

theorem prop_4_1 (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) (C : Clustering Ω a θ c)
    (f : E d → ℝ) (hlim : TendstoL1Loc Ω (fun n => net (a n) (θ n) (c n)) f)
    (hf : MemW11Loc Ω f) (k : Fin C.L) (hk : Meets Ω (C.lim k)) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff (a (C.sub n)) (C.θ' n) C.cl k) atTop
      (𝓝 (A • (C.lim k).aff))

theorem prop_5_1 (Ω : Set (E d)) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) (C : Clustering Ω a θ c)
    (f : E d → ℝ) (hfi : LocallyIntegrableOn f Ω)
    (hlim : TendstoL1Loc Ω (fun n => net (a n) (θ n) (c n)) f)
    (A : Fin C.L → ℝ) (hA : ∀ k, Meets Ω (C.lim k) →
      Tendsto (fun n => clusterAff (a (C.sub n)) (C.θ' n) C.cl k) atTop (𝓝 (A k • (C.lim k).aff)))
    [DecidablePred fun k => Meets Ω (C.lim k)] :
    ∃ m : Aff d, Tendsto C.ℓ atTop (𝓝 m) ∧
      f =ᵐ[volume.restrict Ω] fun x =>
        ∑ k, (if Meets Ω (C.lim k) then A k * relu (z (C.lim k) x) else 0) + m.eval x

theorem theorem_1_1 (hd : 1 ≤ d) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (f : E d → ℝ) (hu : ∀ n, IsNet N Ω (u n))
    (hlim : TendstoL1Loc Ω u f) (hf : MemW11Loc Ω f) : IsNet N Ω f

theorem theorem_1_1_weak (hd : 1 ≤ d) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (Du : ℕ → E d → E d) (f : E d → ℝ) (Df : E d → E d)
    (hu : ∀ n, IsNet N Ω (u n)) (h : WeakTendstoW1p Ω p u Du f Df) : IsNet N Ω f
```

### The axiom

Weakly convergent sequences in `W^{1,1}(B)` converge strongly in `L¹(B)`
(Brezis, Thm. 9.16; Adams–Fournier, Thm. 6.3).

```lean
axiom rellich_ball (x₀ : E d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → E d → ℝ) (Du : ℕ → E d → E d) (f : E d → ℝ) (Df : E d → E d)
    (h : WeakTendstoW1p (ball x₀ r) 1 u Du f Df) :
    Tendsto (fun n => eLpNorm (u n - f) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)
```

## 5. Remaining work

Suggested order: 3.1, then 4.1, then 2.2. The line counts are rough guesses.

### 5.1 `prop_3_1` (about 150 lines; combinatorics and compactness)

1. Pass to a subsequence on which, for each `i`, `Meets Ω (θ n i)` holds for all `n` or for
   none. The map `n ↦ (i ↦ decide (Meets …))` takes finitely many values, so one of them is
   taken infinitely often.
2. Non-meeting neurons have constant sign (`IsPreconnected.intermediate_value₂`), so they are
   affine on `Ω`. Put them into `ℓ`.
3. For meeting neurons `|b| ≤ ρ`. Apply `IsCompact.tendsto_subseq` on the finite product of
   `sphere × [-ρ,ρ]`. Extend by any value on the other indices.
4. Quotient the meeting indices by `θ_i = θ_j ∨ θ_i = -θ_j`, and number the classes with
   `Fintype.equivFin`.
5. Choose a representative. If its hyperplane misses `Ω`, choose the sign with `z < 0`.
   Flip the other members and move `a·z` into `ℓ` using `relu_eq_relu_neg_add`.
6. `far`: `max_D z_k < 0` and uniform convergence. `full`: by counting, every class is a
   singleton and nothing was flipped or absorbed.

### 5.2 `prop_4_1` (about 200 lines)

1. **Generic point** `x₀ ∈ H_k ∩ Ω`, on no other `H_j`. Work in the subtype `H_k`. Each
   `H_j ∩ H_k` (`j ≠ k`) is closed with empty interior: otherwise `z_j` vanishes on an open
   subset of `H_k`, hence on `H_k`, so `lim j = ± lim k`, contradicting `distinct`. Then use
   `dense_iInter_of_isOpen`. This is worth a separate lemma:
   `∃ x ∈ Ω, z (lim k) x = 0 ∧ ∀ j ≠ k, z (lim j) x ≠ 0`.
2. Take a ball `B` around `x₀` with `closure B ⊆ Ω` missing the other `H_j`. Eventually each
   other `v_{j,n}` equals an affine function on `B`, so `u_n = v_{k,n} + m_n`.
3. On a closed ball in `B⁻`, `u_n = m_n`. `lemma_2_1` gives `m_n → m` and `f = m`.
4. On a closed ball in `B⁺`, `P_{k,n} = u_n − m_n`. `lemma_2_1` gives `P_{k,n} → q` and
   `f = m + q`.
5. Exhaust `B^±` by balls, using uniqueness of limits. The hyperplane is null
   (`volume_hyperplane`), so `f = m + q·1_{z_k>0}` a.e. on `B`.
6. Subtract the weak gradient of `m` (classical integration by parts), and apply `lemma_2_2`.

### 5.3 `lemma_2_2` (about 150–250 lines; the only real analysis, and the main risk)

The paper integrates over `H_θ` against surface measure. Avoid Hausdorff measure by using
coordinates:

1. Extend `w` to an orthonormal basis
   (`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`). Translate and rotate, both
   measure preserving, so that `z = x₁`. Split `ℝ^d ≃ ℝ × ℝ^{d−1}`
   (`volume_preserving_piFinSuccAbove`, `integral_prod`).
2. Test with `φ(x) = ψ(x) χ(m x₁)`, where `ψ` and `χ` are smooth bumps and `χ(0) = 1`
   (`ContDiffBump`).
3. As `m → ∞` the gradient side tends to 0 by dominated convergence. In the term containing
   `m χ'(m x₁)`, substitute `t = m x₁`. It tends to `−∫ qψ(0,y) dy`.
4. So `∫ qψ(0,y) dy = 0` for all such `ψ`. Hence `q = 0` on an open subset of `H_θ`
   (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), so `q = A z_θ`.

It is independent of the rest and can be done in parallel. It is also a candidate for upstream
Mathlib.

## 6. Scope and caveats

* The three `sorry`d statements are **not** machine-verified. I checked them against the
  paper's arguments by hand. Their strength is sufficient, since Theorem 1.1 is derived from
  them in Lean.
* `rellich_ball` is assumed. It could later be proved if Mathlib gains Sobolev spaces on
  domains.
* Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4 are outside Theorem 1.1 and are not planned.

To check the files:

    cd ~/mathlib_env && lake env lean <absolute path>/lean/Statements.lean
    cd ~/mathlib_env && lake env lean <absolute path>/lean/Counterexample.lean
