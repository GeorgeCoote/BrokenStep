# Formalisation plan for Theorem 1.1

Files: `ReluClosed.lean` (skeleton) and `Counterexample52.lean` (complete).
The excerpts below are copied from the skeleton, with proofs omitted.

## 0. Read first: a step in the paper is wrong

In Proposition 5.1, (5.2) claims `v_{k,n} → A_k σ(z_k)` uniformly on compact sets. The proof says that each neuron is monotone along the segment `[x⁻, x⁺]`, so `v_{k,n}(x)` lies between the end values. The output weights can have mixed signs, so the sum need not be monotone.

The claim itself is false. Take `d = 1`, `Ω = (-1,1)`, `N = 3` and

    v_n(x) = n σ(x + 1/n) - 2n σ(x) + n σ(x - 1/n).

This is one cluster with `P_n = 0`, so `A = 0`, but `v_n(0) = 1`. `Counterexample52.lean` proves this in Lean.

**Theorem 1.1 is unaffected**, because uniform convergence is not needed:

1. Off the limiting hyperplanes, `v_{k,n}(x) → A_k σ(z_k(x))` pointwise. This is the correct first half of the paper's argument.
2. Pass to a subsequence with `u_n → u` a.e. Then `ℓ_n(x)` converges for a.e. `x`.
3. Affine functions converging a.e. on a non-empty open set converge coefficientwise. This gives `ℓ_n → ℓ` and (5.1).

This repaired argument is proved in `limit_formula`, relative to the leaf lemmas. To repair the paper itself, apply the first half of its argument on a closed ball avoiding all `H_k`, get `ℓ_n → ℓ` there by Lemma 2.1, and then take a.e. limits.

## 1. Status

- The skeleton compiles. `limit_formula` (Prop. 5.1), `theorem_1_1` and `theorem_1_1_weak` are assembled from the lemmas below.
- The leaf lemmas are `sorry`, so **nothing here is yet a verified proof of Theorem 1.1**.
- There is one axiom, Rellich–Kondrachov on a ball. It is used only for the weak and weak-∗ statement.
- Nothing proved in the paper, or in Martinet–Bungert, is assumed as an axiom.

## 2. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| Affine functions and parameters `θ` | both are `E d × ℝ` | `-θ`, `Σ a_i θ_i` and coefficientwise convergence come for free |
| Networks | no constraint `‖w‖ = 1` in the definition | normalise once, in `exists_normalised` |
| `W^{1,p}` | defined by hand with smooth compactly supported test functions | I found no Sobolev spaces on domains in this Mathlib, only whole-space Bessel potential ones |
| Weak and weak-∗ convergence | test `u_n` and `∇u_n` against `L^q`, `q` conjugate to `p` | one definition for all `p`; relies on the usual description of the dual, so check that you accept it |
| Lemma 2.1 and `L^1` limits | replaced by one a.e. subsequence taken at the start | every later limit is then pointwise |
| Lemma 2.2 | slicing and Fubini instead of a surface integral | avoids `H^{d-1}` and Gauss–Green |

## 3. Key definitions

```lean
def relu (t : ℝ) : ℝ := max t 0

def aff (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

structure Network (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Aff d
  c : ℝ

def Network.eval (Φ : Network d N) (x : E d) : ℝ :=
  ∑ i, Φ.a i * relu (aff (Φ.θ i) x) + Φ.c

def Network.Normalised (Φ : Network d N) : Prop := ∀ i, ‖(Φ.θ i).1‖ = 1

def MemNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ Φ : Network d N, u =ᵐ[volume.restrict Ω] Φ.eval
```

```lean
def TendstoL1Loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)

structure IsTest (Ω : Set (E d)) (φ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ω

def HasWeakGradient (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ, IsTest Ω φ → ∀ v : E d,
    ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, ⟪g x, v⟫ * φ x

def MemW11Loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakGradient Ω u g

def MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGradient Ω u g

def WeakTendsto (Ω : Set (E d)) (q : ℝ≥0∞) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (v : E d → ℝ) (h : E d → E d) : Prop :=
  (∀ f : E d → ℝ, MemLp f q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * f x) atTop (𝓝 (∫ x in Ω, v x * f x))) ∧
  (∀ G : E d → E d, MemLp G q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, ⟪g n x, G x⟫) atTop (𝓝 (∫ x in Ω, ⟪h x, G x⟫)))
```

Axiom:

```lean
axiom rellich_kondrachov_ball (c : E d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hu : ∀ n, MemW1p (ball c r) 1 (u n) (g n)) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbd : ∀ n, eLpNorm (u n) 1 (volume.restrict (ball c r))
      + eLpNorm (g n) 1 (volume.restrict (ball c r)) ≤ C) :
    ∃ v : E d → ℝ, MemLp v 1 (volume.restrict (ball c r)) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => eLpNorm (u (φ n) - v) 1 (volume.restrict (ball c r))) atTop (𝓝 0)
```

## 4. Intermediate results, in dependency order

### 4.1 Preliminaries

```lean
lemma exists_normalised (hd : 0 < d) (Φ : Network d N) :
    ∃ Ψ : Network d N, Ψ.Normalised ∧ Ψ.eval = Φ.eval

lemma exists_subseq_tendsto_ae {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ} (hu : ∀ n, Continuous (u n))
    (hv : LocallyIntegrableOn v Ω) (h : TendstoL1Loc Ω u v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x))

lemma tendsto_aff_of_ae {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty)
    {ℓ : ℕ → Aff d} {f : E d → ℝ}
    (h : ∀ᵐ x ∂volume.restrict U, Tendsto (fun n => aff (ℓ n) x) atTop (𝓝 (f x))) :
    ∃ L : Aff d, Tendsto ℓ atTop (𝓝 L)

lemma ae_notMem_hyperplane {θ : Aff d} (hθ : ‖θ.1‖ = 1) :
    ∀ᵐ x ∂(volume : Measure (E d)), aff θ x ≠ 0

lemma eq_smul_of_memW11Loc_indicator {θ q : Aff d} (hθ : ‖θ.1‖ = 1) {c : E d} {r : ℝ}
    (hmeet : ∃ x ∈ ball c r, aff θ x = 0)
    (hW : MemW11Loc (ball c r) ({x | 0 < aff θ x}.indicator (aff q))) :
    ∃ A : ℝ, q = A • θ
```

- `exists_normalised`: if `w = 0` the neuron is constant; otherwise move `‖w‖` into `a`.
- `exists_subseq_tendsto_ae`: `Ω` has finite measure, so take a compact set filling it up to `δ` (`MeasurableSet.exists_isCompact_lt_add`). This gives convergence in measure; then use `TendstoInMeasure.exists_seq_tendsto_ae`.
- `tendsto_aff_of_ae`: the set of convergence has full measure in `U`, so it contains `d+1` affinely independent points. Solve for the coefficients.
- `ae_notMem_hyperplane`: `Measure.addHaar_affineSubspace`.
- `eq_smul_of_memW11Loc_indicator` (Lemma 2.2):
  1. Take `φ = ψ · χ(m z)` with `χ(0) = 1`, and differentiate in the direction `w`.
  2. The terms without `m χ'` tend to 0 by dominated convergence.
  3. Rotate `w` to `e₀`, apply Fubini and substitute `s = m z`. The remaining term tends to `-∫_H q ψ`.
  4. Hence `q = 0` on `H ∩ B` (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` on the slice), and so `q` is a multiple of `θ`.

### 4.2 Sorting the neurons (Proposition 3.1)

```lean
structure Sorting (Ω : Set (E d)) (Φ : ℕ → Network d N) where
  L : ℕ
  /-- `none`: the neuron has been absorbed into `ℓ`. -/
  cluster : Fin N → Option (Fin L)
  /-- The parameters after re-orientation. -/
  θ : ℕ → Fin N → Aff d
  lim : Fin L → Aff d
  ℓ : ℕ → Aff d
  nonempty : ∀ k, ∃ i, cluster i = some k
  oriented : ∀ n i, θ n i = (Φ n).θ i ∨ θ n i = -(Φ n).θ i
  unit_θ : ∀ n i, ‖(θ n i).1‖ = 1
  unit_lim : ∀ k, ‖(lim k).1‖ = 1
  distinct : ∀ j k, j ≠ k → lim j ≠ lim k ∧ lim j ≠ -lim k
  conv : ∀ i k, cluster i = some k → Tendsto (fun n => θ n i) atTop (𝓝 (lim k))
  decomp : ∀ n, ∀ x ∈ Ω, (Φ n).eval x =
    (∑ k, ∑ i ∈ Finset.univ.filter (fun i => cluster i = some k),
      (Φ n).a i * relu (aff (θ n i) x)) + aff (ℓ n) x
  /-- A limiting hyperplane missing `Ω` is oriented so that `z < 0` on `Ω`. -/
  outside : ∀ k, (¬ ∃ x ∈ Ω, aff (lim k) x = 0) → ∀ x ∈ Ω, aff (lim k) x < 0
  /-- Proposition 3.1 (ii). -/
  full : Nat.card {k // ∃ x ∈ Ω, aff (lim k) x = 0} = N → ∀ n, (ℓ n).1 = 0

theorem exists_sorting {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (Φ : ℕ → Network d N) (hΦ : ∀ n, (Φ n).Normalised) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Sorting Ω (Φ ∘ φ))
```

Construction: take subsequences so that each neuron either always or never has a kink in `Ω`. Use compactness for the former (`|b| ≤ sup |x|`). Quotient by `θ_i = ±θ_j`, orient the representatives, and absorb the affine terms into `ℓ`.

Consequences used later (here `S.v k n` is `v_{k,n}`, `S.P k n` is `P_{k,n}`, `S.K` is `K`):

```lean
lemma L_le : S.L ≤ N

lemma eventually_sign (k : Fin S.L) {C : Set (E d)} (hC : IsCompact C)
    (h0 : ∀ x ∈ C, aff (S.lim k) x ≠ 0) :
    ∀ᶠ n in atTop, ∀ i ∈ S.members k, ∀ x ∈ C,
      0 < aff (S.θ n i) x * aff (S.lim k) x

lemma eventually_v_eq_P (k : Fin S.L) {x : E d} (hx : 0 < aff (S.lim k) x) :
    ∀ᶠ n in atTop, S.v k n x = aff (S.P k n) x

lemma eventually_v_eq_zero (k : Fin S.L) {x : E d} (hx : aff (S.lim k) x < 0) :
    ∀ᶠ n in atTop, S.v k n x = 0

lemma exists_generic_ball (hΩ : IsOpen Ω) {k : Fin S.L} (hk : S.Meets k) :
    ∃ c : E d, ∃ r > 0, closedBall c r ⊆ Ω ∧ aff (S.lim k) c = 0 ∧
      ∀ j ≠ k, ∀ x ∈ closedBall c r, aff (S.lim j) x ≠ 0
```

### 4.3 Proposition 4.1

```lean
theorem tendsto_P {Ω : Set (E d)} (hΩ : IsOpen Ω) {Φ : ℕ → Network d N} (S : Sorting Ω Φ)
    {u : E d → ℝ} (hu : MemW11Loc Ω u)
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => (Φ n).eval x) atTop (𝓝 (u x)))
    {k : Fin S.L} (hk : S.Meets k) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • S.lim k))
```

Proof on the generic ball `B`: for large `n`, `u_n = v_{k,n} + m_n` with `m_n` affine. On `B⁻`, `m_n → u` a.e., so `m_n → m`. On `B⁺`, `P_{k,n} → q`. Hence `u = m + q 1_{z_k>0}`; subtract `m` and apply Lemma 2.2.

### 4.4 Proposition 5.1 (proved from the above)

```lean
theorem limit_formula {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {Φ : ℕ → Network d N} (S : Sorting Ω Φ) {u : E d → ℝ}
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => (Φ n).eval x) atTop (𝓝 (u x)))
    (A : Fin S.L → ℝ) (hA : ∀ k ∈ S.K, Tendsto (S.P k) atTop (𝓝 (A k • S.lim k))) :
    ∃ l : Aff d, Tendsto S.ℓ atTop (𝓝 l) ∧
      ∀ᵐ x ∂volume.restrict Ω,
        u x = (∑ k ∈ S.K, A k * relu (aff (S.lim k) x)) + aff l x
```

### 4.5 Width count and main theorem

```lean
lemma exists_network_of_formula (hd : 0 < d) {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    {L : ℕ} (K : Finset (Fin L)) (hK : K.card ≤ N) (A : Fin L → ℝ) (θ : Fin L → Aff d)
    (l : Aff d) (hfull : K.card = N → l.1 = 0) :
    ∃ Ψ : Network d N, ∀ x ∈ Ω,
      Ψ.eval x = (∑ k ∈ K, A k * relu (aff (θ k) x)) + aff l x

theorem theorem_1_1 (hd : 0 < d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    {un : ℕ → E d → ℝ} {u : E d → ℝ} (hun : ∀ n, MemNN N Ω (un n))
    (hconv : TendstoL1Loc Ω un u) (hu : MemW11Loc Ω u) :
    MemNN N Ω u
```

### 4.6 Weak and weak-∗ limits

```lean
lemma tendstoL1Loc_of_weakTendsto {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) [p.HolderConjugate q]
    {un : ℕ → E d → ℝ} {gn : ℕ → E d → E d} {u : E d → ℝ} {g : E d → E d}
    (hun : ∀ n, MemW1p Ω p (un n) (gn n)) (hu : MemW1p Ω p u g)
    (hw : WeakTendsto Ω q un gn u g) :
    TendstoL1Loc Ω un u

lemma memW11Loc_of_memW1p {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : E d → ℝ} {g : E d → E d} (hu : MemW1p Ω p u g) : MemW11Loc Ω u

lemma exists_memW1p_eval {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (p : ℝ≥0∞)
    (Φ : Network d N) : ∃ g, MemW1p Ω p Φ.eval g

theorem theorem_1_1_weak (hd : 0 < d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    {un : ℕ → E d → ℝ} {gn : ℕ → E d → E d} {u : E d → ℝ} {g : E d → E d}
    (hNN : ∀ n, MemNN N Ω (un n)) (hun : ∀ n, MemW1p Ω p (un n) (gn n))
    (hu : MemW1p Ω p u g) (hw : WeakTendsto Ω q un gn u g) :
    MemNN N Ω u
```

- `tendstoL1Loc_of_weakTendsto`: `banach_steinhaus` bounds the norms. Then Rellich on balls, identify the limit through the weak convergence, run the subsequence argument, and cover compact sets by finitely many balls.
- `exists_memW1p_eval` is not used by the main proof. It shows that the Sobolev hypothesis on `u_n` in `theorem_1_1_weak` can always be met.

## 5. Order of work

| Step | Lemmas | Difficulty |
|---|---|---|
| 1 | `eq_smul_of_memW11Loc_indicator` | hardest: rotation, Fubini, limit |
| 2 | `exists_sorting` | long bookkeeping (nested subsequences, quotient) |
| 3 | `tendsto_P`, `exists_generic_ball` | moderate |
| 4 | `tendstoL1Loc_of_weakTendsto` | moderate; independent of steps 1–3 |
| 5 | `exists_memW1p_eval` | moderate (weak derivative of a ReLU); optional |
| 6 | all other leaves | routine |

Finish with `#print axioms`. `theorem_1_1` should show only the three standard Lean axioms. `theorem_1_1_weak` should show those and `rellich_kondrachov_ball`.

Out of scope: Corollaries 6.1 and 6.2, Remark 5.2 and Examples 6.3 and 6.4.
