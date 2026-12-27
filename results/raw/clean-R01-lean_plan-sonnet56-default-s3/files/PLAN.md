# Formalisation plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

Companion file: `ShallowReLU.lean`. It type-checks (Lean/Mathlib v4.37.1).

**Status.** This is a skeleton, not a finished formalisation. The intermediate lemmas are `sorry`, so neither theorem is verified yet.
Proved from those statements: `lemma_2_2`, `prop_4_1`, `theorem_1_1` and `theorem_1_1_weak`.
This shows that the statements fit together. It does not show that each `sorry`d statement is true.

## 1. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| Ambient space | `EuclideanSpace ℝ (Fin d)` | `‖w‖ = 1` and `⟪w, x⟫` as in the paper |
| `θ = (w, b)` | `sphere 0 1 × ℝ` | `-θ`, compactness and limits come from instances |
| Affine functions `A` | coefficient pairs `E d × ℝ` | "converges in `A`" is just `Tendsto` |
| Membership in `NN` | a.e. equality on `Ω` | the paper's convention |
| Weak gradient | own definition with `C^∞_c` test functions | Mathlib has no Sobolev spaces on domains |
| `L¹_loc` convergence | `eLpNorm` on compacts | a non-integrable difference cannot pass as 0, unlike with the Bochner integral |
| Weak / weak-∗ in `W^{1,p}` | test `u_n`, `∇u_n` against `L^q`, `1/p+1/q=1` | one definition for all `1 ≤ p ≤ ∞` |

For `p < ∞` the last row agrees with abstract weak convergence by Hahn–Banach and `(L^p)* = L^q`.
That equivalence is part of the reading of the definition; it is not formalised.

## 2. Key definitions

```lean
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ
abbrev Aff (d : ℕ) := E d × ℝ
def aff (l : Aff d) (x : E d) : ℝ := ⟪l.1, x⟫ + l.2
def zfun (θ : Param d) (x : E d) : ℝ := aff (zAff θ) x
def network (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (zfun (θ i) x) + c
def NN (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
    u =ᵐ[volume.restrict Ω] network a θ c}
def HasWeakGrad (Ω : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ, IsTestFunction Ω φ → ∀ v : E d,
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x
def MemW11loc (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω f g
def TendstoL1Loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)
structure WeakTendstoW1p (Ω : Set (E d)) (p q : ℝ≥0∞)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d) : Prop where
  mem : ∀ n, MemW1p Ω p (un n) (gn n)
  mem_lim : MemW1p Ω p u g
  fn : ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))
  grad : ∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪gn n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, h x⟫))
structure Clusters (d N L : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Param d   -- after the sign changes
  C : Fin L → Finset (Fin N)
  θlim : Fin L → Param d
  ℓ : ℕ → Aff d
structure Valid (Ω : Set (E d)) : Prop where
  disjoint : Pairwise (Function.onFun Disjoint D.C)
  nonempty : ∀ k, (D.C k).Nonempty
  hyperplane_ne : Pairwise fun k j => hyperplane (D.θlim k) ≠ hyperplane (D.θlim j)
  tendsto : ∀ k, ∀ i ∈ D.C k, Tendsto (fun n => D.θ n i) atTop (𝓝 (D.θlim k))
  /-- Proposition 3.1 (i). -/
  vanish : ∀ k ∉ D.K Ω, ∀ S, IsCompact S → S ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ S, D.v k n x = 0
  /-- Proposition 3.1 (ii). -/
  const : (D.K Ω).card = N → ∀ n, (D.ℓ n).1 = 0
```
(`v`, `P`, `K`, `total` are `v_{k,n}`, `P_{k,n}`, `K` and the right side of (3.2).)

## 3. Dependency graph

```
relu_flip, hyperplane_eq_iff ──► prop_3_1 ─────────────────────────────┐
lemma_2_1 ─┬─► local_jump ──┐                                          │
exists_point ┘   memW11loc_jump ─► prop_4_1 ───────────────────────────┤
trace_limit ─► trace_vanishes ─┐     ▲                                 ├─► theorem_1_1
eq_smul_of_vanishes ───────────┴─► lemma_2_2                           │        │
cluster_uniform, lemma_2_1, volume_hyperplane ─► prop_5_1 ─────────────┤        │
aff_eq_neuron ─► mem_NN_of_rep ────────────────────────────────────────┘        ▼
[axiom Rellich] + weak_restrict_ball + weak_L1_bounded ─► tendstoL1Loc_of_weak ─► theorem_1_1_weak
```

## 4. Important intermediate results

### 4.1 Lemma 2.1
```lean
lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm (aff (l n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l₀, Tendsto l atTop (𝓝 l₀) ∧ g =ᵐ[volume.restrict K] aff l₀
```
Proof: the map `Aff d →ₗ Lp ℝ 1 (volume.restrict K)` is injective (a continuous function that is a.e. zero on an open set is zero).
Its domain is finite-dimensional, so `LinearMap.isClosedEmbedding_of_injective` applies.

### 4.2 Lemma 2.2, without surface measure
The paper integrates over `H_θ` with `dH^{d-1}`. Formalising that divergence theorem for a half-space is avoidable.
```lean
def χ (t : ℝ) : ℝ := Real.smoothTransition (2 - t ^ 2)
lemma trace_limit {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (h : MemW11loc (ball c r) (jump θ q)) (ψ : E d → ℝ) (hψ : IsTestFunction (ball c r) ψ) :
    ∫ y in {y | 0 < zfun θ y}, aff q (proj θ y) * ψ (proj θ y) * deriv χ (zfun θ y) = 0
lemma trace_vanishes {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (h : MemW11loc (ball c r) (jump θ q)) :
    ∀ x ∈ hyperplane θ ∩ ball c r, aff q x = 0
lemma eq_smul_of_vanishes {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (hne : (hyperplane θ ∩ ball c r).Nonempty)
    (h : ∀ x ∈ hyperplane θ ∩ ball c r, aff q x = 0) :
    ∃ A : ℝ, q = A • zAff θ
lemma lemma_2_2 {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (hne : (hyperplane θ ∩ ball c r).Nonempty)
    (h : MemW11loc (ball c r) (jump θ q)) :
    ∃ A : ℝ, q = A • zAff θ
```
Proof of `trace_limit`:
1. Apply the weak-gradient identity to `ψ(x) χ(m z(x))` in direction `w`.
2. The terms with `g` and with `∂_w ψ` tend to 0 by dominated convergence, using `volume_hyperplane`.
3. So `∫_{z>0} q ψ m χ'(m z) → 0`.
4. Substitute `x = y - (1-1/m) z(y) w`. This is affine with determinant `1/m` (`LinearMap.transvection.det`, plus a translation), and `z(x) = z(y)/m`.
5. The integral becomes `∫_{z>0} (qψ)(y - (1-1/m) z(y) w) χ'(z(y)) dy`. Let `m → ∞`. It is dominated because `ψ` and `χ'` have compact support.

`trace_vanishes`: if `q(x₀) ≠ 0`, take a bump `ψ ≥ 0` near `x₀`. The integrand then has one sign, since `χ' ≤ 0` on `(0,∞)`, and is nonzero on an open set.

### 4.3 Proposition 3.1
```lean
theorem prop_3_1 {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, L ≤ N ∧ ∃ D : Clusters d N L, D.Valid Ω ∧
      ∀ n, ∀ x ∈ Ω, network (a (φ n)) (θ (φ n)) (c (φ n)) x = D.total n x
```
Steps: replace "for each `i`, pass to a subsequence" by one pigeonhole on the finite set of indices whose hyperplane meets `Ω` (`Finite.exists_infinite_fiber`).
Then use `IsCompact.tendsto_subseq` on `sphere × [-ρ, ρ]`, take the quotient by `θ_i = ±θ_j`, and flip signs with `relu_flip`.
This is mostly bookkeeping and is likely the longest item.

### 4.4 Proposition 4.1
```lean
lemma exists_point_on_one_hyperplane {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (θ : Fin L → Param d) (hne : Pairwise fun k j => hyperplane (θ k) ≠ hyperplane (θ j))
    (k : Fin L) (hk : (hyperplane (θ k) ∩ Ω).Nonempty) :
    ∃ x₀ ∈ hyperplane (θ k) ∩ Ω, ∀ j ≠ k, x₀ ∉ hyperplane (θ j)
lemma local_jump {Ω : Set (E d)} (hΩ : IsOpen Ω) (D : Clusters d N L) (hD : D.Valid Ω)
    (u : E d → ℝ) (hu : LocallyIntegrableOn u Ω) (hconv : TendstoL1Loc Ω D.total u)
    (k : Fin L) (hk : k ∈ D.K Ω) :
    ∃ (x₀ : E d) (r : ℝ) (m q : Aff d), 0 < r ∧ closedBall x₀ r ⊆ Ω ∧
      x₀ ∈ hyperplane (D.θlim k) ∧ Tendsto (D.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)] fun x => aff m x + jump (D.θlim k) q x
lemma memW11loc_jump {Ω B : Set (E d)} (hB : IsOpen B) (hBΩ : B ⊆ Ω) {u : E d → ℝ}
    (hu : MemW11loc Ω u) (θ : Param d) (m q : Aff d)
    (h : u =ᵐ[volume.restrict B] fun x => aff m x + jump θ q x) :
    MemW11loc B (jump θ q)
theorem prop_4_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) (D : Clusters d N L) (hD : D.Valid Ω)
    (u : E d → ℝ) (hu : MemW11loc Ω u) (hconv : TendstoL1Loc Ω D.total u)
    (k : Fin L) (hk : k ∈ D.K Ω) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • zAff (D.θlim k)))
```
For `exists_point…`, use `Submodule.exists_forall_notMem_of_forall_ne_top` inside `w_k^⊥` to find a direction, then move a small distance from any point of `H_k ∩ Ω`.

### 4.5 Proposition 5.1
```lean
lemma cluster_uniform {Ω : Set (E d)} (D : Clusters d N L) (hD : D.Valid Ω) (k : Fin L) (A : ℝ)
    (hA : Tendsto (D.P k) atTop (𝓝 (A • zAff (D.θlim k))))
    (S : Set (E d)) (hS : IsCompact S) (hS0 : ∀ x ∈ S, zfun (D.θlim k) x ≠ 0) :
    TendstoUniformlyOn (D.v k) (fun x => A * relu (zfun (D.θlim k) x)) atTop S
theorem prop_5_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (D : Clusters d N L) (hD : D.Valid Ω)
    (u : E d → ℝ) (hu : LocallyIntegrableOn u Ω) (hconv : TendstoL1Loc Ω D.total u)
    (A : Fin L → ℝ)
    (hA : ∀ k ∈ D.K Ω, Tendsto (D.P k) atTop (𝓝 (A k • zAff (D.θlim k)))) :
    ∃ l : Aff d, Tendsto D.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ D.K Ω, A k * relu (zfun (D.θlim k) x) + aff l x
```
This simplifies the paper. Instead of exhausting by the sets `D_ε`, work on closed balls inside the open set `Ω \ ⋃_{k∈K} H_k`.
Count them countably, and use that the hyperplanes are null.

### 4.6 Counting and the main theorem
```lean
lemma mem_NN_of_rep {Ω : Set (E d)} (hΩm : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω)
    (θ₀ : Param d) (S : Finset (Fin L)) (A : Fin L → ℝ) (θ : Fin L → Param d) (l : Aff d)
    (hcount : S.card < N ∨ (S.card ≤ N ∧ l.1 = 0)) (u : E d → ℝ)
    (hu : u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ S, A k * relu (zfun (θ k) x) + aff l x) :
    u ∈ NN N Ω
theorem theorem_1_1 (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω)
    (hconv : TendstoL1Loc Ω un u) (hu : MemW11loc Ω u) :
    u ∈ NN N Ω
```

### 4.7 Weak convergence
```lean
axiom rellich_kondrachov_ball {d : ℕ} (c : E d) {r : ℝ} (hr : 0 < r)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hf : ∀ n, MemW1p (ball c r) 1 (f n) (g n))
    (M : ℝ≥0∞) (hM : M ≠ (⊤ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball c r))
      + eLpNorm (g n) 1 (volume.restrict (ball c r)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : E d → ℝ, MemLp h 1 (volume.restrict (ball c r)) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - h) 1 (volume.restrict (ball c r))) atTop (𝓝 0)
lemma weak_restrict_ball {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un gn u g} (h : WeakTendstoW1p Ω p q un gn u g)
    (c : E d) (r : ℝ) (hB : closedBall c r ⊆ Ω) :
    WeakTendstoW1p (ball c r) 1 (⊤ : ℝ≥0∞) un gn u g
lemma weak_L1_bounded {B : Set (E d)} {un gn u g} (h : WeakTendstoW1p B 1 (⊤ : ℝ≥0∞) un gn u g) :
    ∃ M : ℝ≥0∞, M ≠ (⊤ : ℝ≥0∞) ∧ ∀ n, eLpNorm (un n) 1 (volume.restrict B)
      + eLpNorm (gn n) 1 (volume.restrict B) ≤ M
lemma tendstoL1Loc_of_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un gn u g} (h : WeakTendstoW1p Ω p q un gn u g) :
    TendstoL1Loc Ω un u
theorem theorem_1_1_weak (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (p q : ℝ≥0∞) [p.HolderConjugate q]
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hun : ∀ n, un n ∈ NN N Ω) (hweak : WeakTendstoW1p Ω p q un gn u g) :
    u ∈ NN N Ω
```
`rellich_kondrachov_ball` is the **only axiom**. It is a textbook result, not one proved in the paper, and the first statement of Theorem 1.1 does not need it.
`#print axioms` does not list it yet, because `tendstoL1Loc_of_weak` is still `sorry`.

In `tendstoL1Loc_of_weak`: Rellich gives an `L¹` limit `h` of a subsequence. Testing against `L^∞` gives `h = u` a.e.
`Filter.tendsto_of_subseq_tendsto` upgrades this to the whole sequence, and finitely many balls cover a compact set.

## 5. Order of work

| Phase | Items | Difficulty | Rough size (lines, a guess) |
|---|---|---|---|
| 1 | §1 of the file (geometry, `relu_flip`, `aff_eq_neuron`) and `mem_NN_of_rep` | routine | 200 |
| 2 | `lemma_2_1`, `eq_smul_of_vanishes`, `cluster_uniform` | routine to moderate | 150 |
| 3 | `trace_limit`, `trace_vanishes` | **hardest analysis** | 200 |
| 4 | `prop_3_1` | **heaviest bookkeeping** | 200 |
| 5 | `local_jump`, `memW11loc_jump`, `prop_5_1` | moderate | 250 |
| 6 | weak-convergence lemmas | moderate | 200 |
| 7 | `network_memW1p` (non-vacuity check) | moderate (weak derivative of ReLU) | 100 |

Do phase 3 early: it carries the most risk, and nothing else depends on how it is proved.

## 6. Differences from the paper, and points to watch

- **`Ω.Nonempty` in Proposition 5.1.** It is needed for `ℓ_n` to converge. The paper gets it from "connected".
- **`d ≥ 1`.** No separate hypothesis: for `d = 0` there are no unit vectors, so `hun` cannot hold when `N ≥ 1`.
- **Representatives.** `u_n` is only a.e. a network. `theorem_1_1` chooses parameters first and transfers convergence with `tendstoL1Loc_congr`.
- **Signs.** `Clusters.θ` stores the flipped parameters. The relation `θ' = ±θ` is dropped because only (3.2) is used later.
- **Vacuity.** `network_memW1p` checks that the hypotheses of the weak theorem can be met. Examples 6.3 and 6.4 would be further good tests of the definitions; they are not in the skeleton.
- **The paper's argument.** I found no gap in the proof of Theorem 1.1 while planning. This is a reading, not a machine check.
- **Out of scope.** Corollaries 6.1, 6.2 and the examples.
