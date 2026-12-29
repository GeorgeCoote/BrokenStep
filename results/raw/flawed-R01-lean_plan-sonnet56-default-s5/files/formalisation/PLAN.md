# Lean 4 formalisation plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

Statements and partial proofs are in `ShallowReLU.lean`. It type-checks on Lean v4.37.1 with Mathlib.
Check it with `cd ~/mathlib_env && lake env lean <path>/ShallowReLU.lean`.

## 0. Correction needed first: equation (5.2) is false

Section 5 claims `v_{k,n} → A_k σ(z_k)` uniformly on **every** compact `D ⊂ Ω`. The argument says that where
`|z_k| ≤ δ_n`, `v_{k,n}` is bounded by a constant times `δ_n`. That needs `Σ|a_{i,n}|` bounded, and it need not be.

**Counterexample** (`d = 1`, `Ω = (-1,1)`, `N = 3`):
`u_n = n^{3/2} (σ(x+1/n) − 2σ(x) + σ(x−1/n))`.
There is one cluster with kink at 0, `P_n = 0` (so `A = 0`) and `u_n → 0` in `L¹`, but `u_n(0) = √n → ∞`.
It is proved in Lean (namespace `Counterexample`, with `n+1` for `n`): `P_eq_zero`, `tendsto_θ`,
`tendsto_L1`, `vn_zero`, `not_uniform`.

**Theorem 1.1 is not affected.** (5.2) is only used to get convergence of `ℓ_n`. It is enough to take compact
`D ⊂ Ω \ ⋃_{k∈K} H_k`. There `|z_k|` is bounded below, so for large `n` each cluster is exactly `P_{k,n}` or `0`.
Lemma 2.1 then gives `ℓ_n → ℓ`, and (5.1) holds off finitely many hyperplanes, hence a.e. The replacement
lemma `cluster_tendstoUniformlyOn` is proved in Lean.

Suggested change to the paper: in the proof of Prop. 5.1, take `D ⊂ Ω \ ⋃_{k∈K} H_k`, delete the sentences about
`|z_k| ≤ δ_n`, and end with "hyperplanes are null sets".

## 1. Design decisions

| Paper | Lean | Reason |
|---|---|---|
| `θ = (w,b)`, `\|w\| = 1` | `Param d = sphere 0 1 × ℝ` | compactness and `-θ` come for free |
| affine space `A` | `Aff d = E d × ℝ` | "converges in A" is `Tendsto` |
| `NN_N` | set of functions, closed under a.e. equality on `Ω` | matches the paper's convention |
| `L¹_loc` convergence | `eLpNorm → 0` on every compact `K ⊆ Ω` | |
| `W^{1,1}_loc`, `W^{1,p}` | own predicates built on test functions | Mathlib has no Sobolev spaces on domains |
| weak / weak-* convergence | pairing of `u` and `∇u` with all of `L^q`, `q` conjugate to `p` | one definition for all `p ∈ [1,∞]` |
| "after passing to a subsequence …" | structure `Clustering` holding the subsequence `φ` and all data | later results take it as an argument |
| surface integrals (Lemma 2.2) | Fubini in coordinates adapted to `w` | avoids the divergence theorem on half-spaces |

The equivalence of `WeakTendstoW1p` with the abstract weak topology of `W^{1,p}` (Hahn–Banach and `L^p` duality)
is a modelling choice and is not formalised.

### Key definitions

```lean
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Aff (d : ℕ) := E d × ℝ

def aff (l : Aff d) (x : E d) : ℝ := ⟪l.1, x⟫ + l.2

abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

def Param.toAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def z (θ : Param d) (x : E d) : ℝ := aff θ.toAff x

def H (θ : Param d) : Set (E d) := {x | z θ x = 0}

def relu (t : ℝ) : ℝ := max t 0

def net (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ), u =ᵐ[volume.restrict Ω] net a θ c}

def TendstoL1loc (Ω : Set (E d)) (f : ℕ → E d → ℝ) (g : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict K)) atTop (𝓝 0)

def HasWeakDirDeriv (Ω : Set (E d)) (f : E d → ℝ) (v : E d) (g : E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, g x * φ x

structure MemW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop where
  locInt : LocallyIntegrableOn u Ω
  deriv : ∀ v, ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakDirDeriv Ω u v g

structure MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : Prop where
  memLp : MemLp u p (volume.restrict Ω)
  memLp_grad : MemLp g p (volume.restrict Ω)
  weakDeriv : ∀ v, HasWeakDirDeriv Ω u v (fun x => ⟪g x, v⟫)

structure WeakTendstoW1p (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop where
  seq : ∀ n, MemW1p Ω p (un n) (gn n)
  lim : MemW1p Ω p u g
  fn : ∀ (q : ℝ≥0∞) [ENNReal.HolderConjugate p q] (ψ : E d → ℝ), MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * ψ x) atTop (𝓝 (∫ x in Ω, u x * ψ x))
  grad : ∀ (q : ℝ≥0∞) [ENNReal.HolderConjugate p q] (Ψ : E d → E d),
    MemLp Ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪gn n x, Ψ x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, Ψ x⟫))
```

## 2. Axioms

One only: Rellich–Kondrachov compactness on a ball, in its textbook form (bounded implies precompact).
The paper's "weakly convergent implies strongly convergent in `L¹`" is *derived* from it.

```lean
axiom rellich_kondrachov_ball {d : ℕ} (x₀ : E d) {r : ℝ} (hr : 0 < r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hW : ∀ n, MemW1p (ball x₀ r) 1 (u n) (g n)) (M : ℝ≥0)
    (hM : ∀ n, eLpNorm (u n) 1 (volume.restrict (ball x₀ r)) +
      eLpNorm (g n) 1 (volume.restrict (ball x₀ r)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : E d → ℝ, MemLp f 1 (volume.restrict (ball x₀ r)) ∧
      Tendsto (fun n => eLpNorm (u (φ n) - f) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)
```

## 3. Dependency graph

```
theorem_1_1_weak
 ├─ tendstoL1loc_of_weakTendsto
 │    ├─ WeakTendstoW1p.restrict_ball
 │    └─ tendsto_L1_of_weakTendsto_W11 ── rellich_kondrachov_ball (axiom)
 ├─ MemW1p.memW11loc
 └─ theorem_1_1                                   [assembly proved]
      ├─ prop_3_1
      ├─ prop_4_1                                 [proved from the three below]
      │    ├─ local_jump_representation ── lemma_2_1
      │    ├─ MemW11loc.sub_aff
      │    └─ lemma_2_2
      ├─ prop_5_1                                 [proved except one L¹ estimate]
      │    ├─ cluster_tendstoUniformlyOn          [proved]
      │    ├─ lemma_2_1
      │    └─ volume_H                            [proved]
      └─ exists_net_of_kinks                      [proved]
           └─ affine_eq_neuron                    [proved]
```

"Proved" refers to the step itself. It may still rest on `sorry`s below it.

## 4. Important intermediate results

### Theorem 1.1

```lean
theorem theorem_1_1 {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N)
    (u : E d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) : u ∈ NN Ω N

theorem theorem_1_1_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {un gn u g}
    (hun : ∀ n, un n ∈ NN Ω N) (h : WeakTendstoW1p Ω p un gn u g) : u ∈ NN Ω N
```

### Lemmas 2.1, 2.2 and (2.2)

```lean
lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm (aff (ℓ n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l : Aff d, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict K] aff l

lemma lemma_2_2 (θ : Param d) (x₀ : E d) {r : ℝ} (hr : 0 < r) (hmeet : (H θ ∩ ball x₀ r).Nonempty)
    (q : Aff d) (hW : MemW11loc (ball x₀ r) (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ.toAff

lemma affine_eq_neuron {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (l : Aff d) (hl : l.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, aff l x = a * relu (z θ x) + c
```

### Proposition 3.1

```lean
def orient (s : Bool) (θ : Param d) : Param d := if s then -θ else θ

structure Clustering (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (c : ℕ → ℝ) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise (Function.onFun Disjoint C)
  flip : Fin N → Bool
  lim : Fin L → Param d
  H_injective : Function.Injective fun k => H (lim k)
  tendsto : ∀ k, ∀ i ∈ C k,
    Tendsto (fun n => orient (flip i) (θ (φ n) i)) atTop (𝓝 (lim k))
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, net (a (φ n)) (θ (φ n)) (c (φ n)) x =
    (∑ k, ∑ i ∈ C k, a (φ n) i * relu (z (orient (flip i) (θ (φ n) i)) x)) + aff (ℓ n) x
  /-- 3.1(i) -/
  vanish : ∀ k, ¬(H (lim k) ∩ Ω).Nonempty → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
    ∑ i ∈ C k, a (φ n) i * relu (z (orient (flip i) (θ (φ n) i)) x) = 0
  /-- 3.1(ii) -/
  full : ∀ S : Finset (Fin L), (∀ k ∈ S, (H (lim k) ∩ Ω).Nonempty) → S.card = N →
    ∀ n, (ℓ n).1 = 0

-- in namespace Clustering
def θ' (n : ℕ) (i : Fin N) : Param d := orient (S.flip i) (θ (S.φ n) i)

def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, a (S.φ n) i * relu (z (S.θ' n i) x)

def P (k : Fin S.L) (n : ℕ) : Aff d := ∑ i ∈ S.C k, a (S.φ n) i • (S.θ' n i).toAff

theorem prop_3_1 {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩb : Bornology.IsBounded Ω) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    Nonempty (Clustering Ω a θ c)
```

### Proposition 4.1

```lean
lemma local_jump_representation (hΩo : IsOpen Ω)
    (hconv : TendstoL1loc Ω (fun n => net (a n) (θ n) (c n)) u)
    (k : Fin S.L) (hk : k ∈ S.active) :
    ∃ (x₀ : E d) (r : ℝ), 0 < r ∧ closedBall x₀ r ⊆ Ω ∧ (H (S.lim k) ∩ ball x₀ r).Nonempty ∧
      ∃ m q : Aff d, Tendsto (S.P k) atTop (𝓝 q) ∧
        u =ᵐ[volume.restrict (ball x₀ r)]
          fun x => aff m x + if 0 < z (S.lim k) x then aff q x else 0

theorem prop_4_1 (hΩo : IsOpen Ω)
    (hconv : TendstoL1loc Ω (fun n => net (a n) (θ n) (c n)) u) (hu : MemW11loc Ω u)
    (k : Fin S.L) (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff))
```

### Proposition 5.1 (with the replacement for (5.2))

```lean
lemma cluster_tendstoUniformlyOn (k : Fin S.L) (A : ℝ)
    (hP : Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)))
    {D : Set (E d)} (hD : IsCompact D) (hav : Disjoint D (H (S.lim k))) :
    TendstoUniformlyOn (S.v k) (fun x => A * relu (z (S.lim k) x)) atTop D

theorem prop_5_1 (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hconv : TendstoL1loc Ω (fun n => net (a n) (θ n) (c n)) u) (hu : MemW11loc Ω u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ l : Aff d, Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => (∑ k ∈ S.active, A k * relu (z (S.lim k) x)) + aff l x
```

### Neuron count

```lean
lemma exists_net_of_kinks {ι : Type*} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    (K : Finset ι) (A : ι → ℝ) (θ : ι → Param d) (l : Aff d) (hcard : K.card ≤ N)
    (hfull : K.card = N → l.1 = 0) (hΘ : Nonempty (Fin N → Param d)) :
    ∃ (a' : Fin N → ℝ) (θ' : Fin N → Param d) (c' : ℝ), ∀ x ∈ Ω,
      (∑ k ∈ K, A k * relu (z (θ k) x)) + aff l x = net a' θ' c' x
```

### Second statement of Theorem 1.1

```lean
lemma WeakTendstoW1p.restrict_ball {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {un gn u g} (h : WeakTendstoW1p Ω p un gn u g)
    {x₀ : E d} {r : ℝ} (hB : ball x₀ r ⊆ Ω) : WeakTendstoW1p (ball x₀ r) 1 un gn u g

lemma tendsto_L1_of_weakTendsto_W11 {x₀ : E d} {r : ℝ} (hr : 0 < r) {un gn u g}
    (h : WeakTendstoW1p (ball x₀ r) 1 un gn u g) :
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

lemma tendstoL1loc_of_weakTendsto {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {un gn u g}
    (h : WeakTendstoW1p Ω p un gn u g) : TendstoL1loc Ω un u

lemma MemW1p.memW11loc {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g} (h : MemW1p Ω p u g) : MemW11loc Ω u
```


## 5. Remaining obligations, in suggested order

There are 10 `sorry`s. They are proof obligations, not axioms. The proof routes below have not been checked in Lean.

| # | Obligation | Difficulty | Route |
|---|---|---|---|
| 1 | `lemma_2_1` | easy | `l ↦ [aff l]` is an injective linear map from finite-dimensional `Aff d` into `L¹(K)` (injective as `K` has interior). `LinearMap.isClosedEmbedding_of_injective` gives the limit. Finiteness of `eLpNorm` for large `n` gives `g ∈ L¹(K)`. |
| 2 | L¹ estimate inside `prop_5_1` | easy | By `decomp`, `ℓ_n − (u − F) = (u_n − u) + Σ_{k∈K}(A_kσ(z_k) − v_{k,n}) − Σ_{k∉K} v_{k,n}` on `D`. Use `TendstoL1loc`, uniform convergence, `vanish`, triangle inequality. |
| 3 | `MemW1p.memW11loc` | easy | `Ω` has finite measure, so `L^p ⊆ L¹`. The weak derivative in direction `v` is `⟪g ·, v⟫`. |
| 4 | `MemW11loc.sub_aff` | easy | Integration by parts for the affine part; test functions supported in `B` see only `B`. |
| 5 | `prop_3_1` | medium, mostly bookkeeping | (a) finitely many subsequences so that each `i` always or never meets `Ω`; (b) `\|b_{i,n}\| ≤ ρ`, so `IsCompact.tendsto_subseq` on the product over `i`; (c) quotient by `θ_i = ±θ_j`; (d) orient representatives that miss `Ω` to be negative there (`IsPreconnected` and intermediate values); (e) collect the flip terms `a z` into `ℓ_n`. |
| 6 | `local_jump_representation` | medium | Find `x₀ ∈ H_k ∩ Ω` off the other `H_j` (a hyperplane in `H_k` is not a finite union of proper affine subspaces; or use a measure on `H_k`). Take a small ball, then `lemma_2_1` on compacts in `B⁻` and then `B⁺`. |
| 7 | `lemma_2_2` | **hardest analytic step** | `φ_m = ψ·χ(m z)`. Then `−∫ q 1_{z>0} ∂_wφ_m = ∫ g φ_m → 0`. The term with `∂_wψ` vanishes in the limit. The term with `m χ'(mz)` tends to `∫_H qψ`, by Fubini on `ℝ × w^⊥` and dominated convergence. Take `ψ = ρq` with a bump `ρ ≥ 0`, so `q = 0` near a point of `H`, hence on `H`. |
| 8 | `WeakTendstoW1p.restrict_ball` | medium | Extend test functions by zero; bounded `Ω` puts them in `L^q(Ω)`. |
| 9 | `tendsto_L1_of_weakTendsto_W11` | medium | `banach_steinhaus` on `L^∞` gives bounded `L¹` norms. Apply the axiom to every subsequence and identify each limit as `u` by testing with `L^∞`. |
| 10 | `tendstoL1loc_of_weakTendsto` | easy | Cover `K` by finitely many balls inside `Ω`. |

Items 1–4 are independent warm-ups. Items 5–7 finish the first statement of the theorem. Items 8–10 finish the second.

## 6. Differences from the paper, and scope

* `theorem_1_1` does not assume `1 ≤ N`. `IsConnected` includes `Ω ≠ ∅`.
* `exists_net_of_kinks` assumes that parameters exist (`Nonempty (Fin N → Param d)`). Without this it is false
  for `d = 0`. The main theorem gets it from `u_n ∈ NN_N`.
* Section 6 (Corollaries 6.1, 6.2, Examples 6.3, 6.4) and Remark 5.2 are not part of Theorem 1.1 and are not planned here.
