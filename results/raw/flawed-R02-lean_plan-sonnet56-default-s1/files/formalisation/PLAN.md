# Lean 4 formalisation plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

Companion file: `formalisation/ShallowReLU.lean` (checked with Mathlib v4.37.1).

**Status.** All statements elaborate. There are 18 declarations with `sorry` and one axiom (Rellich–Kondrachov on a ball).
Already proved: (2.1), the bound of at most N clusters, the neuron count including (2.2), the assembly of Theorem 1.1 from
Props. 3.1, 4.1 and 5.1, and the weak-convergence version from its sub-lemmas. So the statements fit together.
The truth of the `sorry`'d statements rests on my reading of the paper's argument; it is not machine-checked.

## 0. A gap in the paper (fix before formalising)

In the proof of Prop. 3.1(i), for k ∉ K the paper says: z_k < 0 on Ω and z_{i,n} → z_k uniformly on Ω, *hence z_{i,n} < 0 on all
of Ω for large n*. This does not follow, because z_k may tend to 0 at ∂Ω. With Ω = (−1,0) and z_{i,n}(x) = x + 1/(n+2),
each z_{i,n} is positive somewhere in Ω (proved as an `example` in the file).

The stated conclusion (i), v_{k,n} = 0 on each **compact** D ⊂ Ω for large n, is still true: max_D z_k < 0. The repair is
`eventually_neg_on_compact` (proved in the file). Later steps only use (i) on compacta, so Theorem 1.1 is unaffected.

I found no other gap on reading the proof. That reading is not a verification; the formalisation would provide one.

## 1. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| θ = (w,b), \|w\| = 1 | `sphere 0 1 × ℝ` | `-θ`, topology and compactness come free |
| affine space A | `E d × ℝ` (coefficients) | finite-dimensional normed space; convergence in A is `Tendsto` |
| u : Ω → ℝ, a.e. | `E d → ℝ` with `=ᵐ[volume.restrict Ω]` | no subtype functions |
| d ≥ 1 | `[NeZero d]` | needed for unit vectors |
| W^{1,1}_loc, W^{1,p} | own `HasWeakDirDeriv`, with C^∞_c tests | I found no domain Sobolev spaces in Mathlib (its `Sobolev.lean` is the Fourier-side theory on the whole space) |
| weak / weak-* in W^{1,p} | u_n and each ∂_i u_n tested against L^q, q conjugate to p | one definition for 1 ≤ p ≤ ∞ |
| index set K | `Decomp.active` | the paper also uses K for compact sets (here `D`) |
| "after passing to a subsequence" | `∃ s, StrictMono s ∧ …` once, in Prop. 3.1 | everything later is stated for the thinned sequence |

The weak-convergence row is a **modelling choice to review**: it is the usual characterisation of weak convergence in W^{1,p}
(via the embedding into (L^p)^{d+1} and Hahn–Banach), but that equivalence is not formalised here.

## 2. Key definitions

```lean
def relu (t : ℝ) : ℝ := max t 0

abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

abbrev Aff (d : ℕ) := E d × ℝ

structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval (ν : Net d N) (x : E d) : ℝ := ∑ i, ν.a i * relu (z (ν.θ i) x) + ν.c

def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ ν : Net d N, u =ᵐ[volume.restrict Ω] ν.eval}

def TendstoL1loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ D ⊆ Ω, IsCompact D →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict D)) atTop (𝓝 0)

def HasWeakDirDeriv (Ω : Set (E d)) (v : E d) (f g : E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x v = - ∫ x, g x * φ x

def MemW11loc (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧
    ∀ v : E d, ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakDirDeriv Ω v f g

structure MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) (G : Fin d → E d → ℝ) : Prop where
  memLp : MemLp f p (volume.restrict Ω)
  memLp_grad : ∀ i, MemLp (G i) p (volume.restrict Ω)
  weak : ∀ i, HasWeakDirDeriv Ω (EuclideanSpace.single i 1) f (G i)

def WeakTendstoLp (Ω : Set (E d)) (p : ℝ≥0∞) (fn : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, fn n x * h x) atTop (𝓝 (∫ x in Ω, f x * h x))
```

## 3. The only axiom

```lean
axiom rellich_kondrachov_ball (c : E d) (r : ℝ) (hr : 0 < r)
    (f : ℕ → E d → ℝ) (G : ℕ → Fin d → E d → ℝ)
    (hW : ∀ n, MemW1p (ball c r) 1 (f n) (G n)) (C : ℝ≥0)
    (hf : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball c r)) ≤ C)
    (hG : ∀ n i, eLpNorm (G n i) 1 (volume.restrict (ball c r)) ≤ C) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : E d → ℝ, MemLp g 1 (volume.restrict (ball c r)) ∧
      Tendsto (fun n => eLpNorm (f (s n) - g) 1 (volume.restrict (ball c r))) atTop (𝓝 0)
```

This is the textbook compactness of W^{1,1}(B) ↪ L^1(B). Everything else is to be proved from Mathlib, and
Theorem 1.1's first statement does not use the axiom at all.

## 4. Dependency graph

| Result | Depends on |
|---|---|
| `exists_clustering` (Prop. 3.1) | `relu_flip`, `abs_offset_le`, `const_sign_of_disjoint`, `eventually_neg_on_compact`, `hyperplane_eq_iff` |
| `eq_smul_of_jump_memW11` (Lemma 2.2) | `integral_halfspace_dirDeriv` → `integral_plane_eq_zero` |
| `local_form` (4.2) | `affine_L1_limit` (Lemma 2.1) |
| `cluster_limit` (Prop. 4.1) | `exists_isolating_ball`, `local_form`, Lemma 2.2 |
| `limit_representation` (Prop. 5.1) | Lemma 2.1, `cluster_tendstoUniformlyOn` (5.2) |
| `NN_closed_L1loc` (**proved from these**) | Props. 3.1, 4.1, 5.1, `mem_NN_of_representation` (proved) |
| `tendstoL1loc_of_weak` (**proved from these**) | the lemmas of §5.7, `rellich_kondrachov_ball` (axiom) |
| `NN_weakly_closed` (**proved from these**) | `NN_closed_L1loc`, `tendstoL1loc_of_weak`, `MemW1p.memW11loc` |

## 5. Intermediate results and proof strategies

Line counts are rough guesses.

### 5.1 Preliminaries (§2)

```lean
lemma hyperplane_eq_iff [NeZero d] (θ θ' : Param d) :
    hyperplane θ = hyperplane θ' ↔ θ' = θ ∨ θ' = -θ

lemma abs_offset_le {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) (θ : Param d)
    (h : (hyperplane θ ∩ Ω).Nonempty) : |θ.2| ≤ ρ

lemma const_sign_of_disjoint {Ω : Set (E d)} (hΩ : IsPreconnected Ω) (θ : Param d)
    (h : Disjoint (hyperplane θ) Ω) : (∀ x ∈ Ω, z θ x < 0) ∨ (∀ x ∈ Ω, 0 < z θ x)

lemma affine_L1_limit {D : Set (E d)} (hD : IsCompact D) (hint : (interior D).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict D))
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict D)) atTop (𝓝 0)) :
    ∃ l : Aff d, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict D] l.eval
```

- `hyperplane_eq_iff` (~40 lines): equal zero sets give equal directions wᗮ, so w' = ±w; then compare b.
  It is only used to justify the classes θ_i = ±θ_j.
- `abs_offset_le` (~10): b = −⟪w,x⟫ and Cauchy–Schwarz.
- `const_sign_of_disjoint` (~15): `IsPreconnected.intermediate_value₂`.
- `affine_L1_limit` (~60): p ↦ [p.eval] is a linear map `Aff d → Lp ℝ 1 (volume.restrict D)`. It is injective because D has
  interior. Apply `LinearMap.isClosedEmbedding_of_injective`.

### 5.2 Lemma 2.2 (the analytic core)

```lean
def plane (θ : Param d) (y : (ℝ ∙ (θ.1 : E d))ᗮ) : E d := (-θ.2) • (θ.1 : E d) + (y : E d)

lemma integral_halfspace_dirDeriv (θ : Param d) (F : E d → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ∫ x in {x | 0 < z θ x}, fderiv ℝ F x (θ.1 : E d) = - ∫ y, F (plane θ y)

lemma integral_plane_eq_zero (θ : Param d) (c : E d) (r : ℝ) (q : Aff d)
    (h : MemW11loc (ball c r) ({x | 0 < z θ x}.indicator q.eval))
    (ψ : E d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball c r) :
    ∫ y, q.eval (plane θ y) * ψ (plane θ y) = 0

lemma eq_smul_of_jump_memW11 (θ : Param d) (c : E d) (r : ℝ)
    (hmeet : (hyperplane θ ∩ ball c r).Nonempty) (q : Aff d)
    (h : MemW11loc (ball c r) ({x | 0 < z θ x}.indicator q.eval)) :
    ∃ A : ℝ, q = A • θ.toAff
```

**Deviation from the paper:** no Hausdorff measure. The surface integral over H_θ becomes a Lebesgue integral over wᗮ.

- Slice formula (~80): the isometry E ≃ ℝ × wᗮ (`Submodule.orthogonalDecomposition`, measure preserving), then
  `integral_prod`, then `HasCompactSupport.integral_Ioi_deriv_eq` on each line.
- `integral_plane_eq_zero` (~100): take φ(x) = ψ(x) χ(m z(x)) with χ a `ContDiffBump`. The plane integral of qφ does not depend
  on m. The other side tends to 0 by dominated convergence, since {z = 0} is null. This is the most calculation-heavy step.
- Lemma 2.2 (~80): test functions on wᗮ extend as ψ(x) = η(proj x) β(z x). Then
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` on wᗮ gives q = 0 on a relatively open piece of H, hence on H,
  hence q = A z.

The hypothesis is `MemW11loc (ball c r)`, which is weaker than the paper's W^{1,1}(B) and therefore gives a stronger lemma.

### 5.3 Sorting the neurons (§3)

```lean
def cluster (a : Fin N → ℝ) (θ : Fin N → Param d) (C : Finset (Fin N)) (x : E d) : ℝ :=
  ∑ i ∈ C, a i * relu (z (θ i) x)

def clusterAff (a : Fin N → ℝ) (θ : Fin N → Param d) (C : Finset (Fin N)) : Aff d :=
  ∑ i ∈ C, a i • (θ i).toAff

structure Decomp (Ω : Set (E d)) (ν : ℕ → Net d N) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  lim : Fin L → Param d
  hyp_injective : Function.Injective fun k => hyperplane (lim k)
  θ : ℕ → Fin N → Param d
  ℓ : ℕ → Aff d
  eq_on : ∀ n, ∀ x ∈ Ω,
    (ν n).eval x = ∑ k, cluster (ν n).a (θ n) (C k) x + (ℓ n).eval x
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ n i) atTop (𝓝 (lim k))

def Decomp.active {Ω : Set (E d)} {ν : ℕ → Net d N} (P : Decomp Ω ν) : Finset (Fin P.L) :=
  Finset.univ.filter fun k => (hyperplane (P.lim k) ∩ Ω).Nonempty

structure Clustering (Ω : Set (E d)) (ν : ℕ → Net d N) extends Decomp Ω ν where
  /-- Proposition 3.1(i) -/
  vanish : ∀ k ∉ toDecomp.active, ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, cluster (ν n).a (θ n) (C k) x = 0
  /-- Proposition 3.1(ii) -/
  const : toDecomp.active.card = N → ∀ n, (ℓ n).1 = 0

theorem exists_clustering [NeZero d] {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (ν : ℕ → Net d N) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Clustering Ω (ν ∘ s))
```

`Decomp` holds the data; `Clustering` adds (i) and (ii). Prop. 4.1 needs only `Decomp`.

Proof of `exists_clustering` (~200, mostly bookkeeping):
1. Use a finite number of subsequence extractions (or one, on `Fin N → Bool`) so that "H_{i,n} meets Ω" does not depend on n.
2. Let I be the set of neurons that meet Ω. Their parameters lie in sphere × [−ρ,ρ], which is compact, so apply
   `IsCompact.tendsto_subseq` to the whole tuple in `I → Param d`.
3. C_k are the classes of the setoid θ_i = ±θ_j. Choose representatives; flip the representative if H misses Ω and z > 0.
4. Define θ_{i,n} (flipped or not) and ℓ_n (neurons outside I, the flip terms from `relu_flip`, and c_n).
5. (i) from `eventually_neg_on_compact`. (ii): |K| = N forces I = univ, singleton classes and no flips.

### 5.4 One cluster (§4)

```lean
lemma exists_isolating_ball [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) {ν : ℕ → Net d N}
    (P : Decomp Ω ν) {k} (hk : k ∈ P.active) :
    ∃ x₀ ∈ hyperplane (P.lim k), ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyperplane (P.lim j))

lemma local_form {Ω : Set (E d)} {ν : ℕ → Net d N} (P : Decomp Ω ν) {u : E d → ℝ}
    (hu : LocallyIntegrableOn u Ω) (hlim : TendstoL1loc Ω (fun n => (ν n).eval) u)
    (k : Fin P.L) (x₀ : E d) (hx₀ : x₀ ∈ hyperplane (P.lim k)) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall x₀ r ⊆ Ω)
    (hiso : ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyperplane (P.lim j))) :
    ∃ m q : Aff d,
      Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => m.eval x + {x | 0 < z (P.lim k) x}.indicator q.eval x

theorem cluster_limit [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) {ν : ℕ → Net d N}
    (P : Decomp Ω ν) {u : E d → ℝ} (hu : MemW11loc Ω u)
    (hlim : TendstoL1loc Ω (fun n => (ν n).eval) u) {k} (hk : k ∈ P.active) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop
      (𝓝 (A • (P.lim k).toAff))
```

- Isolating ball (~60): in wᗮ, each other hyperplane pulls back to a closed set with empty interior (by injectivity of the
  hyperplanes), so finitely many of them cannot cover the open set plane⁻¹(Ω) (`dense_iInter_of_isOpen`).
- `local_form` (~100): for j ≠ k, v_{j,n} is eventually affine on the ball, so u_n = v_{k,n} + m_n. Apply Lemma 2.1 on a closed
  ball inside B⁻, then on one inside B⁺. Exhaust B^± by countably many such balls; the limits are unique, so they agree.
- Prop. 4.1 (~30): isolating ball, `local_form`, subtract the affine m, then Lemma 2.2.

### 5.5 Limit (§5)

```lean
lemma cluster_tendstoUniformlyOn {Ω : Set (E d)} {ν : ℕ → Net d N} (P : Decomp Ω ν)
    (k : Fin P.L) (A : ℝ)
    (hA : Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop (𝓝 (A • (P.lim k).toAff)))
    (D : Set (E d)) (hD : IsCompact D) (ε : ℝ) (hε : 0 < ε) :
    TendstoUniformlyOn (fun n => cluster (ν n).a (P.θ n) (P.C k))
      (fun x => A * relu (z (P.lim k) x)) atTop (D ∩ {x | ε ≤ |z (P.lim k) x|})

theorem limit_representation [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {ν : ℕ → Net d N} (P : Clustering Ω ν) {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hlim : TendstoL1loc Ω (fun n => (ν n).eval) u) (A : Fin P.L → ℝ)
    (hA : ∀ k ∈ P.toDecomp.active,
      Tendsto (fun n => clusterAff (ν n).a (P.θ n) (P.C k)) atTop (𝓝 (A k • (P.lim k).toAff))) :
    ∃ l : Aff d, Tendsto P.ℓ atTop (𝓝 l) ∧ u =ᵐ[volume.restrict Ω]
      fun x => ∑ k ∈ P.toDecomp.active, A k * relu (z (P.lim k) x) + l.eval x
```

- (5.2) (~40): once sup_D |z_{i,n} − z_k| < ε the signs agree, and v_{k,n} is P_{k,n} or 0.
- Prop. 5.1 (~100): fix one closed ball D₀ ⊂ Ω and ε₀ with D₀ ∩ {|z_k| ≥ ε₀} having interior; Lemma 2.1 gives ℓ_n → l.
  Then, for almost every x ∈ Ω (off the finitely many null hyperplanes, `addHaar_affineSubspace`), identify u on a small
  closed ball around x. This replaces the paper's exhaustion by D_ε.

### 5.6 Main theorem

```lean
lemma exists_net_of_card_le [NeZero d] {ι : Type*} [Fintype ι] (h : Fintype.card ι ≤ N)
    (a : ι → ℝ) (θ : ι → Param d) (c : ℝ) :
    ∃ ν : Net d N, ∀ x, ν.eval x = ∑ i, a i * relu (z (θ i) x) + c

lemma mem_NN_of_representation [NeZero d] {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {ι : Type*} (S : Finset ι) (hS : S.card ≤ N)
    (A : ι → ℝ) (θ : ι → Param d) (l : Aff d) (hl : S.card = N → l.1 = 0) :
    (fun x => ∑ k ∈ S, A k * relu (z (θ k) x) + l.eval x) ∈ NN Ω N

theorem NN_closed_L1loc [NeZero d] {Ω : Set (E d)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N)
    (hlim : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) : u ∈ NN Ω N
```

All three are proved.

### 5.7 "In particular": weak and weak-* convergence

```lean
lemma bounded_L1_of_weak {Ω B : Set (E d)} (hB : B ⊆ Ω) (hBm : MeasurableSet B)
    (hBfin : volume B ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) (fn : ℕ → E d → ℝ) (f : E d → ℝ)
    (hmem : ∀ n, MemLp (fn n) p (volume.restrict Ω)) (h : WeakTendstoLp Ω p fn f) :
    ∃ C : ℝ≥0, ∀ n, eLpNorm (fn n) 1 (volume.restrict B) ≤ C

lemma ae_eq_of_weak_of_strong {Ω B : Set (E d)} (hB : B ⊆ Ω) (hBo : IsOpen B)
    (hBfin : volume B ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) (fn : ℕ → E d → ℝ) (f g : E d → ℝ)
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp g 1 (volume.restrict B))
    (hmem : ∀ n, MemLp (fn n) p (volume.restrict Ω))
    (hw : WeakTendstoLp Ω p fn f)
    (hs : Tendsto (fun n => eLpNorm (fn n - g) 1 (volume.restrict B)) atTop (𝓝 0)) :
    g =ᵐ[volume.restrict B] f

lemma MemW1p.restrict_ball {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {f G}
    (h : MemW1p Ω p f G) {c r} (hB : ball c r ⊆ Ω) : MemW1p (ball c r) 1 f G

lemma tendstoL1loc_of_balls {Ω : Set (E d)} (ho : IsOpen Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (un n - u) (volume.restrict Ω))
    (h : ∀ c r, 0 < r → closedBall c r ⊆ Ω →
      Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball c r))) atTop (𝓝 0)) :
    TendstoL1loc Ω un u

lemma MemW1p.memW11loc {Ω : Set (E d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {f G}
    (h : MemW1p Ω p f G) : MemW11loc Ω f

lemma tendstoL1loc_of_weak {Ω : Set (E d)} (ho : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (Gn : ℕ → Fin d → E d → ℝ) (G : Fin d → E d → ℝ)
    (hun : ∀ n, MemW1p Ω p (un n) (Gn n)) (hu : MemW1p Ω p u G)
    (hw : WeakTendstoLp Ω p un u) (hwG : ∀ i, WeakTendstoLp Ω p (fun n => Gn n i) (G i)) :
    TendstoL1loc Ω un u

theorem NN_weakly_closed [NeZero d] {Ω : Set (E d)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (Gn : ℕ → Fin d → E d → ℝ) (G : Fin d → E d → ℝ)
    (hNN : ∀ n, un n ∈ NN Ω N) (hun : ∀ n, MemW1p Ω p (un n) (Gn n)) (hu : MemW1p Ω p u G)
    (hw : WeakTendstoLp Ω p un u) (hwG : ∀ i, WeakTendstoLp Ω p (fun n => Gn n i) (G i)) :
    u ∈ NN Ω N :=
  NN_closed_L1loc ho hb hc un u hNN
    (tendstoL1loc_of_weak ho hp un u Gn G hun hu hw hwG) (hu.memW11loc hp)
```

- `bounded_L1_of_weak` (~80): `banach_steinhaus` for h ↦ ∫ f_n h on L^q (`ContinuousLinearMap.lpPairing`), then test with
  h = sign f_n · 1_B. The case p = 1, q = ∞ needs no separate argument, but check the norm bound there.
- `ae_eq_of_weak_of_strong` (~40): test with h ∈ C^∞_c(B).
- The other three (~80 in total) are routine.
- `tendstoL1loc_of_weak` and `NN_weakly_closed` are proved from the above and the axiom.

## 6. Order of work

1. **Lemma 2.2 chain** (slice formula, cut-off limit, conclusion). It has the most analytic risk and is independent of the rest.
2. Lemma 2.1, then (5.2), `local_form`, Prop. 4.1.
3. Prop. 3.1. Low mathematical risk, but the most index bookkeeping.
4. Prop. 5.1. This completes the first statement of Theorem 1.1 with no axioms.
5. The weak-convergence lemmas.

Once it grows, split the file into `Defs`, `Affine`, `Jump`, `Clustering`, `Limit`, `Main`, `Weak`.

Acceptance check: `#print axioms NN_closed_L1loc` shows only `propext`, `Classical.choice`, `Quot.sound`;
`NN_weakly_closed` shows those plus `rellich_kondrachov_ball`.

## 7. Out of scope, and optional checks

Corollaries 6.1 and 6.2 are not part of Theorem 1.1. Examples 6.3 and 6.4 would be worthwhile tests that the definitions of
`NN`, `MemW11loc` and `TendstoL1loc` mean what the paper means; they are not yet stated.
