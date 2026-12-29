import Mathlib

/-!
# Weak closedness of shallow ReLU networks of fixed width (plan / statement skeleton)

Everything below is *statements only*: every `theorem` ends in `sorry`, every literature
result that Mathlib lacks is an `axiom`.  The file is meant to typecheck.
-/

open MeasureTheory Set Filter Topology ENNReal
open scoped ContDiff BigOperators NNReal

noncomputable section
namespace ReluClosed

/-! ## 0. Definitions -/

/-- The ambient space `ℝ^d`. -/
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A parameter `θ = (w, b)`.  It is also used to encode the affine function
`x ↦ ⟪w,x⟫ + b`, so that the affine functions `𝒜` of the paper are literally `Par d`
(a finite-dimensional normed space, of dimension `d+1`). -/
abbrev Par (d : ℕ) := Ed d × ℝ

variable {d : ℕ}

def relu (t : ℝ) : ℝ := max t 0

/-- `z_θ(x) = w · x + b`; also the evaluation of the affine function encoded by `θ`. -/
def aff (θ : Par d) (x : Ed d) : ℝ := inner ℝ θ.1 x + θ.2

/-- `H_θ`. -/
def hyp (θ : Par d) : Set (Ed d) := {x | aff θ x = 0}

def IsUnitPar (θ : Par d) : Prop := ‖θ.1‖ = 1

/-- The network `x ↦ ∑ aᵢ σ(wᵢ·x + bᵢ) + c`. -/
def net {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Par d) (c : ℝ) (x : Ed d) : ℝ :=
  ∑ i, a i * relu (aff (θ i) x) + c

/-- `𝒩_N` as a set of genuine functions on `Ω` (equality *everywhere* on `Ω`). -/
def NN (Ω : Set (Ed d)) (N : ℕ) : Set (Ed d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Par d) (c : ℝ),
        (∀ i, IsUnitPar (θ i)) ∧ ∀ x ∈ Ω, u x = net a θ c x}

/-- `𝒩_N` as a subset of `L¹_loc(Ω)`: agreement almost everywhere on `Ω`. -/
def NNae (Ω : Set (Ed d)) (N : ℕ) : Set (Ed d → ℝ) :=
  {u | ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] v}

/-- `uₙ → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (Ed d)) (u : ℕ → Ed d → ℝ) (v : Ed d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `g` is the weak gradient of `u` on the open set `Ω` (tested against `C_c^∞(Ω)`),
with `u, g` locally integrable on `Ω`. -/
def HasWeakGrad (Ω : Set (Ed d)) (u : Ed d → ℝ) (g : Ed d → Ed d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : Ed d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin d,
      ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
        = - ∫ x in Ω, g x i * φ x

/-- `W^{1,1}_loc(Ω)`. -/
def InW11loc (Ω : Set (Ed d)) (u : Ed d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `W^{1,1}(B)` (global integrability of `u` and of its weak gradient on `B`). -/
def InW11 (B : Set (Ed d)) (u : Ed d → ℝ) : Prop :=
  ∃ g, HasWeakGrad B u g ∧ IntegrableOn u B ∧ IntegrableOn g B

/-- `W^{1,p}(Ω)` with its (explicit) weak gradient `g`. -/
def InW1p (p : ℝ≥0∞) (Ω : Set (Ed d)) (u : Ed d → ℝ) (g : Ed d → Ed d) : Prop :=
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp (fun x => ‖g x‖) p (volume.restrict Ω)

/-- The `W^{1,p}(Ω)` norm of the pair `(u, ∇u)`. -/
def w1pNorm (p : ℝ≥0∞) (Ω : Set (Ed d)) (u : Ed d → ℝ) (g : Ed d → Ed d) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict Ω) + eLpNorm (fun x => ‖g x‖) p (volume.restrict Ω)

/-- Weak convergence in `W^{1,p}(Ω)` for `1 ≤ p < ∞` and weak-* convergence in `W^{1,∞}(Ω)`,
in concrete form.  `W^{1,p}` embeds isometrically in `L^p × (L^p)^d` via `u ↦ (u,∇u)`, so (Hahn–Banach)
weak convergence of `uₙ` is the same as weak convergence of `uₙ` and of every component of `∇uₙ`
in `L^p`; for `p = ∞` we test against `L¹ = q`.  `q` is the conjugate exponent. -/
def WeakConvW1 (_p q : ℝ≥0∞) (Ω : Set (Ed d)) (u : ℕ → Ed d → ℝ) (g : ℕ → Ed d → Ed d)
    (u₀ : Ed d → ℝ) (g₀ : Ed d → Ed d) : Prop :=
  ∀ ψ : Ed d → ℝ, MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * ψ x) atTop (𝓝 (∫ x in Ω, u₀ x * ψ x)) ∧
    ∀ i : Fin d,
      Tendsto (fun n => ∫ x in Ω, g n x i * ψ x) atTop (𝓝 (∫ x in Ω, g₀ x i * ψ x))

/-! ## 1. Elementary algebra of neurons -/

/-- (2.1): `σ(t) = σ(-t) + t`, i.e. `a σ(z_θ) = a σ(z_{-θ}) + a z_θ`. -/
theorem relu_eq_relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total t 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]

theorem aff_neg (θ : Par d) (x : Ed d) : aff (-θ) x = - aff θ x := by
  simp [aff, inner_neg_left]; ring

theorem aff_smul_add (a : ℝ) (θ θ' : Par d) (x : Ed d) :
    aff (a • θ + θ') x = a * aff θ x + aff θ' x := by
  simp [aff, inner_add_left, inner_smul_left]; ring

/-- (2.2): on `Ω ⊆ closedBall 0 ρ`, a non-constant affine function is one neuron. -/
theorem affine_is_one_neuron {Ω : Set (Ed d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (ℓ : Par d) (hℓ : ℓ.1 ≠ 0) :
    ∀ x ∈ Ω, aff ℓ x =
      ‖ℓ.1‖ * relu (aff ((‖ℓ.1‖⁻¹ • ℓ.1, ρ) : Par d) x) + (ℓ.2 - ‖ℓ.1‖ * ρ) := by
  sorry

/-- Hyperplanes are Lebesgue-null (needs `0 < d` and a unit normal). -/
theorem hyp_null (hd : 0 < d) {θ : Par d} (hθ : IsUnitPar θ) : volume (hyp θ) = 0 := by
  sorry

/-! ## 2. Preliminaries (Lemmas 2.1 and 2.2) -/

/-- **Lemma 2.1.**  `L¹(K)`-limits of affine functions on a compact `K` with non-empty interior:
the coefficients converge, and the limit agrees a.e. with the limiting affine function.
Plan: `p ↦ (aff p)|_K ∈ L¹(K)` is a linear injective map from the finite-dimensional space `Par d`
(injective because an affine function vanishing a.e. on a set with interior vanishes on an open set),
hence a closed embedding (`LinearMap.isClosedEmbedding_of_injective` / `LinearEquiv.toContinuousLinearEquiv`
onto its range, which is closed because finite-dimensional). -/
theorem affine_L1_limit {K : Set (Ed d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    {p : ℕ → Par d} {g : Ed d → ℝ} (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (p n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ q : Par d, Tendsto p atTop (𝓝 q) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff q x := by
  sorry

/-- Weak gradients restrict to open subsets (test functions supported in `B ⊆ Ω` are supported in `Ω`). -/
theorem HasWeakGrad.restrict {Ω B : Set (Ed d)} {u : Ed d → ℝ} {g : Ed d → Ed d}
    (h : HasWeakGrad Ω u g) (hB : IsOpen B) (hBΩ : B ⊆ Ω) : HasWeakGrad B u g := by
  sorry

/-- Weak gradients only depend on the a.e.-class of `u`. -/
theorem HasWeakGrad.congr_ae {Ω : Set (Ed d)} {u u' : Ed d → ℝ} {g : Ed d → Ed d}
    (h : HasWeakGrad Ω u g) (hu : u =ᵐ[volume.restrict Ω] u') : HasWeakGrad Ω u' g := by
  sorry

/-- Smooth (here: affine) functions have their classical gradient as weak gradient.
Plan: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` from
`Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`. -/
theorem hasWeakGrad_aff (Ω : Set (Ed d)) (hΩ : IsOpen Ω) (m : Par d) :
    HasWeakGrad Ω (aff m) (fun _ => m.1) := by
  sorry

/-- `u - m ∈ W^{1,1}` if `u ∈ W^{1,1}` and `m` is affine. -/
theorem InW11.sub_aff {B : Set (Ed d)} (hB : IsOpen B) (hbd : Bornology.IsBounded B)
    {u : Ed d → ℝ} (hu : InW11 B u) (m : Par d) : InW11 B (fun x => u x - aff m x) := by
  sorry

/-- A `W^{1,1}_loc(Ω)` function is `W^{1,1}` on every ball whose closure lies in `Ω`. -/
theorem InW11loc.restrict_ball {Ω : Set (Ed d)} {u : Ed d → ℝ} (hu : InW11loc Ω u)
    (hΩ : IsOpen Ω) {x₀ : Ed d} {r : ℝ} (h : Metric.closedBall x₀ r ⊆ Ω) :
    InW11 (Metric.ball x₀ r) u := by
  sorry

/-- **Slab lemma** (the only place where Fubini / a change of orthonormal coordinates is needed).
For a unit vector `w`, a ball `B(x₁,r)` and `h ≥ 0` measurable on `ℝ`, there is `c > 0`
(depending on `d, r`) with
`∫_{B(x₁,r)} h(⟪w,x⟫ + b) dx ≥ c · ∫_{|t - (⟪w,x₁⟫+b)| < r/2} h(t) dt`.
Plan: complete `w` to an orthonormal basis (`Orthonormal.exists_orthonormalBasis_extension`),
use `OrthonormalBasis.measurePreserving_repr` and `volume_preserving_piFinSuccAbove` to split off the
`w`-coordinate, and bound the ball from below by a cylinder. -/
theorem slab_lower_bound (hd : 0 < d) {w : Ed d} (hw : ‖w‖ = 1) (x₁ : Ed d) {r : ℝ} (hr : 0 < r)
    (b : ℝ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ h : ℝ → ℝ≥0∞, Measurable h →
      c * ∫⁻ t in Ioo (inner ℝ w x₁ + b - r / 2) (inner ℝ w x₁ + b + r / 2), h t
        ≤ ∫⁻ x in Metric.ball x₁ r, h (inner ℝ w x + b) := by
  sorry

/-- **Lemma 2.2.**  If `q · 1_{z_θ > 0}` is `W^{1,1}` on a ball meeting `H_θ`, then `q = A z_θ`.
(Plan, avoiding Hausdorff measure/trace theory: if `q(x₁) ≠ 0` for some `x₁ ∈ H_θ ∩ B`, say `q > c > 0`
on a small ball around `x₁`; test the weak derivative `∂_w` against `φₘ = ψ · χ(m z_θ)` with
`ψ ≥ 0` a bump at `x₁`, `χ` smooth decreasing, `χ(0)=1`, compactly supported (`Real.smoothTransition`).
Then `∫_{z>0} q ψ m χ'(m z) → 0` by dominated convergence, but by `slab_lower_bound` it stays `≥ c' > 0`.
Conclude `q = 0` on `H_θ ∩ B`, hence on `H_θ`, hence `q ∈ ℝ·θ`.) -/
theorem jump_lemma (hd : 0 < d) {θ : Par d} (hθ : IsUnitPar θ) {x₀ : Ed d} {r : ℝ} (hr : 0 < r)
    (hmeet : (hyp θ ∩ Metric.ball x₀ r).Nonempty) (q : Par d)
    (h : InW11 (Metric.ball x₀ r) (fun x => if 0 < aff θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## 3. Sorting the neurons (Proposition 3.1) -/

open Classical in
/-- `v_{k,n}(x) = ∑_{i ∈ C_k} a_{i,n} σ(z_{i,n}(x))`. -/
def clusterFun {N L : ℕ} (κ : Fin N → Option (Fin L)) (a : Fin N → ℕ → ℝ)
    (θn : Fin N → ℕ → Par d) (k : Fin L) (n : ℕ) (x : Ed d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i n * relu (aff (θn i n) x)

open Classical in
/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n}` (4.1), as an element of `Par d ≅ 𝒜`. -/
def clusterAff {N L : ℕ} (κ : Fin N → Option (Fin L)) (a : Fin N → ℕ → ℝ)
    (θn : Fin N → ℕ → Par d) (k : Fin L) (n : ℕ) : Par d :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i n • θn i n

/-- Cluster of the neurons of a sequence of networks `u n = ∑ᵢ aᵢ,ₙ σ(z_{θᵢ,ₙ}) + cₙ`.

* `κ i = some k` : neuron `i` belongs to the cluster `k`;  `κ i = none` : its hyperplane never
  meets `Ω`, so it is affine on `Ω` and is absorbed in `ℓ n`.
* `a, θn` : output weights and hyperplanes **after** the sign changes `θ ↦ -θ` of Prop. 3.1.
* `θ k` : the limiting hyperplanes; pairwise distinct as hyperplanes (`θ k ≠ ±θ k'`).
* `ℓ n` : the accumulated affine part. -/
structure ClusterData (Ω : Set (Ed d)) (N : ℕ) (u : ℕ → Ed d → ℝ) where
  L : ℕ
  hL : L ≤ N
  θ : Fin L → Par d
  hθ : ∀ k, IsUnitPar (θ k)
  hθne : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k'
  κ : Fin N → Option (Fin L)
  hκ : ∀ k, ∃ i, κ i = some k
  a : Fin N → ℕ → ℝ
  θn : Fin N → ℕ → Par d
  hθn_unit : ∀ i n, IsUnitPar (θn i n)
  hθn : ∀ i k, κ i = some k → Tendsto (θn i) atTop (𝓝 (θ k))
  ℓ : ℕ → Par d
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, u n x = ∑ k, clusterFun κ a θn k n x + aff (ℓ n) x

namespace ClusterData
variable {Ω : Set (Ed d)} {N : ℕ} {u : ℕ → Ed d → ℝ}

open Classical in
/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}`. -/
def Kset (C : ClusterData Ω N u) : Finset (Fin C.L) :=
  Finset.univ.filter (fun k => (hyp (C.θ k) ∩ Ω).Nonempty)

end ClusterData

/-- `L¹_loc` convergence passes to subsequences. -/
theorem TendstoL1loc.comp {Ω : Set (Ed d)} {u : ℕ → Ed d → ℝ} {v : Ed d → ℝ}
    (h : TendstoL1loc Ω u v) {φ : ℕ → ℕ} (hφ : StrictMono φ) : TendstoL1loc Ω (u ∘ φ) v := by
  sorry

/-- **Proposition 3.1** (sorting the neurons), after passing to a subsequence `φ`:
the clusters satisfy
(i) `k ∉ K` ⇒ `v_{k,n} = 0` on each compact `D ⊆ Ω` for large `n`;
(ii) `|K| = N` ⇒ `ℓ n` is constant (zero linear part).
Plan: pigeonhole on `n ↦ (i ↦ decide ((H_{i,n} ∩ Ω).Nonempty)) ∈ Fin N → Bool`; constant sign of `z_{i,n}`
on the connected set `Ω` (`IsPreconnected.intermediate_value`); `|b| ≤ ρ`, so parameters live in a compact
set (`IsCompact.tendsto_subseq`); equivalence classes of `θᵢ = ±θⱼ`; sign flips via `relu_eq_relu_neg_add`. -/
theorem sorting (hd : 0 < d) {Ω : Set (Ed d)} (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    {N : ℕ} {u : ℕ → Ed d → ℝ} (hu : ∀ n, u n ∈ NN Ω N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : ClusterData Ω N (u ∘ φ),
      (∀ k, k ∉ C.Kset → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun C.κ C.a C.θn k n x = 0) ∧
      (C.Kset.card = N → ∀ n, (C.ℓ n).1 = 0) := by
  sorry

/-! ## 4. The affine function produced by a cluster (Proposition 4.1) -/

/-- **Proposition 4.1.**  `P_{k,n} → A_k z_k` in `Par d`, for each `k ∈ K`.
Plan: pick `x₀ ∈ H_k ∩ Ω` off all other `H_j` (`H_j ∩ H_k` has empty interior in `H_k`),
a ball `B` around it with `closure B ⊆ Ω` missing the other `H_j`; there `u_n = v_{k,n} + m_n`,
`m_n ∈ 𝒜`.  On compact `K ⊆ B⁻`, `u_n = m_n`, so `m_n → m` (Lemma 2.1) and `u = m` a.e. on `B⁻`
(countable exhaustion; limits are unique so no compatibility check); on compact `K ⊆ B⁺`,
`P_{k,n} = u_n - m_n → q`, `u = m + q` a.e. on `B⁺`.  So `u = m + q 1_{z_k>0}` a.e. on `B`
and `jump_lemma` (+ `InW11.sub_aff`, `HasWeakGrad.congr_ae`) gives `q = A z_k`. -/
theorem cluster_limit (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω)
    {N : ℕ} {u : ℕ → Ed d → ℝ} {u₀ : Ed d → ℝ}
    (hconv : TendstoL1loc Ω u u₀) (hu₀ : InW11loc Ω u₀)
    (C : ClusterData Ω N u) (hmeas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict Ω))
    (hbd : ∀ k, k ∉ C.Kset → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun C.κ C.a C.θn k n x = 0)
    {k : Fin C.L} (hk : k ∈ C.Kset) :
    ∃ A : ℝ, Tendsto (clusterAff C.κ C.a C.θn k) atTop (𝓝 (A • C.θ k)) := by
  sorry

/-! ## 5. Proof of the main theorem -/

/-- **Local stabilisation of signs** (replaces the paper's claim (5.2), which is false — see the
notes).  On a ball `D` with `closure D ⊆ Ω ∖ ⋃_{k∈K} H_k`, for large `n`
`v_{k,n} = P_{k,n}` if `z_k > 0` on `D`, and `v_{k,n} = 0` if `z_k < 0` on `D`. -/
theorem cluster_eventually_affine_on_ball {Ω : Set (Ed d)} {N : ℕ} {u : ℕ → Ed d → ℝ}
    (C : ClusterData Ω N u) {k : Fin C.L} {D : Set (Ed d)} (hD : IsCompact D) (hDc : IsPreconnected D)
    (hk : ∀ x ∈ D, aff (C.θ k) x ≠ 0) :
    ((∀ x ∈ D, 0 < aff (C.θ k) x) ∧
      ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun C.κ C.a C.θn k n x = aff (clusterAff C.κ C.a C.θn k n) x) ∨
    ((∀ x ∈ D, aff (C.θ k) x < 0) ∧
      ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun C.κ C.a C.θn k n x = 0) := by
  sorry

/-- **Proposition 5.1** (corrected proof).  Work on closed balls `D ⊆ Ω ∖ ⋃_{k∈K} H_k`
(these cover `Ω ∖ ⋃ H_k`, which has full measure by `hyp_null`).  On such a ball, by
`cluster_eventually_affine_on_ball` and `cluster_limit`,
`ℓ n = u n - ∑_{k∈K, z_k>0 on D} P_{k,n} → u₀ - ∑_{k∈K, z_k>0 on D} A_k z_k` in `L¹(D)`,
so `ℓ n → ℓ` in `Par d` by `affine_L1_limit` (the limit is the same for all `D` since `ℓ n` is one sequence).
No uniform estimate on `v_{k,n}` is claimed. -/
theorem limit_formula (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω)
    {N : ℕ} {u : ℕ → Ed d → ℝ} {u₀ : Ed d → ℝ}
    (hconv : TendstoL1loc Ω u u₀) (hu₀ : InW11loc Ω u₀)
    (C : ClusterData Ω N u) (hmeas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict Ω))
    (hbd : ∀ k, k ∉ C.Kset → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun C.κ C.a C.θn k n x = 0) :
    ∃ (A : Fin C.L → ℝ) (ℓ₀ : Par d), Tendsto C.ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u₀ x = ∑ k ∈ C.Kset, A k * relu (aff (C.θ k) x) + aff ℓ₀ x := by
  sorry

/-- **Theorem 1.1** (first statement). -/
theorem main (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ → Ed d → ℝ} {u₀ : Ed d → ℝ}
    (hu : ∀ n, u n ∈ NNae Ω N) (hconv : TendstoL1loc Ω u u₀) (hu₀ : InW11loc Ω u₀) :
    u₀ ∈ NNae Ω N := by
  sorry

/-! ## 6. The "in particular" part, via Rellich–Kondrachov -/

/-- **Rellich–Kondrachov** (literature, not in Mathlib), in the exact form needed: the embedding
`W^{1,1}(B) ↪ L¹(B)` of a ball is compact, hence maps weakly convergent sequences to strongly
convergent ones. -/
axiom rellich_ball {d : ℕ} (hd : 0 < d) (x₀ : Ed d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → Ed d → ℝ) (g : ℕ → Ed d → Ed d) (u₀ : Ed d → ℝ) (g₀ : Ed d → Ed d)
    (hu : ∀ n, InW1p 1 (Metric.ball x₀ r) (u n) (g n)) (hu₀ : InW1p 1 (Metric.ball x₀ r) u₀ g₀)
    (hw : WeakConvW1 1 (⊤ : ℝ≥0∞) (Metric.ball x₀ r) u g u₀ g₀) :
    Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- Weak (resp. weak-*) convergence in `W^{1,p}(Ω)` implies `L¹_loc` convergence.
Plan: restrict to balls (`WeakConvW1` restricts: extend `ψ ∈ L^∞(B)` by zero, `B` bounded),
`rellich_ball`, and cover a compact set by finitely many balls. -/
theorem weakConv_imp_L1loc (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u : ℕ → Ed d → ℝ} {g : ℕ → Ed d → Ed d} {u₀ : Ed d → ℝ} {g₀ : Ed d → Ed d}
    (hu : ∀ n, InW1p p Ω (u n) (g n)) (hu₀ : InW1p p Ω u₀ g₀) (hw : WeakConvW1 p q Ω u g u₀ g₀) :
    TendstoL1loc Ω u u₀ := by
  sorry

/-- **Theorem 1.1** (second statement): weak convergence in `W^{1,p}`, `1 ≤ p < ∞`,
or weak-* convergence in `W^{1,∞}`, preserves `𝒩_N`. -/
theorem main_weak (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u : ℕ → Ed d → ℝ} {g : ℕ → Ed d → Ed d} {u₀ : Ed d → ℝ} {g₀ : Ed d → Ed d}
    (hu : ∀ n, u n ∈ NNae Ω N) (hg : ∀ n, InW1p p Ω (u n) (g n)) (hu₀ : InW1p p Ω u₀ g₀)
    (hw : WeakConvW1 p q Ω u g u₀ g₀) : u₀ ∈ NNae Ω N := by
  sorry

/-! ## 7. Corollaries -/

/-- Networks are Lipschitz, hence in `W^{1,p}(Ω)` for every `p`.
Plan: `relu ∘ aff θ` has weak gradient `1_{z_θ>0} w`: integrate by parts for the smooth
`ε·softplus(t/ε)` (Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) and let `ε → 0`
by dominated convergence. -/
theorem NN_subset_W1p (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) {N : ℕ} {u : Ed d → ℝ} (hu : u ∈ NNae Ω N) :
    ∃ g, InW1p p Ω u g := by
  sorry

/-- Sequential weak(-*) compactness of bounded sets of `L^p(μ)`, `1 < p ≤ ∞` (reflexivity of `L^p`
for `p<∞`; Banach–Alaoglu + separability of `L¹` for `p=∞`; not in Mathlib in this form). -/
axiom lp_bounded_seq_compact {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    [MeasurableSpace.CountablyGenerated X]
    (p q : ℝ≥0∞) [ENNReal.HolderConjugate p q] (hp : 1 < p) (f : ℕ → X → ℝ) (R : ℝ≥0∞) (hR : R < ⊤)
    (hf : ∀ n, MemLp (f n) p μ ∧ eLpNorm (f n) p μ ≤ R) :
    ∃ (φ : ℕ → ℕ) (f₀ : X → ℝ), StrictMono φ ∧ MemLp f₀ p μ ∧
      ∀ ψ : X → ℝ, MemLp ψ q μ →
        Tendsto (fun n => ∫ x, f (φ n) x * ψ x ∂μ) atTop (𝓝 (∫ x, f₀ x * ψ x ∂μ))

/-- Weak limits of pairs `(uₙ, ∇uₙ)` are again pairs `(u, ∇u)`: the weak-gradient identity passes to the limit
(test functions `φ ∈ C_c^∞(Ω)` lie in every `L^q(Ω)`). -/
theorem HasWeakGrad.of_weakConv {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u : ℕ → Ed d → ℝ} {g : ℕ → Ed d → Ed d} {u₀ : Ed d → ℝ} {g₀ : Ed d → Ed d}
    (hg : ∀ n, HasWeakGrad Ω (u n) (g n)) (hw : WeakConvW1 p q Ω u g u₀ g₀)
    (hu₀ : MemLp u₀ p (volume.restrict Ω)) (hg₀ : ∀ i, MemLp (fun x => g₀ x i) p (volume.restrict Ω)) :
    HasWeakGrad Ω u₀ g₀ := by
  sorry

/-- Coercivity on `W^{1,p}(Ω)`: sublevel sets are bounded. -/
def Coercive (p : ℝ≥0∞) (Ω : Set (Ed d)) (E : (Ed d → ℝ) → WithTop ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ u g, InW1p p Ω u g → E u ≤ (M : WithTop ℝ) → w1pNorm p Ω u g ≤ R

/-- Sequential weak(-*) lower semicontinuity. -/
def WeakSeqLSC (p q : ℝ≥0∞) (Ω : Set (Ed d)) (E : (Ed d → ℝ) → WithTop ℝ) : Prop :=
  ∀ (u : ℕ → Ed d → ℝ) (g : ℕ → Ed d → Ed d) (u₀ : Ed d → ℝ) (g₀ : Ed d → Ed d),
    (∀ n, InW1p p Ω (u n) (g n)) → InW1p p Ω u₀ g₀ → WeakConvW1 p q Ω u g u₀ g₀ →
      E u₀ ≤ liminf (fun n => E (u n)) atTop

/-- **Corollary 6.1.**  (`E` is a function of the a.e.-class of `u`.) -/
theorem exists_minimiser (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : 1 < p)
    (E : (Ed d → ℝ) → WithTop ℝ) (hE : ∀ u v, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (hcoer : Coercive p Ω E) (hlsc : WeakSeqLSC p q Ω E) :
    ∃ u ∈ NNae Ω N, ∀ v ∈ NNae Ω N, E u ≤ E v := by
  sorry

/-- Standard fact (product of `W^{1,1}_loc` with a locally Lipschitz function; not in Mathlib,
needs Rademacher + mollification; *not* proved in this paper, so allowed as an axiom). -/
def LocLip (Ω : Set (Ed d)) (f : Ed d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ≥0, LipschitzOnWith C f K

axiom InW11loc.mul_locLip {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω) {u f : Ed d → ℝ}
    (hu : InW11loc Ω u) (hf : LocLip Ω f) : InW11loc Ω (fun x => f x * u x)

/-- **Corollary 6.2.**  (`φ 𝒩_N`) -/
theorem main_weighted (hd : 0 < d) {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {φ : Ed d → ℝ} (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφl : LocLip Ω φ) {u : ℕ → Ed d → ℝ} {u₀ : Ed d → ℝ}
    (hu : ∀ n, ∃ v ∈ NNae Ω N, u n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : TendstoL1loc Ω u u₀) (hu₀ : InW11loc Ω u₀) :
    ∃ v ∈ NNae Ω N, u₀ =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

end ReluClosed
