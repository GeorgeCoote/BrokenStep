import Mathlib

/-!
# Weak closedness of shallow ReLU networks of fixed width (blueprint)

Skeleton for a formalisation of Theorem 1.1.  Everything here is a *statement*;
proofs are `sorry` except where trivial.  The file is meant to compile as is.

Sections
  0. Definitions (ReLU, networks, W^{1,1}_loc, weak convergence)
  1. Axioms (standard results NOT proved in the paper and NOT in Mathlib)
  2. Section 2 of the paper   (Lemma 2.1, Lemma 2.2 and their ingredients)
  3. Section 3               (clusters, Prop 3.1)
  4. Section 4               (Prop 4.1)
  5. Section 5               (Prop 5.1, Theorem 1.1)
  6. Section 6               (Corollaries 6.1, 6.2, sharpness remarks)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff RealInnerProductSpace BigOperators

noncomputable section
namespace ReLUClosed

/-- The ambient space `ℝ^d`. -/
abbrev Ev (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ## 0. Definitions -/

/-- The ReLU activation. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A parameter `θ = (w, b)` and the affine function `z_θ(x) = ⟪w,x⟫ + b`.
The same encoding (`Ev d × ℝ`, a finite-dimensional normed space) is used for the space `A`
of all affine functions: `ℓ = (v, q)` stands for `x ↦ v·x + q`. -/
def aff (ℓ : Ev d × ℝ) (x : Ev d) : ℝ := inner ℝ (ℓ.1) (x) + ℓ.2

/-- The hyperplane `H_θ = {z_θ = 0}`. -/
def hyp (θ : Ev d × ℝ) : Set (Ev d) := {x | aff θ x = 0}

/-- A one-hidden-layer network with `N` neurons: parameters of (1.1), with `|w_i| = 1`. -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → Ev d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

/-- `x ↦ ∑ aᵢ σ(wᵢ·x + bᵢ) + c`. -/
def Net.eval {N : ℕ} (p : Net d N) (x : Ev d) : ℝ :=
  ∑ i, p.a i * relu (aff (p.w i, p.b i) x) + p.c

/-- Membership in `𝒩_N` for a function on `Ω` (an `L¹_loc` class): a.e. equal to a network. -/
def InNet (Ω : Set (Ev d)) (N : ℕ) (u : Ev d → ℝ) : Prop :=
  ∃ p : Net d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x

/-- Convergence in `L¹_loc(Ω)` (formulated with `lintegral` so that no integrability junk values
appear). -/
def L1locConv (Ω : Set (Ev d)) (u : ℕ → Ev d → ℝ) (v : Ev d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- Test functions `C_c^∞(Ω)`. -/
def IsTestFn (Ω : Set (Ev d)) (φ : Ev d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak gradient of `u` on `Ω`:  `∫ u ∂_v φ = - ∫ ⟪g, v⟫ φ` for all test functions. -/
def HasWeakGradOn (Ω : Set (Ev d)) (u : Ev d → ℝ) (g : Ev d → Ev d) : Prop :=
  ∀ φ, IsTestFn Ω φ → ∀ v : Ev d,
    ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) (v) * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def W11loc (Ω : Set (Ev d)) (u : Ev d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : Ev d → Ev d, LocallyIntegrableOn g Ω ∧ HasWeakGradOn Ω u g

/-- `u ∈ W^{1,1}(B)` (used on balls). -/
def IsW11On (B : Set (Ev d)) (u : Ev d → ℝ) : Prop :=
  IntegrableOn u B ∧ ∃ g : Ev d → Ev d, IntegrableOn g B ∧ HasWeakGradOn B u g

/-- `(u, g) ∈ W^{1,p}(Ω)`, `g` the weak gradient. -/
def InW1p (Ω : Set (Ev d)) (p : ℝ≥0∞) (u : Ev d → ℝ) (g : Ev d → Ev d) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGradOn Ω u g

/-- Weak (`p < ∞`) resp. weak-* (`p = ∞`) convergence `uₙ ⇀ u₀` in `W^{1,p}(Ω)`, expressed via the
isometric embedding `W^{1,p} ↪ L^p × (L^p)^d` (dual pairing with `L^q`, `q` the conjugate
exponent; for `p = ∞` this is the pairing with the predual `L¹`).  By Hahn–Banach this is
equivalent to weak convergence in the Banach space `W^{1,p}(Ω)`. -/
def WeakConvW1p (Ω : Set (Ev d)) (p : ℝ≥0∞) (u : ℕ → Ev d → ℝ) (u₀ : Ev d → ℝ) : Prop :=
  ∃ (g : ℕ → Ev d → Ev d) (g₀ : Ev d → Ev d),
    (∀ n, InW1p Ω p (u n) (g n)) ∧ InW1p Ω p u₀ g₀ ∧
    ∀ q : ℝ≥0∞, p.HolderConjugate q →
      (∀ h : Ev d → ℝ, MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, u₀ x * h x))) ∧
      (∀ h : Ev d → Ev d, MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (h x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g₀ x) (h x))))

/-- The standing assumptions on the domain. (`IsConnected` includes `Ω.Nonempty`.) -/
structure Dom (Ω : Set (Ev d)) : Prop where
  open_ : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  conn : IsConnected Ω
  dpos : 1 ≤ d

/-! ## 1. Axioms: standard results from the literature, not in Mathlib

None of these is proved in the paper. -/

/-- Rellich–Kondrachov for a ball, in "compact operator maps weakly convergent sequences to
norm convergent ones" form: if `(uₙ, ∇uₙ) ⇀ (u₀, ∇u₀)` weakly in `L¹(B)^{1+d}`, with all
functions in `W^{1,1}(B)`, then `uₙ → u₀` in `L¹(B)`. -/
axiom rellich_weak_to_strong {B : Set (Ev d)} {c : Ev d} {r : ℝ} (hr : 0 < r)
    (hB : B = Metric.ball c r)
    (u : ℕ → Ev d → ℝ) (g : ℕ → Ev d → Ev d) (u₀ : Ev d → ℝ) (g₀ : Ev d → Ev d)
    (hu : ∀ n, IntegrableOn (u n) B ∧ IntegrableOn (g n) B ∧ HasWeakGradOn B (u n) (g n))
    (hu₀ : IntegrableOn u₀ B ∧ IntegrableOn g₀ B ∧ HasWeakGradOn B u₀ g₀)
    (hw₁ : ∀ h : Ev d → ℝ, MemLp h (⊤ : ℝ≥0∞) (volume.restrict B) →
      Tendsto (fun n => ∫ x in B, u n x * h x) atTop (𝓝 (∫ x in B, u₀ x * h x)))
    (hw₂ : ∀ h : Ev d → Ev d, MemLp h (⊤ : ℝ≥0∞) (volume.restrict B) →
      Tendsto (fun n => ∫ x in B, inner ℝ (g n x) (h x)) atTop (𝓝 (∫ x in B, inner ℝ (g₀ x) (h x)))) :
    Tendsto (fun n => ∫⁻ x in B, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- Banach–Alaoglu / reflexivity for `W^{1,p}(Ω)`, `1 < p ≤ ∞` (any open `Ω`): a sequence bounded
in `W^{1,p}` has a weakly (weakly-* if `p = ∞`) convergent subsequence. -/
axiom W1p_bounded_weak_compact (Ω : Set (Ev d)) (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 < p)
    (u : ℕ → Ev d → ℝ) (g : ℕ → Ev d → Ev d) (R : ℝ≥0∞) (hR : R < ⊤)
    (h : ∀ n, InW1p Ω p (u n) (g n) ∧
      eLpNorm (u n) p (volume.restrict Ω) + eLpNorm (g n) p (volume.restrict Ω) ≤ R) :
    ∃ (φ : ℕ → ℕ) (u₀ : Ev d → ℝ), StrictMono φ ∧ WeakConvW1p Ω p (u ∘ φ) u₀

/-- Product rule: `W^{1,1}_loc · (locally Lipschitz) ⊆ W^{1,1}_loc`. -/
axiom W11loc_mul_locLipschitz {Ω : Set (Ev d)} (hΩ : IsOpen Ω) {u f : Ev d → ℝ}
    (hu : W11loc Ω u) (hf : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K : NNReal, LipschitzOnWith K f U) :
    W11loc Ω (fun x => f x * u x)

/-! ## 2. Preliminaries (paper §2) -/

lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- (2.2): an affine function costs at most one neuron. For `v ≠ 0`, on `Ω ⊆ closedBall 0 ρ`,
`v·x + q = |v| σ(|v|⁻¹ v·x + ρ) + q - |v| ρ`. -/
lemma aff_eq_relu {ρ : ℝ} {v : Ev d} (hv : v ≠ 0) {x : Ev d} (hx : ‖x‖ ≤ ρ) (q : ℝ) :
    aff (v, q) x = ‖v‖ * relu (aff (‖v‖⁻¹ • v, ρ) x) + (q - ‖v‖ * ρ) := by
  sorry

/-- Padding: a network with `m ≤ N` neurons plus a constant is in `𝒩_N` (set the remaining
`aᵢ = 0`; needs `d ≥ 1` for a unit vector).  This is why `𝒩_N` = "at most `N` neurons". -/
lemma InNet.of_le (hd : 1 ≤ d) {Ω : Set (Ev d)} {N m : ℕ} (hm : m ≤ N)
    (a : Fin m → ℝ) (w : Fin m → Ev d) (hw : ∀ i, ‖w i‖ = 1) (b : Fin m → ℝ) (c : ℝ)
    {u : Ev d → ℝ} (hu : ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ i, a i * relu (aff (w i, b i) x) + c) :
    InNet Ω N u := by
  sorry

/-- **Lemma 2.1.** If affine `ℓₙ → g` in `L¹(K)`, `K` compact with nonempty interior, then
`ℓₙ → ℓ` in `A = Ev d × ℝ` and `g = ℓ` a.e. on `K`.
Proof plan: `ℓ ↦ ∫⁻_K |aff ℓ|` is injective (continuous function vanishing a.e. on `interior K`
vanishes there, hence `v = 0, q = 0`); finite-dim ⇒ antilipschitz
(`LinearMap.exists_antilipschitzWith` for the linear map `ℓ ↦ [aff ℓ] ∈ L¹(K)`), so Cauchy in
`L¹(K)` ⇒ Cauchy in `A` ⇒ convergent (`A` complete). -/
lemma lemma_2_1 {K : Set (Ev d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Ev d × ℝ) (g : Ev d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Ev d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff ℓ₀ x := by
  sorry

/-- Gauss–Green on a half space, in a form that avoids Hausdorff measures: for a unit `θ = (w,b)`
there is a locally finite measure `σ` (the surface measure of `H_θ`) carried by `H_θ`, charging
every neighbourhood of every point of `H_θ`, with
`∫_{z_θ>0} ∂_w f dx = - ∫ f dσ` for `f ∈ C¹_c`.
Proof plan: pick a linear equivalence `Ev d ≃ₗ ℝ × (ℝ∙w)ᗮ`, transport Lebesgue measure
(`Measure.addHaar` uniqueness: the push-forward is a constant multiple of the product Haar
measure), `Measure.prod`/`integral_prod` and FTC on `(0,∞)` (`integral_Ioi_of_hasDerivAt_of_tendsto`),
and put `σ` = (const) · push-forward of Haar measure on `(ℝ∙w)ᗮ` under `y ↦ y - b w`. -/
lemma halfspace_gauss_green (θ : Ev d × ℝ) (hθ : ‖θ.1‖ = 1) :
    ∃ σ : Measure (Ev d), IsLocallyFiniteMeasure σ ∧ σ (hyp θ)ᶜ = 0 ∧
      (∀ x ∈ hyp θ, ∀ U ∈ 𝓝 x, 0 < σ U) ∧
      ∀ f : Ev d → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
        ∫ x in {x | 0 < aff θ x}, fderiv ℝ f x θ.1 = - ∫ x, f x ∂σ := by
  sorry

/-- An affine function vanishing on a nonempty relatively open piece of `H_θ` is a multiple of
`z_θ`.  (Linear algebra: vanishing on `x₀ + (small ball of w^⊥)` ⇒ `v ∥ w`.) -/
lemma aff_eq_smul_of_vanish_on_hyp {θ q : Ev d × ℝ} (hθ : ‖θ.1‖ = 1) {x₀ : Ev d}
    (hx₀ : x₀ ∈ hyp θ) {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ hyp θ ∩ Metric.ball x₀ r, aff q x = 0) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-- **Lemma 2.2.** -/
lemma lemma_2_2 {B : Set (Ev d)} {c : Ev d} {r : ℝ} (hr : 0 < r) (hB : B = Metric.ball c r)
    {θ : Ev d × ℝ} (hθ : ‖θ.1‖ = 1) (hmeet : (hyp θ ∩ B).Nonempty) (q : Ev d × ℝ)
    (hf : IsW11On B (fun x => if 0 < aff θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := by
  -- plan: weak derivative `g` in direction `w`; Gauss–Green gives
  -- `∫ q φ dσ = ∫ (g - 1_{z>0} ∂_w q) φ`; take `φ = ψ · χ(m z_θ)`, `m → ∞`
  -- (dominated convergence); conclude `∫ q ψ dσ = 0` ∀ψ, so `q = 0` on `H ∩ B` by continuity
  -- and `σ`-positivity on neighbourhoods; then `aff_eq_smul_of_vanish_on_hyp`.
  sorry

/-! ## 3. Sorting the neurons (paper §3) -/

/-- Contribution of the `k`-th cluster `v_{k,n}`, after the sign flips `εᵢ`:
`∑_{i ∈ C_k} aᵢ σ(εᵢ zᵢ)`. -/
def clusterFun {N L : ℕ} (p : Net d N) (κ : Fin N → Option (Fin L)) (ε : Fin N → ℝ)
    (k : Fin L) (x : Ev d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
    p.a i * relu (ε i * aff (p.w i, p.b i) x)

/-- The datum of Proposition 3.1 for a sequence of networks `p n`.
`κ i = some k` means neuron `i` belongs to cluster `C_k`; `κ i = none` means the neuron is affine
on `Ω` for all `n` and is absorbed into `ℓₙ`.  `ε i = ±1` records the sign change `θ ↦ -θ`
(fixed, independent of `n`). -/
structure Clustering (Ω : Set (Ev d)) (N : ℕ) (p : ℕ → Net d N) where
  L : ℕ
  κ : Fin N → Option (Fin L)
  κ_surj : ∀ k, ∃ i, κ i = some k
  θ : Fin L → Ev d × ℝ
  θ_unit : ∀ k, ‖(θ k).1‖ = 1
  θ_ne : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k'
  ε : Fin N → ℝ
  ε_pm : ∀ i, ε i = 1 ∨ ε i = -1
  ℓ : ℕ → Ev d × ℝ
  tends : ∀ i k, κ i = some k →
    Tendsto (fun n => ε i • ((p n).w i, (p n).b i)) atTop (𝓝 (θ k))
  decomp : ∀ n, ∀ x ∈ Ω, (p n).eval x = ∑ k, clusterFun (p n) κ ε k x + aff (ℓ n) x

namespace Clustering
variable {Ω : Set (Ev d)} {N : ℕ} {p : ℕ → Net d N}

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}`. -/
def K (C : Clustering Ω N p) : Finset (Fin C.L) :=
  open Classical in Finset.univ.filter (fun k => (hyp (C.θ k) ∩ Ω).Nonempty)

/-- `P_{k,n} = ∑_{i ∈ C_k} aᵢ,ₙ zᵢ,ₙ ∈ A` (eq. (4.1)), with the sign flips built in. -/
def P (C : Clustering Ω N p) (k : Fin C.L) (n : ℕ) : Ev d × ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k),
    (p n).a i • (C.ε i • ((p n).w i, (p n).b i))

end Clustering

/-- Passing to a subsequence of the networks. -/
def Net.subseq {N : ℕ} (p : ℕ → Net d N) (φ : ℕ → ℕ) : ℕ → Net d N := p ∘ φ

/-- **Proposition 3.1.**
Proof plan: (a) pigeonhole (`Finite.exists_infinite_fiber`/`tendsto_subseq`) on the finitely many
sets `{i | H_{i,n} ∩ Ω ≠ ∅}`; (b) for `i ∈ I`, `|b_{i,n}| ≤ ρ`, so the tuple of parameters lies in a
compact set (`IsCompact.tendsto_subseq` in `Fin N → Ev d × ℝ`, proper space); (c) classes of
`θᵢ = ±θⱼ` (choose representatives; index the classes by `Fin L` via `Finset.equivFin`);
(d) for `i ∉ I`, `zᵢ,ₙ` has constant sign on connected `Ω` (IVT/`IsPreconnected`), so affine;
(e) sign flips by `relu_neg_add`; (f) (i) from uniform convergence on `D`; (ii) from counting. -/
theorem prop_3_1 {Ω : Set (Ev d)} (hΩ : Dom Ω) {N : ℕ} (p : ℕ → Net d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : Clustering Ω N (p ∘ φ),
      (∀ k, hyp (C.θ k) ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun ((p ∘ φ) n) C.κ C.ε k x = 0) ∧
      (C.K.card = N → ∀ n, (C.ℓ n).1 = 0) := by
  sorry

/-! ## 4. The affine function produced by a cluster (paper §4) -/

/-- Existence of a good base point: a point of `H_k ∩ Ω` lying on no other `H_j`.
Proof plan: line `x₁ + t h` with `h ⟂ w_k` avoiding finitely many proper subspaces
(`Subspace.biUnion_ne_univ_of_top_notMem`), then avoid finitely many `t` (affine in `t`). -/
lemma exists_point_on_one_hyperplane {Ω : Set (Ev d)} (hΩ : IsOpen Ω) {L : ℕ}
    (θ : Fin L → Ev d × ℝ) (hu : ∀ k, ‖(θ k).1‖ = 1)
    (hne : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k') (k : Fin L)
    (hk : (hyp (θ k) ∩ Ω).Nonempty) :
    ∃ x₀ ∈ hyp (θ k) ∩ Ω, ∃ r > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ j, j ≠ k → Disjoint (hyp (θ j)) (Metric.closedBall x₀ r) := by
  sorry

/-- Restriction: `u ∈ W^{1,1}_loc(Ω)` and `closedBall ⊆ Ω` ⇒ `u ∈ W^{1,1}(ball)`. -/
lemma W11loc.isW11On {Ω : Set (Ev d)} {u : Ev d → ℝ} (hu : W11loc Ω u) {c : Ev d} {r : ℝ}
    (h : Metric.closedBall c r ⊆ Ω) : IsW11On (Metric.ball c r) u := by
  sorry

/-- `W^{1,1}(B)` is stable under subtracting an affine function and under a.e. equality.
(Integration by parts: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`.) -/
lemma IsW11On.sub_aff {B : Set (Ev d)} {u v : Ev d → ℝ} (hB : Bornology.IsBounded B)
    (hu : IsW11On B u) (m : Ev d × ℝ) (huv : ∀ᵐ x ∂(volume.restrict B), v x = u x - aff m x) :
    IsW11On B v := by
  sorry

/-- **Proposition 4.1.** -/
theorem prop_4_1 {Ω : Set (Ev d)} (hΩ : Dom Ω) {N : ℕ} {p : ℕ → Net d N}
    (C : Clustering Ω N p)
    {u : Ev d → ℝ} (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : W11loc Ω u)
    (k : Fin C.L) (hk : k ∈ C.K) :
    ∃ A : ℝ, Tendsto (fun n => C.P k n) atTop (𝓝 (A • C.θ k)) := by
  -- plan: ball `B` around `x₀` (`exists_point_on_one_hyperplane`); other clusters affine on `B`
  -- for large `n` (sign of `z_{i,n}` = sign of `z_j` on `B`); `uₙ = v_{k,n} + mₙ` on `B`;
  -- Lemma 2.1 on compact `K ⊆ B^-` and `K ⊆ B^+`; get `u = m + q 1_{z_k>0}` a.e. on `B`
  -- (4.2); `IsW11On.sub_aff`, `W11loc.isW11On`, `lemma_2_2`.
  sorry

/-! ## 5. Proof of the main theorem (paper §5) -/

/-- The uniform convergence (5.2) on `D_ε = {x ∈ D : |z_k x| ≥ ε ∀ k ∈ K}`. -/
lemma cluster_uniform_conv {Ω : Set (Ev d)} {N : ℕ} {p : ℕ → Net d N} (C : Clustering Ω N p)
    {k : Fin C.L} {A : ℝ} (hP : Tendsto (fun n => C.P k n) atTop (𝓝 (A • C.θ k)))
    {D : Set (Ev d)} (hD : Bornology.IsBounded D) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun n x => clusterFun (p n) C.κ C.ε k x) (fun x => A * relu (aff (C.θ k) x))
      atTop {x ∈ D | ε ≤ |aff (C.θ k) x|} := by
  sorry

/-- A compact set with nonempty interior contains `D_ε` with nonempty interior for small `ε`
(finitely many hyperplanes are null: `Measure.addHaar_affineSubspace`). -/
lemma exists_eps_interior {D : Set (Ev d)} (hint : (interior D).Nonempty) {L : ℕ}
    (θ : Fin L → Ev d × ℝ) (hu : ∀ k, ‖(θ k).1‖ = 1) (s : Finset (Fin L)) :
    ∃ ε > 0, (interior {x ∈ D | ∀ k ∈ s, ε ≤ |aff (θ k) x|}).Nonempty := by
  sorry

/-- **Proposition 5.1.** -/
theorem prop_5_1 {Ω : Set (Ev d)} (hΩ : Dom Ω) {N : ℕ} {p : ℕ → Net d N}
    (C : Clustering Ω N p)
    {u : Ev d → ℝ} (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : W11loc Ω u)
    (hvan : ∀ k, hyp (C.θ k) ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, clusterFun (p n) C.κ C.ε k x = 0) :
    ∃ (ℓ : Ev d × ℝ) (A : Fin C.L → ℝ), Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ C.K, A k * relu (aff (C.θ k) x) + aff ℓ x := by
  -- plan: `A k` from `prop_4_1`; on compact `D` with `interior D ≠ ∅` and small ε,
  -- `ℓₙ = uₙ - ∑ v_{k,n} → u - ∑ A_k σ(z_k)` in `L¹(D_ε)`; Lemma 2.1; independence of `D` by
  -- uniqueness of limits; exhaust `Ω` by countably many closed balls (Lindelöf) and
  -- `D_{1/m} ↑ D ∖ ⋃ H_k` (null).
  sorry

/-- **Theorem 1.1** (first statement). -/
theorem main_closedness {Ω : Set (Ev d)} (hΩ : Dom Ω) (N : ℕ) (hN : 1 ≤ N)
    (u : ℕ → Ev d → ℝ) (v : Ev d → ℝ)
    (hu : ∀ n, InNet Ω N (u n)) (hconv : L1locConv Ω u v) (hv : W11loc Ω v) :
    InNet Ω N v := by
  -- plan: choose `p n` with `u n = (p n).eval` a.e. on Ω; `L1locConv` transfers
  -- (`lintegral_congr_ae`); `prop_3_1` gives φ, C (the subsequence still converges to `v`);
  -- `prop_5_1`; count: `C.K.card ≤ C.L ≤ N`, if `< N` use `aff_eq_relu` + `InNet.of_le`,
  -- if `= N` then `(ℓ n).1 = 0` so `ℓ.1 = 0` (limit) and `InNet.of_le` with `m = N`.
  sorry

/-- **Theorem 1.1** (second statement): weak (resp. weak-*) limits in `W^{1,p}`. -/
theorem main_weak {Ω : Set (Ev d)} (hΩ : Dom Ω) (N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → Ev d → ℝ) (v : Ev d → ℝ)
    (hu : ∀ n, InNet Ω N (u n)) (hw : WeakConvW1p Ω p u v) : InNet Ω N v := by
  -- plan: for a ball `B` with `closedBall ⊆ Ω`, pairing with `h ∈ L^∞(B)` (extended by 0; it is in
  -- `L^q(Ω)` since `B` is bounded) gives weak convergence in `L¹(B)`, so `rellich_weak_to_strong`
  -- gives `uₙ → v` in `L¹(B)`; cover compacts by finitely many balls ⇒ `L1locConv`;
  -- `W^{1,p}(Ω) ⊆ W^{1,1}_loc(Ω)` since `Ω` is bounded (Hölder); apply `main_closedness`.
  sorry

/-! ## 6. Consequences -/

/-- Networks lie in `W^{1,∞}(Ω)`, with weak gradient `∑ aᵢ 1_{zᵢ>0} wᵢ`.
Plan: `C¹` smoothing `s_ε(t) = (t+ε)²/(4ε)` on `[-ε,ε]`, `0` / `t` outside; integration by parts
(`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) and dominated convergence as `ε → 0`. -/
lemma Net.inW1p {Ω : Set (Ev d)} (hΩ : Dom Ω) {N : ℕ} (p : Net d N) (q : ℝ≥0∞) :
    ∃ g, InW1p Ω q p.eval g := by
  sorry

/-- The `W^{1,p}`-norm used for coercivity. -/
def sobNorm (Ω : Set (Ev d)) (p : ℝ≥0∞) (u : Ev d → ℝ) (g : Ev d → Ev d) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω)

/-- **Corollary 6.1.** `E : W^{1,p} → (-∞,∞]` given on functions, compatible with a.e. equality. -/
theorem cor_6_1 {Ω : Set (Ev d)} (hΩ : Dom Ω) {p : ℝ≥0∞} (hp : 1 < p) (N : ℕ)
    (E : (Ev d → ℝ) → EReal) (hbot : ∀ u, E u ≠ ⊥)
    (hae : ∀ u u', u =ᵐ[volume.restrict Ω] u' → E u = E u')
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ u g, InW1p Ω p u g → E u ≤ M → sobNorm Ω p u g ≤ R)
    (hlsc : ∀ (u : ℕ → Ev d → ℝ) (u₀ : Ev d → ℝ), WeakConvW1p Ω p u u₀ →
      E u₀ ≤ liminf (fun n => E (u n)) atTop) :
    ∃ u₀, InNet Ω N u₀ ∧ ∀ u, InNet Ω N u → E u₀ ≤ E u := by
  sorry

/-- **Corollary 6.2.** -/
theorem cor_6_2 {Ω : Set (Ev d)} (hΩ : Dom Ω) (N : ℕ) (φ : Ev d → ℝ)
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K : NNReal, LipschitzOnWith K φ U)
    (u : ℕ → Ev d → ℝ) (v : Ev d → ℝ)
    (hu : ∀ n, ∃ f, InNet Ω N f ∧ ∀ x ∈ Ω, u n x = φ x * f x)
    (hconv : L1locConv Ω u v) (hv : W11loc Ω v) :
    ∃ f, InNet Ω N f ∧ ∀ x ∈ Ω, v x = φ x * f x := by
  -- plan: `1/φ` locally Lipschitz and locally bounded ⇒ `uₙ/φ → v/φ` in `L¹_loc`;
  -- `W11loc_mul_locLipschitz` with `f = 1/φ`; `main_closedness`.
  sorry

/-! ### Sharpness / necessity examples (optional) -/

/-- Remark 5.2: `|x| ∈ 𝒩₂ ∖ 𝒩₁` on `Ω = (-1,1) ⊂ ℝ`. -/
example : True := trivial

/-- Example 6.3: `nσ(x+1/n) - nσ(x) → 1_{x>0}` in `L¹_loc(-1,1)` (`N = 2`), and the limit is not in
`W^{1,1}_loc`.  Example 6.4: disconnectedness breaks the theorem. -/
example : True := trivial

end ReLUClosed
