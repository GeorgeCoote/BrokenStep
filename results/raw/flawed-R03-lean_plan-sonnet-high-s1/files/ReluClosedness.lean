import Mathlib

/-!
# Skeleton for the formalisation of Theorem 1.1
("Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces")

Every `sorry` is a proof obligation of the plan; every `axiom` is a standard result which is
neither in Mathlib nor proved in the paper.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open Classical

noncomputable section

namespace ReluClosed

/-! ## 0. Basic definitions -/

/-- `ℝ^d` with the Euclidean norm; `volume` is Lebesgue measure. -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The ReLU activation `σ`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters `θ = (w, b) : ℝ^d × ℝ`; `zf θ x = w · x + b`.  Also used for *affine functions*
(the space `A` of the paper is identified with `Eu d × ℝ`, which has the product topology;
"convergence in `A`" = convergence in `Eu d × ℝ`). -/
def zf (θ : Eu d × ℝ) (x : Eu d) : ℝ := inner ℝ θ.1 x + θ.2

/-- The hyperplane `H_θ`. -/
def hyp (θ : Eu d × ℝ) : Set (Eu d) := {x | zf θ x = 0}

/-- A parametrisation `(1.1)` of a network with `N` hidden neurons. -/
structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Eu d × ℝ
  c : ℝ
  unit : ∀ i, ‖(θ i).1‖ = 1

/-- The function `x ↦ ∑ aᵢ σ(wᵢ·x+bᵢ) + c`. -/
def NetParams.eval {N : ℕ} (p : NetParams d N) (x : Eu d) : ℝ :=
  ∑ i, p.a i * relu (zf (p.θ i) x) + p.c

/-- `u ∈ 𝒩_N` on `Ω`: `u` agrees a.e. on `Ω` with a network of width `N`.  (Functions are
`Eu d → ℝ`, restricted to `Ω` by the measure `volume.restrict Ω`; this avoids subtypes.) -/
def IsNet (Ω : Set (Eu d)) (N : ℕ) (u : Eu d → ℝ) : Prop :=
  ∃ p : NetParams d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x

/-- Convergence in `L¹_loc(Ω)`. -/
def L1locConv (Ω : Set (Eu d)) (u : ℕ → Eu d → ℝ) (v : Eu d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- Test functions on `Ω`. -/
def IsTest (Ω : Set (Eu d)) (φ : Eu d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is a weak gradient of `u` on `Ω`:  `∫ u ∂_v φ = - ∫ ⟨g, v⟩ φ` for all test `φ`, all `v`. -/
def HasWeakGrad (Ω : Set (Eu d)) (u : Eu d → ℝ) (g : Eu d → Eu d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ, IsTest Ω φ → ∀ v : Eu d,
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW11loc (Ω : Set (Eu d)) (u : Eu d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `u ∈ W^{1,p}(Ω)`. -/
def IsW1p (p : ℝ≥0∞) (Ω : Set (Eu d)) (u : Eu d → ℝ) : Prop :=
  ∃ g, HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

/-- Weak convergence `uₙ ⇀ v` in `W^{1,p}(Ω)` (weak-* if `p = ∞`), `1 ≤ p ≤ ∞`.  Concretely:
`uₙ` and `∇uₙ` converge against every `L^q` test function (`q` the dual exponent).  This is
the usual definition via the isometric embedding `W^{1,p} ↪ L^p × (L^p)^d` and Hahn–Banach. -/
def WeakConvW1p (p : ℝ≥0∞) (Ω : Set (Eu d)) (u : ℕ → Eu d → ℝ) (v : Eu d → ℝ) : Prop :=
  ∃ (g : ℕ → Eu d → Eu d) (G : Eu d → Eu d),
    (∀ n, HasWeakGrad Ω (u n) (g n) ∧ MemLp (u n) p (volume.restrict Ω) ∧
      MemLp (g n) p (volume.restrict Ω)) ∧
    (HasWeakGrad Ω v G ∧ MemLp v p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω)) ∧
    ∀ q : ℝ≥0∞, p.HolderConjugate q →
      (∀ ψ : Eu d → ℝ, MemLp ψ q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, u n x * ψ x) atTop (𝓝 (∫ x in Ω, v x * ψ x))) ∧
      (∀ ψ : Eu d → Eu d, MemLp ψ q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (ψ x)) atTop
          (𝓝 (∫ x in Ω, inner ℝ (G x) (ψ x))))

/-! ## 1. Statement of the main theorem -/

/-- **Theorem 1.1** (first part). -/
theorem main_L1loc [NeZero d] {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ}
    (hu : ∀ n, IsNet Ω N (u n)) (hconv : L1locConv Ω u v) (hv : IsW11loc Ω v) :
    IsNet Ω N v := by
  sorry

/-- **Theorem 1.1** (second part). -/
theorem main_weak [NeZero d] {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : p ≠ 0 ∧ 1 ≤ p)
    {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ}
    (hu : ∀ n, IsNet Ω N (u n)) (hconv : WeakConvW1p p Ω u v) :
    IsNet Ω N v := by
  sorry

/-! ## 2. Preliminaries -/

/-- Networks are continuous, so a.e. equality on the open set `Ω` gives equality on `Ω`.
Hence `IsNet` can be replaced by an everywhere-on-`Ω` identity. -/
lemma isNet_iff_eqOn {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (N : ℕ) (u : Eu d → ℝ)
    (hu : Continuous u) :
    IsNet Ω N u ↔ ∃ p : NetParams d N, EqOn u p.eval Ω := by
  sorry  -- `MeasureTheory.Measure.eqOn_open_of_ae_eq`; continuity of `NetParams.eval`

/-- (2.1) `σ(t) = σ(-t) + t`. -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2) An affine function on a bounded `Ω` costs at most one neuron. -/
lemma affine_as_neuron [NeZero d] {Ω : Set (Eu d)} {ρ : ℝ} (hρ : Ω ⊆ closedBall 0 ρ)
    (ℓ : Eu d × ℝ) (hℓ : ℓ.1 ≠ 0) :
    ∃ (a b : ℝ) (w : Eu d), ‖w‖ = 1 ∧ ∃ c : ℝ,
      ∀ x ∈ Ω, zf ℓ x = a * relu (inner ℝ w x + b) + c := by
  sorry  -- `a = ‖ℓ.1‖`, `w = ‖ℓ.1‖⁻¹ • ℓ.1`, `b = ρ`, `c = ℓ.2 - ‖ℓ.1‖ ρ`

/-- **Lemma 2.1.**  `‖·‖_{L¹(K)}` is a norm on the finite-dimensional space of affine maps. -/
lemma affine_L1_limit {K : Set (Eu d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Eu d × ℝ) (g : Eu d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖zf (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓlim : Eu d × ℝ, Tendsto ℓ atTop (𝓝 ℓlim) ∧ ∀ᵐ x ∂(volume.restrict K), g x = zf ℓlim x := by
  sorry
  -- (a) `ℓ ↦ ∫⁻_K ‖zf ℓ‖ₑ` is a norm-like map: `zf ℓ = 0` a.e. on `K` ⇒ `ℓ = 0`
  --     (continuity + `IsOpen.measure_pos`, `interior K` nonempty open).
  -- (b) `g` is a.e. the `L¹` limit; Cauchy in the norm `N(ℓ)=∫_K |zf ℓ|` ⇒ converges, by
  --     equivalence of norms on `Eu d × ℝ` (`LinearMap.exists_antilipschitzWith`/
  --     `Module.Finite` : any two norms on a f.d. space are equivalent).

/-- Variant (used in the repaired proof of Prop. 5.1): affine maps converging pointwise on a
set of full measure of a nonempty open set converge coefficientwise. -/
lemma affine_tendsto_of_ae_tendsto {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (ℓ : ℕ → Eu d × ℝ) (h : ∀ᵐ x ∂(volume.restrict Ω), ∃ y, Tendsto (fun n => zf (ℓ n) x) atTop (𝓝 y)) :
    ∃ ℓlim, Tendsto ℓ atTop (𝓝 ℓlim) := by
  sorry
  -- the convergence set `S` has full measure in `Ω` so is not inside an affine hyperplane
  -- (`Measure.addHaar_affineSubspace`), hence contains `d+1` affinely independent points
  -- `x₀..x_d`; `ℓ ↦ (zf ℓ x_j)_j` is a linear equivalence `Eu d × ℝ ≃ ℝ^{d+1}`.

/-! ### Lemma 2.2 : a jump across a hyperplane is not weakly differentiable -/

/-- Weak-gradient calculus needed below. -/
lemma HasWeakGrad.congr_ae {Ω : Set (Eu d)} {u u' : Eu d → ℝ} {g : Eu d → Eu d}
    (h : HasWeakGrad Ω u g) (huu' : ∀ᵐ x ∂(volume.restrict Ω), u x = u' x) :
    HasWeakGrad Ω u' g := by sorry

lemma HasWeakGrad.sub_affine {Ω : Set (Eu d)} {u : Eu d → ℝ} {g : Eu d → Eu d}
    (h : HasWeakGrad Ω u g) (m : Eu d × ℝ) :
    HasWeakGrad Ω (fun x => u x - zf m x) (fun x => g x - m.1) := by sorry

lemma HasWeakGrad.mono {Ω Ω' : Set (Eu d)} (hΩ : Ω' ⊆ Ω) {u : Eu d → ℝ} {g : Eu d → Eu d}
    (h : HasWeakGrad Ω u g) : HasWeakGrad Ω' u g := by sorry

/-- Change of variables by a linear isometry (used to reduce to `w = e₀`; the isometry is the
Mathlib reflection `reflection (ℝ ∙ (w - e₀))ᗮ`, see `reflection_sub`). -/
lemma HasWeakGrad.comp_isometry {Ω : Set (Eu d)} {u : Eu d → ℝ} {g : Eu d → Eu d}
    (T : Eu d ≃ₗᵢ[ℝ] Eu d) (h : HasWeakGrad Ω u g) :
    HasWeakGrad (T ⁻¹' Ω) (u ∘ T) (fun x => T.symm (g (T x))) := by sorry

/-- Half-space integration by parts in the flat case `θ = (e₀, 0)`, `d = n+1`:
for `F ∈ C¹_c`,  `∫_{x₀>0} ∂₀F = - ∫_{ℝ^n} F(0,y) dy`.  Proof: Fubini
(`volume_preserving_piFinSuccAbove`, `EuclideanSpace.volume_preserving_measurableEquiv`) and the
FTC `integral_Ioi_of_hasDerivAt_of_tendsto`. -/
lemma halfspace_ibp_flat (n : ℕ) (F : Eu (n + 1) → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ∫ x in {x : Eu (n + 1) | 0 < x 0}, fderiv ℝ F x (EuclideanSpace.single 0 1)
      = - ∫ y : Fin n → ℝ, F ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.cons 0 y)) := by
  sorry

/-- **Lemma 2.2, flat version.**  If `x ↦ q(x)·1_{x₀>0}` has a weak `e₀`-derivative on an open
set `B` meeting `{x₀=0}` then `q` vanishes on `B ∩ {x₀=0}`.
(Test function `ψ(x) χ(m x₀)`, `m → ∞`, dominated convergence.) -/
lemma jump_vanishes_flat (n : ℕ) {B : Set (Eu (n + 1))} (hB : IsOpen B) (q : Eu (n + 1) × ℝ)
    (g : Eu (n + 1) → Eu (n + 1))
    (h : HasWeakGrad B (fun x => if 0 < x 0 then zf q x else 0) g) :
    ∀ x ∈ B, x 0 = 0 → zf q x = 0 := by
  sorry

/-- **Lemma 2.2.** -/
lemma affine_jump_is_multiple [NeZero d] {B : Set (Eu d)} (hB : IsOpen B) (θ q : Eu d × ℝ)
    (hθ : ‖θ.1‖ = 1) (hmeet : (hyp θ ∩ B).Nonempty) (g : Eu d → Eu d)
    (h : HasWeakGrad B (fun x => if 0 < zf θ x then zf q x else 0) g) :
    ∃ A : ℝ, q = A • θ := by
  sorry
  -- Rotate with `T` (`T w = e₀`), apply `jump_vanishes_flat`; `q` vanishes on the non-empty
  -- relatively open piece `hyp θ ∩ B`, hence on all of `hyp θ` (affine), hence `q = A • θ`.

/-! ## 3. Sorting the neurons (Proposition 3.1) -/

/-- The cluster function `v_{k,n}` of (3.2). -/
def clusterFun {N L : ℕ} (a : Fin N → ℝ) (κ : Fin N → Option (Fin L))
    (θ' : Fin N → Eu d × ℝ) (k : Fin L) (x : Eu d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i * relu (zf (θ' i) x)

/-- The output of Proposition 3.1 (for a sequence of parameters `p n`):
`κ i = some k` means neuron `i` belongs to the cluster `C_k`; `κ i = none` means that it has
been absorbed in the affine part `ℓₙ`.  `θ' i n` are the sign-corrected parameters. -/
structure Sorting (Ω : Set (Eu d)) (N : ℕ) (p : ℕ → NetParams d N) where
  L : ℕ
  κ : Fin N → Option (Fin L)
  θ : Fin L → Eu d × ℝ                       -- the limit parameters `θ^{(k)}`
  θ' : Fin N → ℕ → Eu d × ℝ                  -- `θ_{i,n}` after sign changes
  ℓ : ℕ → Eu d × ℝ                           -- affine part
  θ_unit : ∀ k, ‖(θ k).1‖ = 1
  θ'_unit : ∀ i n, ‖(θ' i n).1‖ = 1
  θ_ne : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k'          -- pairwise different hyperplanes
  κ_surj : ∀ k, ∃ i, κ i = some k                              -- the `C_k` are non-empty
  tendsto : ∀ i k, κ i = some k → Tendsto (θ' i) atTop (𝓝 (θ k))
  repr : ∀ n, ∀ x ∈ Ω, (p n).eval x
      = ∑ k, clusterFun (p n).a κ (fun i => θ' i n) k x + zf (ℓ n) x     -- (3.2)
  neg : ∀ k, hyp (θ k) ∩ Ω = ∅ → ∀ x ∈ Ω, zf (θ k) x < 0       -- sign normalisation
  affine_const : (Finset.univ.filter (fun k => (hyp (θ k) ∩ Ω).Nonempty)).card = N →
      ∀ n, (ℓ n).1 = 0                                          -- Prop 3.1 (ii)

namespace Sorting
variable {N : ℕ} {Ω : Set (Eu d)} {p : ℕ → NetParams d N}

/-- The set `K` of clusters whose limiting hyperplane meets `Ω`. -/
def meets (S : Sorting Ω N p) (k : Fin S.L) : Prop := (hyp (S.θ k) ∩ Ω).Nonempty

/-- `v_{k,n}`. -/
def v (S : Sorting Ω N p) (k : Fin S.L) (n : ℕ) (x : Eu d) : ℝ :=
  clusterFun (p n).a S.κ (fun i => S.θ' i n) k x

/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n} ∈ A` (4.1), as an element of `Eu d × ℝ`. -/
def P (S : Sorting Ω N p) (k : Fin S.L) (n : ℕ) : Eu d × ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.κ i = some k), (p n).a i • S.θ' i n

/-- Passing to a subsequence. -/
def comp (S : Sorting Ω N p) (φ : ℕ → ℕ) (hφ : StrictMono φ) : Sorting Ω N (fun n => p (φ n)) :=
  sorry

end Sorting

/-- **Proposition 3.1.**  Needs only that `Ω` is open, bounded and connected. -/
theorem exists_sorting {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (p : ℕ → NetParams d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Sorting Ω N (fun n => p (φ n))) := by
  sorry
  -- Steps: (1) infinite pigeonhole / `Filter.Frequently` to get, for each `i`, a subsequence on
  -- which `H_{i,n} ∩ Ω ≠ ∅` always or never (`Nat.exists_strictMono_subsequence`-style);
  -- (2) never ⇒ `zf` has constant sign on connected `Ω` (`IsPreconnected.intermediate_value`),
  -- neuron is affine, absorb in `ℓ`; (3) otherwise `|b| ≤ ρ`, so `θ_{i,n}` bounded in a compact
  -- subset of `Eu d × ℝ` (`tendsto_subseq` / `IsCompact.tendsto_subseq`, applied to
  -- `Fin N → _` which is compact); (4) quotient of `{i | meets}` by `θ_i = ±θ_j` via
  -- `Setoid`/`Quotient`, choose representatives; (5) sign flips via `relu_neg`.

/-- Prop. 3.1 (i): for `k ∉ K` the cluster vanishes on compacts for large `n`. -/
lemma Sorting.cluster_eventually_zero {N : ℕ} {Ω : Set (Eu d)} {p : ℕ → NetParams d N}
    (S : Sorting Ω N p) (k : Fin S.L) (hk : ¬ S.meets k) {D : Set (Eu d)} (hD : IsCompact D)
    (hDΩ : D ⊆ Ω) : ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0 := by
  sorry  -- `max_D zf θ(k) < 0` + uniform convergence `zf (θ' i n) → zf (θ k)` on `D`

/-! ## 4. The affine function produced by a cluster -/

/-- Where all neurons of cluster `k` are positive, `v = P`; where all negative, `v = 0`. -/
lemma Sorting.v_eq_P {N : ℕ} {Ω : Set (Eu d)} {p : ℕ → NetParams d N} (S : Sorting Ω N p)
    (k : Fin S.L) (n : ℕ) (x : Eu d) :
    (∀ i, S.κ i = some k → 0 < zf (S.θ' i n) x) → S.v k n x = zf (S.P k n) x := by sorry

lemma Sorting.v_eq_zero {N : ℕ} {Ω : Set (Eu d)} {p : ℕ → NetParams d N} (S : Sorting Ω N p)
    (k : Fin S.L) (n : ℕ) (x : Eu d) :
    (∀ i, S.κ i = some k → zf (S.θ' i n) x < 0) → S.v k n x = 0 := by sorry

/-- A point of `H_k ∩ Ω` avoiding all other `H_j`, and a ball around it. -/
lemma exists_good_ball {N : ℕ} {Ω : Set (Eu d)} (hΩ : IsOpen Ω) {p : ℕ → NetParams d N}
    (S : Sorting Ω N p) (k : Fin S.L) (hk : S.meets k) :
    ∃ x₀ r, 0 < r ∧ x₀ ∈ hyp (S.θ k) ∧ closedBall x₀ r ⊆ Ω ∧
      ∀ j, j ≠ k → Disjoint (closedBall x₀ r) (hyp (S.θ j)) := by
  sorry  -- `hyp (θ j) ∩ hyp (θ k)` has empty interior in `hyp (θ k)`; finite union of nowhere
         -- dense sets in the relatively open `hyp (θ k) ∩ Ω` (Baire not needed: finite).

/-- **Proposition 4.1.** -/
theorem cluster_affine_limit [NeZero d] {Ω : Set (Eu d)} (hΩ : IsOpen Ω) {N : ℕ}
    {p : ℕ → NetParams d N} (S : Sorting Ω N p) {v : Eu d → ℝ}
    (hconv : L1locConv Ω (fun n => (p n).eval) v) (hv : IsW11loc Ω v)
    (k : Fin S.L) (hk : S.meets k) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.θ k)) := by
  sorry
  -- good ball `B`; `u_n = v_{k,n} + m_n` on `B` for large `n` (`m_n` affine, other clusters are
  -- affine on `B`); `B^-`: `m_n → m` by `affine_L1_limit`; `B^+`: `P_{k,n} = u_n - m_n → q`;
  -- so `v = m + q 1_{zk>0}` a.e. on `B`; weak gradient via `HasWeakGrad.congr_ae/sub_affine/mono`;
  -- apply `affine_jump_is_multiple`.

/-! ## 5. Proof of the main theorem -/

/-- Diagonal argument: `L¹_loc` convergence gives an a.e. convergent subsequence
(choose `n_j` with `∫_{K_j}|u_{n_j}-v| < 2^{-j}` for a compact exhaustion `K_j` and use
`ae_lt_top`/Borel–Cantelli-type summability on every `K_m`). -/
lemma exists_subseq_ae_tendsto {Ω : Set (Eu d)} (hΩ : IsOpen Ω) {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ}
    (h : L1locConv Ω u v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
  sorry

/-- **Pointwise convergence of a cluster** off its hyperplane.
(This replaces the uniform estimate (5.2) of the paper; see the remark below.) -/
lemma Sorting.v_tendsto {N : ℕ} {Ω : Set (Eu d)} {p : ℕ → NetParams d N} (S : Sorting Ω N p)
    (k : Fin S.L) (A : ℝ) (hA : Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.θ k)))
    {x : Eu d} (hx : zf (S.θ k) x ≠ 0) :
    Tendsto (fun n => S.v k n x) atTop (𝓝 (A * relu (zf (S.θ k) x))) := by
  sorry  -- `zf (θ' i n) x → zf (θ k) x ≠ 0` for every `i ∈ C_k`; so eventually all have the sign of
         -- `zf (θ k) x`; apply `v_eq_P` / `v_eq_zero`.

/-- **Proposition 5.1** (repaired form). -/
theorem representation [NeZero d] {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hne : Ω.Nonempty) {N : ℕ}
    {p : ℕ → NetParams d N} (S : Sorting Ω N p) {v : Eu d → ℝ}
    (hconv : L1locConv Ω (fun n => (p n).eval) v) (hv : IsW11loc Ω v) :
    ∃ (A : Fin S.L → ℝ) (ℓ : Eu d × ℝ),
      (∀ k, ¬ S.meets k → A k = 0) ∧
      (∀ᵐ x ∂(volume.restrict Ω), v x = ∑ k, A k * relu (zf (S.θ k) x) + zf ℓ x) ∧
      ((Finset.univ.filter (fun k => S.meets k)).card = N → ℓ.1 = 0) := by
  sorry
  -- `A k` from `cluster_affine_limit` if `meets`, else `0`.
  -- subsequence `φ` from `exists_subseq_ae_tendsto`; off the null set `⋃ₖ hyp (θ k)`
  -- (`Measure.addHaar_affineSubspace`) `ℓ_{φ n}(x) = u_{φ n}(x) - ∑ₖ v_{k,φ n}(x)` converges;
  -- `affine_tendsto_of_ae_tendsto` gives `ℓ_{φ n} → ℓ`, pointwise limit identifies `v`.
  -- For `k ∉ K`, `Sorting.neg` gives `v_{k,n}(x) → 0` pointwise.
  -- `affine_const` gives `(ℓ_n).1 = 0`, hence `ℓ.1 = 0`.

/-- Counting the neurons: a function of the form (5.1) is in `𝒩_N`. -/
lemma isNet_of_representation [NeZero d] {Ω : Set (Eu d)} (hΩb : Bornology.IsBounded Ω) {N L : ℕ}
    (θ : Fin L → Eu d × ℝ) (hθ : ∀ k, ‖(θ k).1‖ = 1) (A : Fin L → ℝ) (ℓ : Eu d × ℝ)
    (K : Finset (Fin L)) (hAK : ∀ k ∉ K, A k = 0) (hcard : K.card ≤ N)
    (hℓ : K.card = N → ℓ.1 = 0) (v : Eu d → ℝ)
    (hv : ∀ᵐ x ∂(volume.restrict Ω), v x = ∑ k, A k * relu (zf (θ k) x) + zf ℓ x) :
    IsNet Ω N v := by
  sorry  -- case `ℓ.1 = 0`: `ℓ` constant; case `ℓ.1 ≠ 0`: `K.card < N`, use `affine_as_neuron`;
         -- pad with `a = 0` neurons (needs a unit vector: `NeZero d`).

/-- Proof of **Theorem 1.1**, first part, from the pieces above. -/
example [NeZero d] {Ω : Set (Eu d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ}
    (hu : ∀ n, IsNet Ω N (u n)) (hconv : L1locConv Ω u v) (hv : IsW11loc Ω v) :
    IsNet Ω N v := by
  -- choose `p n` with `u n = (p n).eval` a.e. on Ω, hence `L1locConv Ω (eval ∘ p) v`
  -- `exists_sorting` → `S`; `L1locConv` is stable under subsequences; `representation`;
  -- `isNet_of_representation` with `K = {k | S.meets k}`, `card K ≤ S.L ≤ N`
  --   (`κ_surj` makes `k ↦ i` injective, so `S.L ≤ N`).
  sorry

/-! ## 6. Second part of Theorem 1.1 -/

/-- **Axiom (Rellich–Kondrachov, `p = 1`, balls).**  Standard (e.g. Evans, Thm 5.7.1; Mathlib has
no Sobolev embeddings): the embedding `W^{1,1}(B) ↪ L¹(B)` of a ball is compact, hence maps weakly
convergent sequences to norm convergent ones. -/
axiom rellich_kondrachov_ball {c : Eu d} {r : ℝ} (hr : 0 < r) {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ}
    (h : WeakConvW1p 1 (ball c r) u v) :
    Tendsto (fun n => ∫⁻ x in ball c r, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- Weak convergence in `W^{1,p}(Ω)` (resp. weak-* for `p=∞`) restricts to weak convergence in
`W^{1,1}(B)`, `B ⊆ Ω` a ball: test functions in `L^∞(B)` extended by `0` are in `L^q(Ω)`
(`B` has finite measure; `MemLp.mono_exponent`-type lemmas). -/
lemma WeakConvW1p.restrict_ball {Ω : Set (Eu d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → Eu d → ℝ}
    {v : Eu d → ℝ} (h : WeakConvW1p p Ω u v) {c : Eu d} {r : ℝ} (hB : ball c r ⊆ Ω) :
    WeakConvW1p 1 (ball c r) u v := by
  sorry

lemma WeakConvW1p.l1loc {Ω : Set (Eu d)} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ} (h : WeakConvW1p p Ω u v) : L1locConv Ω u v := by
  sorry  -- compact `K ⊆ Ω` is covered by finitely many balls `B` with `closure B ⊆ Ω`.

lemma IsW1p.isW11loc {Ω : Set (Eu d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {u : Eu d → ℝ}
    (h : IsW1p p Ω u) : IsW11loc Ω u := by
  sorry  -- `MemLp` ⇒ `LocallyIntegrableOn` (`MemLp.locallyIntegrable...`, `p ≥ 1`)

/-! ## 7. Corollaries (optional; need further standard facts as axioms) -/

/-- Standard: Lipschitz functions on a bounded domain are in `W^{1,∞}` (Rademacher / Evans–Gariepy
§4.2.3).  (Alternatively prove directly for networks from `halfspace_ibp_flat`.) -/
axiom lipschitz_isW1p {Ω : Set (Eu d)} (hΩ : Bornology.IsBounded Ω) {f : Eu d → ℝ} {C : NNReal}
    (hf : LipschitzWith C f) (p : ℝ≥0∞) (hp : 1 ≤ p) : IsW1p p Ω f

/-- Standard: Banach–Alaoglu / reflexivity + Eberlein–Šmulian, `1 < p ≤ ∞`.
(Bounded sequences in `W^{1,p}` have weakly(-*) convergent subsequences.) -/
axiom bounded_has_weakly_convergent_subseq {Ω : Set (Eu d)} {p : ℝ≥0∞} (hp : 1 < p)
    {u : ℕ → Eu d → ℝ} (hb : ∃ C : ℝ, ∀ n, ∃ g, HasWeakGrad Ω (u n) g ∧
      (eLpNorm (u n) p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω)) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, WeakConvW1p p Ω (fun n => u (φ n)) v

/-- Standard Leibniz rule: `W^{1,1}_loc · locally Lipschitz ⊆ W^{1,1}_loc`. -/
axiom isW11loc_mul_locLipschitz {Ω : Set (Eu d)} {u ψ : Eu d → ℝ} (hu : IsW11loc Ω u)
    (hψ : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C : NNReal, LipschitzOnWith C ψ U) : IsW11loc Ω (u * ψ)

/-- **Corollary 6.2.** -/
theorem hard_boundary_closed [NeZero d] {Ω : Set (Eu d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {φ : Eu d → ℝ}
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C : NNReal, LipschitzOnWith C φ U)
    {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ}
    (hu : ∀ n, ∃ w, IsNet Ω N w ∧ ∀ᵐ x ∂(volume.restrict Ω), u n x = φ x * w x)
    (hconv : L1locConv Ω u v) (hv : IsW11loc Ω v) :
    ∃ w, IsNet Ω N w ∧ ∀ᵐ x ∂(volume.restrict Ω), v x = φ x * w x := by
  sorry  -- apply `main_L1loc` to `u n / φ → v / φ`; `1/φ` is locally Lipschitz (positive, continuous)

/-- **Corollary 6.1.** -/
theorem exists_minimiser [NeZero d] {Ω : Set (Eu d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞}
    (hp : 1 < p) (E : (Eu d → ℝ) → EReal)
    (hcoer : ∀ M : ℝ, ∃ C : ℝ, ∀ u, IsW1p p Ω u → E u ≤ M →
        ∃ g, HasWeakGrad Ω u g ∧
          eLpNorm u p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω) ≤ ENNReal.ofReal C)
    (hlsc : ∀ (u : ℕ → Eu d → ℝ) (v : Eu d → ℝ), WeakConvW1p p Ω u v →
        E v ≤ liminf (fun n => E (u n)) atTop) :
    ∃ u₀, IsNet Ω N u₀ ∧ ∀ u, IsNet Ω N u → E u₀ ≤ E u := by
  sorry

end ReluClosed
