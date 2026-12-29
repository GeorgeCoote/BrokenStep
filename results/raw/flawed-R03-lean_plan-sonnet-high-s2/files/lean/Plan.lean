import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace ShallowReLU

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A parameter `θ = (w, b)`; the normalisation `‖w‖ = 1` is carried separately. -/
abbrev Param (d : ℕ) := E d × ℝ

/-- `z_θ(x) = w ⬝ x + b`. -/
def z {d : ℕ} (θ : Param d) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2

/-- The hyperplane `H_θ`. -/
def hyp {d : ℕ} (θ : Param d) : Set (E d) := {x | z θ x = 0}

/-- The affine function `x ↦ v ⬝ x + q`, coded as a pair `(v,q) ∈ A = E × ℝ`. -/
def aff {d : ℕ} (p : Param d) (x : E d) : ℝ := ⟪p.1, x⟫ + p.2

/-- The function (1.1), as a function on all of `ℝ^d`. -/
def netFun {d N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- `u ∈ 𝒩_N(Ω)`: `u` agrees a.e. on `Ω` with a network (1.1) with at most `N` neurons. -/
def NN {d : ℕ} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
        (∀ i, ‖(θ i).1‖ = 1) ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = netFun a θ c x}

/-- Convergence in `L¹_loc(Ω)`. -/
def L1locConv {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `g` is a weak gradient of `f` on the open set `U`
(tested against `C¹` functions with compact support in `U`). -/
def HasWeakGrad {d : ℕ} (U : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn g U ∧
  ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x, f x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫ * φ x

/-- `f ∈ W^{1,1}_loc(U)`. -/
def InW1loc {d : ℕ} (U : Set (E d)) (f : E d → ℝ) : Prop := ∃ g, HasWeakGrad U f g

/-- `f ∈ W^{1,1}(U)`. -/
def InW11 {d : ℕ} (U : Set (E d)) (f : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad U f g ∧ IntegrableOn f U ∧ IntegrableOn g U

/-- `f ∈ W^{1,p}(U)`, `p ∈ [1,∞]`, with weak gradient `g`. -/
def InW1p {d : ℕ} (U : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) (g : E d → E d) : Prop :=
  HasWeakGrad U f g ∧ MemLp f p (volume.restrict U) ∧ MemLp g p (volume.restrict U)

/-- Weak (`p < ∞`) or weak-* (`p = ∞`) convergence in `L^p(U)`:
test against `L^q`, `q` the conjugate exponent. -/
def WeakConvLp {d : ℕ} (U : Set (E d)) (p : ℝ≥0∞) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : ℕ → E d → F) (f₀ : E d → F) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ φ : E d → F, MemLp φ q (volume.restrict U) →
    Tendsto (fun n => ∫ x in U, ⟪f n x, φ x⟫) atTop (𝓝 (∫ x in U, ⟪f₀ x, φ x⟫))

/-- Weak (weak-*) convergence `u_n ⇀ u` in `W^{1,p}(U)`: both `u_n` and the weak gradients
converge weakly (weak-*) in `L^p`. -/
def WeakConvW1p {d : ℕ} (U : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) : Prop :=
  ∃ (g : ℕ → E d → E d) (g₀ : E d → E d),
    (∀ n, InW1p U p (u n) (g n)) ∧ InW1p U p u₀ g₀ ∧
    WeakConvLp U p u u₀ ∧ WeakConvLp U p g g₀

/-! ## Standard results from the literature, taken as axioms -/

/-- Rellich–Kondrachov on a ball (compactness of `W^{1,1}(B) ↪ L¹(B)`, in the form:
weak convergence in `W^{1,1}(B)` implies strong convergence in `L¹(B)`). -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (h : WeakConvW1p B 1 u u₀) :
    Tendsto (fun n => ∫⁻ x in B, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- Banach–Alaoglu in `W^{1,p}(U)`, `1 < p ≤ ∞` (sequential: `L^q` is separable for `q < ∞`). -/
axiom weak_compact_W1p {d : ℕ} (U : Set (E d)) (hU : IsOpen U) (p : ℝ≥0∞) (hp : 1 < p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hu : ∀ n, InW1p U p (u n) (g n))
    (M : ℝ) (hM : ∀ n, (eLpNorm (u n) p (volume.restrict U)).toReal +
                        (eLpNorm (g n) p (volume.restrict U)).toReal ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : E d → ℝ), StrictMono φ ∧ WeakConvW1p U p (u ∘ φ) u₀

/-- Lipschitz functions on `ℝ^d` are in `W^{1,∞}` (Rademacher + integration by parts). -/
axiom lipschitz_hasWeakGrad {d : ℕ} (U : Set (E d)) {f : E d → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) :
    ∃ g : E d → E d, HasWeakGrad U f g ∧ ∀ x, ‖g x‖ ≤ K

/-- Product rule: (locally) Lipschitz × `W^{1,1}_loc` is `W^{1,1}_loc`. -/
axiom InW1loc.mul_locLipschitz {d : ℕ} {U : Set (E d)} (hU : IsOpen U) {f ψ : E d → ℝ}
    (hf : InW1loc U f) (hψ : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ K, LipschitzOnWith K ψ V) :
    InW1loc U (fun x => ψ x * f x)

/-! ## 1. Preliminaries (Section 2) -/

/-- Lemma 2.1: `‖·‖_{L¹(K)}` is a norm on the finite-dimensional space `A = E × ℝ`; so
`L¹(K)`-convergent sequences of affine functions converge coefficientwise. -/
theorem affine_L1_limit {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓ : ℕ → Param d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Param d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff ℓ₀ x := by
  sorry

/-- Auxiliary: an affine function vanishing a.e. on a set with interior vanishes identically. -/
theorem aff_eq_zero_of_ae {d : ℕ} {K : Set (E d)} (hKi : (interior K).Nonempty) (p : Param d)
    (h : ∀ᵐ x ∂(volume.restrict K), aff p x = 0) : p = 0 := by
  sorry

/-- Lemma 2.2: if `q · 1_{z_θ>0} ∈ W^{1,1}(B)` and `H_θ` meets `B`, then `q = A z_θ`.
(`q = (v,q₀)`; conclusion `q = A • θ`.) -/
theorem affine_times_halfspace {d : ℕ} (θ : Param d) (hθ : ‖θ.1‖ = 1) (B : Set (E d))
    (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r) (hHB : (hyp θ ∩ B).Nonempty) (q : Param d)
    (hW : InW11 B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## 2. Sorting the neurons (Section 3) -/

/-- Output of Proposition 3.1 (after passing to the subsequence).
Neuron `i` of `u n` is `a n i • relu (z (θ n i))`; `I` is the set of neurons whose hyperplane
meets `Ω` for all `n`; `κ : I → Fin L` the cluster map; `s i = ±1` the sign switches;
`ℓ n` the affine remainder. -/
structure ClusterDecomp {d : ℕ} (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  a : ℕ → Fin N → ℝ
  θo : ℕ → Fin N → Param d             -- original parameters
  c : ℕ → ℝ
  norm_w : ∀ n i, ‖(θo n i).1‖ = 1
  eq_net : ∀ n, ∀ x ∈ Ω, u n x = netFun (a n) (θo n) (c n) x
  L : ℕ
  I : Finset (Fin N)
  κ : Fin N → Fin L
  κ_surj : ∀ k, ∃ i ∈ I, κ i = k       -- clusters non-empty
  s : Fin N → ℝ
  s_sign : ∀ i, s i = 1 ∨ s i = -1
  θL : Fin L → Param d                 -- limit parameters θ^{(k)}
  norm_θL : ∀ k, ‖(θL k).1‖ = 1
  θL_inj : ∀ k k', θL k = θL k' ∨ θL k = -θL k' → k = k'   -- pairwise different hyperplanes
  tendsto_θ : ∀ i ∈ I, Tendsto (fun n => s i • θo n i) atTop (𝓝 (θL (κ i)))
  ℓ : ℕ → Param d                      -- affine remainder ℓ_n
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ k, (∑ i ∈ I.filter (fun i => κ i = k), a n i * relu (z (s i • θo n i) x)) + aff (ℓ n) x
  /-- clusters whose limit hyperplane misses `Ω` have `z < 0` on `Ω` -/
  neg_of_disjoint : ∀ k, (hyp (θL k) ∩ Ω = ∅) → ∀ x ∈ Ω, z (θL k) x < 0

namespace ClusterDecomp
variable {d N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ} (D : ClusterDecomp Ω N u)

/-- `v_{k,n}` -/
def v (k : Fin D.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ D.I.filter (fun i => D.κ i = k), D.a n i * relu (z (D.s i • D.θo n i) x)

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` -/
def Kset : Set (Fin D.L) := {k | (hyp (D.θL k) ∩ Ω).Nonempty}

/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} ∈ A` (4.1). -/
def P (k : Fin D.L) (n : ℕ) : Param d :=
  ∑ i ∈ D.I.filter (fun i => D.κ i = k), D.a n i • (D.s i • D.θo n i)

end ClusterDecomp

/-- Proposition 3.1 (cluster decomposition, after passing to a subsequence), including
part (ii): if `K` has `N` elements, then no sign switch occurred and `ℓ_n = c_n` is constant.
(Part (ii) must be part of the construction: an arbitrary `ClusterDecomp` may switch signs.) -/
theorem exists_clusterDecomp {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NN N Ω) :
    ∃ (φ : ℕ → ℕ) (D : ClusterDecomp Ω N (u ∘ φ)), StrictMono φ ∧
      (D.Kset.ncard = N → ∀ n, (D.ℓ n).1 = 0) := by
  sorry

/-- Proposition 3.1 (i): clusters with `H ∩ Ω = ∅` vanish on compacts for large `n`. -/
theorem ClusterDecomp.eventually_zero {d N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ}
    (D : ClusterDecomp Ω N u) {k : Fin D.L} (hk : k ∉ D.Kset) {C : Set (E d)} (hC : IsCompact C)
    (hCΩ : C ⊆ Ω) : ∀ᶠ n in atTop, ∀ x ∈ C, D.v k n x = 0 := by
  sorry

/-! ## 3. The affine function produced by a cluster (Section 4) -/

/-- Proposition 4.1. -/
theorem ClusterDecomp.tendsto_P {d N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (hΩo : IsOpen Ω) (D : ClusterDecomp Ω N u) (hconv : L1locConv Ω u u₀)
    (hW : InW1loc Ω u₀) {k : Fin D.L} (hk : k ∈ D.Kset) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • D.θL k)) := by
  sorry

/-! ## 4. Proof of the main theorem (Section 5) -/

/-- Estimate (5.2): `v_{k,n} → A_k σ(z_k)` uniformly on compacts of `Ω`. -/
theorem ClusterDecomp.tendsto_v_uniform {d N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ}
    (D : ClusterDecomp Ω N u) {k : Fin D.L} (A : ℝ)
    (hP : Tendsto (D.P k) atTop (𝓝 (A • D.θL k))) {C : Set (E d)} (hC : IsCompact C)
    (hCΩ : C ⊆ interior Ω) :
    TendstoUniformlyOn (fun n x => D.v k n x) (fun x => A * relu (z (D.θL k) x)) atTop C := by
  sorry

/-- Proposition 5.1. -/
theorem ClusterDecomp.limit_formula {d N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (D : ClusterDecomp Ω N u)
    (hconv : L1locConv Ω u u₀) (hW : InW1loc Ω u₀) :
    ∃ (A : D.Kset → ℝ) (ℓ₀ : Param d), Tendsto D.ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u₀ x = ∑ᶠ k : D.Kset, A k * relu (z (D.θL k) x) + aff ℓ₀ x := by
  sorry

/-- Packaging: `∑_{k ∈ K} A_k σ(z_k) + ℓ` is in `𝒩_N` provided `|K| ≤ N - 1`, or `|K| ≤ N`
and `ℓ` constant; used for the final width count. -/
theorem mem_NN_of_cluster {d N : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    (K : Finset (Fin N)) (A : Fin N → ℝ) (θ : Fin N → Param d) (hθ : ∀ i, ‖(θ i).1‖ = 1)
    (ℓ₀ : Param d) (hcard : K.card < N ∨ (K.card = N ∧ ℓ₀.1 = 0)) :
    (fun x => ∑ k ∈ K, A k * relu (z (θ k) x) + aff ℓ₀ x) ∈ NN N Ω := by
  sorry  -- uses (2.2): `v ⬝ x + q = |v| σ(|v|⁻¹ v ⬝ x + ρ) + q − |v| ρ` on Ω

/-- **Theorem 1.1** (first statement). -/
theorem main_theorem {d : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (hu : ∀ n, u n ∈ NN N Ω)
    (hconv : L1locConv Ω u u₀) (hW : InW1loc Ω u₀) : u₀ ∈ NN N Ω := by
  sorry

/-- Weak convergence in `W^{1,p}(Ω)` implies `L¹_loc` convergence (Rellich on balls). -/
theorem L1locConv_of_weakConv {d : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (h : WeakConvW1p Ω p u u₀) : L1locConv Ω u u₀ := by
  sorry

/-- `W^{1,p}(Ω) ⊂ W^{1,1}_loc(Ω)` for bounded `Ω`. -/
theorem InW1loc_of_InW1p {d : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : E d → ℝ} {g : E d → E d} (h : InW1p Ω p f g) : InW1loc Ω f :=
  ⟨g, h.1⟩

/-- **Theorem 1.1** (second statement). -/
theorem main_theorem_weak {d : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (hu : ∀ n, u n ∈ NN N Ω)
    (hw : WeakConvW1p Ω p u u₀) : u₀ ∈ NN N Ω := by
  sorry

/-! ## 5. Consequences (Section 6) -/

/-- Networks are in `W^{1,p}(Ω)`. -/
theorem NN_subset_W1p {d : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (N : ℕ)
    (p : ℝ≥0∞) {f : E d → ℝ} (hf : f ∈ NN N Ω) : ∃ g, InW1p Ω p f g := by
  sorry

/-- Corollary 6.1. `E : W^{1,p}(Ω) → (-∞,∞]`, modelled on pairs `(f,g)`; we phrase it on functions
`f` with `E f = ⊤` when `f ∉ W^{1,p}`. -/
theorem exists_minimiser {d : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 1 < p)
    (Φ : (E d → ℝ) → EReal)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ f g, InW1p Ω p f g → Φ f ≤ M →
        (eLpNorm f p (volume.restrict Ω)).toReal + (eLpNorm g p (volume.restrict Ω)).toReal ≤ R)
    (hlsc : ∀ (u : ℕ → E d → ℝ) (u₀ : E d → ℝ), WeakConvW1p Ω p u u₀ →
        Φ u₀ ≤ liminf (fun n => Φ (u n)) atTop) :
    ∃ u ∈ NN N Ω, ∀ v ∈ NN N Ω, Φ u ≤ Φ v := by
  sorry

/-- Corollary 6.2. -/
theorem main_theorem_mul {d : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (φ : E d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφ : ∀ x ∈ Ω, ∃ V ∈ 𝓝 x, ∃ K, LipschitzOnWith K φ V)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (hu : ∀ n, ∃ v ∈ NN N Ω, ∀ᵐ x ∂(volume.restrict Ω), u n x = φ x * v x)
    (hconv : L1locConv Ω u u₀) (hW : InW1loc Ω u₀) :
    ∃ v ∈ NN N Ω, ∀ᵐ x ∂(volume.restrict Ω), u₀ x = φ x * v x := by
  sorry

/-! ## 6. Sharpness and examples (optional) -/

/-- Remark 5.2: `|x| ∈ 𝒩₂ \ 𝒩₁` on `Ω = (-1,1)`. -/
example : (fun x : E 1 => |x 0|) ∈ NN 2 (Metric.ball (0 : E 1) 1) ∧
    (fun x : E 1 => |x 0|) ∉ NN 1 (Metric.ball (0 : E 1) 1) := by
  sorry

/-- Example 6.3: the Heaviside function is an `L¹_loc` limit of elements of `𝒩₂` but is not in
`𝒩_N` for any `N` (it is not a.e. continuous) — hypothesis `W^{1,1}_loc` is needed. -/
example : ∃ u : ℕ → E 1 → ℝ, (∀ n, u n ∈ NN 2 (Metric.ball (0 : E 1) 1)) ∧
    L1locConv (Metric.ball (0 : E 1) 1) u (fun x => if 0 < x 0 then 1 else 0) ∧
    (fun x : E 1 => if 0 < x 0 then (1:ℝ) else 0) ∉ NN 2 (Metric.ball (0 : E 1) 1) := by
  sorry

end ShallowReLU
