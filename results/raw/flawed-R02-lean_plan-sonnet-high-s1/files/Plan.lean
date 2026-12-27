import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ShallowReLU
noncomputable section

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters `θ = (w, b)` with `|w| = 1`. -/
abbrev Θ (d : ℕ) := Metric.sphere (0 : E d) 1 × ℝ

variable {d : ℕ}

/-- `−θ = (−w, −b)`. -/
def Θ.neg (θ : Θ d) : Θ d := (⟨-θ.1.1, by simp⟩, -θ.2)

/-- `z_θ(x) = w · x + b`. -/
def z (θ : Θ d) (x : E d) : ℝ := inner ℝ (θ.1.1) (x) + θ.2

/-- `H_θ`. -/
def hyp (θ : Θ d) : Set (E d) := {x | z θ x = 0}

/-- The space `A` of affine functions, as coefficients `(v, q)` of `x ↦ v·x + q`
(so "convergence in `A`" is convergence in the product topology). -/
abbrev Aff (d : ℕ) := E d × ℝ

def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := inner ℝ (ℓ.1) (x) + ℓ.2

/-- the affine function `z_θ` as an element of `A`. -/
def Aff.ofΘ (θ : Θ d) : Aff d := (θ.1.1, θ.2)

/-- parameters of a one-hidden-layer network with `N` neurons. -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Θ d
  c : ℝ

def Net.eval {N : ℕ} (p : Net d N) (x : E d) : ℝ := ∑ i, p.a i * relu (z (p.θ i) x) + p.c

/-- `𝒩_N` as a set of functions (only values on `Ω` matter). -/
def NN (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) := {f | ∃ p : Net d N, ∀ x ∈ Ω, f x = p.eval x}

/-- "`u ∈ 𝒩_N`" for a class in `L¹_loc(Ω)`: agrees a.e. on `Ω` with a network. -/
def NNae (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ f ∈ NN N Ω, u =ᵐ[volume.restrict Ω] f}

/-- `L¹_loc(Ω)` convergence (lintegral form, no integrability side conditions). -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-! ### Sobolev notions (not in Mathlib): via `C_c^∞` test functions -/

def IsTestOn (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak derivative of `u` in the direction `v` on `Ω`. -/
def HasWeakDeriv (Ω : Set (E d)) (u : E d → ℝ) (v : E d) (g : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ, IsTestOn Ω φ → ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, g x * φ x

/-- `g` is the weak gradient of `u` on `Ω`. -/
def HasWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ, IsTestOn Ω φ → ∀ v : E d,
    ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) (v) * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g`. -/
def IsW1p (p : ℝ≥0∞) (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp (fun x => ‖g x‖) p (volume.restrict Ω)

/-- Weak convergence in `W^{1,p}(Ω)` (`p < ∞`), resp. weak-* (`p = ∞`): `u_n → u` and
`∇u_n → ∇u` converge when tested against every `h ∈ L^q`, `q` the conjugate exponent.
(`W^{1,p}` embeds isometrically in `L^p × (L^p)^d`, which is why this is equivalent to the
usual definition.) -/
def WeakConvW1p (p : ℝ≥0∞) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u' : E d → ℝ) (g' : E d → E d) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, u' x * h x)) ∧
    ∀ v : E d, Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (v) * h x) atTop
      (𝓝 (∫ x in Ω, inner ℝ (g' x) (v) * h x))

/-! ## Axiom: the only external (non-Mathlib) input -/

/-- Rellich–Kondrachov on a ball, in the form: weak `W^{1,1}(B)` convergence implies strong
`L¹(B)` convergence (compact operators map weakly convergent sequences to norm convergent
ones; the weak limit identifies the subsequential limit). -/
axiom rellich_ball [NeZero d] (x₀ : E d) (r : ℝ) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u' : E d → ℝ) (g' : E d → E d)
    (hu : ∀ n, IsW1p 1 (Metric.ball x₀ r) (u n) (g n)) (hu' : IsW1p 1 (Metric.ball x₀ r) u' g')
    (hw : WeakConvW1p 1 (Metric.ball x₀ r) u g u' g') :
    Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖u n x - u' x‖ₑ) atTop (𝓝 0)

/-! ## 2. Preliminaries -/

/-- (2.1) -/
lemma relu_neg_add (a t : ℝ) : a * relu t = a * relu (-t) + a * t := by
  sorry

/-- (2.2): an affine function with `v ≠ 0` is one neuron on a set where `|x| ≤ ρ`. -/
lemma aff_eq_relu (ℓ : Aff d) (ρ : ℝ) (hℓ : ℓ.1 ≠ 0) (x : E d) (hx : ‖x‖ ≤ ρ) :
    ℓ.eval x = ‖ℓ.1‖ * relu (inner ℝ (‖ℓ.1‖⁻¹ • ℓ.1) (x) + ρ) + (ℓ.2 - ‖ℓ.1‖ * ρ) := by
  sorry

/-- Lemma 2.1. -/
lemma aff_L1_limit (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ' : Aff d, Tendsto ℓ atTop (𝓝 ℓ') ∧ g =ᵐ[volume.restrict K] ℓ'.eval := by
  -- injective linear map `Aff d →ₗ Lp ℝ 1 (volume.restrict K)` (a.e.-zero affine ⇒ zero on an
  -- open set ⇒ zero), `LinearMap.exists_antilipschitzWith`, Cauchy ⇒ convergent.
  sorry

/-- Lemma 2.2. -/
lemma halfspace_weakDeriv (x₀ : E d) (r : ℝ) (θ : Θ d) (hH : (hyp θ ∩ Metric.ball x₀ r).Nonempty)
    (q : Aff d) (g : E d → ℝ)
    (hg : HasWeakDeriv (Metric.ball x₀ r) (fun x => if 0 < z θ x then q.eval x else 0) θ.1.1 g) :
    ∃ A : ℝ, q = A • Aff.ofΘ θ := by
  -- test with `ψ(x) χ(m z_θ(x))`, integrate by parts along `w`, let `m → ∞`; Fubini in
  -- coordinates `E = w^⊥ × ℝ`.
  sorry

/-! ## 3. Sorting the neurons -/

variable {N : ℕ}
open Classical in
/-- cluster `k` of a network: `v_{k}(x) = ∑_{i ∈ C_k} a_i σ(z_{θ'_i}(x))`. -/
noncomputable def clusterFn {L : ℕ} (cl : Fin N → Option (Fin L)) (a : Fin N → ℝ)
    (θ : Fin N → Θ d) (k : Fin L) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => cl i = some k), a i * relu (z (θ i) x)

open Classical in
/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n} ∈ A` (4.1). -/
noncomputable def clusterAff {L : ℕ} (cl : Fin N → Option (Fin L)) (a : Fin N → ℝ)
    (θ : Fin N → Θ d) (k : Fin L) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => cl i = some k), a i • Aff.ofΘ (θ i)

/-- The output of Proposition 3.1 for a sequence of networks `p n`. -/
structure ClusterDecomp (Ω : Set (E d)) (L : ℕ) (p : ℕ → Net d N) where
  cl : Fin N → Option (Fin L)           -- `i ∈ C_k ↔ cl i = some k`; `none`: absorbed in `ℓ_n`
  ϑ : Fin L → Θ d                       -- `θ^{(k)}`
  θ' : ℕ → Fin N → Θ d                  -- sign-adjusted `θ_{i,n}`
  ℓ : ℕ → Aff d
  nonempty : ∀ k, ∃ i, cl i = some k
  distinct : ∀ k k', k ≠ k' → ϑ k ≠ ϑ k' ∧ ϑ k ≠ (ϑ k').neg
  tendsto : ∀ i k, cl i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (ϑ k))
  decomp : ∀ n, ∀ x ∈ Ω,
    (p n).eval x = ∑ k, clusterFn cl (p n).a (θ' n) k x + (ℓ n).eval x
  neg_of_empty : ∀ k, hyp (ϑ k) ∩ Ω = ∅ → ∀ x ∈ Ω, z (ϑ k) x < 0

namespace ClusterDecomp
variable {Ω : Set (E d)} {L : ℕ} {p : ℕ → Net d N}

/-- `K = {k : H_{θ^{(k)}} ∩ Ω ≠ ∅}`. -/
def K (D : ClusterDecomp Ω L p) : Set (Fin L) := {k | (hyp (D.ϑ k) ∩ Ω).Nonempty}

def v (D : ClusterDecomp Ω L p) (k : Fin L) (n : ℕ) : E d → ℝ :=
  clusterFn D.cl (p n).a (D.θ' n) k

def P (D : ClusterDecomp Ω L p) (k : Fin L) (n : ℕ) : Aff d :=
  clusterAff D.cl (p n).a (D.θ' n) k
end ClusterDecomp

/-- Proposition 3.1 (with (i) and (ii)). -/
theorem cluster_decomposition [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (p : ℕ → Net d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L ≤ N, ∃ D : ClusterDecomp Ω L (p ∘ φ),
      (∀ k, k ∉ D.K → ∀ Dc ⊆ Ω, IsCompact Dc → ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0) ∧
      (Set.ncard D.K = N → ∀ n, (D.ℓ n).1 = 0) := by
  -- subsequence so that `H_{i,n} ∩ Ω ≠ ∅` is constant in `n`, else neuron affine by connectedness;
  -- `|b_{i,n}| ≤ ρ` ⇒ compactness of `Θ d`; classes of `θ_i = ± θ_j`; flip signs via (2.1).
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- geometric lemma: a point of `H_k ∩ Ω` off all the other hyperplanes, and a ball around it. -/
lemma exists_ball_meeting_only (Hs : Finset (Θ d)) (θ : Θ d) (hθ : θ ∉ Hs ∧ θ.neg ∉ Hs)
    {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : (hyp θ ∩ Ω).Nonempty) :
    ∃ x₀ r, 0 < r ∧ Metric.closedBall x₀ r ⊆ Ω ∧ (hyp θ ∩ Metric.ball x₀ r).Nonempty ∧
      ∀ θ' ∈ Hs, Metric.closedBall x₀ r ∩ hyp θ' = ∅ := by
  -- `hyp θ ∩ hyp θ'` is a proper affine subspace of `hyp θ`, `Measure.addHaar_affineSubspace`.
  sorry

/-- (4.2): the local structure of the limit near a single hyperplane. -/
lemma local_structure [NeZero d] {Ω : Set (E d)} {L : ℕ} {p : ℕ → Net d N}
    (D : ClusterDecomp Ω L p) {u : ℕ → E d → ℝ} {u' : E d → ℝ}
    (hu : ∀ n x, x ∈ Ω → u n x = (p n).eval x) (hconv : TendstoL1loc Ω u u')
    (k : Fin L) (hk : k ∈ D.K) (x₀ : E d) (r : ℝ) (hr : 0 < r) (hB : Metric.closedBall x₀ r ⊆ Ω)
    (hmiss : ∀ j, j ≠ k → Metric.closedBall x₀ r ∩ hyp (D.ϑ j) = ∅) :
    ∃ m q : Aff d, Tendsto (D.P k) atTop (𝓝 q) ∧
      u' =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun x => m.eval x + if 0 < z (D.ϑ k) x then q.eval x else 0 := by
  sorry

/-- Proposition 4.1. -/
theorem cluster_aff_limit [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) {L : ℕ} {p : ℕ → Net d N}
    (D : ClusterDecomp Ω L p) {u : ℕ → E d → ℝ} {u' : E d → ℝ}
    (hu : ∀ n x, x ∈ Ω → u n x = (p n).eval x) (hconv : TendstoL1loc Ω u u')
    (hW : IsW11loc Ω u') (k : Fin L) (hk : k ∈ D.K) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • Aff.ofΘ (D.ϑ k))) := by
  -- `exists_ball_meeting_only`, `local_structure`, restrict `W11loc` to the ball and apply
  -- `halfspace_weakDeriv` to `u' - m`.
  sorry

/-! ## 5. Proof of the main theorem -/

/-- uniform convergence (5.2) of a cluster on `D_ε`. -/
lemma cluster_unif [NeZero d] {Ω : Set (E d)} {L : ℕ} {p : ℕ → Net d N}
    (D : ClusterDecomp Ω L p) (k : Fin L) (A : ℝ) (hA : Tendsto (D.P k) atTop (𝓝 (A • Aff.ofΘ (D.ϑ k))))
    (Dc : Set (E d)) (hDc : Dc ⊆ Ω) (hcomp : IsCompact Dc) (ε : ℝ) (hε : 0 < ε) :
    TendstoUniformlyOn (fun n x => D.v k n x) (fun x => A * relu (z (D.ϑ k) x)) atTop
      {x ∈ Dc | ε ≤ |z (D.ϑ k) x|} := by
  sorry

/-- a compact set with nonempty interior contains a compact `D_ε` with nonempty interior. -/
lemma exists_Deps {Dc : Set (E d)} (hint : (interior Dc).Nonempty) (θs : Finset (Θ d)) :
    ∃ ε > 0, (interior {x ∈ Dc | ∀ θ ∈ θs, ε ≤ |z θ x|}).Nonempty := by
  sorry

/-- Proposition 5.1. -/
theorem limit_formula [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {L : ℕ} {p : ℕ → Net d N} (D : ClusterDecomp Ω L p) {u : ℕ → E d → ℝ} {u' : E d → ℝ}
    (hu : ∀ n x, x ∈ Ω → u n x = (p n).eval x) (hconv : TendstoL1loc Ω u u')
    (hW : IsW11loc Ω u') :
    ∃ (A : Fin L → ℝ) (ℓ : Aff d), Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      u' =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ (Set.toFinite D.K).toFinset, A k * relu (z (D.ϑ k) x) + ℓ.eval x := by
  sorry

/-- counting: `m ≤ N` neurons plus a constant are in `NN N`. -/
lemma sum_relu_mem_NN {m : ℕ} (hm : m ≤ N) (Ω : Set (E d)) [NeZero d] (A : Fin m → ℝ) (θ : Fin m → Θ d)
    (c : ℝ) : (fun x => ∑ i, A i * relu (z (θ i) x) + c) ∈ NN N Ω := by
  sorry

/-- an affine function plus `m < N` neurons is in `NN N` on bounded `Ω` (via (2.2)). -/
lemma sum_relu_add_aff_mem_NN [NeZero d] {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) {m : ℕ}
    (hm : m < N) (A : Fin m → ℝ) (θ : Fin m → Θ d) (ℓ : Aff d) :
    (fun x => ∑ i, A i * relu (z (θ i) x) + ℓ.eval x) ∈ NN N Ω := by
  sorry

/-- **Theorem 1.1, first part.** -/
theorem main [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (hN : 1 ≤ N) (u : ℕ → E d → ℝ) (u' : E d → ℝ)
    (hu : ∀ n, u n ∈ NN N Ω) (hconv : TendstoL1loc Ω u u') (hW : IsW11loc Ω u') :
    u' ∈ NNae N Ω := by
  -- choose parameters `p n` (`choose`), apply `cluster_decomposition`, `limit_formula`
  -- (subsequences preserve `TendstoL1loc`), then count with `K.ncard ≤ N`.
  sorry

/-! ## Second part: weak convergence in `W^{1,p}` -/

lemma TendstoL1loc.of_balls {Ω : Set (E d)} {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (h : ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      Tendsto (fun n => ∫⁻ y in Metric.ball x r, ‖u n y - v y‖ₑ) atTop (𝓝 0)) :
    TendstoL1loc Ω u v := by
  -- finite subcover of a compact set; `lintegral_iUnion_le`/`measure_biUnion_finset_le` style.
  sorry

lemma IsW1p.restrict_ball {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    {u : E d → ℝ} {g : E d → E d} (h : IsW1p p Ω u g) {B : Set (E d)} (hB : B ⊆ Ω) (hBo : IsOpen B) :
    IsW1p 1 B u g := by sorry

lemma WeakConvW1p.restrict_ball {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    {u : ℕ → E d → ℝ} {g : ℕ → E d → E d} {u' : E d → ℝ} {g' : E d → E d}
    (h : WeakConvW1p p Ω u g u' g') {B : Set (E d)} (hB : B ⊆ Ω) (hBm : MeasurableSet B) :
    WeakConvW1p 1 B u g u' g' := by
  -- test function `h ∈ L^∞(B)`, extended by `0`, lies in `L^q(Ω)` since `Ω` is bounded.
  sorry

/-- **Theorem 1.1, second part.** (`p = ∞` is the weak-* case.) -/
theorem main_weak [NeZero d] {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (u' : E d → ℝ) (g' : E d → E d)
    (hu : ∀ n, u n ∈ NN N Ω) (hun : ∀ n, IsW1p p Ω (u n) (g n)) (hu' : IsW1p p Ω u' g')
    (hw : WeakConvW1p p Ω u g u' g') : u' ∈ NNae N Ω := by
  -- balls + `rellich_ball` + `TendstoL1loc.of_balls` give `TendstoL1loc`; `IsW1p → IsW11loc`
  -- (`MemLp p` on bounded `Ω` ⇒ `L¹`); apply `main`.
  sorry

end
end ShallowReLU
