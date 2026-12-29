import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace Classical

noncomputable section

namespace ReluClosed

/-- ambient space `ℝ^d` -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## 0. Definitions -/

/-- ReLU activation. -/
def relu (t : ℝ) : ℝ := max t 0

/-- `Aff d = E × ℝ`: the pair `(v, q)` encodes `x ↦ ⟪v,x⟫ + q`. It is a finite-dimensional
real vector space, and `θ = (w,b)` encodes `z_θ`.  Convergence in `A` = convergence in `E × ℝ`. -/
abbrev Aff (d : ℕ) := E d × ℝ

/-- evaluation of an affine function / of `z_θ`. -/
def Aff.eval {d} (θ : Aff d) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2

/-- Parameters of a shallow network (1.1) with `N` neurons, unit-length weights. -/
structure Params (d N : ℕ) where
  θ : Fin N → Aff d
  unit : ∀ i, ‖(θ i).1‖ = 1
  a : Fin N → ℝ
  c : ℝ

/-- The function `x ↦ ∑ aᵢ σ(wᵢ·x + bᵢ) + c`. -/
def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu ((p.θ i).eval x) + p.c

/-- `u ∈ 𝒩_N` : a.e. equal on `Ω` to a network with at most `N` neurons. -/
def IsNN {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ p : Params d N, u =ᵐ[volume.restrict Ω] p.eval

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def L1locConv {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- `g` is a weak gradient of `f` on the open set `U`: integration by parts against `C_c^∞(U)`. -/
def HasWeakGrad {d} (U : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x in U, f x * fderiv ℝ φ x v = - ∫ x in U, ⟪g x, v⟫ * φ x

/-- `W^{1,1}_loc(U)`. -/
def IsW11loc {d} (U : Set (E d)) (f : E d → ℝ) : Prop :=
  LocallyIntegrableOn f U volume ∧
  ∃ g : E d → E d, LocallyIntegrableOn g U volume ∧ HasWeakGrad U f g

/-- `W^{1,1}(U)`. -/
def IsW11 {d} (U : Set (E d)) (f : E d → ℝ) : Prop :=
  IntegrableOn f U volume ∧
  ∃ g : E d → E d, IntegrableOn g U volume ∧ HasWeakGrad U f g

/-! ## 1. Main theorem -/

theorem main_theorem {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, IsNN N Ω (u n)) (hconv : L1locConv Ω u v) (hv : IsW11loc Ω v) :
    IsNN N Ω v := by
  sorry

/-! ## 2. Preliminaries -/

/-- Lemma 2.1 -/
theorem affine_L1_limit {d} {K : Set (E d)} (hK : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖(ℓ n).eval x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := by
  sorry

/-- (2.2): an affine function costs at most one neuron on bounded `Ω`. -/
theorem affine_eq_neuron {d} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) :
    ∃ ρ : ℝ, ∀ (v : E d) (q : ℝ), v ≠ 0 → ∀ x ∈ Ω,
      ⟪v, x⟫ + q = ‖v‖ * relu (⟪‖v‖⁻¹ • v, x⟫ + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-- Half-space integration by parts, boundary term depends only on the trace on `H_θ`
(this replaces the `∫_{H_θ} … dℋ^{d-1}` of Lemma 2.2; proof: split `E = ℝw ⊕ w^⊥`, Fubini,
and the 1-D fundamental theorem of calculus).  Here `μ⊥` is Lebesgue measure on `w^⊥`. -/
theorem halfspace_ibp {d} (θ : Aff d) (hθ : ‖θ.1‖ = 1) (F : E d → ℝ)
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x in {x | 0 < θ.eval x}, fderiv ℝ F x θ.1 =
      - ∫ y : (ℝ ∙ θ.1)ᗮ, F ((-θ.2) • θ.1 + (y : E d)) := by
  sorry

/-- Lemma 2.2 -/
theorem affine_indicator_W11 {d} {B : Set (E d)} (hB : ∃ c r, B = Metric.ball c r)
    (θ : Aff d) (hθ : ‖θ.1‖ = 1) (hHB : ∃ x ∈ B, θ.eval x = 0) (q : Aff d)
    (hq : IsW11 B (fun x => if 0 < θ.eval x then q.eval x else 0)) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## 3. Sorting the neurons -/

/-- value of the `k`-th cluster -/
def clusterVal {d N L : ℕ} (κ : Fin N → Option (Fin L)) (a : Fin N → ℝ)
    (θ : Fin N → Aff d) (k : Fin L) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i * relu ((θ i).eval x)

/-- the set `K` of clusters whose limit hyperplane meets `Ω` -/
def kinkSet {d L : ℕ} (Ω : Set (E d)) (θlim : Fin L → Aff d) : Finset (Fin L) :=
  Finset.univ.filter (fun k => ∃ x ∈ Ω, (θlim k).eval x = 0)

/-- Output of Proposition 3.1 (for an already-extracted subsequence).  Indices with
`κ i = none` are the neurons whose kink misses `Ω`; they are absorbed into `ℓ n`. -/
structure Clustering {d N : ℕ} (Ω : Set (E d)) (p : ℕ → Params d N) (L : ℕ) where
  κ : Fin N → Option (Fin L)
  nonempty_class : ∀ k, ∃ i, κ i = some k
  θlim : Fin L → Aff d
  θlim_unit : ∀ k, ‖(θlim k).1‖ = 1
  distinct : ∀ k k', k ≠ k' → θlim k ≠ θlim k' ∧ θlim k ≠ -θlim k'
  /-- parameters after sign changes `θ_{i,n} ↦ -θ_{i,n}` -/
  θ' : ℕ → Fin N → Aff d
  tends : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω,
    (p n).eval x = ∑ k, clusterVal κ (p n).a (θ' n) k x + (ℓ n).eval x
  /-- (i) clusters whose limit hyperplane misses `Ω` vanish locally uniformly eventually -/
  vanish : ∀ k, (∀ x ∈ Ω, (θlim k).eval x ≠ 0) → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, clusterVal κ (p n).a (θ' n) k x = 0
  /-- (ii) -/
  const_of_full : (kinkSet Ω θlim).card = N →
    ∀ n, (ℓ n).1 = 0

/-- Combinatorial core: grouping finitely many unit hyperplanes up to `±`. -/
theorem exists_pm_classes {d N : ℕ} (I : Finset (Fin N)) (θ : Fin N → Aff d)
    (hθ : ∀ i, ‖(θ i).1‖ = 1) :
    ∃ (L : ℕ) (κ : Fin N → Option (Fin L)) (θ₀ : Fin L → Aff d),
      (∀ i, (κ i).isSome ↔ i ∈ I) ∧ (∀ k, ∃ i, κ i = some k) ∧
      (∀ i k, κ i = some k → θ i = θ₀ k ∨ θ i = -θ₀ k) ∧
      (∀ k k', k ≠ k' → θ₀ k ≠ θ₀ k' ∧ θ₀ k ≠ -θ₀ k') := by
  sorry

/-- Proposition 3.1 -/
theorem sorting {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ) (L : ℕ), StrictMono φ ∧ L ≤ N ∧ Nonempty (Clustering Ω (p ∘ φ) L) := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} (w_{i,n}, b_{i,n}) ∈ A` -/
def clusterAff {d N L : ℕ} (κ : Fin N → Option (Fin L)) (a : Fin N → ℝ)
    (θ : Fin N → Aff d) (k : Fin L) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i • θ i

/-- geometric lemma: a point of `H_k ∩ Ω` off all other hyperplanes -/
theorem exists_point_on_only_one {d L : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (θ : Fin L → Aff d) (hθ : ∀ k, ‖(θ k).1‖ = 1)
    (hd : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k') (k : Fin L)
    (hk : ∃ x ∈ Ω, (θ k).eval x = 0) :
    ∃ x₀ ∈ Ω, (θ k).eval x₀ = 0 ∧ ∀ j ≠ k, (θ j).eval x₀ ≠ 0 := by
  sorry

/-- Proposition 4.1 -/
theorem cluster_affine_limit {d N L : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω)
    {p : ℕ → Params d N} (C : Clustering Ω p L) {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, ∀ x ∈ Ω, u n x = (p n).eval x)
    (hconv : L1locConv Ω u v) (hv : IsW11loc Ω v)
    (k : Fin L) (hk : ∃ x ∈ Ω, (C.θlim k).eval x = 0) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff C.κ (p n).a (C.θ' n) k) atTop (𝓝 (A • C.θlim k)) := by
  sorry

/-! ## 5. Proof of the main theorem -/

/-- (5.2): uniform convergence of a cluster to `A σ(z_k)` on compacts, *no bound on the weights*. -/
theorem cluster_uniform {d M : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (θn : ℕ → Fin M → Aff d) (a : ℕ → Fin M → ℝ) (θ : Aff d) (hθ : ‖θ.1‖ = 1)
    (hθn : ∀ i, Tendsto (fun n => θn n i) atTop (𝓝 θ)) (A : ℝ)
    (hP : Tendsto (fun n => ∑ i, a n i • θn n i) atTop (𝓝 (A • θ)))
    {D : Set (E d)} (hDΩ : D ⊆ Ω) (hD : IsCompact D) :
    TendstoUniformlyOn
      (fun n x => ∑ i, a n i * relu ((θn n i).eval x)) (fun x => A * relu (θ.eval x)) atTop D := by
  sorry

/-- Proposition 5.1 -/
theorem limit_representation {d N L : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω)
    {p : ℕ → Params d N} (C : Clustering Ω p L) {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, ∀ x ∈ Ω, u n x = (p n).eval x)
    (hconv : L1locConv Ω u v) (hv : IsW11loc Ω v) :
    ∃ (A : Fin L → ℝ) (ℓ : Aff d), Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        v x = ∑ k ∈ kinkSet Ω C.θlim,
                A k * relu ((C.θlim k).eval x) + ℓ.eval x) := by
  sorry

/-- Neuron counting at the end of the proof of Theorem 1.1. -/
theorem isNN_of_cluster_sum {d N : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    {ι : Type*} (s : Finset ι) (θ : ι → Aff d) (hθ : ∀ k, ‖(θ k).1‖ = 1) (A : ι → ℝ)
    (ℓ : Aff d) (h : s.card + 1 ≤ N ∨ (s.card ≤ N ∧ ℓ.1 = 0)) :
    IsNN N Ω (fun x => ∑ k ∈ s, A k * relu ((θ k).eval x) + ℓ.eval x) := by
  sorry

/-- a.e.-invariance used to pass from `IsNN` to `Params` with pointwise equality on `Ω`
(for open `Ω`, a.e. equality of continuous functions upgrades to pointwise on `Ω` ) -/
theorem IsNN.congr_ae {d N : ℕ} {Ω : Set (E d)} {u u' : E d → ℝ}
    (h : IsNN N Ω u) (h' : u =ᵐ[volume.restrict Ω] u') : IsNN N Ω u' := by
  sorry

/-- Subsequences keep the `L¹_loc` limit. -/
theorem L1locConv.comp {d} {Ω : Set (E d)} {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (h : L1locConv Ω u v) {φ : ℕ → ℕ} (hφ : StrictMono φ) : L1locConv Ω (u ∘ φ) v := by
  sorry


/-! ## 6. Sobolev spaces `W^{1,p}(Ω)`, weak convergence, and the second statement of Thm 1.1 -/

section Sobolev
variable {d : ℕ}

/-- `W^{1,p}(Ω)` as a subset of `L^p(Ω) × L^p(Ω; ℝ^d)` (pairs `(u, ∇u)`); the product carries the
sup norm, which is equivalent to the usual Sobolev norm. -/
def Sob (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (E d)) :
    Set (Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω)) :=
  {s | HasWeakGrad Ω (⇑s.1) (⇑s.2)}

/-- Weak convergence in `W^{1,p}` (`p < ∞`) or weak-* (`p = ∞`), tested against `L^q × L^q`,
`q` the conjugate exponent of `p`.  By the Riesz representation theorem this is the usual
notion, as `W^{1,p}(Ω) ↪ L^p × L^p` isometrically. -/
def SobConv (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Set (E d))
    (s : ℕ → Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω))
    (t : Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω)) : Prop :=
  ∀ (f : Lp ℝ q (volume.restrict Ω)) (G : Lp (E d) q (volume.restrict Ω)),
    Tendsto (fun n => ∫ x, ((s n).1 x * f x + ⟪(s n).2 x, G x⟫) ∂(volume.restrict Ω)) atTop
      (𝓝 (∫ x, (t.1 x * f x + ⟪t.2 x, G x⟫) ∂(volume.restrict Ω)))

/-- Standard result (Rellich–Kondrachov / compactness in `BV`) on a ball: a sequence bounded in
`W^{1,1}(B)` has an `L¹(B)`-convergent subsequence.  NOT in Mathlib. -/
axiom rellich_kondrachov_ball {B : Set (E d)} (hB : ∃ c r, B = Metric.ball c r)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (R : ℝ)
    (hfg : ∀ n, IntegrableOn (f n) B ∧ IntegrableOn (g n) B ∧ HasWeakGrad B (f n) (g n))
    (hR : ∀ n, ∫ x in B, ‖f n x‖ + ‖g n x‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (F : E d → ℝ), StrictMono φ ∧ IntegrableOn F B ∧
      Tendsto (fun n => ∫⁻ x in B, ‖f (φ n) x - F x‖ₑ) atTop (𝓝 0)

/-- Standard result: bounded sequences in `W^{1,p}(Ω)`, `1 < p ≤ ∞`, have weakly(-*) convergent
subsequences (reflexivity of `L^p` / Banach–Alaoglu with separable predual).  NOT in Mathlib. -/
axiom sob_weak_compact {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (hp : 1 < p) {Ω : Set (E d)} (s : ℕ → Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω))
    (hs : ∀ n, s n ∈ Sob p Ω) (hb : ∃ R, ∀ n, ‖s n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (t : Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω)),
      StrictMono φ ∧ t ∈ Sob p Ω ∧ SobConv q Ω (s ∘ φ) t

/-- Second half of the proof of Theorem 1.1: weak convergence ⇒ `L¹_loc` convergence.
Proof: restrict to balls `B ⋐ Ω` (Hölder, `B` bounded, restriction of weak gradients),
apply `rellich_kondrachov_ball`, identify the limit by testing with `C_c^∞(B)` and use the
sub-subsequence principle; cover compacts by finitely many balls. -/
theorem weak_conv_implies_L1loc {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (s : ℕ → Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω))
    (t : Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω))
    (hs : ∀ n, s n ∈ Sob p Ω) (ht : t ∈ Sob p Ω) (h : SobConv q Ω s t) :
    L1locConv Ω (fun n => ⇑(s n).1) ⇑t.1 := by
  sorry

/-- Theorem 1.1, second statement. -/
theorem main_theorem_weak {N : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (s : ℕ → Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω))
    (t : Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω))
    (hs : ∀ n, s n ∈ Sob p Ω) (ht : t ∈ Sob p Ω) (h : SobConv q Ω s t)
    (hNN : ∀ n, IsNN N Ω ⇑(s n).1) : IsNN N Ω ⇑t.1 := by
  sorry

/-- networks are Lipschitz, so lie in `W^{1,p}(Ω)` for bounded `Ω` -/
theorem exists_sob_of_isNN {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (E d)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : E d → ℝ} (hu : IsNN N Ω u) :
    ∃ s ∈ Sob p Ω, ⇑s.1 =ᵐ[volume.restrict Ω] u := by
  sorry

/-- Corollary 6.1 -/
theorem exists_minimiser {N : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (hp : 1 < p) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (Energy : Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω) → EReal)
    (hcoer : ∀ C : ℝ, ∃ R : ℝ, ∀ s ∈ Sob p Ω, Energy s ≤ C → ‖s‖ ≤ R)
    (hlsc : ∀ (s : ℕ → _) (t : _), (∀ n, s n ∈ Sob p Ω) → t ∈ Sob p Ω → SobConv q Ω s t →
      Energy t ≤ liminf (fun n => Energy (s n)) atTop)
    (hfin : ∃ s ∈ Sob p Ω, IsNN N Ω ⇑s.1 ∧ Energy s ≠ ⊤) :
    ∃ s ∈ Sob p Ω, IsNN N Ω ⇑s.1 ∧
      ∀ t ∈ Sob p Ω, IsNN N Ω ⇑t.1 → Energy s ≤ Energy t := by
  sorry

end Sobolev

/-- Product rule: standard fact `W^{1,1}_loc · Lip_loc ⊆ W^{1,1}_loc`.  NOT in Mathlib. -/
axiom W11loc_mul_locLipschitz {d} {Ω : Set (E d)} (hΩo : IsOpen Ω) {f ψ : E d → ℝ}
    (hf : IsW11loc Ω f) (hψ : LocallyLipschitzOn Ω ψ) : IsW11loc Ω (fun x => ψ x * f x)

/-- `φ 𝒩_N` -/
def IsφNN {d} (N : ℕ) (Ω : Set (E d)) (φ : E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ v, IsNN N Ω v ∧ u =ᵐ[volume.restrict Ω] fun x => φ x * v x

/-- Corollary 6.2 -/
theorem closed_with_boundary_factor {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    {φ : E d → ℝ} (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    {u : ℕ → E d → ℝ} {v : E d → ℝ} (hu : ∀ n, IsφNN N Ω φ (u n))
    (hconv : L1locConv Ω u v) (hv : IsW11loc Ω v) : IsφNN N Ω φ v := by
  sorry

/-! ## 7. Examples / sharpness (d = 1) -/

/-- Remark 5.2: `|x| ∈ 𝒩₂ \ 𝒩₁` on `(-1,1)`. -/
theorem abs_mem_NN2_not_NN1 :
    IsNN 2 (Ω := {x : E 1 | |x 0| < 1}) (fun x => |x 0|) ∧
    ¬ IsNN 1 (Ω := {x : E 1 | |x 0| < 1}) (fun x => |x 0|) := by
  sorry

/-- Example 6.3: `W^{1,1}_loc` cannot be dropped. -/
theorem heaviside_not_closed :
    let Ω : Set (E 1) := {x | |x 0| < 1}
    ∃ u : ℕ → E 1 → ℝ, (∀ n, IsNN 2 Ω (u n)) ∧
      L1locConv Ω u (fun x => if 0 < x 0 then 1 else 0) ∧
      ¬ IsNN 2 Ω (fun x => if 0 < x 0 then 1 else 0) := by
  sorry

/-- Example 6.4: connectedness cannot be dropped. -/
theorem disconnected_not_closed :
    let Ω : Set (E 1) := {x | |x 0| < 1 ∧ x 0 ≠ 0}
    ∃ u : ℕ → E 1 → ℝ, (∀ n, IsNN 2 Ω (u n)) ∧
      L1locConv Ω u (fun x => if 0 < x 0 then x 0 + 1 else 0) ∧
      IsW11loc Ω (fun x => if 0 < x 0 then x 0 + 1 else 0) ∧
      ∀ M, ¬ IsNN M Ω (fun x => if 0 < x 0 then x 0 + 1 else 0) := by
  sorry

end ReluClosed
