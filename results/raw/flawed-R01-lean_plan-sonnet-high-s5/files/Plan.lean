import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open Classical

noncomputable section
namespace ShallowReLU

/-! ## 0. Definitions -/

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d N : ℕ}

def relu (t : ℝ) : ℝ := max t 0

/-- Hyperplane parameters `θ = (w, b)` with `‖w‖ = 1`. -/
def Hyp (d : ℕ) : Type := {θ : Euc d × ℝ // ‖θ.1‖ = 1}

instance : TopologicalSpace (Hyp d) := instTopologicalSpaceSubtype

/-- `z_θ(x) = w ⬝ x + b`. -/
def Hyp.z (θ : Hyp d) (x : Euc d) : ℝ := ⟪θ.1.1, x⟫ + θ.1.2

/-- `H_θ`. -/
def Hyp.locus (θ : Hyp d) : Set (Euc d) := {x | θ.z x = 0}

instance : Neg (Hyp d) := ⟨fun θ => ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩⟩

/-- Affine functions `x ↦ v ⬝ x + q`, coded by `(v, q) : Euc d × ℝ` (the space `A`, dim `d+1`). -/
def aff (p : Euc d × ℝ) (x : Euc d) : ℝ := ⟪p.1, x⟫ + p.2

/-- A shallow network with `N` neurons, formula (1.1). -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Hyp d
  c : ℝ

def Net.eval (f : Net d N) (x : Euc d) : ℝ := ∑ i, f.a i * relu ((f.θ i).z x) + f.c

/-- `𝒩_N` as an a.e.-class: `u` agrees a.e. on `Ω` with a network. -/
def NNae (Ω : Set (Euc d)) (N : ℕ) : Set (Euc d → ℝ) :=
  {u | ∃ f : Net d N, u =ᵐ[volume.restrict Ω] f.eval}

/-- `L¹_loc(Ω)`-convergence. -/
def TendstoL1loc (Ω : Set (Euc d)) (un : ℕ → Euc d → ℝ) (u : Euc d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- `g` is a weak gradient of `u` on `Ω` (tested against `C_c^∞(Ω)`). -/
def HasWeakGrad (Ω : Set (Euc d)) (u : Euc d → ℝ) (g : Euc d → Euc d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : Euc d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : Euc d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, φ x * ⟪g x, v⟫

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def IsW11loc (Ω : Set (Euc d)) (u : Euc d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `u ∈ W^{1,p}(Ω)`, with weak gradient `g`. -/
def IsW1p (p : ℝ≥0∞) (Ω : Set (Euc d)) (u : Euc d → ℝ) (g : Euc d → Euc d) : Prop :=
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

/-- Weak (`p<∞`) resp. weak-* (`p=∞`) convergence in `W^{1,p}(Ω)`, tested against the
Hölder-conjugate Lebesgue space (`L^q`, `q = p'`; for `p = ∞` this is `L¹`). -/
def WeakConvW1p (p : ℝ≥0∞) (Ω : Set (Euc d)) (un : ℕ → Euc d → ℝ) (gn : ℕ → Euc d → Euc d)
    (u : Euc d → ℝ) (g : Euc d → Euc d) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q →
    (∀ h : Euc d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))) ∧
    (∀ k : Euc d → Euc d, MemLp k q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, ⟪gn n x, k x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, k x⟫)))

/-! ## 1. Standard results not in Mathlib (axioms) -/

/-- Rellich–Kondrachov on a ball: bounded sequences in `W^{1,1}(B)` have `L¹(B)`-convergent
subsequences. -/
axiom rellich_ball (x₀ : Euc d) (r : ℝ) (hr : 0 < r) (v : ℕ → Euc d → ℝ) (g : ℕ → Euc d → Euc d)
    (M : ℝ≥0∞) (hv : ∀ n, IsW1p 1 (Metric.ball x₀ r) (v n) (g n))
    (hM : ∀ n, eLpNorm (v n) 1 (volume.restrict (Metric.ball x₀ r)) ≤ M ∧
               eLpNorm (g n) 1 (volume.restrict (Metric.ball x₀ r)) ≤ M) :
    ∃ (φ : ℕ → ℕ) (w : Euc d → ℝ), StrictMono φ ∧
      Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖v (φ n) x - w x‖ₑ) atTop (𝓝 0)

/-- Weakly (weak-*) convergent sequences in `W^{1,p}` are bounded (Banach–Steinhaus). -/
axiom weakConv_bounded (p : ℝ≥0∞) (hp : 1 ≤ p) (Ω : Set (Euc d)) (un : ℕ → Euc d → ℝ)
    (gn : ℕ → Euc d → Euc d) (u : Euc d → ℝ) (g : Euc d → Euc d)
    (hun : ∀ n, IsW1p p Ω (un n) (gn n)) (h : WeakConvW1p p Ω un gn u g) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n, eLpNorm (un n) p (volume.restrict Ω) ≤ M ∧
                              eLpNorm (gn n) p (volume.restrict Ω) ≤ M

/-- Reflexivity of `W^{1,p}` (`1<p<∞`) / Banach–Alaoglu (`p=∞`), for bounded open `Ω`:
bounded sequences have weakly(-*) convergent subsequences. -/
axiom W1p_seq_compact (p : ℝ≥0∞) (hp : 1 < p) (Ω : Set (Euc d)) (hΩ : IsOpen Ω)
    (un : ℕ → Euc d → ℝ) (gn : ℕ → Euc d → Euc d) (M : ℝ≥0∞)
    (hun : ∀ n, IsW1p p Ω (un n) (gn n))
    (hM : ∀ n, eLpNorm (un n) p (volume.restrict Ω) ≤ M ∧ eLpNorm (gn n) p (volume.restrict Ω) ≤ M) :
    ∃ (φ : ℕ → ℕ) (u : Euc d → ℝ) (g : Euc d → Euc d), StrictMono φ ∧ IsW1p p Ω u g ∧
      WeakConvW1p p Ω (un ∘ φ) (gn ∘ φ) u g

/-- Product of `W^{1,1}_loc` with a locally Lipschitz function is `W^{1,1}_loc`. -/
axiom W11loc_mul_locLipschitz (Ω : Set (Euc d)) (hΩ : IsOpen Ω) (u ψ : Euc d → ℝ)
    (hu : IsW11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : IsW11loc Ω (fun x => ψ x * u x)

/-! ## 2. Preliminaries -/

/-- Lemma 2.1. -/
theorem lemma_2_1 {K : Set (Euc d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Euc d × ℝ) (g : Euc d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓlim : Euc d × ℝ, Tendsto ℓ atTop (𝓝 ℓlim) ∧ g =ᵐ[volume.restrict K] aff ℓlim := sorry

/-- Lemma 2.1' (replaces the uniform-convergence step of the paper):
a.e. convergence of affine functions on a set of positive measure forces convergence of the
coefficients. -/
theorem lemma_2_1' {D : Set (Euc d)} (hD : 0 < volume D) (ℓ : ℕ → Euc d × ℝ) (g : Euc d → ℝ)
    (h : ∀ᵐ x ∂(volume.restrict D), Tendsto (fun n => aff (ℓ n) x) atTop (𝓝 (g x))) :
    ∃ ℓlim : Euc d × ℝ, Tendsto ℓ atTop (𝓝 ℓlim) ∧ g =ᵐ[volume.restrict D] aff ℓlim := sorry

/-- An affine function vanishing a.e. on a set of positive measure is `0`. -/
theorem aff_eq_of_ae_eq {D : Set (Euc d)} (hD : 0 < volume D) {p q : Euc d × ℝ}
    (h : aff p =ᵐ[volume.restrict D] aff q) : p = q := sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 (B : Set (Euc d)) (hB : IsOpen B) (θ : Hyp d) (hHB : (θ.locus ∩ B).Nonempty)
    (q : Euc d × ℝ)
    (hq : IsW11loc B (fun x => if 0 < θ.z x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ.1 := sorry

/-- Sub-lemma of 2.2, in coordinates (`w = e₀`, via an orthonormal basis with first vector `w`):
for `φ ∈ C_c^1`, `∫_{z_θ>0} ∂_w φ = - ∫_{H_θ} φ`.  Stated with the hyperplane parametrised by
`y ↦ -b • w + y`, `y ⊥ w`. -/
theorem halfspace_ibp (θ : Hyp d) (φ : Euc d → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x in {x | 0 < θ.z x}, fderiv ℝ φ x θ.1.1 =
      - ∫ y : (ℝ ∙ θ.1.1)ᗮ, φ (-θ.1.2 • θ.1.1 + (y : Euc d)) := sorry

/-- `x ↦ relu(z_θ x)` has weak gradient `1_{z_θ>0} w` (proof: smooth approximation
`(t + √(t²+ε²))/2` of `relu` and dominated convergence). -/
theorem relu_hasWeakGrad (Ω : Set (Euc d)) (θ : Hyp d) :
    HasWeakGrad Ω (fun x => relu (θ.z x)) (fun x => if 0 < θ.z x then θ.1.1 else 0) := sorry

theorem net_isW1p (p : ℝ≥0∞) (Ω : Set (Euc d)) (hΩ : Bornology.IsBounded Ω) (f : Net d N) :
    ∃ g, IsW1p p Ω f.eval g := sorry

/-! ## 3. Sorting the neurons -/

/-- Output of Proposition 3.1. -/
structure ClusterData (Ω : Set (Euc d)) (N : ℕ) (net : ℕ → Net d N) where
  L : ℕ
  L_le : L ≤ N
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  /-- limit parameters `θ^{(k)}` -/
  θ : Fin L → Hyp d
  θ_distinct : ∀ j k, j ≠ k → θ j ≠ θ k ∧ θ j ≠ -θ k
  /-- the output weights and parameters after the sign changes `θ_{i,n} ↦ -θ_{i,n}` -/
  a : ℕ → Fin N → ℝ
  θn : ℕ → Fin N → Hyp d
  ℓ : ℕ → Euc d × ℝ
  decomp : ∀ n, ∀ x ∈ Ω,
    (net (φ n)).eval x = ∑ k, ∑ i ∈ C k, a n i * relu ((θn n i).z x) + aff (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θn n i) atTop (𝓝 (θ k))
  /-- (i) clusters whose hyperplane misses `Ω` vanish on compacts -/
  vanish : ∀ k, (θ k).locus ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, a n i * relu ((θn n i).z x) = 0
  /-- (ii) -/
  const_of_full : {k | ((θ k).locus ∩ Ω).Nonempty}.ncard = N → ∀ n, ∃ c, ℓ n = (0, c)

namespace ClusterData
variable {Ω : Set (Euc d)} {net : ℕ → Net d N} (cd : ClusterData Ω N net)

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` -/
def K : Finset (Fin cd.L) := Finset.univ.filter fun k => ((cd.θ k).locus ∩ Ω).Nonempty

/-- `v_{k,n}` -/
def v (k : Fin cd.L) (n : ℕ) (x : Euc d) : ℝ := ∑ i ∈ cd.C k, cd.a n i * relu ((cd.θn n i).z x)

/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` as a coefficient pair. -/
def P (k : Fin cd.L) (n : ℕ) : Euc d × ℝ := ∑ i ∈ cd.C k, cd.a n i • (cd.θn n i).1

end ClusterData

/-- Proposition 3.1. -/
theorem prop_3_1 (Ω : Set (Euc d)) (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (net : ℕ → Net d N) :
    Nonempty (ClusterData Ω N net) := sorry

/-! ## 4. The affine function produced by a cluster -/

/-- Step 1 of Prop. 4.1: a point of `H_k ∩ Ω` on no other `H_j`, with a ball around it. -/
theorem exists_isolated_point {L : ℕ} (θ : Fin L → Hyp d) (hθ : ∀ j k, j ≠ k → θ j ≠ θ k ∧ θ j ≠ -θ k)
    (Ω : Set (Euc d)) (hΩ : IsOpen Ω) (k : Fin L) (hk : ((θ k).locus ∩ Ω).Nonempty) :
    ∃ x₀ ∈ (θ k).locus ∩ Ω, ∃ r > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, ∀ x ∈ Metric.closedBall x₀ r, (θ j).z x ≠ 0 := sorry

/-- Proposition 4.1. -/
theorem prop_4_1 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {net : ℕ → Net d N}
    (cd : ClusterData Ω N net) {u : Euc d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => (net (cd.φ n)).eval) u) (hu : IsW11loc Ω u)
    (k : Fin cd.L) (hk : k ∈ cd.K) :
    ∃ A : ℝ, Tendsto (fun n => cd.P k n) atTop (𝓝 (A • (cd.θ k).1)) := sorry

/-! ## 5. Proof of the main theorem -/

/-- Pointwise convergence `v_{k,n}(x) → A_k σ(z_k(x))` off the hyperplanes.  (The paper claims
uniform convergence on compacts; that is false in general, e.g. `n σ(x+1/n)+nσ(x-1/n)-2nσ(x)`.) -/
theorem v_tendsto_of_ne {Ω : Set (Euc d)} {net : ℕ → Net d N} (cd : ClusterData Ω N net)
    (k : Fin cd.L) (A : ℝ) (hA : Tendsto (fun n => cd.P k n) atTop (𝓝 (A • (cd.θ k).1)))
    (x : Euc d) (hx : (cd.θ k).z x ≠ 0) :
    Tendsto (fun n => cd.v k n x) atTop (𝓝 (A * relu ((cd.θ k).z x))) := sorry

/-- Proposition 5.1 (with a.e./subsequence argument in place of uniform convergence). -/
theorem prop_5_1 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {net : ℕ → Net d N}
    (cd : ClusterData Ω N net) {u : Euc d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => (net (cd.φ n)).eval) u) (hu : IsW11loc Ω u) :
    ∃ (A : Fin cd.L → ℝ) (ℓ : Euc d × ℝ), Tendsto cd.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ cd.K, A k * relu ((cd.θ k).z x) + aff ℓ x := sorry

/-- Neuron counting, `(2.2)` and the last paragraph of the proof. -/
theorem mem_NNae_of_representation {Ω : Set (Euc d)} (hb : Bornology.IsBounded Ω)
    {L : ℕ} (θ : Fin L → Hyp d) (S : Finset (Fin L)) (A : Fin L → ℝ) (ℓ : Euc d × ℝ)
    (hS : S.card ≤ N) (hℓ : S.card = N → ℓ.1 = 0) (u : Euc d → ℝ)
    (hu : u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ S, A k * relu ((θ k).z x) + aff ℓ x) :
    u ∈ NNae Ω N := sorry

/-- **Theorem 1.1** (first statement). -/
theorem theorem_1_1 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (un : ℕ → Euc d → ℝ) (hun : ∀ n, un n ∈ NNae Ω N) (u : Euc d → ℝ)
    (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) : u ∈ NNae Ω N := sorry

/-- Second statement, step 1: weak `W^{1,p}` convergence gives `L¹_loc` convergence. -/
theorem L1loc_of_weakConv {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (un : ℕ → Euc d → ℝ) (gn : ℕ → Euc d → Euc d)
    (u : Euc d → ℝ) (g : Euc d → Euc d) (hun : ∀ n, IsW1p p Ω (un n) (gn n))
    (hu : IsW1p p Ω u g) (h : WeakConvW1p p Ω un gn u g) : TendstoL1loc Ω un u := sorry

/-- **Theorem 1.1** (second statement). -/
theorem theorem_1_1_weak {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (un : ℕ → Euc d → ℝ) (gn : ℕ → Euc d → Euc d) (u : Euc d → ℝ) (g : Euc d → Euc d)
    (hnet : ∀ n, un n ∈ NNae Ω N) (hun : ∀ n, IsW1p p Ω (un n) (gn n))
    (hu : IsW1p p Ω u g) (h : WeakConvW1p p Ω un gn u g) : u ∈ NNae Ω N := sorry

/-! ## 6. Consequences -/

/-- Corollary 6.1. `E` is a functional on a.e.-classes with values in `(-∞, ∞]`. -/
theorem corollary_6_1 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 < p)
    (E : (Euc d → ℝ) → EReal) (hbot : ∀ u, E u ≠ ⊥)
    (hae : ∀ u v, u =ᵐ[volume.restrict Ω] v → E u = E v)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ u g, IsW1p p Ω u g → E u ≤ M →
       eLpNorm u p (volume.restrict Ω) ≤ R ∧ eLpNorm g p (volume.restrict Ω) ≤ R)
    (hlsc : ∀ (un : ℕ → Euc d → ℝ) (gn : ℕ → Euc d → Euc d) u g, (∀ n, IsW1p p Ω (un n) (gn n)) →
       IsW1p p Ω u g → WeakConvW1p p Ω un gn u g → E u ≤ liminf (fun n => E (un n)) atTop) :
    ∃ u ∈ NNae Ω N, ∀ v ∈ NNae Ω N, E u ≤ E v := sorry

/-- Corollary 6.2. -/
theorem corollary_6_2 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (φ : Euc d → ℝ)
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : LocallyLipschitzOn Ω φ)
    (un : ℕ → Euc d → ℝ) (hun : ∀ n, ∃ v ∈ NNae Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (u : Euc d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : IsW11loc Ω u) :
    ∃ v ∈ NNae Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := sorry

/-- Example 6.3 / 6.4 and Remark 5.2 are sanity checks on the hypotheses/sharpness. -/
theorem abs_mem_N2_not_N1 : (fun x : Euc 1 => |x 0|) ∈ NNae (Metric.ball (0 : Euc 1) 1) 2 ∧
    (fun x : Euc 1 => |x 0|) ∉ NNae (Metric.ball (0 : Euc 1) 1) 1 := sorry

end ShallowReLU
