import Mathlib

/-!
# Weak closedness of shallow ReLU networks of fixed width (skeleton)

Plan / statement file.  Every `sorry` is a lemma to be proved; every `axiom` is a
standard external result that is not in Mathlib and is not proved in the paper.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace Classical

noncomputable section
namespace ShallowReLU

/-! ## 0. Definitions -/

/-- Ambient space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- Neuron parameters `θ = (w, b)` with `|w| = 1`. Subtype topology. -/
abbrev Θ (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}

namespace Θ
variable {d : ℕ}
def w (θ : Θ d) : E d := θ.1.1
def b (θ : Θ d) : ℝ := θ.1.2
/-- `z_θ(x) = w·x + b`. -/
def z (θ : Θ d) (x : E d) : ℝ := ⟪θ.w, x⟫ + θ.b
/-- `H_θ`. -/
def hyp (θ : Θ d) : Set (E d) := {x | θ.z x = 0}
instance : Neg (Θ d) := ⟨fun θ => ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩⟩
lemma z_neg (θ : Θ d) (x : E d) : (-θ).z x = - θ.z x := by
  simp [z, w, b, Neg.neg]; sorry
/-- (2.1): `σ(z_θ) = σ(z_{-θ}) + z_θ`. -/
lemma relu_eq_neg (θ : Θ d) (x : E d) : relu (θ.z x) = relu ((-θ).z x) + θ.z x := by
  rw [z_neg]; unfold relu
  rcases le_total (θ.z x) 0 with h | h <;> simp [h]
/-- `H_θ = H_θ'` iff `θ' = ± θ`. -/
lemma hyp_eq_iff (θ θ' : Θ d) : θ.hyp = θ'.hyp ↔ θ' = θ ∨ θ' = -θ := by sorry
end Θ

/-- Affine functions `x ↦ v·x + q`, as the coefficient space `ℝ^d × ℝ` (dimension `d+1`). -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d : ℕ} (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2
def Θ.toAff {d : ℕ} (θ : Θ d) : Aff d := (θ.w, θ.b)

/-- Parameters of a shallow network with `N` hidden neurons; `a i = 0` is allowed, so this is
"at most `N` neurons". -/
structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Θ d
  c : ℝ

def NetParams.eval {d N : ℕ} (p : NetParams d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu ((p.θ i).z x) + p.c

/-- `𝒩_N`: functions a.e. equal on `Ω` to a network (1.1). -/
def ShallowNet {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {f | ∃ p : NetParams d N, f =ᵐ[volume.restrict Ω] p.eval}

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- Weak partial derivative of `u` in direction `e` on `Ω` is `g` (`C^∞_c(Ω)` test functions). -/
def IsWeakPartialDeriv {d : ℕ} (Ω : Set (E d)) (u g : E d → ℝ) (e : E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, u x * fderiv ℝ φ x e = - ∫ x, g x * φ x

/-- `W^{1,1}_loc(Ω)`: all coordinate weak derivatives exist and are locally integrable. -/
def IsW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧
  ∃ g : Fin d → E d → ℝ, ∀ i, IsWeakPartialDeriv Ω u (g i) (EuclideanSpace.single i 1)

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g`. -/
structure IsSobolev {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : Fin d → E d → ℝ) :
    Prop where
  memLp : MemLp u p (volume.restrict Ω)
  memLp_grad : ∀ i, MemLp (g i) p (volume.restrict Ω)
  weak : ∀ i, IsWeakPartialDeriv Ω u (g i) (EuclideanSpace.single i 1)

/-- Weak convergence in `W^{1,p}(Ω)` (`1 ≤ p < ∞`) and weak-* convergence (`p = ∞`),
both as "convergence against `L^q × (L^q)^d`", `q` the conjugate exponent. -/
def SobolevWeakConv {d : ℕ} (Ω : Set (E d)) (p q : ℝ≥0∞)
    (u : ℕ → E d → ℝ) (g : ℕ → Fin d → E d → ℝ) (u₀ : E d → ℝ) (g₀ : Fin d → E d → ℝ) : Prop :=
  ∀ (φ : E d → ℝ) (ψ : Fin d → E d → ℝ), MemLp φ q (volume.restrict Ω) →
    (∀ i, MemLp (ψ i) q (volume.restrict Ω)) →
    Tendsto (fun n => ∫ x in Ω, (u n x * φ x + ∑ i, g n i x * ψ i x)) atTop
      (𝓝 (∫ x in Ω, (u₀ x * φ x + ∑ i, g₀ i x * ψ i x)))

def sobNorm {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : Fin d → E d → ℝ) : ℝ :=
  (eLpNorm u p (volume.restrict Ω) + ∑ i, eLpNorm (g i) p (volume.restrict Ω)).toReal

variable {d : ℕ} {Ω : Set (E d)}

/-! ## 1. Preliminaries (Section 2 of the paper) -/

/-- Lemma 2.1. `∫_K |ℓ_n - g| → 0` forces coefficient convergence. -/
theorem aff_L1_limit {K : Set (E d)} (hK : IsCompact K) (hKi : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => ∫⁻ x in K, ‖(ℓ n).eval x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := by
  sorry
-- Proof plan: `T : Aff d →ₗ[ℝ] (K →₁[volume] ℝ)` is injective (affine ae-zero on a set with
-- interior is zero: `Continuous.ae_eq_iff_eq` + `Measure.IsOpenPosMeasure`), finite-dim domain ⇒
-- `LinearMap.isClosedEmbedding_of_injective`; so a Cauchy/convergent image has a convergent preimage.

/-- Weak derivatives only depend on the a.e.-class. -/
lemma IsWeakPartialDeriv.congr_ae {u u' g g' : E d → ℝ} {e : E d}
    (hu : u =ᵐ[volume.restrict Ω] u') (hg : g =ᵐ[volume.restrict Ω] g')
    (h : IsWeakPartialDeriv Ω u g e) : IsWeakPartialDeriv Ω u' g' e := by sorry

/-- `W^{1,1}_loc` is stable under a.e. equality, restriction to open subsets,
and has weak derivatives in every direction (linear combination of coordinate ones). -/
lemma IsW11loc.congr_ae {u u' : E d → ℝ} (hu : u =ᵐ[volume.restrict Ω] u')
    (h : IsW11loc Ω u) : IsW11loc Ω u' := by sorry
lemma IsW11loc.mono {U : Set (E d)} (hU : U ⊆ Ω) {u : E d → ℝ} (h : IsW11loc Ω u) :
    IsW11loc U u := by sorry
lemma IsW11loc.exists_weakDeriv_dir {u : E d → ℝ} (h : IsW11loc Ω u) (e : E d) :
    ∃ g, IsWeakPartialDeriv Ω u g e := by sorry
/-- Smooth functions (e.g. affine ones) are in `W^{1,1}_loc`, and `W^{1,1}_loc` is a vector space. -/
lemma IsW11loc.sub_aff {u : E d → ℝ} (ℓ : Aff d) (h : IsW11loc Ω u) :
    IsW11loc Ω (fun x => u x - ℓ.eval x) := by sorry

/-- Key identity for Lemma 2.2 (integration of `∂_w (qφ)` over the half space):
`∫_{z_θ>0} ∂_w(qφ) = - ∫_{H_θ} qφ dH^{d-1}`, with `H_θ = {y - b w : y ⊥ w}`. -/
lemma halfspace_boundary_formula (θ : Θ d) (q : Aff d) (φ : E d → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x in {x | 0 < θ.z x}, fderiv ℝ (fun x => q.eval x * φ x) x θ.w =
      - ∫ y : (ℝ ∙ θ.w)ᗮ, q.eval ((y : E d) - θ.b • θ.w) * φ ((y : E d) - θ.b • θ.w) := by
  sorry
-- Proof plan: isometry `E d ≃ₗᵢ ℝ × (ℝ ∙ w)ᗮ` (or an orthonormal basis starting at `w`),
-- measure preserving, then Fubini (`integral_prod`) and the 1-D fundamental theorem of calculus
-- `integral_Ioi_of_hasDerivAt_of_tendsto`.

/-- Lemma 2.2. -/
theorem halfspace_affine_of_W11 (θ : Θ d) {U : Set (E d)} (hU : IsOpen U)
    (hHU : (θ.hyp ∩ U).Nonempty) (q : Aff d)
    (hW : IsW11loc U (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, ∀ x, q.eval x = A * θ.z x := by
  sorry
-- Proof plan (as in the paper): (2.3) from `halfspace_boundary_formula`; test with
-- `φ = ψ · χ(m z_θ)`, `m → ∞` (dominated convergence) ⇒ `∫_H qψ = 0` ∀ψ ⇒ `q = 0` on `H ∩ U`
-- (continuity) ⇒ `q = 0` on `H` (affine function vanishing on a relatively open piece of a hyperplane)
-- ⇒ `q = A z_θ`.

/-! ## 2. Sorting the neurons (Section 3) -/

/-- Output of Proposition 3.1 (for a sequence `u n` of networks, already along a subsequence). -/
structure ClusterDecomp (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  L : ℕ
  hL : L ≤ N
  /-- `κ i = some k` : neuron `i` lies in the cluster `C_k`; `none` : neuron is affine on `Ω`
  and has been absorbed in `ℓ n`. -/
  κ : Fin N → Option (Fin L)
  κ_surj : ∀ k, ∃ i, κ i = some k
  a : ℕ → Fin N → ℝ
  /-- parameters after the sign changes `θ ↦ -θ` -/
  θ' : ℕ → Fin N → Θ d
  /-- limiting parameters `θ^{(k)}` -/
  θ : Fin L → Θ d
  ℓ : ℕ → Aff d
  hyp_ne : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ -θ k'
  tendsto_θ : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θ k))
  /-- normalisation of `θ k` when `H_k ∩ Ω = ∅` -/
  neg_of_disjoint : ∀ k, (θ k).hyp ∩ Ω = ∅ → ∀ x ∈ Ω, (θ k).z x < 0
  /-- (3.2) -/
  repr : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ k, (∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a n i * relu ((θ' n i).z x)) +
      (ℓ n).eval x
  /-- Prop. 3.1 (ii) -/
  ℓ_const : (Finset.univ.filter (fun k => ((θ k).hyp ∩ Ω).Nonempty)).card = N →
    ∀ n, (ℓ n).1 = 0

namespace ClusterDecomp
variable {N : ℕ} {u : ℕ → E d → ℝ} (D : ClusterDecomp Ω N u)
/-- `K = {k : H_k ∩ Ω ≠ ∅}` -/
def K : Finset (Fin D.L) := Finset.univ.filter (fun k => ((D.θ k).hyp ∩ Ω).Nonempty)
/-- `v_{k,n}` -/
def v (k : Fin D.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.κ i = some k), D.a n i * relu ((D.θ' n i).z x)
/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` as an affine function (4.1) -/
def P (k : Fin D.L) (n : ℕ) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => D.κ i = some k), D.a n i • (D.θ' n i).toAff

/-- Prop. 3.1 (i): clusters whose limit hyperplane misses `Ω` die locally uniformly. -/
lemma v_eventually_zero (hk : k ∉ D.K) {C : Set (E d)} (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ C, D.v k n x = 0 := by sorry
/-- `v = P` or `0` where all neurons of the cluster have a constant sign. -/
lemma v_eq_P_of_pos {k n x} (h : ∀ i, D.κ i = some k → 0 < (D.θ' n i).z x) :
    D.v k n x = (D.P k n).eval x := by sorry
lemma v_eq_zero_of_neg {k n x} (h : ∀ i, D.κ i = some k → (D.θ' n i).z x < 0) :
    D.v k n x = 0 := by sorry
end ClusterDecomp

/-- Proposition 3.1. -/
theorem exists_cluster_decomp (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {N : ℕ} (p : ℕ → NetParams d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (ClusterDecomp Ω N (fun n => (p (φ n)).eval)) := by
  sorry
/- Proof plan, with auxiliary lemmas:
 * `exists_subseq_const_pattern` : pigeonhole (`Finite.exists_infinite_fiber`, `Nat.nth`) for the
   pattern `i ↦ (H_{i,n} ∩ Ω ≠ ∅)`;
 * `hyp_disjoint_eq_aff` : `H ∩ Ω = ∅`, `Ω` preconnected ⇒ `relu ∘ z` is `z` or `0` on `Ω`
   (`IsPreconnected.intermediate_value`);
 * `abs_b_le` : `H_θ ∩ Ω ≠ ∅` ⇒ `|b| ≤ ρ`; Bolzano–Weierstrass (`tendsto_subseq_of_bounded`) in
   `Fin N → Θ d`;
 * equivalence classes of `θ_i = ± θ_j` (`Setoid`, `Quotient`), choice of `θ^{(k)}`;
 * sign flips with `Θ.relu_eq_neg`. -/

/-! ## 3. The affine function produced by a cluster (Section 4) -/

/-- A point of `H_k ∩ Ω` on no other `H_j`, with a ball around it. -/
lemma exists_generic_ball {N} {u : ℕ → E d → ℝ} (D : ClusterDecomp Ω N u) (hΩo : IsOpen Ω)
    {k : Fin D.L} (hk : k ∈ D.K) :
    ∃ (x₀ : E d) (r : ℝ), 0 < r ∧ x₀ ∈ (D.θ k).hyp ∧ Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ j, j ≠ k → Disjoint (Metric.closedBall x₀ r) (D.θ j).hyp := by
  sorry
-- finite union of proper affine subspaces `H_k ∩ H_j` of `H_k` is nowhere dense in `H_k`.

/-- Local structure near a generic point of `H_k`: (4.2). -/
lemma local_structure {N} {u : ℕ → E d → ℝ} {v : E d → ℝ} (D : ClusterDecomp Ω N u)
    (hconv : TendstoL1loc Ω u v) {k : Fin D.L} {x₀ : E d} {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall x₀ r ⊆ Ω) (hx₀ : x₀ ∈ (D.θ k).hyp)
    (hgen : ∀ j, j ≠ k → Disjoint (Metric.closedBall x₀ r) (D.θ j).hyp) :
    ∃ (m q : Aff d), Tendsto (D.P k) atTop (𝓝 q) ∧
      v =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun x => m.eval x + if 0 < (D.θ k).z x then q.eval x else 0 := by
  sorry

/-- Proposition 4.1. -/
theorem cluster_affine_limit {N} {u : ℕ → E d → ℝ} {v : E d → ℝ} (D : ClusterDecomp Ω N u)
    (hΩo : IsOpen Ω) (hconv : TendstoL1loc Ω u v) (hv : IsW11loc Ω v)
    {k : Fin D.L} (hk : k ∈ D.K) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • (D.θ k).toAff)) := by
  sorry

/-! ## 4. Passing to the limit (Section 5) — CORRECTED.

The paper's (5.2) (uniform convergence `v_{k,n} → A_k σ(z_k)`) is FALSE, since the argument
"each neuron is monotone along the segment ⇒ the sum is monotone" ignores signs of `a_{i,n}`:
`v_n = δ⁻¹(σ(x+δ) - 2σ(x) + σ(x-δ))` has `P_n = 0`, `v_n(±3δ) = 0` but `v_n(0) = 1`.
It is not needed: Prop. 4.1 suffices, as follows. -/

/-- Step 1: on a closed ball avoiding all `H_k`, `k ∈ K`, `u_n = ℓ_n + ∑_{k∈K, z_k>0} P_{k,n}`. -/
lemma repr_on_ball {N} {u : ℕ → E d → ℝ} (D : ClusterDecomp Ω N u)
    {x₀ : E d} {r : ℝ} (hr : 0 < r) (hB : Metric.closedBall x₀ r ⊆ Ω)
    (hfree : ∀ k ∈ D.K, Disjoint (Metric.closedBall x₀ r) (D.θ k).hyp) :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall x₀ r,
      u n x = (D.ℓ n).eval x +
        ∑ k ∈ D.K.filter (fun k => 0 < (D.θ k).z x₀), (D.P k n).eval x := by
  sorry

/-- Step 2: the `ℓ_n` converge (use one ball `B₀ ⊆ Ω ∖ ⋃_{k∈K} H_k`, which exists because the
finite union of hyperplanes is Lebesgue-null, plus Lemma 2.1). -/
lemma ell_converges {N} {u : ℕ → E d → ℝ} {v : E d → ℝ} (D : ClusterDecomp Ω N u)
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hconv : TendstoL1loc Ω u v) (hv : IsW11loc Ω v)
    (A : Fin D.L → ℝ) (hA : ∀ k ∈ D.K, Tendsto (D.P k) atTop (𝓝 (A k • (D.θ k).toAff))) :
    ∃ ℓ : Aff d, Tendsto D.ℓ atTop (𝓝 ℓ) := by
  sorry

/-- Step 3 (replaces Prop. 5.1): a.e. identification off the null set `⋃_{k∈K} H_k`. -/
theorem limit_formula {N} {u : ℕ → E d → ℝ} {v : E d → ℝ} (D : ClusterDecomp Ω N u)
    (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hconv : TendstoL1loc Ω u v) (hv : IsW11loc Ω v) :
    ∃ (A : Fin D.L → ℝ) (ℓ : Aff d),
      Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      v =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ D.K, A k * relu ((D.θ k).z x) + ℓ.eval x := by
  sorry

/-- Counting neurons (end of the proof of Thm 1.1). Uses (2.2) to absorb `ℓ` into one neuron. -/
theorem isNet_of_sum (hΩb : Bornology.IsBounded Ω) [NeZero d] {N L : ℕ} (hL : L ≤ N)
    (K : Finset (Fin L)) (A : Fin L → ℝ) (θ : Fin L → Θ d) (ℓ : Aff d)
    (hcard : K.card = N → ℓ.1 = 0) :
    (fun x => ∑ k ∈ K, A k * relu ((θ k).z x) + ℓ.eval x) ∈ ShallowNet Ω N := by
  sorry

/-! ## 5. Main theorem -/

lemma TendstoL1loc.congr_ae {u u' : ℕ → E d → ℝ} {v : E d → ℝ}
    (h : TendstoL1loc Ω u v) (hae : ∀ n, u n =ᵐ[volume.restrict Ω] u' n) :
    TendstoL1loc Ω u' v := by sorry
lemma TendstoL1loc.comp {u : ℕ → E d → ℝ} {v : E d → ℝ} (h : TendstoL1loc Ω u v)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : TendstoL1loc Ω (u ∘ φ) v := by sorry

/-- **Theorem 1.1, first statement.** -/
theorem shallowNet_closed [NeZero d] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hu : ∀ n, u n ∈ ShallowNet Ω N) (hconv : TendstoL1loc Ω u v) (hv : IsW11loc Ω v) :
    v ∈ ShallowNet Ω N := by
  sorry
-- Proof: choose `p n` with `u n =ᵐ (p n).eval`; replace `u n` by `(p n).eval` (`congr_ae`);
-- `exists_cluster_decomp`; `limit_formula`; `isNet_of_sum` (with `ℓ_const`), and `ShallowNet`
-- is invariant under a.e. changes.

/-! ## 6. Weak / weak-* corollary: external results -/

/-- AXIOM (Banach–Steinhaus in `L^p × (L^p)^d`). Weakly convergent sequences are bounded. -/
axiom sobolev_weakConv_bounded {Ω : Set (E d)} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {u : ℕ → E d → ℝ} {g : ℕ → Fin d → E d → ℝ} {u₀ : E d → ℝ} {g₀ : Fin d → E d → ℝ}
    (hs : ∀ n, IsSobolev Ω p (u n) (g n)) (hs₀ : IsSobolev Ω p u₀ g₀)
    (h : SobolevWeakConv Ω p q u g u₀ g₀) : ∃ R, ∀ n, sobNorm Ω p (u n) (g n) ≤ R

/-- AXIOM (Rellich–Kondrachov on a ball, `W^{1,1}(B) ⋐ L¹(B)`). -/
axiom rellich_ball {x₀ : E d} {r : ℝ} (hr : 0 < r) {u : ℕ → E d → ℝ}
    {g : ℕ → Fin d → E d → ℝ}
    (hs : ∀ n, IsSobolev (Metric.ball x₀ r) 1 (u n) (g n))
    (hb : ∃ R, ∀ n, sobNorm (Metric.ball x₀ r) 1 (u n) (g n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (w : E d → ℝ), StrictMono φ ∧
      Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖u (φ n) x - w x‖ₑ) atTop (𝓝 0)

/-- AXIOM (reflexivity of `W^{1,p}`, `1 < p < ∞`, and Banach–Alaoglu for `p = ∞`):
bounded sequences have weakly(-*) convergent subsequences. -/
axiom sobolev_bounded_weak_subseq {Ω : Set (E d)} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hp : 1 < p) {u : ℕ → E d → ℝ} {g : ℕ → Fin d → E d → ℝ}
    (hs : ∀ n, IsSobolev Ω p (u n) (g n)) (hb : ∃ R, ∀ n, sobNorm Ω p (u n) (g n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (u₀ : E d → ℝ) (g₀ : Fin d → E d → ℝ), StrictMono φ ∧ IsSobolev Ω p u₀ g₀ ∧
      SobolevWeakConv Ω p q (u ∘ φ) (fun n => g (φ n)) u₀ g₀

/-- AXIOM (Sobolev product rule): `W^{1,1}_loc · Lip_loc ⊆ W^{1,1}_loc`. -/
axiom IsW11loc.mul_locLipschitz {Ω : Set (E d)} (hΩ : IsOpen Ω) {u φ : E d → ℝ}
    (hu : IsW11loc Ω u) (hφ : LocallyLipschitzOn Ω φ) : IsW11loc Ω (fun x => φ x * u x)

/-- Networks are Lipschitz, hence in `W^{1,∞}(Ω)` (explicit weak gradient `∑ aᵢ 1_{zᵢ>0} wᵢ`).
(Provable directly by Fubini + 1-D integration by parts; alternatively an axiom
"Lipschitz ⇒ `W^{1,∞}`".) -/
lemma ShallowNet.isSobolev (hΩb : Bornology.IsBounded Ω) {N p} {f : E d → ℝ}
    (hf : f ∈ ShallowNet Ω N) : ∃ g, IsSobolev Ω p f g := by sorry

/-- Theorem 1.1, second statement. -/
theorem shallowNet_weakly_closed [NeZero d] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {u : ℕ → E d → ℝ} {g : ℕ → Fin d → E d → ℝ} {u₀ : E d → ℝ} {g₀ : Fin d → E d → ℝ}
    (hu : ∀ n, u n ∈ ShallowNet Ω N) (hs : ∀ n, IsSobolev Ω p (u n) (g n))
    (hs₀ : IsSobolev Ω p u₀ g₀) (hw : SobolevWeakConv Ω p q u g u₀ g₀) :
    u₀ ∈ ShallowNet Ω N := by
  sorry
-- Proof: (Banach–Steinhaus axiom) bound ⇒ on each ball `B ⋐ Ω` bounded in `W^{1,1}(B)`
-- (Hölder, `B` bounded) ⇒ Rellich axiom ⇒ subsequence converges in `L¹(B)` to `w`;
-- test against `φ = 1_B · sign(u₀ - w) ∈ L^q` to get `w = u₀`; sub-subsequence principle
-- (`tendsto_of_subseq_tendsto`) ⇒ whole sequence; cover compacts by finitely many balls;
-- `IsW11loc Ω u₀` from `IsSobolev` ⇒ apply `shallowNet_closed`.

/-- Corollary 6.1. -/
theorem exists_minimiser [NeZero d] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (hp : 1 < p)
    (Energy : (E d → ℝ) → EReal)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ u g, IsSobolev Ω p u g → Energy u ≤ M → sobNorm Ω p u g ≤ R)
    (hlsc : ∀ (u : ℕ → E d → ℝ) (g : ℕ → Fin d → E d → ℝ) (u₀ : E d → ℝ) (g₀ : Fin d → E d → ℝ),
      (∀ n, IsSobolev Ω p (u n) (g n)) → IsSobolev Ω p u₀ g₀ →
      SobolevWeakConv Ω p q u g u₀ g₀ → Energy u₀ ≤ liminf (fun n => Energy (u n)) atTop) :
    ∃ u₀ ∈ ShallowNet Ω N, ∀ v ∈ ShallowNet Ω N, Energy u₀ ≤ Energy v := by
  sorry

/-- Corollary 6.2: networks with a hard-constraint factor. -/
theorem shallowNet_mul_closed [NeZero d] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (φ : E d → ℝ) (hφ : LocallyLipschitzOn Ω φ)
    (hpos : ∀ x ∈ Ω, 0 < φ x) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hu : ∀ n, ∃ f ∈ ShallowNet Ω N, u n =ᵐ[volume.restrict Ω] fun x => φ x * f x)
    (hconv : TendstoL1loc Ω u v) (hv : IsW11loc Ω v) :
    ∃ f ∈ ShallowNet Ω N, v =ᵐ[volume.restrict Ω] fun x => φ x * f x := by
  sorry
-- Proof: `f_n = u_n / φ`, `1/φ` locally Lipschitz (positive, continuous), product-rule axiom
-- gives `v/φ ∈ W^{1,1}_loc`, `TendstoL1loc` of `u_n/φ` since `1/φ` is locally bounded.

/-! ## 7. Sharpness / counterexamples (optional, for the final file) -/
/-- Remark 5.2: `|x| ∈ 𝒩₂ ∖ 𝒩₁` on `(-1,1)`. -/
example : (fun x : E 1 => |x 0|) ∈ ShallowNet (Metric.ball (0 : E 1) 1) 2 := by sorry
example : (fun x : E 1 => |x 0|) ∉ ShallowNet (Metric.ball (0 : E 1) 1) 1 := by sorry

end ShallowReLU
