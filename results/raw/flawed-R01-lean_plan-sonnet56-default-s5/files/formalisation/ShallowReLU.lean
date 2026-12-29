/-
Formalisation skeleton for "Weak closedness of shallow ReLU networks of fixed width
in Sobolev spaces", Theorem 1.1.

* `sorry` marks a proof obligation of the plan (see PLAN.md). It is NOT an axiom.
* There is exactly one `axiom`: Rellich–Kondrachov on a ball (not in Mathlib, not
  proved in the paper).
* Equation (5.2) of the paper is false as stated (see `Counterexample` at the end of
  this file). The plan uses `cluster_tendstoUniformlyOn`, which replaces it.
-/
import Mathlib

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

namespace ShallowReLU

noncomputable section

variable {d N : ℕ}

/-! ## 1. Basic definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The paper's space `A` of affine functions, `(v, q) ↦ (x ↦ v · x + q)`. It is a
finite-dimensional normed space, so "converges in A" is just `Tendsto`. -/
abbrev Aff (d : ℕ) := E d × ℝ

def aff (l : Aff d) (x : E d) : ℝ := ⟪l.1, x⟫ + l.2

/-- `θ = (w, b)` with `|w| = 1`. `-θ` comes from the `Neg` instances on the sphere and `ℝ`. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

def Param.toAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def z (θ : Param d) (x : E d) : ℝ := aff θ.toAff x

def H (θ : Param d) : Set (E d) := {x | z θ x = 0}

def relu (t : ℝ) : ℝ := max t 0

/-- The function (1.1). -/
def net (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- `NN_N` on `Ω`, as a set of functions closed under a.e. equality on `Ω`. -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ), u =ᵐ[volume.restrict Ω] net a θ c}

def TendstoL1loc (Ω : Set (E d)) (f : ℕ → E d → ℝ) (g : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is the weak derivative of `f` on `Ω` in the direction `v`. Local integrability is
imposed separately: without it the Bochner integrals below could be junk values. -/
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

/-- Weak convergence in `W^{1,p}` for `p < ∞`, weak-* convergence for `p = ∞`: pairing of the
function and of its gradient with every element of `L^q`, `q` the conjugate exponent. -/
structure WeakTendstoW1p (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop where
  seq : ∀ n, MemW1p Ω p (un n) (gn n)
  lim : MemW1p Ω p u g
  fn : ∀ (q : ℝ≥0∞) [ENNReal.HolderConjugate p q] (ψ : E d → ℝ), MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * ψ x) atTop (𝓝 (∫ x in Ω, u x * ψ x))
  grad : ∀ (q : ℝ≥0∞) [ENNReal.HolderConjugate p q] (Ψ : E d → E d),
    MemLp Ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪gn n x, Ψ x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, Ψ x⟫))

/-! ## 2. The one external axiom -/

/-- Rellich–Kondrachov: `W^{1,1}(B) ↪ L¹(B)` is compact for a ball `B`.
(e.g. Evans, *PDE*, §5.7; Adams–Fournier, Thm. 6.3.) -/
axiom rellich_kondrachov_ball {d : ℕ} (x₀ : E d) {r : ℝ} (hr : 0 < r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hW : ∀ n, MemW1p (ball x₀ r) 1 (u n) (g n)) (M : ℝ≥0)
    (hM : ∀ n, eLpNorm (u n) 1 (volume.restrict (ball x₀ r)) +
      eLpNorm (g n) 1 (volume.restrict (ball x₀ r)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : E d → ℝ, MemLp f 1 (volume.restrict (ball x₀ r)) ∧
      Tendsto (fun n => eLpNorm (u (φ n) - f) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

/-! ## 3. Preliminaries -/

lemma continuous_aff (l : Aff d) : Continuous (aff l) := by
  unfold aff; fun_prop

lemma continuous_z (θ : Param d) : Continuous (z θ) := continuous_aff _

lemma isClosed_H (θ : Param d) : IsClosed (H θ) :=
  isClosed_eq (continuous_z θ) continuous_const

/-- Hyperplanes are Lebesgue-null. -/
lemma volume_H (θ : Param d) : volume (H θ) = 0 := by
  have hw : ‖(θ.1 : E d)‖ = 1 := by simp
  let S : AffineSubspace ℝ (E d) :=
    AffineSubspace.mk' (-θ.2 • (θ.1 : E d)) (LinearMap.ker (innerₛₗ ℝ (θ.1 : E d)))
  have hS : (S : Set (E d)) = H θ := by
    ext x
    simp [S, H, z, aff, Param.toAff, AffineSubspace.mem_mk', inner_add_right, inner_smul_right,
      hw, add_comm]
  rw [← hS]
  refine Measure.addHaar_affineSubspace volume S fun h => ?_
  have hmem : (-θ.2 + 1) • (θ.1 : E d) ∈ S := h ▸ AffineSubspace.mem_top ℝ (E d) _
  rw [← SetLike.mem_coe, hS] at hmem
  simp [H, z, aff, Param.toAff, inner_smul_right, hw] at hmem

/-- (2.2): on a bounded set an affine function costs at most one neuron (none if constant). -/
lemma affine_eq_neuron {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (l : Aff d) (hl : l.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, aff l x = a * relu (z θ x) + c := by
  obtain ⟨ρ, hρ⟩ := hΩ.exists_norm_le
  have hv : ‖l.1‖ ≠ 0 := norm_ne_zero_iff.2 hl
  refine ⟨‖l.1‖, (⟨‖l.1‖⁻¹ • l.1, by simp [norm_smul, hv]⟩, ρ), l.2 - ‖l.1‖ * ρ, fun x hx => ?_⟩
  have hz : z (d := d) (⟨‖l.1‖⁻¹ • l.1, by simp [norm_smul, hv]⟩, ρ) x
      = ‖l.1‖⁻¹ * ⟪l.1, x⟫ + ρ := by
    simp [z, aff, Param.toAff, real_inner_smul_left]
  have h0 : 0 ≤ ‖l.1‖⁻¹ * ⟪l.1, x⟫ + ρ := by
    have h1 : |⟪l.1, x⟫| ≤ ‖l.1‖ * ρ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hρ x hx) (norm_nonneg _))
    have h2 : -ρ ≤ ‖l.1‖⁻¹ * ⟪l.1, x⟫ := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith [(abs_le.1 h1).1]
    linarith
  rw [hz, relu, max_eq_left h0, aff]
  field_simp
  ring

/-- Lemma 2.1. No measurability hypothesis on `g` is needed: in this Mathlib version `eLpNorm`
of a non-measurable function is `∞`. -/
lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm (aff (ℓ n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l : Aff d, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict K] aff l := by
  sorry

/-- Lemma 2.2. Proof route avoiding surface measure: test with `ψ(x) χ(m z θ x)`, apply Fubini
in coordinates `x = y + t w`, `y ⊥ w`, and let `m → ∞`. -/
lemma lemma_2_2 (θ : Param d) (x₀ : E d) {r : ℝ} (hr : 0 < r) (hmeet : (H θ ∩ ball x₀ r).Nonempty)
    (q : Aff d) (hW : MemW11loc (ball x₀ r) (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-! ## 4. Sorting the neurons (Proposition 3.1) -/

/-- Replace `θ` by `-θ` when `s` is true. -/
def orient (s : Bool) (θ : Param d) : Param d := if s then -θ else θ

/-- The conclusion of Proposition 3.1 as data. -/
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

namespace Clustering

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
  (S : Clustering Ω a θ c)

/-- `θ_{i,n}` after passing to the subsequence and changing signs. -/
def θ' (n : ℕ) (i : Fin N) : Param d := orient (S.flip i) (θ (S.φ n) i)

/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, a (S.φ n) i * relu (z (S.θ' n i) x)

/-- `P_{k,n}`, (4.1) -/
def P (k : Fin S.L) (n : ℕ) : Aff d := ∑ i ∈ S.C k, a (S.φ n) i • (S.θ' n i).toAff

open Classical in
/-- The set `K`. -/
def active : Finset (Fin S.L) :=
  Finset.univ.filter fun k => (H (S.lim k) ∩ Ω).Nonempty

lemma mem_active {k : Fin S.L} : k ∈ S.active ↔ (H (S.lim k) ∩ Ω).Nonempty := by
  simp [active]

lemma aff_P (k : Fin S.L) (n : ℕ) (x : E d) :
    aff (S.P k n) x = ∑ i ∈ S.C k, a (S.φ n) i * z (S.θ' n i) x := by
  simp only [P, aff, z, Param.toAff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    sum_inner, real_inner_smul_left, smul_eq_mul, mul_add, Finset.sum_add_distrib]

end Clustering

theorem prop_3_1 {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩb : Bornology.IsBounded Ω) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    Nonempty (Clustering Ω a θ c) := by
  sorry

/-! ## 5. The affine function produced by a cluster (Proposition 4.1) -/

section
variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
  (S : Clustering Ω a θ c) {u : E d → ℝ}

/-- (4.2). -/
lemma local_jump_representation (hΩo : IsOpen Ω)
    (hconv : TendstoL1loc Ω (fun n => net (a n) (θ n) (c n)) u)
    (k : Fin S.L) (hk : k ∈ S.active) :
    ∃ (x₀ : E d) (r : ℝ), 0 < r ∧ closedBall x₀ r ⊆ Ω ∧ (H (S.lim k) ∩ ball x₀ r).Nonempty ∧
      ∃ m q : Aff d, Tendsto (S.P k) atTop (𝓝 q) ∧
        u =ᵐ[volume.restrict (ball x₀ r)]
          fun x => aff m x + if 0 < z (S.lim k) x then aff q x else 0 := by
  sorry

/-- Restrict to a smaller open set and subtract an affine function. -/
lemma MemW11loc.sub_aff {B : Set (E d)} (hu : MemW11loc Ω u) (hB : IsOpen B) (hBΩ : B ⊆ Ω)
    (m : Aff d) {f : E d → ℝ} (h : u =ᵐ[volume.restrict B] fun x => aff m x + f x) :
    MemW11loc B f := by
  sorry

/-- Proposition 4.1: `local_jump_representation` followed by `lemma_2_2`. -/
theorem prop_4_1 (hΩo : IsOpen Ω)
    (hconv : TendstoL1loc Ω (fun n => net (a n) (θ n) (c n)) u) (hu : MemW11loc Ω u)
    (k : Fin S.L) (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
  obtain ⟨x₀, r, hr, hsub, hmeet, m, q, hq, hrep⟩ := local_jump_representation S hΩo hconv k hk
  have hW : MemW11loc (ball x₀ r) (fun x => if 0 < z (S.lim k) x then aff q x else 0) :=
    hu.sub_aff isOpen_ball (ball_subset_closedBall.trans hsub) m hrep
  obtain ⟨A, rfl⟩ := lemma_2_2 (S.lim k) x₀ hr hmeet q hW
  exact ⟨A, hq⟩

/-! ## 6. Passage to the limit (Proposition 5.1) -/

/-- Replacement for (5.2): uniform convergence on compacts which **avoid the limit
hyperplane**. -/
lemma cluster_tendstoUniformlyOn (k : Fin S.L) (A : ℝ)
    (hP : Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)))
    {D : Set (E d)} (hD : IsCompact D) (hav : Disjoint D (H (S.lim k))) :
    TendstoUniformlyOn (S.v k) (fun x => A * relu (z (S.lim k) x)) atTop D := by
  obtain ⟨R, hR⟩ := hD.isBounded.exists_norm_le
  -- `z` is Lipschitz in the parameter, uniformly on `D`
  have hlip : ∀ l l' : Aff d, ∀ x ∈ D, |aff l x - aff l' x| ≤ (max R 0 + 1) * dist l l' := by
    intro l l' x hx
    have e : aff l x - aff l' x = ⟪l.1 - l'.1, x⟫ + (l.2 - l'.2) := by
      simp only [aff, inner_sub_left]; ring
    have h1 : ‖l.1 - l'.1‖ ≤ dist l l' := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have h2 : |l.2 - l'.2| ≤ dist l l' := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have h3 : |⟪l.1 - l'.1, x⟫| ≤ dist l l' * max R 0 :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul h1 ((hR x hx).trans (le_max_left _ _)) (norm_nonneg _) dist_nonneg)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have hC : 0 < max R 0 + 1 := by positivity
  -- `|z_k|` is bounded below on `D`
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ x ∈ D, δ ≤ |z (S.lim k) x| := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hD.exists_isMinOn h (continuous_z (S.lim k)).abs.continuousOn
    exact ⟨_, abs_pos.2 fun h0 => Set.disjoint_left.1 hav hx₀ h0, fun x hx => hmin hx⟩
  have htoAff : Continuous (Param.toAff (d := d)) := by
    unfold Param.toAff; fun_prop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hθ : ∀ᶠ n in atTop, ∀ i ∈ S.C k,
      dist (S.θ' n i).toAff (S.lim k).toAff < δ / (max R 0 + 1) := by
    rw [eventually_all_finset]
    intro i hi
    exact Metric.tendsto_nhds.1 ((htoAff.tendsto _).comp (S.tendsto k i hi)) _ (div_pos hδ hC)
  have hPn := Metric.tendsto_nhds.1 hP _ (div_pos hε hC)
  filter_upwards [hθ, hPn] with n hn hPn x hx
  have hclose : ∀ i ∈ S.C k, |z (S.θ' n i) x - z (S.lim k) x| < δ := by
    intro i hi
    refine (hlip _ _ x hx).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hC).1 (hn i hi)
  have hPx : |aff (S.P k n) x - A * z (S.lim k) x| < ε := by
    have e : aff (A • (S.lim k).toAff) x = A * z (S.lim k) x := by
      simp [z, aff, real_inner_smul_left, mul_add]
    rw [← e]
    refine (hlip _ _ x hx).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hC).1 hPn
  rw [dist_comm, Real.dist_eq]
  rcases le_total 0 (z (S.lim k) x) with hpos | hneg
  · have hz : δ ≤ z (S.lim k) x := by simpa [abs_of_nonneg hpos] using hδD x hx
    have hv : S.v k n x = aff (S.P k n) x := by
      rw [S.aff_P]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := (abs_lt.1 (hclose i hi)).1
      rw [relu, max_eq_left (by linarith)]
    rw [hv, relu, max_eq_left hpos]
    exact hPx
  · have hz : z (S.lim k) x ≤ -δ := by
      have := hδD x hx
      rw [abs_of_nonpos hneg] at this
      linarith
    have hv : S.v k n x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := (abs_lt.1 (hclose i hi)).2
      rw [relu, max_eq_right (by linarith), mul_zero]
    rw [hv, relu, max_eq_right hneg]
    simpa using hε

/-- Proposition 5.1. -/
theorem prop_5_1 (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hconv : TendstoL1loc Ω (fun n => net (a n) (θ n) (c n)) u) (hu : MemW11loc Ω u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ l : Aff d, Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => (∑ k ∈ S.active, A k * relu (z (S.lim k) x)) + aff l x := by
  classical
  -- `Ω` minus the active hyperplanes
  set U : Set (E d) := Ω \ ⋃ k ∈ S.active, H (S.lim k) with hU
  have hnull : volume (⋃ k ∈ S.active, H (S.lim k)) = 0 :=
    (measure_biUnion_null_iff S.active.countable_toSet).2 fun k _ => volume_H _
  have hUo : IsOpen U :=
    hΩo.sdiff (isClosed_biUnion_finset fun k _ => isClosed_H _)
  have hUne : U.Nonempty := by
    rw [hU, ← Set.ne_empty_iff_nonempty, Ne, Set.sdiff_eq_empty]
    intro h
    exact (hΩo.measure_pos volume hΩne).ne' (measure_mono_null h hnull)
  set F : E d → ℝ := fun x => ∑ k ∈ S.active, A k * relu (z (S.lim k) x) with hF
  have hFc : Continuous F := by
    unfold F relu
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_z _).max continuous_const)
  -- the key step: convergence of `ℓ n` in `L¹(D)` for compact `D ⊆ U`
  have key : ∀ D ⊆ U, IsCompact D →
      Tendsto (fun n => eLpNorm (aff (S.ℓ n) - (u - F)) 1 (volume.restrict D)) atTop (𝓝 0) := by
    -- `ℓ n = u_n - ∑ v_k`, then `TendstoL1loc`, `S.vanish` and `cluster_tendstoUniformlyOn`
    sorry
  have hrep : ∀ l : Aff d, Tendsto S.ℓ atTop (𝓝 l) → ∀ D ⊆ U, IsCompact D →
      (interior D).Nonempty → (u - F) =ᵐ[volume.restrict D] aff l := by
    intro l hl D hD hDc hDi
    obtain ⟨l', hl', he⟩ := lemma_2_1 hDc hDi S.ℓ (u - F) (key D hD hDc)
    rwa [tendsto_nhds_unique hl hl']
  -- existence of the limit, from one closed ball in `U`
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx₀)
  have hint : (interior (closedBall x₀ r)).Nonempty :=
    ⟨x₀, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds x₀ hr)⟩
  obtain ⟨l, hl, -⟩ := lemma_2_1 (isCompact_closedBall x₀ r) hint S.ℓ (u - F)
    (key _ hrU (isCompact_closedBall x₀ r))
  refine ⟨l, hl, ?_⟩
  -- identification a.e. on `U`, hence on `Ω`
  have hUae : ∀ᵐ x ∂(volume.restrict U), u x = F x + aff l x := by
    have : ∀ x ∈ U, ∃ t ∈ 𝓝[U] x,
        ∀ᵐ y ∂(volume.restrict t), u y = F y + aff l y := by
      intro x hx
      obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx)
      refine ⟨closedBall x s, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hs), ?_⟩
      have := hrep l hl _ hsU (isCompact_closedBall x s)
        ⟨x, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds x hs)⟩
      filter_upwards [this] with y hy
      simp only [Pi.sub_apply] at hy
      linarith
    choose! t ht hP using this
    obtain ⟨T, hTU, hTc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
    refine ae_restrict_of_ae_restrict_of_subset hcov ?_
    exact (ae_restrict_biUnion_iff t hTc _).2 fun x hx => hP x (hTU hx)
  have hae : U =ᵐ[volume] Ω := sdiff_null_ae_eq_self hnull
  rw [Measure.restrict_congr_set hae] at hUae
  exact hUae

end

/-! ## 7. The main theorem -/

/-- The neuron count: at most `N` kinks plus an affine function which is constant when all
`N` neurons are used by kinks. -/
lemma exists_net_of_kinks {ι : Type*} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    (K : Finset ι) (A : ι → ℝ) (θ : ι → Param d) (l : Aff d) (hcard : K.card ≤ N)
    (hfull : K.card = N → l.1 = 0) (hΘ : Nonempty (Fin N → Param d)) :
    ∃ (a' : Fin N → ℝ) (θ' : Fin N → Param d) (c' : ℝ), ∀ x ∈ Ω,
      (∑ k ∈ K, A k * relu (z (θ k) x)) + aff l x = net a' θ' c' x := by
  rcases hcard.eq_or_lt with h | h
  · have e : Fin N ≃ K := (K.equivFinOfCardEq h).symm
    refine ⟨fun i => A (e i), fun i => θ (e i), l.2, fun x _ => ?_⟩
    rw [net, ← Finset.sum_coe_sort K,
      ← Equiv.sum_comp e (fun k : K => A k * relu (z (θ k) x))]
    simp [aff, hfull h]
  · -- a parameter for the unused neurons
    obtain ⟨Θ⟩ := hΘ
    obtain ⟨p⟩ : Nonempty (Param d) := ⟨Θ ⟨0, by omega⟩⟩
    have haff : ∃ (a₀ : ℝ) (θ₀ : Param d) (c₀ : ℝ), ∀ x ∈ Ω,
        aff l x = a₀ * relu (z θ₀ x) + c₀ := by
      rcases eq_or_ne l.1 0 with hl | hl
      · exact ⟨0, p, l.2, fun x _ => by simp [aff, hl]⟩
      · exact affine_eq_neuron hΩ l hl
    obtain ⟨a₀, θ₀, c₀, h₀⟩ := haff
    obtain ⟨f⟩ : Nonempty (Option K ↪ Fin N) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h)
    set α : Option K → ℝ := fun o => o.elim a₀ fun k => A k with hα
    set β : Option K → Param d := fun o => o.elim θ₀ fun k => θ k with hβ
    refine ⟨Function.extend f α 0, Function.extend f β fun _ => p, c₀, fun x hx => ?_⟩
    have hsum : ∑ o, α o * relu (z (β o) x)
        = ∑ i, Function.extend f α 0 i * relu (z (Function.extend f β (fun _ => p) i) x) := by
      refine Fintype.sum_of_injective f f.injective _ _ (fun i hi => ?_) fun o => ?_
      · rw [Function.extend_apply' _ _ _ (by simpa using hi), Pi.zero_apply, zero_mul]
      · rw [f.injective.extend_apply, f.injective.extend_apply]
    rw [net, ← hsum, Fintype.sum_option, h₀ x hx, ← Finset.sum_coe_sort K]
    simp only [hα, hβ, Option.elim]
    ring


/-- Theorem 1.1, first statement. (`1 ≤ N` and boundedness of `Ω` are as in the paper;
`1 ≤ N` turns out not to be needed.) -/
theorem theorem_1_1 {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N)
    (u : E d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : MemW11loc Ω u) : u ∈ NN Ω N := by
  classical
  choose a θ c hae using hun
  -- replace `un` by the continuous representatives
  have hconv' : TendstoL1loc Ω (fun n => net (a n) (θ n) (c n)) u := by
    intro K hK hKc
    refine (hconv K hK hKc).congr fun n => eLpNorm_congr_ae ?_
    have e : un n =ᵐ[volume.restrict K] net (a n) (θ n) (c n) :=
      ae_restrict_of_ae_restrict_of_subset hK (hae n)
    exact e.sub EventuallyEq.rfl
  obtain ⟨S⟩ := prop_3_1 hΩo hΩc.isPreconnected hΩb a θ c
  have hA : ∀ k, ∃ A : ℝ, k ∈ S.active → Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
    intro k
    by_cases hk : k ∈ S.active
    · obtain ⟨A, h⟩ := prop_4_1 S hΩo hconv' hu k hk
      exact ⟨A, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA
  obtain ⟨l, hl, hrep⟩ := prop_5_1 S hΩo hΩc.nonempty hconv' hu A hA
  -- counting neurons
  have hcard : S.active.card ≤ N := by
    have hdis : (S.active : Set (Fin S.L)).PairwiseDisjoint S.C :=
      fun i _ j _ hij => S.C_disjoint hij
    calc S.active.card ≤ (S.active.biUnion S.C).card :=
          Finset.card_le_card_biUnion hdis fun k _ => S.C_nonempty k
      _ ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have width := exists_net_of_kinks hΩb S.active A S.lim l hcard (hΘ := ⟨θ 0⟩)
    (hfull := fun h => by
    have h0 : ∀ n, (S.ℓ n).1 = 0 := S.full S.active (fun k hk => S.mem_active.1 hk) h
    refine tendsto_nhds_unique (hl.fst_nhds) ?_
    simp [h0])
  obtain ⟨a', θ', c', h⟩ := width
  refine ⟨a', θ', c', hrep.trans ?_⟩
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx using h x hx

/-! ## 8. The second statement: weak and weak-* convergence -/

/-- Weak convergence in `W^{1,p}(Ω)` restricts to weak convergence in `W^{1,1}(B)`:
extend test functions from `L^∞(B)` by zero; they lie in `L^q(Ω)` since `Ω` is bounded. -/
lemma WeakTendstoW1p.restrict_ball {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {un gn u g} (h : WeakTendstoW1p Ω p un gn u g)
    {x₀ : E d} {r : ℝ} (hB : ball x₀ r ⊆ Ω) : WeakTendstoW1p (ball x₀ r) 1 un gn u g := by
  sorry

/-- Uses the axiom. Weakly convergent sequences are norm bounded (Banach–Steinhaus), so every
subsequence has an `L¹`-convergent sub-subsequence, whose limit is `u` by weak convergence. -/
lemma tendsto_L1_of_weakTendsto_W11 {x₀ : E d} {r : ℝ} (hr : 0 < r) {un gn u g}
    (h : WeakTendstoW1p (ball x₀ r) 1 un gn u g) :
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict (ball x₀ r))) atTop (𝓝 0) := by
  sorry

lemma tendstoL1loc_of_weakTendsto {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {un gn u g}
    (h : WeakTendstoW1p Ω p un gn u g) : TendstoL1loc Ω un u := by
  -- finitely many balls with closure in `Ω` cover `K`
  sorry

lemma MemW1p.memW11loc {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g} (h : MemW1p Ω p u g) : MemW11loc Ω u := by
  sorry

/-- Theorem 1.1, second statement. `p = ∞` is weak-* convergence. -/
theorem theorem_1_1_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {un gn u g}
    (hun : ∀ n, un n ∈ NN Ω N) (h : WeakTendstoW1p Ω p un gn u g) : u ∈ NN Ω N :=
  theorem_1_1 hΩo hΩc hΩb un hun u (tendstoL1loc_of_weakTendsto hΩo hΩb hp h)
    (h.lim.memW11loc hΩb hp)

/-! ## Counterexample to equation (5.2)

`d = 1`, three neurons in one cluster: `n^{3/2} (σ(x + 1/n) - 2σ(x) + σ(x - 1/n))`
(with `n + 1` in place of `n`). `P_n = 0`, the parameters converge to one hyperplane and the
networks tend to `0` in `L¹`, but their value at `0` is `√(n+1)`. -/
namespace Counterexample

def e : sphere (0 : E 1) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

def h (n : ℕ) : ℝ := 1 / (n + 1)

def M (n : ℕ) : ℝ := (n + 1) * √(n + 1)

def a (n : ℕ) : Fin 3 → ℝ := ![M n, -2 * M n, M n]

def θ (n : ℕ) : Fin 3 → Param 1 := ![(e, h n), (e, 0), (e, -h n)]

def vn (n : ℕ) : E 1 → ℝ := net (a n) (θ n) 0

lemma P_eq_zero (n : ℕ) : ∑ i, a n i • (θ n i).toAff = 0 := by
  refine Prod.ext ?_ ?_
  · simp only [Fin.sum_univ_three, a, θ, Param.toAff, Prod.fst_add, Prod.smul_fst,
      Matrix.cons_val, Prod.fst_zero, ← add_smul]
    rw [show M n + -2 * M n + M n = 0 by ring, zero_smul]
  · simp [Fin.sum_univ_three, a, θ, Param.toAff]

lemma tendsto_h : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_θ (i : Fin 3) : Tendsto (fun n => θ n i) atTop (𝓝 (e, 0)) := by
  fin_cases i <;> simp only [θ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact tendsto_const_nhds.prodMk_nhds tendsto_h
  · exact tendsto_const_nhds
  · simpa using tendsto_const_nhds.prodMk_nhds tendsto_h.neg

lemma z_e (b : ℝ) (x : E 1) : z (e, b) x = x 0 + b := by
  simp [z, aff, Param.toAff, e, EuclideanSpace.inner_single_left]

lemma vn_eq (n : ℕ) (x : E 1) :
    vn n x = M n * (relu (x 0 + h n) - 2 * relu (x 0) + relu (x 0 - h n)) := by
  simp only [vn, net, Fin.sum_univ_three, a, θ, Matrix.cons_val, z_e, add_zero,
    ← sub_eq_add_neg]
  ring

lemma vn_zero (n : ℕ) : vn n 0 = √(n + 1) := by
  have hh : 0 ≤ h n := by unfold h; positivity
  have e1 : relu (h n) = h n := max_eq_left hh
  have e2 : relu (-h n) = 0 := max_eq_right (neg_nonpos.2 hh)
  have e3 : relu 0 = 0 := max_self 0
  simp only [vn_eq, PiLp.zero_apply, zero_add, zero_sub, e1, e2, e3, mul_zero, sub_zero,
    add_zero]
  unfold M h
  field_simp

lemma abs_vn_le (n : ℕ) (x : E 1) :
    ‖vn n x‖ ≤ ‖(closedBall (0 : E 1) (h n)).indicator (fun _ => √(n + 1)) x‖ := by
  have hh : 0 ≤ h n := by unfold h; positivity
  have hM : 0 ≤ M n := by unfold M; positivity
  have hMh : M n * h n = √(n + 1) := by unfold M h; field_simp
  have hx : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  set t := x 0 with ht
  have tent : 0 ≤ relu (t + h n) - 2 * relu t + relu (t - h n) ∧
      relu (t + h n) - 2 * relu t + relu (t - h n) ≤ max (h n - |t|) 0 := by
    unfold relu
    rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases max_cases (t + h n) 0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases max_cases t 0 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases max_cases (t - h n) 0 with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rcases max_cases (h n - |t|) 0 with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
    constructor <;> linarith
  rw [vn_eq, ← ht, Real.norm_of_nonneg (mul_nonneg hM tent.1)]
  by_cases hmem : x ∈ closedBall (0 : E 1) (h n)
  · rw [indicator_of_mem hmem, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hMh]
    exact mul_le_mul_of_nonneg_left (tent.2.trans (max_le (by linarith [abs_nonneg t]) hh)) hM
  · have : h n < |t| := by simpa [hx] using hmem
    have h0 : relu (t + h n) - 2 * relu t + relu (t - h n) = 0 :=
      le_antisymm (tent.2.trans (max_le (by linarith) le_rfl)) tent.1
    simp [h0, indicator_of_notMem hmem]

/-- `v_n → 0` in `L¹` (even on all of `ℝ`). -/
lemma tendsto_L1 : Tendsto (fun n => eLpNorm (vn n) 1 volume) atTop (𝓝 0) := by
  set V := volume (ball (0 : E 1) 1) with hV
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  have bound : ∀ n, eLpNorm (vn n) 1 volume ≤ ENNReal.ofReal (√(n + 1) * h n) * V := by
    intro n
    have hh : 0 ≤ h n := by unfold h; positivity
    have hcont : Continuous (vn n) := by
      rw [show vn n = _ from funext (vn_eq n)]; unfold relu; fun_prop
    refine (eLpNorm_mono hcont.aestronglyMeasurable (abs_vn_le n)).trans ?_
    rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
      Measure.addHaar_closedBall _ _ hh, finrank_euclideanSpace_fin, pow_one,
      Real.eNorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_one, div_one, ENNReal.rpow_one,
      ← hV, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have lim : Tendsto (fun n : ℕ => √(n + 1) * h n) atTop (𝓝 0) := by
    have e1 : (fun n : ℕ => √(n + 1) * h n) = fun n => √(h n) := by
      funext n
      unfold h
      rw [mul_one_div, Real.sqrt_div_self, Real.sqrt_div' _ (by positivity), Real.sqrt_one,
        one_div]
    rw [e1]
    simpa using tendsto_h.sqrt
  have : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n + 1) * h n) * V) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal lim) (Or.inr hVtop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
    bound

/-- So (5.2) fails: here `A_k = 0`, but the convergence is not uniform on a compact
neighbourhood of the kink inside `Ω = (-1, 1)`. -/
theorem not_uniform : ¬TendstoUniformlyOn vn (fun _ => 0) atTop (closedBall 0 (1 / 2)) := by
  intro H
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 H 1 one_pos).exists
  have := hn 0 (by simp)
  rw [vn_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  exact this.not_ge (Real.one_le_sqrt.2 (by simp))

end Counterexample

end

end ShallowReLU

#print axioms ShallowReLU.Counterexample.not_uniform
#print axioms ShallowReLU.Counterexample.tendsto_L1
#print axioms ShallowReLU.cluster_tendstoUniformlyOn
#print axioms ShallowReLU.theorem_1_1_weak
#print axioms ShallowReLU.exists_net_of_kinks
