/-
Skeleton for Theorem 1.1 of "Weak closedness of shallow ReLU networks of fixed
width in Sobolev spaces".

`sorry` marks work still to be done.  Section 5 is proved (from the earlier
statements) by a route that differs from the paper, because the paper's claim
(5.2) is false: see `hat_not_tendstoUniformlyOn` at the end of the file.
-/
import Mathlib

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ReluClosed

variable {d N : ℕ}

/-! ## 1. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def σ (t : ℝ) : ℝ := max t 0

/-- A normalised neuron parameter `θ = (w, b)` with `‖w‖ = 1`.  Negation `-θ`
on the sphere factor and on `ℝ` is inherited from Mathlib. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- Coefficients `(v, q)` of an affine function; this is the space `𝒜`, with the
product topology giving "coefficientwise convergence". -/
abbrev Aff (d : ℕ) := E d × ℝ

def aff (m : Aff d) (x : E d) : ℝ := ⟪m.1, x⟫ + m.2

/-- The coefficients of `z_θ`. -/
def coeff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def z (θ : Param d) (x : E d) : ℝ := aff (coeff θ) x

/-- The hyperplane `H_θ`. -/
def H (θ : Param d) : Set (E d) := {x | z θ x = 0}

/-- The network (1.1). -/
def network (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * σ (z (θ i) x) + c

/-- `𝒩_N` on `Ω`: functions a.e. equal on `Ω` to a network with `N` neurons. -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
    u =ᵐ[volume.restrict Ω] network a θ c}

/-- Convergence in `L¹_loc(Ω)`.  `eLpNorm` avoids the junk value `0` that the
Bochner integral takes on non-integrable functions. -/
def TendstoL1Loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `g` is the weak derivative of `f` on `Ω` in the direction `v`. -/
structure HasWeakDirDeriv (Ω : Set (E d)) (v : E d) (f g : E d → ℝ) : Prop where
  locInt : LocallyIntegrableOn f Ω
  locInt_deriv : LocallyIntegrableOn g Ω
  integral_eq : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, g x * φ x

/-- The `j`-th basis vector. -/
def e (j : Fin d) : E d := EuclideanSpace.single j 1

/-- `f ∈ W^{1,1}_loc(Ω)`. -/
structure MemW11Loc (Ω : Set (E d)) (f : E d → ℝ) : Prop where
  locInt : LocallyIntegrableOn f Ω
  deriv : ∀ j, ∃ g, HasWeakDirDeriv Ω (e j) f g

/-- `f ∈ W^{1,p}(Ω)`. -/
structure MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) : Prop where
  memLp : MemLp f p (volume.restrict Ω)
  deriv : ∀ j, ∃ g, MemLp g p (volume.restrict Ω) ∧ HasWeakDirDeriv Ω (e j) f g

/-- Weak convergence in `L^p(Ω)` (weak-∗ if `p = ∞`): test against `L^q`,
where `q` is the conjugate exponent. -/
def WeakTendstoLp (Ω : Set (E d)) (p q : ℝ≥0∞) (fn : ℕ → E d → ℝ)
    (f : E d → ℝ) : Prop :=
  (∀ n, MemLp (fn n) p (volume.restrict Ω)) ∧ MemLp f p (volume.restrict Ω) ∧
    ∀ h, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, fn n x * h x) atTop (𝓝 (∫ x in Ω, f x * h x))

/-- Weak (`p < ∞`) or weak-∗ (`p = ∞`) convergence in `W^{1,p}(Ω)`: the
function and every first derivative converge in that sense. -/
structure WeakTendstoW1p (Ω : Set (E d)) (p q : ℝ≥0∞) (un : ℕ → E d → ℝ)
    (u : E d → ℝ) : Prop where
  fn : WeakTendstoLp Ω p q un u
  deriv : ∀ j, ∃ (gn : ℕ → E d → ℝ) (g : E d → ℝ),
    (∀ n, HasWeakDirDeriv Ω (e j) (un n) (gn n)) ∧
    HasWeakDirDeriv Ω (e j) u g ∧ WeakTendstoLp Ω p q gn g

/-! ## 2. The one external axiom -/

/-- Rellich–Kondrachov on a ball, `W^{1,1}(B) ⊂⊂ L¹(B)`, in sequential form.
Standard (e.g. Evans, *PDE*, §5.7); not in Mathlib. -/
axiom rellich_kondrachov_ball {d : ℕ} (c : E d) {r : ℝ} (hr : 0 < r)
    (un : ℕ → E d → ℝ) (gn : Fin d → ℕ → E d → ℝ) (M : ℝ≥0)
    (hderiv : ∀ j n, HasWeakDirDeriv (ball c r) (e j) (un n) (gn j n))
    (hbound : ∀ n, eLpNorm (un n) 1 (volume.restrict (ball c r))
      + ∑ j, eLpNorm (gn j n) 1 (volume.restrict (ball c r)) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧
      MemLp v 1 (volume.restrict (ball c r)) ∧
      Tendsto (fun n => eLpNorm (un (φ n) - v) 1 (volume.restrict (ball c r)))
        atTop (𝓝 0)

/-! ## 3. Preliminaries (paper §2) -/

lemma continuous_aff (m : Aff d) : Continuous (aff m) :=
  (continuous_const.inner continuous_id).add continuous_const

lemma continuous_z (θ : Param d) : Continuous (z θ) := continuous_aff _

lemma isClosed_H (θ : Param d) : IsClosed (H θ) :=
  isClosed_eq (continuous_z θ) continuous_const

lemma tendsto_aff {ι : Type*} {l : Filter ι} {m : ι → Aff d} {y : ι → E d}
    {m₀ : Aff d} {y₀ : E d} (hm : Tendsto m l (𝓝 m₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => aff (m n) (y n)) l (𝓝 (aff m₀ y₀)) :=
  (hm.fst_nhds.inner hy).add hm.snd_nhds

lemma tendsto_coeff {ι : Type*} {l : Filter ι} {θ : ι → Param d} {θ₀ : Param d}
    (h : Tendsto θ l (𝓝 θ₀)) : Tendsto (fun n => coeff (θ n)) l (𝓝 (coeff θ₀)) :=
  ((continuous_subtypeVal.tendsto _).comp h.fst_nhds).prodMk_nhds h.snd_nhds

lemma tendsto_z {ι : Type*} {l : Filter ι} {θ : ι → Param d} {y : ι → E d}
    {θ₀ : Param d} {y₀ : E d} (h : Tendsto θ l (𝓝 θ₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => z (θ n) (y n)) l (𝓝 (z θ₀ y₀)) :=
  tendsto_aff (tendsto_coeff h) hy

/-- `a σ(z_θ) = a σ(z_{-θ}) + a z_θ`, equation (2.1). -/
lemma sigma_flip (θ : Param d) (x : E d) : σ (z θ x) = σ (z (-θ) x) + z θ x := by
  have h : z (-θ) x = - z θ x := by
    simp [z, aff, coeff, inner_neg_left]; ring
  rw [h]; simp only [σ]
  rcases le_total (z θ x) 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]; ring
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]; ring

/-- Two hyperplanes coincide iff the parameters agree up to sign. -/
lemma H_eq_iff (θ θ' : Param d) : H θ = H θ' ↔ θ' = θ ∨ θ' = -θ := by
  sorry

/-- Hyperplanes are Lebesgue-null.  (From `Measure.addHaar_affineSubspace`.) -/
lemma volume_H (θ : Param d) : volume (H θ) = 0 := by
  sorry

/-- (2.2): on a bounded set an affine function is one neuron plus a constant
(`d ≥ 1` is needed to have a unit vector when the linear part vanishes). -/
lemma aff_eq_neuron [NeZero d] {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    (m : Aff d) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, aff m x = a * σ (z θ x) + c := by
  sorry

/-- Lemma 2.1. -/
lemma aff_tendsto_of_L1 {K : Set (E d)} (hK : IsCompact K)
    (hint : (interior K).Nonempty) (l : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm (aff (l n) - g) 1 (volume.restrict K))
      atTop (𝓝 0)) :
    ∃ m : Aff d, Tendsto l atTop (𝓝 m) ∧ g =ᵐ[volume.restrict K] aff m := by
  sorry

/-- Lemma 2.2: a Sobolev function cannot jump across a hyperplane. -/
lemma eq_smul_of_indicator_memW11 (θ : Param d) (c : E d) {r : ℝ} (hr : 0 < r)
    (hmeet : (H θ ∩ ball c r).Nonempty) (q : Aff d)
    (h : MemW1p (ball c r) 1 ({x | 0 < z θ x}.indicator (aff q))) :
    ∃ A : ℝ, q = A • coeff θ := by
  sorry

/-! ## 4. Sorting the neurons (paper §3) -/

/-- The data and conclusions of Proposition 3.1.  `κ i = some k` means neuron
`i` lies in the cluster `C_k`; `κ i = none` means it was absorbed into `ℓ_n`.
`φ` is the subsequence and `θ' n i` the sign-corrected parameter. -/
structure Sorting (Ω : Set (E d)) (a : ℕ → Fin N → ℝ)
    (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  κ : Fin N → Option (Fin L)
  cluster_nonempty : ∀ k, ∃ i, κ i = some k
  lim : Fin L → Param d
  lim_distinct : Pairwise fun k k' => H (lim k) ≠ H (lim k')
  θ' : ℕ → Fin N → Param d
  sign : ∀ n i, θ' n i = θ (φ n) i ∨ θ' n i = -θ (φ n) i
  tendsto_θ' : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (lim k))
  ℓ : ℕ → Aff d
  /-- equation (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, network (a (φ n)) (θ (φ n)) (c (φ n)) x =
    (∑ k, ∑ i with κ i = some k, a (φ n) i * σ (z (θ' n i) x)) + aff (ℓ n) x
  /-- 3.1 (i) -/
  vanish : ∀ k, ¬ (H (lim k) ∩ Ω).Nonempty → ∀ D ⊆ Ω, IsCompact D →
    ∀ᶠ n in atTop, ∀ x ∈ D, ∀ i, κ i = some k → σ (z (θ' n i) x) = 0
  /-- 3.1 (ii) -/
  const : Nat.card {k // (H (lim k) ∩ Ω).Nonempty} = N → ∀ n, (ℓ n).1 = 0

namespace Sorting

variable {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d}
  {c : ℕ → ℝ} (S : Sorting Ω a θ c)

/-- `v_{k,n}`. -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i with S.κ i = some k, a (S.φ n) i * σ (z (S.θ' n i) x)

/-- `P_{k,n}`, equation (4.1). -/
def P (k : Fin S.L) (n : ℕ) : Aff d :=
  ∑ i with S.κ i = some k, a (S.φ n) i • coeff (S.θ' n i)

/-- The index set `𝒦`. -/
def meets (k : Fin S.L) : Prop := (H (S.lim k) ∩ Ω).Nonempty

end Sorting

/-- Proposition 3.1. -/
theorem exists_sorting {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (a : ℕ → Fin N → ℝ)
    (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) : Nonempty (Sorting Ω a θ c) := by
  sorry

/-! ## 5. The affine function produced by a cluster (paper §4) -/

/-- Off its limiting hyperplane a cluster is eventually affine, on a whole
neighbourhood: it equals `P_{k,n}` on the positive side and `0` on the negative
side.  (Used in the proofs of 4.1 and 5.1.) -/
lemma Sorting.eventually_v_eq {Ω : Set (E d)} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ} (S : Sorting Ω a θ c)
    (k : Fin S.L) {x : E d} (hx : x ∉ H (S.lim k)) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r,
      S.v k n y = if 0 < z (S.lim k) x then aff (S.P k n) y else 0 := by
  have key : ∀ i, S.κ i = some k → ∀ᶠ p : ℕ × E d in atTop ×ˢ 𝓝 x,
      (0 < z (S.lim k) x → 0 < z (S.θ' p.1 i) p.2) ∧
      (z (S.lim k) x < 0 → z (S.θ' p.1 i) p.2 < 0) := by
    intro i hi
    have ht : Tendsto (fun p : ℕ × E d => z (S.θ' p.1 i) p.2) (atTop ×ˢ 𝓝 x)
        (𝓝 (z (S.lim k) x)) :=
      tendsto_z ((S.tendsto_θ' i k hi).comp tendsto_fst) tendsto_snd
    refine Eventually.and ?_ ?_
    · by_cases h : 0 < z (S.lim k) x
      · exact (ht.eventually_const_lt h).mono fun p hp _ => hp
      · exact Eventually.of_forall fun p hp => absurd hp h
    · by_cases h : z (S.lim k) x < 0
      · exact (ht.eventually_lt_const h).mono fun p hp _ => hp
      · exact Eventually.of_forall fun p hp => absurd hp h
  have all : ∀ᶠ p : ℕ × E d in atTop ×ˢ 𝓝 x, ∀ i, S.κ i = some k →
      (0 < z (S.lim k) x → 0 < z (S.θ' p.1 i) p.2) ∧
      (z (S.lim k) x < 0 → z (S.θ' p.1 i) p.2 < 0) := by
    rw [eventually_all]
    intro i
    by_cases hi : S.κ i = some k
    · exact (key i hi).mono fun p hp _ => hp
    · exact Eventually.of_forall fun p h => absurd h hi
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 all
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  refine ⟨r, hr, hpa.mono fun n hn y hy => ?_⟩
  have hs := h hn (hball y hy)
  have hne : z (S.lim k) x ≠ 0 := hx
  split_ifs with hpos
  · have : aff (S.P k n) y
        = ∑ i with S.κ i = some k, a (S.φ n) i * z (S.θ' n i) y := by
      simp only [Sorting.P, z, aff, Prod.fst_sum, Prod.snd_sum, sum_inner,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [coeff, real_inner_smul_left]; ring
    rw [this]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (hs i (Finset.mem_filter.1 hi).2).1 hpos
    rw [σ, max_eq_left this.le]
  · have hneg : z (S.lim k) x < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (hs i (Finset.mem_filter.1 hi).2).2 hneg
    rw [σ, max_eq_right this.le, mul_zero]

/-- A point of `H_k ∩ Ω` on no other limiting hyperplane, with a ball around it
(first paragraph of the proof of 4.1). -/
lemma Sorting.exists_generic_ball {Ω : Set (E d)} {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ} (S : Sorting Ω a θ c) (hΩ : IsOpen Ω)
    (k : Fin S.L) (hk : S.meets k) :
    ∃ x₀ ∈ H (S.lim k), ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (H (S.lim j)) := by
  sorry

/-- Proposition 4.1. -/
theorem tendsto_P {Ω : Set (E d)} (hΩo : IsOpen Ω) {a : ℕ → Fin N → ℝ}
    {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ} (S : Sorting Ω a θ c)
    {u : E d → ℝ} (hu : MemW11Loc Ω u)
    (hconv : TendstoL1Loc Ω (fun n => network (a n) (θ n) (c n)) u)
    (k : Fin S.L) (hk : S.meets k) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • coeff (S.lim k))) := by
  sorry

/-! ## 6. Proof of the main theorem (paper §5, repaired) -/

open Classical in
/-- The limit of cluster `k` (zero if its hyperplane misses `Ω`). -/
def clusterLim {L : ℕ} (lim : Fin L → Param d) (Ω : Set (E d)) (A : Fin L → ℝ)
    (x : E d) : ℝ :=
  ∑ k, if (H (lim k) ∩ Ω).Nonempty then A k * σ (z (lim k) x) else 0

/-- Replacement for (5.2): near every point of `Ω` off the limiting
hyperplanes, `∑ₖ v_{k,n}` converges uniformly to `∑_{k∈𝒦} A_k σ(z_k)`. -/
lemma tendstoUniformlyOn_sum_v {Ω : Set (E d)} (hΩo : IsOpen Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
    (S : Sorting Ω a θ c) (A : Fin S.L → ℝ)
    (hA : ∀ k, S.meets k → Tendsto (S.P k) atTop (𝓝 (A k • coeff (S.lim k))))
    {x : E d} (hx : x ∈ Ω) (hgen : ∀ k, x ∉ H (S.lim k)) :
    ∃ r > 0, closedBall x r ⊆ Ω ∧
      TendstoUniformlyOn (fun n y => ∑ k, S.v k n y) (clusterLim S.lim Ω A)
        atTop (closedBall x r) := by
  classical
  -- one cluster at a time
  have one : ∀ k, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      TendstoUniformlyOn (fun n => S.v k n)
        (fun y => if (H (S.lim k) ∩ Ω).Nonempty then A k * σ (z (S.lim k) y) else 0)
        atTop (closedBall x r) ∧ closedBall x r ⊆ Ω := by
    intro k
    obtain ⟨r₀, hr₀, hv⟩ := S.eventually_v_eq k (hgen k)
    obtain ⟨r₁, hr₁, hΩ₁⟩ := Metric.isOpen_iff.1 hΩo x hx
    -- `z_k` keeps its sign near `x`
    have hsign : ∀ᶠ y in 𝓝 x, (0 < z (S.lim k) x → 0 < z (S.lim k) y) ∧
        (z (S.lim k) x < 0 → z (S.lim k) y < 0) := by
      have ht := (continuous_z (S.lim k)).tendsto x
      refine Eventually.and ?_ ?_
      · by_cases h : 0 < z (S.lim k) x
        · exact (ht.eventually_const_lt h).mono fun p hp _ => hp
        · exact Eventually.of_forall fun p hp => absurd hp h
      · by_cases h : z (S.lim k) x < 0
        · exact (ht.eventually_lt_const h).mono fun p hp _ => hp
        · exact Eventually.of_forall fun p hp => absurd hp h
    obtain ⟨r₂, hr₂, hs⟩ := Metric.eventually_nhds_iff_ball.1 hsign
    have hmin : 0 < min r₀ (min r₁ r₂) := lt_min hr₀ (lt_min hr₁ hr₂)
    filter_upwards [Ioo_mem_nhdsGT hmin] with r hr
    have h0 : closedBall x r ⊆ ball x r₀ :=
      closedBall_subset_ball (hr.2.trans_le (min_le_left _ _))
    have h1 : closedBall x r ⊆ ball x r₁ := closedBall_subset_ball
      (hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : closedBall x r ⊆ ball x r₂ := closedBall_subset_ball
      (hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hD : closedBall x r ⊆ Ω := h1.trans hΩ₁
    refine ⟨?_, hD⟩
    by_cases hk : (H (S.lim k) ∩ Ω).Nonempty
    · simp only [ite_eq_left hk]
      by_cases hpos : 0 < z (S.lim k) x
      · have haff : TendstoUniformlyOn (fun n y => aff (S.P k n) y)
            (aff (A k • coeff (S.lim k))) atTop (closedBall x r) := by
          rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
            (isCompact_closedBall x r), tendstoLocallyUniformlyOn_iff_forall_tendsto]
          intro y _
          have hy : Tendsto (fun p : ℕ × E d => p.2)
              (atTop ×ˢ 𝓝[closedBall x r] y) (𝓝 y) :=
            tendsto_snd.mono_right nhdsWithin_le_nhds
          have h1 := tendsto_aff (l := atTop ×ˢ 𝓝[closedBall x r] y)
            (tendsto_const_nhds (x := A k • coeff (S.lim k))) hy
          have h2 := tendsto_aff ((hA k hk).comp
            (tendsto_fst (g := 𝓝[closedBall x r] y))) hy
          exact (h1.prodMk_nhds h2).mono_right (nhds_le_uniformity _)
        refine (haff.congr ?_).congr_right ?_
        · filter_upwards [hv] with n hn y hy
          rw [hn y (h0 hy), ite_eq_left hpos]
        · intro y hy
          have hy0 := (hs y (h2 hy)).1 hpos
          have e1 : aff (A k • coeff (S.lim k)) y = A k * z (S.lim k) y := by
            simp [z, aff, real_inner_smul_left]; ring
          have e2 : σ (z (S.lim k) y) = z (S.lim k) y := max_eq_left hy0.le
          change aff (A k • coeff (S.lim k)) y = A k * σ (z (S.lim k) y)
          rw [e1, e2]
      · have hneg : z (S.lim k) x < 0 :=
          lt_of_le_of_ne (not_lt.1 hpos) (hgen k)
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [hv] with n hn y hy
        have hy0 := (hs y (h2 hy)).2 hneg
        rw [hn y (h0 hy), ite_eq_right hpos, σ, max_eq_right hy0.le]
        simpa using hε
    · simp only [ite_eq_right hk]
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [S.vanish k hk _ hD (isCompact_closedBall x r)] with n hn y hy
      have : S.v k n y = 0 := Finset.sum_eq_zero fun i hi => by
        rw [hn y hy i (Finset.mem_filter.1 hi).2, mul_zero]
      simpa [this] using hε
  -- combine the finitely many clusters
  have hall := (eventually_all.2 one).and
    ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (show ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ Ω from by
        obtain ⟨r₁, hr₁, hΩ₁⟩ := Metric.isOpen_iff.1 hΩo x hx
        filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
        exact (closedBall_subset_ball hr.2).trans hΩ₁))
  obtain ⟨r, hr, hr0, hrΩ⟩ := hall.exists
  refine ⟨r, hr0, hrΩ, ?_⟩
  have key : ∀ s : Finset (Fin S.L), TendstoUniformlyOn
      (fun n y => ∑ k ∈ s, S.v k n y)
      (fun y => ∑ k ∈ s,
        if (H (S.lim k) ∩ Ω).Nonempty then A k * σ (z (S.lim k) y) else 0)
      atTop (closedBall x r) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun n y _ => by simpa using hε
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hr j).1.add ih
  exact key Finset.univ

/-- Proposition 5.1. -/
theorem tendsto_ℓ_and_limit {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param d} {c : ℕ → ℝ}
    (S : Sorting Ω a θ c) {u : E d → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1Loc Ω (fun n => network (a n) (θ n) (c n)) u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k, S.meets k → Tendsto (S.P k) atTop (𝓝 (A k • coeff (S.lim k)))) :
    ∃ ℓ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x => clusterLim S.lim Ω A x + aff ℓ x := by
  set G : Set (E d) := Ω \ ⋃ k, H (S.lim k) with hG
  have hnull : volume (⋃ k, H (S.lim k)) = 0 :=
    measure_iUnion_null fun k => volume_H _
  have hGo : IsOpen G :=
    hΩo.sdiff (isClosed_iUnion_of_finite fun k => isClosed_H _)
  have hGne : G.Nonempty := by
    by_contra h
    have hsub : Ω ⊆ ⋃ k, H (S.lim k) :=
      sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h)
    exact (hΩo.measure_pos volume hΩne).ne' (measure_mono_null hsub hnull)
  have hcont : Continuous (clusterLim S.lim Ω A) := by
    unfold clusterLim σ
    refine continuous_finsetSum _ fun k _ => ?_
    split_ifs
    · exact continuous_const.mul ((continuous_z _).max continuous_const)
    · exact continuous_const
  -- on a small ball around a generic point, `ℓ_n → u - ∑ A_k σ(z_k)` in `L¹`
  have local_L1 : ∀ x ∈ G, ∃ r > 0, Tendsto (fun n => eLpNorm
      (aff (S.ℓ n) - (u - clusterLim S.lim Ω A)) 1
      (volume.restrict (closedBall x r))) atTop (𝓝 0) := by
    intro x hx
    obtain ⟨r, hr, hsub, hunif⟩ := tendstoUniformlyOn_sum_v hΩo S A hA hx.1
      (fun k hk => hx.2 (mem_iUnion.2 ⟨k, hk⟩))
    refine ⟨r, hr, ?_⟩
    set μ := volume.restrict (closedBall x r) with hμ
    have : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall x r).measure_lt_top.ne
    have h1 : Tendsto (fun n => eLpNorm
        (network (a (S.φ n)) (θ (S.φ n)) (c (S.φ n)) - u) 1 μ) atTop (𝓝 0) :=
      (hconv _ hsub (isCompact_closedBall x r)).comp S.φ_mono.tendsto_atTop
    have h2 : Tendsto (fun n => eLpNorm
        ((fun y => ∑ k, S.v k n y) - clusterLim S.lim Ω A) 1 μ) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ μ univ * ENNReal.ofReal δ ≤ ε := by
        have ht : Tendsto (fun δ : ℝ => μ univ * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
          have := ENNReal.Tendsto.const_mul (a := μ univ)
            (ENNReal.tendsto_ofReal (tendsto_id.mono_left
              (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))))
            (Or.inr (measure_ne_top μ univ))
          simpa using this
        obtain ⟨δ, h, hδ⟩ := ((ht.eventually (ge_mem_nhds hε)).and
          self_mem_nhdsWithin).exists
        exact ⟨δ, hδ, h⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ] with n hn
      have hm : AEStronglyMeasurable
          ((fun y => ∑ k, S.v k n y) - clusterLim S.lim Ω A) μ := by
        refine (Continuous.sub ?_ hcont).aestronglyMeasurable
        unfold Sorting.v σ
        exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_z _).max continuous_const)
      refine le_trans (eLpNorm_le_of_ae_bound (C := δ) hm ?_) (by simpa using hδε)
      refine (ae_restrict_iff' measurableSet_closedBall).2
        (Eventually.of_forall fun y hy => ?_)
      have := hn y hy
      rw [dist_comm, dist_eq_norm] at this
      exact this.le
    have hum : AEStronglyMeasurable u μ :=
      (hu.integrableOn_compact_subset hsub
        (isCompact_closedBall x r)).aestronglyMeasurable
    have hnm : ∀ n, AEStronglyMeasurable (network (a n) (θ n) (c n)) μ := by
      intro n
      refine Continuous.aestronglyMeasurable ?_
      unfold network σ
      exact (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_z _).max continuous_const)).add
        continuous_const
    have h12 := h1.add h2
    rw [add_zero] at h12
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12
      (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_sub_le le_rfl)
    refine (ae_restrict_iff' measurableSet_closedBall).2
      (Eventually.of_forall fun y hy => ?_)
    have := S.decomp n y (hsub hy)
    simp only [Pi.sub_apply, this, Sorting.v]
    ring
  obtain ⟨x₀, hx₀⟩ := hGne
  obtain ⟨r₀, hr₀, h₀⟩ := local_L1 x₀ hx₀
  obtain ⟨ℓ, hℓ, -⟩ := aff_tendsto_of_L1 (isCompact_closedBall x₀ r₀)
    (by
      refine ⟨x₀, ?_⟩
      exact interior_mono ball_subset_closedBall
        (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr₀)) S.ℓ _ h₀
  refine ⟨ℓ, hℓ, ?_⟩
  have hae : ∀ᵐ x ∂volume.restrict G,
      u x = clusterLim S.lim Ω A x + aff ℓ x := by
    rw [ae_restrict_iff' hGo.measurableSet]
    have : ∀ x ∈ G, ∃ t ∈ 𝓝[G] x, ∀ᵐ y ∂volume, y ∈ t →
        u y = clusterLim S.lim Ω A y + aff ℓ y := by
      intro x hx
      obtain ⟨r, hr, h⟩ := local_L1 x hx
      obtain ⟨m, hm, hae⟩ := aff_tendsto_of_L1 (isCompact_closedBall x r)
        (by
          refine ⟨x, ?_⟩
          exact interior_mono ball_subset_closedBall
            (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)) S.ℓ _ h
      obtain rfl : m = ℓ := tendsto_nhds_unique hm hℓ
      refine ⟨closedBall x r,
        mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), ?_⟩
      exact (ae_restrict_iff' measurableSet_closedBall).1 hae |>.mono
        fun y hy hmem => by
          have := hy hmem
          simp only [Pi.sub_apply] at this
          linarith
    -- second countability: countably many such balls cover `G`
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxG : x ∈ G := by
      by_contra h; exact hx fun h' => absurd h' h
    obtain ⟨t, ht, hta⟩ := this x hxG
    rw [nhdsWithin_eq_nhds.2 (hGo.mem_nhds hxG)] at ht
    refine ⟨_ ∩ t, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ht),
      measure_mono_null ?_ (ae_iff.1 hta)⟩
    rintro y ⟨hy, hyt⟩ h
    exact hy fun _ => h hyt
  have hGΩ : volume.restrict G = volume.restrict Ω :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self hnull)
  rwa [hGΩ] at hae

/-- At most `N` neurons indexed by any finite type form an `N`-neuron network. -/
lemma exists_fin_neurons {ι : Type*} [Fintype ι] (b : ι → ℝ) (τ : ι → Param d)
    (θ₀ : Param d) (h : Fintype.card ι ≤ N) :
    ∃ (a : Fin N → ℝ) (θ : Fin N → Param d),
      ∀ x, ∑ i, a i * σ (z (θ i) x) = ∑ j, b j * σ (z (τ j) x) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := ι) (β := Fin N) (by simpa using h)
  refine ⟨Function.extend f b 0, Function.extend f τ (fun _ => θ₀), fun x => ?_⟩
  symm
  refine Fintype.sum_of_injective f f.injective _ _ (fun i hi => ?_) fun j => ?_
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
  · rw [f.injective.extend_apply, f.injective.extend_apply]

/-- **Theorem 1.1**, first statement. -/
theorem mem_NN_of_tendstoL1Loc [NeZero d] {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (_hN : 1 ≤ N)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : E d → ℝ)
    (hconv : TendstoL1Loc Ω un u) (hu : MemW11Loc Ω u) : u ∈ NN Ω N := by
  -- choose parameters; `L¹_loc` convergence only sees a.e. classes
  choose a θ c h using hun
  have hconv' : TendstoL1Loc Ω (fun n => network (a n) (θ n) (c n)) u := by
    intro K hK hKc
    refine (hconv K hK hKc).congr fun n => eLpNorm_congr_ae ?_
    have hn : un n =ᵐ[volume.restrict K] network (a n) (θ n) (c n) :=
      ae_restrict_of_ae_restrict_of_subset hK (h n)
    exact hn.sub EventuallyEq.rfl
  obtain ⟨S⟩ := exists_sorting hΩo hΩc hΩb a θ c
  have hA' : ∀ k, ∃ A : ℝ,
      S.meets k → Tendsto (S.P k) atTop (𝓝 (A • coeff (S.lim k))) := by
    intro k
    by_cases hk : S.meets k
    · obtain ⟨A, hA⟩ := tendsto_P hΩo S hu hconv' k hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA'
  obtain ⟨ℓ, hℓ, hlim⟩ :=
    tendsto_ℓ_and_limit hΩo hΩc.nonempty S hu.locInt hconv' A hA
  -- neuron count
  classical
  have hLN : S.L ≤ N := by
    choose r hr using S.cluster_nonempty
    have : Function.Injective r := fun k k' h =>
      Option.some_injective _ (by rw [← hr k, ← hr k', h])
    simpa using Fintype.card_le_of_injective r this
  have hcl : ∀ x, clusterLim S.lim Ω A x
      = ∑ k : {k // S.meets k}, A k * σ (z (S.lim k) x) := by
    intro x
    unfold clusterLim
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun k => by simp [Sorting.meets]) _
  have hle : Fintype.card {k // S.meets k} ≤ N :=
    (Fintype.card_subtype_le _).trans (by simpa using hLN)
  obtain ⟨a₀, θ₀, c₀, h₀⟩ := aff_eq_neuron hΩb ℓ
  rcases hle.lt_or_eq with hlt | heq
  · -- fewer than `N` clusters meet `Ω`: one spare neuron carries `ℓ`
    obtain ⟨a', θ', h'⟩ := exists_fin_neurons (N := N)
      (fun o : Option {k // S.meets k} => o.elim a₀ fun k => A k)
      (fun o => o.elim θ₀ fun k => S.lim k) θ₀ (by simpa using hlt)
    refine ⟨a', θ', c₀, hlim.trans ?_⟩
    refine (ae_restrict_iff' hΩo.measurableSet).2
      (Eventually.of_forall fun x hx => ?_)
    simp only [network, h', Fintype.sum_option, Option.elim_none, Option.elim_some,
      hcl, h₀ x hx]
    ring
  · -- exactly `N`: `ℓ` is constant
    have h1 : ℓ.1 = 0 := by
      have hc := S.const (by rw [Nat.card_eq_fintype_card]; exact heq)
      exact tendsto_nhds_unique hℓ.fst_nhds
        (tendsto_const_nhds.congr fun n => (hc n).symm)
    obtain ⟨a', θ', h'⟩ := exists_fin_neurons (N := N)
      (fun k : {k // S.meets k} => A k) (fun k => S.lim k) θ₀ heq.le
    refine ⟨a', θ', ℓ.2, hlim.trans (Eventually.of_forall fun x => ?_)⟩
    simp only [network, h', hcl, aff, h1, inner_zero_left, zero_add]

/-! ## 7. The "in particular" clause -/

/-- Weak (weak-∗) convergence in `W^{1,p}(Ω)` implies `L¹_loc` convergence.
Uses uniform boundedness (`banach_steinhaus`), the axiom above, identification
of the limit, and the subsequence principle. -/
theorem tendstoL1Loc_of_weakW1p {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (p q : ℝ≥0∞) [p.HolderConjugate q]
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : WeakTendstoW1p Ω p q un u) :
    TendstoL1Loc Ω un u := by
  sorry

lemma memW11Loc_of_weakW1p {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) [p.HolderConjugate q] (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (h : WeakTendstoW1p Ω p q un u) : MemW11Loc Ω u := by
  sorry

/-- **Theorem 1.1**, second statement (`1 ≤ p ≤ ∞`). -/
theorem mem_NN_of_weakW1p [NeZero d] {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hN : 1 ≤ N)
    (p q : ℝ≥0∞) [p.HolderConjugate q]
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : E d → ℝ)
    (h : WeakTendstoW1p Ω p q un u) : u ∈ NN Ω N :=
  mem_NN_of_tendstoL1Loc hΩo hΩc hΩb hN un hun u
    (tendstoL1Loc_of_weakW1p hΩo hΩb p q un u h)
    (memW11Loc_of_weakW1p hΩb p q un u h)

/-! ## 8. The paper's claim (5.2) is false (fully proved, no `sorry`)

On the real line (`d = 1`), take the cluster
`v_n(x) = n σ(x + 1/n) - 2n σ(x) + n σ(x - 1/n)`.
All three kinks tend to `0`, `P_n = 0` (so `A = 0`), but `v_n 0 = 1`. -/

def hat (n : ℕ) (x : ℝ) : ℝ :=
  n * σ (x + 1 / n) - 2 * n * σ x + n * σ (x - 1 / n)

/-- `P_n` vanishes identically. -/
lemma hat_P (n : ℕ) (x : ℝ) :
    (n : ℝ) * (x + 1 / n) - 2 * n * x + n * (x - 1 / n) = 0 := by ring

lemma hat_zero {n : ℕ} (hn : 0 < n) : hat n 0 = 1 := by
  have h : (0 : ℝ) < 1 / n := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [hat, σ, zero_add, zero_sub]
  rw [max_eq_left h.le, max_self, max_eq_right (neg_nonpos.2 h.le)]
  field_simp
  ring

lemma hat_mem_Icc {n : ℕ} (hn : 0 < n) (x : ℝ) : hat n x ∈ Icc (0 : ℝ) 1 := by
  have h : (0 : ℝ) < 1 / n := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have h1 : (n : ℝ) * (1 / n) = 1 := by field_simp
  unfold hat σ
  rcases le_total (x + 1 / n) 0 with h₁ | h₁ <;>
  rcases le_total x 0 with h₂ | h₂ <;>
  rcases le_total (x - 1 / n) 0 with h₃ | h₃ <;>
  (first | rw [max_eq_left h₁] | rw [max_eq_right h₁]) <;>
  (first | rw [max_eq_left h₂] | rw [max_eq_right h₂]) <;>
  (first | rw [max_eq_left h₃] | rw [max_eq_right h₃]) <;>
  constructor <;> nlinarith

lemma hat_eq_zero {n : ℕ} {x : ℝ} (hx : 1 / (n : ℝ) ≤ |x|) : hat n x = 0 := by
  have h : (0 : ℝ) ≤ 1 / n := by positivity
  unfold hat σ
  rcases le_abs.1 hx with hx | hx
  · rw [max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]; ring

/-- The sequence does converge in `L¹` to `0 ∈ W^{1,1}`, so all hypotheses of
Theorem 1.1 hold (with `N = 3`, one cluster, `θ = (1, 0)`, `A = 0`). -/
theorem hat_tendsto_L1 :
    Tendsto (fun n => ∫ x in Icc (-1 : ℝ) 1, |hat n x|) atTop (𝓝 0) := by
  have key : Tendsto (fun n => ∫ x in Icc (-1 : ℝ) 1, |hat n x|) atTop
      (𝓝 (∫ _ in Icc (-1 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      unfold hat σ; fun_prop
    · refine Eventually.of_forall fun x => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hat]
      · have := hat_mem_Icc hn x
        rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg this.1]; exact this.2
    · have h0 : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), x ≠ 0 :=
        ae_restrict_of_ae (Measure.ae_ne volume 0)
      refine h0.mono fun x hx => tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const
        (abs_pos.2 hx)] with n hn
      rw [hat_eq_zero hn, abs_zero]
  simpa using key

theorem hat_not_tendstoUniformlyOn :
    ¬ TendstoUniformlyOn hat (fun x => 0 * σ x) atTop (Icc (-(1/2)) (1/2)) := by
  intro h
  have h0 := h.tendsto_at (x := (0 : ℝ)) (by constructor <;> norm_num)
  have h1 : Tendsto (fun n => hat n 0) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono
      fun n hn => (hat_zero hn).symm
  have := tendsto_nhds_unique h0 h1
  norm_num at this

end ReluClosed

#print axioms ReluClosed.hat_not_tendstoUniformlyOn
#print axioms ReluClosed.hat_tendsto_L1
#print axioms ReluClosed.mem_NN_of_tendstoL1Loc
#print axioms ReluClosed.mem_NN_of_weakW1p
