/-
Skeleton for Theorem 1.1 of
"Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

* `sorry` marks a result still to be proved (all are results of the paper, or elementary).
* The only `axiom` is Rellich–Kondrachov on a ball (used for the weak-convergence part only).
* The assembly steps (Prop. 5.1, Theorem 1.1) are proved from the leaf statements.
* Deviation from the paper: (5.2) is false as stated (see `Counterexample52.lean`).
  We replace uniform convergence by a.e. convergence along a subsequence.
-/
import Mathlib

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ReluClosed

variable {d N : ℕ}

/-! ## §0  Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Coefficients `(v, q)` of `x ↦ ⟪v, x⟫ + q`. This is both the space `A` of the paper and the
space of parameters `θ = (w, b)`; `-θ` and convergence are those of the product. -/
abbrev Aff (d : ℕ) := E d × ℝ

def aff (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

def relu (t : ℝ) : ℝ := max t 0

/-- A shallow network with `N` neurons. No normalisation is imposed here. -/
structure Network (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Aff d
  c : ℝ

def Network.eval (Φ : Network d N) (x : E d) : ℝ :=
  ∑ i, Φ.a i * relu (aff (Φ.θ i) x) + Φ.c

def Network.Normalised (Φ : Network d N) : Prop := ∀ i, ‖(Φ.θ i).1‖ = 1

/-- `u ∈ 𝒩_N` on `Ω`: `u` agrees a.e. on `Ω` with a network. -/
def MemNN (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ Φ : Network d N, u =ᵐ[volume.restrict Ω] Φ.eval

def TendstoL1Loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)

structure IsTest (Ω : Set (E d)) (φ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ω

/-- `g` is a weak gradient of `u` on `Ω`. Only meaningful together with local integrability
of `u` and `g` (a Bochner integral of a non-integrable function is `0`). -/
def HasWeakGradient (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ, IsTest Ω φ → ∀ v : E d,
    ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, ⟪g x, v⟫ * φ x

def MemW11Loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakGradient Ω u g

def MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : E d → E d) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGradient Ω u g

/-- Testing against `L^q`, `q` the conjugate exponent: weak convergence in `W^{1,p}` for
`p < ∞`, weak-∗ convergence for `p = ∞`. -/
def WeakTendsto (Ω : Set (E d)) (q : ℝ≥0∞) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (v : E d → ℝ) (h : E d → E d) : Prop :=
  (∀ f : E d → ℝ, MemLp f q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * f x) atTop (𝓝 (∫ x in Ω, v x * f x))) ∧
  (∀ G : E d → E d, MemLp G q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, ⟪g n x, G x⟫) atTop (𝓝 (∫ x in Ω, ⟪h x, G x⟫)))

/-! ## Axiom: a standard result that is not in Mathlib -/

/-- Rellich–Kondrachov: `W^{1,1}(B)` embeds compactly into `L^1(B)` for a ball `B`. -/
axiom rellich_kondrachov_ball (c : E d) (r : ℝ) (hr : 0 < r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hu : ∀ n, MemW1p (ball c r) 1 (u n) (g n)) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbd : ∀ n, eLpNorm (u n) 1 (volume.restrict (ball c r))
      + eLpNorm (g n) 1 (volume.restrict (ball c r)) ≤ C) :
    ∃ v : E d → ℝ, MemLp v 1 (volume.restrict (ball c r)) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => eLpNorm (u (φ n) - v) 1 (volume.restrict (ball c r))) atTop (𝓝 0)

/-! ## §1  Preliminaries -/

/-- (2.1) -/
lemma relu_eq_relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  rcases le_total 0 t with h | h <;> simp [relu, h]

lemma aff_neg (ℓ : Aff d) (x : E d) : aff (-ℓ) x = -aff ℓ x := by
  simp [aff, inner_neg_left]; ring

lemma continuous_eval (Φ : Network d N) : Continuous Φ.eval := by
  unfold Network.eval aff relu; fun_prop

/-- The normalisation `‖w‖ = 1` is no restriction when `d ≥ 1`. -/
lemma exists_normalised (hd : 0 < d) (Φ : Network d N) :
    ∃ Ψ : Network d N, Ψ.Normalised ∧ Ψ.eval = Φ.eval := by
  sorry

/-- A single subsequence converging a.e. on all of `Ω`. Route: convergence in measure for
`volume.restrict Ω` (inner regularity by compacts), then `exists_seq_tendsto_ae`. -/
lemma exists_subseq_tendsto_ae {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ} (hu : ∀ n, Continuous (u n))
    (hv : LocallyIntegrableOn v Ω) (h : TendstoL1Loc Ω u v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
  sorry

/-- Replaces Lemma 2.1. A full-measure subset of a non-empty open set affinely spans `ℝ^d`. -/
lemma tendsto_aff_of_ae {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty)
    {ℓ : ℕ → Aff d} {f : E d → ℝ}
    (h : ∀ᵐ x ∂volume.restrict U, Tendsto (fun n => aff (ℓ n) x) atTop (𝓝 (f x))) :
    ∃ L : Aff d, Tendsto ℓ atTop (𝓝 L) := by
  sorry

/-- Lemma 2.2: a `W^{1,1}` function cannot jump across a hyperplane. -/
lemma eq_smul_of_memW11Loc_indicator {θ q : Aff d} (hθ : ‖θ.1‖ = 1) {c : E d} {r : ℝ}
    (hmeet : ∃ x ∈ ball c r, aff θ x = 0)
    (hW : MemW11Loc (ball c r) ({x | 0 < aff θ x}.indicator (aff q))) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## §3  Sorting the neurons (Proposition 3.1) -/

/-- The conclusion of Proposition 3.1 for a sequence of networks `Φ`. -/
structure Sorting (Ω : Set (E d)) (Φ : ℕ → Network d N) where
  L : ℕ
  /-- `none`: the neuron has been absorbed into `ℓ`. -/
  cluster : Fin N → Option (Fin L)
  /-- The parameters after re-orientation. -/
  θ : ℕ → Fin N → Aff d
  lim : Fin L → Aff d
  ℓ : ℕ → Aff d
  nonempty : ∀ k, ∃ i, cluster i = some k
  oriented : ∀ n i, θ n i = (Φ n).θ i ∨ θ n i = -(Φ n).θ i
  unit_θ : ∀ n i, ‖(θ n i).1‖ = 1
  unit_lim : ∀ k, ‖(lim k).1‖ = 1
  distinct : ∀ j k, j ≠ k → lim j ≠ lim k ∧ lim j ≠ -lim k
  conv : ∀ i k, cluster i = some k → Tendsto (fun n => θ n i) atTop (𝓝 (lim k))
  decomp : ∀ n, ∀ x ∈ Ω, (Φ n).eval x =
    (∑ k, ∑ i ∈ Finset.univ.filter (fun i => cluster i = some k),
      (Φ n).a i * relu (aff (θ n i) x)) + aff (ℓ n) x
  /-- A limiting hyperplane missing `Ω` is oriented so that `z < 0` on `Ω`. -/
  outside : ∀ k, (¬ ∃ x ∈ Ω, aff (lim k) x = 0) → ∀ x ∈ Ω, aff (lim k) x < 0
  /-- Proposition 3.1 (ii). -/
  full : Nat.card {k // ∃ x ∈ Ω, aff (lim k) x = 0} = N → ∀ n, (ℓ n).1 = 0

namespace Sorting

variable {Ω : Set (E d)} {Φ : ℕ → Network d N} (S : Sorting Ω Φ)

def members (k : Fin S.L) : Finset (Fin N) := Finset.univ.filter fun i => S.cluster i = some k

/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.members k, (Φ n).a i * relu (aff (S.θ n i) x)

/-- `P_{k,n}` of (4.1) -/
def P (k : Fin S.L) (n : ℕ) : Aff d := ∑ i ∈ S.members k, (Φ n).a i • S.θ n i

/-- `k ∈ K` -/
def Meets (k : Fin S.L) : Prop := ∃ x ∈ Ω, aff (S.lim k) x = 0

open Classical in
def K : Finset (Fin S.L) := Finset.univ.filter S.Meets

lemma L_le : S.L ≤ N := by
  sorry

/-- On a compact set off `H_k`, all neurons of cluster `k` eventually have the sign of `z_k`. -/
lemma eventually_sign (k : Fin S.L) {C : Set (E d)} (hC : IsCompact C)
    (h0 : ∀ x ∈ C, aff (S.lim k) x ≠ 0) :
    ∀ᶠ n in atTop, ∀ i ∈ S.members k, ∀ x ∈ C,
      0 < aff (S.θ n i) x * aff (S.lim k) x := by
  sorry

lemma eventually_v_eq_P (k : Fin S.L) {x : E d} (hx : 0 < aff (S.lim k) x) :
    ∀ᶠ n in atTop, S.v k n x = aff (S.P k n) x := by
  sorry

lemma eventually_v_eq_zero (k : Fin S.L) {x : E d} (hx : aff (S.lim k) x < 0) :
    ∀ᶠ n in atTop, S.v k n x = 0 := by
  sorry

/-- A point of `H_k ∩ Ω` away from the other limiting hyperplanes (start of Prop. 4.1). -/
lemma exists_generic_ball (hΩ : IsOpen Ω) {k : Fin S.L} (hk : S.Meets k) :
    ∃ c : E d, ∃ r > 0, closedBall c r ⊆ Ω ∧ aff (S.lim k) c = 0 ∧
      ∀ j ≠ k, ∀ x ∈ closedBall c r, aff (S.lim j) x ≠ 0 := by
  sorry

end Sorting

/-- Proposition 3.1. -/
theorem exists_sorting {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (Φ : ℕ → Network d N) (hΦ : ∀ n, (Φ n).Normalised) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Sorting Ω (Φ ∘ φ)) := by
  sorry

/-! ## §4  The affine function produced by a cluster -/

/-- Proposition 4.1. -/
theorem tendsto_P {Ω : Set (E d)} (hΩ : IsOpen Ω) {Φ : ℕ → Network d N} (S : Sorting Ω Φ)
    {u : E d → ℝ} (hu : MemW11Loc Ω u)
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => (Φ n).eval x) atTop (𝓝 (u x)))
    {k : Fin S.L} (hk : S.Meets k) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • S.lim k)) := by
  sorry

/-! ## §5  Proof of the main theorem -/

lemma ae_notMem_hyperplane {θ : Aff d} (hθ : ‖θ.1‖ = 1) :
    ∀ᵐ x ∂(volume : Measure (E d)), aff θ x ≠ 0 := by
  sorry

/-- Proposition 5.1, proved without the (false) uniform convergence (5.2). -/
theorem limit_formula {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {Φ : ℕ → Network d N} (S : Sorting Ω Φ) {u : E d → ℝ}
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => (Φ n).eval x) atTop (𝓝 (u x)))
    (A : Fin S.L → ℝ) (hA : ∀ k ∈ S.K, Tendsto (S.P k) atTop (𝓝 (A k • S.lim k))) :
    ∃ l : Aff d, Tendsto S.ℓ atTop (𝓝 l) ∧
      ∀ᵐ x ∂volume.restrict Ω,
        u x = (∑ k ∈ S.K, A k * relu (aff (S.lim k) x)) + aff l x := by
  classical
  have hoff : ∀ᵐ x ∂volume.restrict Ω, ∀ k, aff (S.lim k) x ≠ 0 :=
    ae_restrict_of_ae (ae_all_iff.2 fun k => ae_notMem_hyperplane (S.unit_lim k))
  -- pointwise limit of each cluster off the limiting hyperplanes
  have hv : ∀ x ∈ Ω, (∀ k, aff (S.lim k) x ≠ 0) → ∀ k,
      Tendsto (fun n => S.v k n x) atTop
        (𝓝 (if k ∈ S.K then A k * relu (aff (S.lim k) x) else 0)) := by
    intro x hx h0 k
    rcases lt_or_gt_of_ne (h0 k) with hneg | hpos
    · have : (if k ∈ S.K then A k * relu (aff (S.lim k) x) else 0) = 0 := by
        simp [relu, max_eq_right hneg.le]
      rw [this]
      exact tendsto_const_nhds.congr' ((S.eventually_v_eq_zero k hneg).mono fun _ h => h.symm)
    · have hk : k ∈ S.K := by
        by_contra hk
        have hk' : ¬ S.Meets k := by simpa [Sorting.K] using hk
        exact absurd (S.outside k hk' x hx) (not_lt.2 hpos.le)
      simp only [hk, ite_true]
      have hc : Continuous fun p : Aff d => aff p x := by unfold aff; fun_prop
      have h1 := (hc.tendsto _).comp (hA k hk)
      have h2 : aff (A k • S.lim k) x = A k * relu (aff (S.lim k) x) := by
        rw [relu, max_eq_left hpos.le]; simp [aff, inner_smul_left]; ring
      rw [h2] at h1
      exact h1.congr' ((S.eventually_v_eq_P k hpos).mono fun _ h => h.symm)
  have hℓ : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => aff (S.ℓ n) x) atTop
      (𝓝 (u x - ∑ k ∈ S.K, A k * relu (aff (S.lim k) x))) := by
    filter_upwards [hae, hoff, ae_restrict_mem hΩ.measurableSet] with x hx h0 hxΩ
    have hs := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => hv x hxΩ h0 k
    rw [Finset.sum_ite_mem, Finset.univ_inter] at hs
    refine (hx.sub hs).congr fun n => ?_
    rw [S.decomp n x hxΩ]
    simp [Sorting.v, Sorting.members]
  obtain ⟨l, hl⟩ := tendsto_aff_of_ae hΩ hne hℓ
  refine ⟨l, hl, ?_⟩
  filter_upwards [hℓ] with x hx
  have hc : Continuous fun p : Aff d => aff p x := by unfold aff; fun_prop
  have := tendsto_nhds_unique hx ((hc.tendsto l).comp hl)
  linarith

/-- The neuron count: (2.2) costs one neuron, and is only used when fewer than `N`
hyperplanes meet `Ω`. -/
lemma exists_network_of_formula (hd : 0 < d) {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    {L : ℕ} (K : Finset (Fin L)) (hK : K.card ≤ N) (A : Fin L → ℝ) (θ : Fin L → Aff d)
    (l : Aff d) (hfull : K.card = N → l.1 = 0) :
    ∃ Ψ : Network d N, ∀ x ∈ Ω,
      Ψ.eval x = (∑ k ∈ K, A k * relu (aff (θ k) x)) + aff l x := by
  sorry

/-- **Theorem 1.1**, first statement. -/
theorem theorem_1_1 (hd : 0 < d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    {un : ℕ → E d → ℝ} {u : E d → ℝ} (hun : ∀ n, MemNN N Ω (un n))
    (hconv : TendstoL1Loc Ω un u) (hu : MemW11Loc Ω u) :
    MemNN N Ω u := by
  classical
  -- replace `un` by normalised networks
  choose Φ₀ hΦ₀ using hun
  choose Φ hn he using fun n => exists_normalised hd (Φ₀ n)
  have hL1 : TendstoL1Loc Ω (fun n => (Φ n).eval) u := by
    intro C hC hCc
    refine (hconv C hC hCc).congr fun n => eLpNorm_congr_ae ?_
    have h := ae_restrict_of_ae_restrict_of_subset hC (hΦ₀ n)
    filter_upwards [h] with x hx
    simp [he n, hx]
  obtain ⟨φ₁, hφ₁, hae⟩ := exists_subseq_tendsto_ae hΩ hb
    (fun n => continuous_eval (Φ n)) hu.1 hL1
  obtain ⟨φ₂, hφ₂, ⟨S⟩⟩ := exists_sorting hb hc.isPreconnected (Φ ∘ φ₁) (fun n => hn _)
  have hae' : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun n => (((Φ ∘ φ₁) ∘ φ₂) n).eval x) atTop (𝓝 (u x)) := by
    filter_upwards [hae] with x hx
    exact hx.comp hφ₂.tendsto_atTop
  have hA : ∀ k, ∃ A : ℝ, k ∈ S.K → Tendsto (S.P k) atTop (𝓝 (A • S.lim k)) := by
    intro k
    by_cases hk : k ∈ S.K
    · obtain ⟨A, hA⟩ := tendsto_P hΩ S hu hae' (by simpa [Sorting.K] using hk)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA
  obtain ⟨l, hl, hform⟩ := limit_formula hΩ hc.nonempty S hae' A hA
  have hKN : S.K.card ≤ N := le_trans (by simpa using S.K.card_le_univ) S.L_le
  have hfull : S.K.card = N → l.1 = 0 := by
    intro h
    have h0 : ∀ n, (S.ℓ n).1 = 0 := by
      refine S.full (Eq.trans ?_ h)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    have := (continuous_fst.tendsto l).comp hl
    exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun n => (h0 n).symm)
  obtain ⟨Ψ, hΨ⟩ := exists_network_of_formula hd hb S.K hKN A S.lim l hfull
  refine ⟨Ψ, ?_⟩
  filter_upwards [hform, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  rw [hx, hΨ x hxΩ]

/-! ### Second statement: weak and weak-∗ limits -/

/-- Weak(-∗) convergence in `W^{1,p}` implies `L^1_loc` convergence. Banach–Steinhaus gives a
uniform `W^{1,1}(B)` bound, then Rellich–Kondrachov, identification of the limit, finite cover. -/
lemma tendstoL1Loc_of_weakTendsto {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p q : ℝ≥0∞) [p.HolderConjugate q]
    {un : ℕ → E d → ℝ} {gn : ℕ → E d → E d} {u : E d → ℝ} {g : E d → E d}
    (hun : ∀ n, MemW1p Ω p (un n) (gn n)) (hu : MemW1p Ω p u g)
    (hw : WeakTendsto Ω q un gn u g) :
    TendstoL1Loc Ω un u := by
  sorry

lemma memW11Loc_of_memW1p {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : E d → ℝ} {g : E d → E d} (hu : MemW1p Ω p u g) : MemW11Loc Ω u := by
  sorry

/-- Networks belong to `W^{1,p}(Ω)`; so the hypothesis `hun` below is not an extra assumption. -/
lemma exists_memW1p_eval {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (p : ℝ≥0∞)
    (Φ : Network d N) : ∃ g, MemW1p Ω p Φ.eval g := by
  sorry

/-- **Theorem 1.1**, second statement (`p < ∞`: weak; `p = ∞`, `q = 1`: weak-∗). -/
theorem theorem_1_1_weak (hd : 0 < d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    {un : ℕ → E d → ℝ} {gn : ℕ → E d → E d} {u : E d → ℝ} {g : E d → E d}
    (hNN : ∀ n, MemNN N Ω (un n)) (hun : ∀ n, MemW1p Ω p (un n) (gn n))
    (hu : MemW1p Ω p u g) (hw : WeakTendsto Ω q un gn u g) :
    MemNN N Ω u :=
  theorem_1_1 hd hΩ hb hc hNN
    (tendstoL1Loc_of_weakTendsto hΩ hb p q hun hu hw)
    (memW11Loc_of_memW1p hb (ENNReal.HolderConjugate.one_le p q) hu)

end ReluClosed
