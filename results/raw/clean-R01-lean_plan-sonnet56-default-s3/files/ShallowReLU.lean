/-
Skeleton for Theorem 1.1 of "Weak closedness of shallow ReLU networks of fixed width
in Sobolev spaces".

`sorry` = still to be proved.  The only `axiom` is Rellich–Kondrachov on a ball.
The assembly steps (Lemma 2.2, Proposition 4.1, both halves of Theorem 1.1) are proved
from the other statements, to check that the statements fit together.
-/
import Mathlib

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace ShallowReLU

variable {d N L : ℕ}

/-! ## 0. Definitions -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `θ = (w, b)` with `|w| = 1`.  `-θ = (-w, -b)` comes from the instances. -/
abbrev Param (d : ℕ) := sphere (0 : E d) 1 × ℝ

/-- Coefficients `(v, q)` of `x ↦ v · x + q`.  Convergence in `A` is convergence here. -/
abbrev Aff (d : ℕ) := E d × ℝ

def relu (t : ℝ) : ℝ := max t 0

def aff (l : Aff d) (x : E d) : ℝ := ⟪l.1, x⟫ + l.2

/-- `z_θ` as an element of `A`. -/
def zAff (θ : Param d) : Aff d := ((θ.1 : E d), θ.2)

def zfun (θ : Param d) (x : E d) : ℝ := aff (zAff θ) x

def hyperplane (θ : Param d) : Set (E d) := {x | zfun θ x = 0}

def network (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (zfun (θ i) x) + c

/-- `N_N`: functions agreeing a.e. on `Ω` with a network of width `N`. -/
def NN (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
    u =ᵐ[volume.restrict Ω] network a θ c}

structure IsTestFunction (Ω : Set (E d)) (φ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  subset : tsupport φ ⊆ Ω

/-- `g` is a distributional gradient of `f` on `Ω`.  Integrability is imposed separately. -/
def HasWeakGrad (Ω : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ, IsTestFunction Ω φ → ∀ v : E d,
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, ⟪g x, v⟫ * φ x

def MemW11loc (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω f g

def MemW1p (Ω : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) (g : E d → E d) : Prop :=
  MemLp f p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGrad Ω f g

def TendstoL1Loc (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- Testing against `L^q`, `q` conjugate to `p`.
For `p < ∞` this is weak convergence in `W^{1,p}`; for `p = ∞` it is weak-∗. -/
structure WeakTendstoW1p (Ω : Set (E d)) (p q : ℝ≥0∞)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d) : Prop where
  mem : ∀ n, MemW1p Ω p (un n) (gn n)
  mem_lim : MemW1p Ω p u g
  fn : ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))
  grad : ∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ⟪gn n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, h x⟫))

/-! ## 1. Geometry and measure theory -/

/-- (2.1). -/
lemma relu_flip (a : ℝ) (θ : Param d) (x : E d) :
    a * relu (zfun θ x) = a * relu (zfun (-θ) x) + aff (a • zAff θ) x := by
  sorry

lemma hyperplane_eq_iff (θ θ' : Param d) :
    hyperplane θ = hyperplane θ' ↔ θ' = θ ∨ θ' = -θ := by
  sorry

lemma volume_hyperplane (θ : Param d) : volume (hyperplane θ) = 0 := by
  sorry

/-- The choice of `x₀` in Proposition 4.1. -/
lemma exists_point_on_one_hyperplane {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (θ : Fin L → Param d) (hne : Pairwise fun k j => hyperplane (θ k) ≠ hyperplane (θ j))
    (k : Fin L) (hk : (hyperplane (θ k) ∩ Ω).Nonempty) :
    ∃ x₀ ∈ hyperplane (θ k) ∩ Ω, ∀ j ≠ k, x₀ ∉ hyperplane (θ j) := by
  sorry

/-- (2.2): a non-constant affine function is one neuron plus a constant on a bounded set. -/
lemma aff_eq_neuron {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (l : Aff d) (hl : l.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, aff l x = a * relu (zfun θ x) + c := by
  sorry

lemma tendstoL1Loc_congr {Ω : Set (E d)} {un vn : ℕ → E d → ℝ} {u : E d → ℝ}
    (h : ∀ n, un n =ᵐ[volume.restrict Ω] vn n) (hu : TendstoL1Loc Ω un u) :
    TendstoL1Loc Ω vn u := by
  sorry

/-! ## 2. The two lemmas of Section 2 -/

lemma lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → Aff d) (g : E d → ℝ) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm (aff (l n) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l₀, Tendsto l atTop (𝓝 l₀) ∧ g =ᵐ[volume.restrict K] aff l₀ := by
  sorry

/-- `q · 1_{z_θ > 0}`. -/
def jump (θ : Param d) (q : Aff d) (x : E d) : ℝ := if 0 < zfun θ x then aff q x else 0

/-- Cut-off: `1` near `0`, compactly supported, non-increasing on `[0, ∞)`. -/
def χ (t : ℝ) : ℝ := Real.smoothTransition (2 - t ^ 2)

/-- Orthogonal projection onto `H_θ`. -/
def proj (θ : Param d) (y : E d) : E d := y - zfun θ y • (θ.1 : E d)

/-- Replaces (2.3).  Test with `ψ · χ(m z_θ)`, substitute `x = y - (1 - 1/m) z_θ(y) w`
(determinant `1/m`), and let `m → ∞`.  No surface measure is needed. -/
lemma trace_limit {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (h : MemW11loc (ball c r) (jump θ q)) (ψ : E d → ℝ) (hψ : IsTestFunction (ball c r) ψ) :
    ∫ y in {y | 0 < zfun θ y}, aff q (proj θ y) * ψ (proj θ y) * deriv χ (zfun θ y) = 0 := by
  sorry

lemma trace_vanishes {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (h : MemW11loc (ball c r) (jump θ q)) :
    ∀ x ∈ hyperplane θ ∩ ball c r, aff q x = 0 := by
  -- from `trace_limit`, with `ψ` a small bump at a point where `aff q ≠ 0`
  sorry

lemma eq_smul_of_vanishes {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (hne : (hyperplane θ ∩ ball c r).Nonempty)
    (h : ∀ x ∈ hyperplane θ ∩ ball c r, aff q x = 0) :
    ∃ A : ℝ, q = A • zAff θ := by
  sorry

lemma lemma_2_2 {c : E d} {r : ℝ} (θ : Param d) (q : Aff d)
    (hne : (hyperplane θ ∩ ball c r).Nonempty)
    (h : MemW11loc (ball c r) (jump θ q)) :
    ∃ A : ℝ, q = A • zAff θ :=
  eq_smul_of_vanishes θ q hne (trace_vanishes θ q h)

/-! ## 3. Clusters -/

/-- The data of Proposition 3.1, already passed to the subsequence. -/
structure Clusters (d N L : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Param d   -- after the sign changes
  C : Fin L → Finset (Fin N)
  θlim : Fin L → Param d
  ℓ : ℕ → Aff d

namespace Clusters

variable (D : Clusters d N L)

def v (k : Fin L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ D.C k, D.a n i * relu (zfun (D.θ n i) x)

/-- (4.1). -/
def P (k : Fin L) (n : ℕ) : Aff d := ∑ i ∈ D.C k, D.a n i • zAff (D.θ n i)

open Classical in
def K (Ω : Set (E d)) : Finset (Fin L) :=
  Finset.univ.filter fun k => (hyperplane (D.θlim k) ∩ Ω).Nonempty

/-- Right-hand side of (3.2). -/
def total (n : ℕ) (x : E d) : ℝ := ∑ k, D.v k n x + aff (D.ℓ n) x

structure Valid (Ω : Set (E d)) : Prop where
  disjoint : Pairwise (Function.onFun Disjoint D.C)
  nonempty : ∀ k, (D.C k).Nonempty
  hyperplane_ne : Pairwise fun k j => hyperplane (D.θlim k) ≠ hyperplane (D.θlim j)
  tendsto : ∀ k, ∀ i ∈ D.C k, Tendsto (fun n => D.θ n i) atTop (𝓝 (D.θlim k))
  /-- Proposition 3.1 (i). -/
  vanish : ∀ k ∉ D.K Ω, ∀ S, IsCompact S → S ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ S, D.v k n x = 0
  /-- Proposition 3.1 (ii). -/
  const : (D.K Ω).card = N → ∀ n, (D.ℓ n).1 = 0

end Clusters

theorem prop_3_1 {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, L ≤ N ∧ ∃ D : Clusters d N L, D.Valid Ω ∧
      ∀ n, ∀ x ∈ Ω, network (a (φ n)) (θ (φ n)) (c (φ n)) x = D.total n x := by
  sorry

/-! ## 4. The affine function produced by a cluster -/

/-- (4.2), together with the convergence of `P_{k,n}`. -/
lemma local_jump {Ω : Set (E d)} (hΩ : IsOpen Ω) (D : Clusters d N L) (hD : D.Valid Ω)
    (u : E d → ℝ) (hu : LocallyIntegrableOn u Ω) (hconv : TendstoL1Loc Ω D.total u)
    (k : Fin L) (hk : k ∈ D.K Ω) :
    ∃ (x₀ : E d) (r : ℝ) (m q : Aff d), 0 < r ∧ closedBall x₀ r ⊆ Ω ∧
      x₀ ∈ hyperplane (D.θlim k) ∧ Tendsto (D.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)] fun x => aff m x + jump (D.θlim k) q x := by
  sorry

/-- Subtracting an affine function and passing to a ball keeps `W^{1,1}_loc`. -/
lemma memW11loc_jump {Ω B : Set (E d)} (hB : IsOpen B) (hBΩ : B ⊆ Ω) {u : E d → ℝ}
    (hu : MemW11loc Ω u) (θ : Param d) (m q : Aff d)
    (h : u =ᵐ[volume.restrict B] fun x => aff m x + jump θ q x) :
    MemW11loc B (jump θ q) := by
  sorry

theorem prop_4_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) (D : Clusters d N L) (hD : D.Valid Ω)
    (u : E d → ℝ) (hu : MemW11loc Ω u) (hconv : TendstoL1Loc Ω D.total u)
    (k : Fin L) (hk : k ∈ D.K Ω) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • zAff (D.θlim k))) := by
  obtain ⟨x₀, r, m, q, hr, hB, hx, hP, hform⟩ := local_jump hΩ D hD u hu.1 hconv k hk
  have hW := memW11loc_jump isOpen_ball (ball_subset_closedBall.trans hB) hu _ m q hform
  obtain ⟨A, rfl⟩ := lemma_2_2 _ q ⟨x₀, hx, mem_ball_self hr⟩ hW
  exact ⟨A, hP⟩

/-! ## 5. Passage to the limit and counting -/

/-- (5.2), on compact sets which miss `H_k`. -/
lemma cluster_uniform {Ω : Set (E d)} (D : Clusters d N L) (hD : D.Valid Ω) (k : Fin L) (A : ℝ)
    (hA : Tendsto (D.P k) atTop (𝓝 (A • zAff (D.θlim k))))
    (S : Set (E d)) (hS : IsCompact S) (hS0 : ∀ x ∈ S, zfun (D.θlim k) x ≠ 0) :
    TendstoUniformlyOn (D.v k) (fun x => A * relu (zfun (D.θlim k) x)) atTop S := by
  sorry

/-- (5.1).  `Ω.Nonempty` is needed: otherwise nothing forces `ℓ_n` to converge. -/
theorem prop_5_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (D : Clusters d N L) (hD : D.Valid Ω)
    (u : E d → ℝ) (hu : LocallyIntegrableOn u Ω) (hconv : TendstoL1Loc Ω D.total u)
    (A : Fin L → ℝ)
    (hA : ∀ k ∈ D.K Ω, Tendsto (D.P k) atTop (𝓝 (A k • zAff (D.θlim k)))) :
    ∃ l : Aff d, Tendsto D.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ D.K Ω, A k * relu (zfun (D.θlim k) x) + aff l x := by
  sorry

/-- The neuron count.  `θ₀` is used to pad with zero neurons. -/
lemma mem_NN_of_rep {Ω : Set (E d)} (hΩm : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω)
    (θ₀ : Param d) (S : Finset (Fin L)) (A : Fin L → ℝ) (θ : Fin L → Param d) (l : Aff d)
    (hcount : S.card < N ∨ (S.card ≤ N ∧ l.1 = 0)) (u : E d → ℝ)
    (hu : u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ S, A k * relu (zfun (θ k) x) + aff l x) :
    u ∈ NN N Ω := by
  sorry

/-- **Theorem 1.1**, first statement. -/
theorem theorem_1_1 (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω)
    (hconv : TendstoL1Loc Ω un u) (hu : MemW11loc Ω u) :
    u ∈ NN N Ω := by
  choose a θ c hrep using hun
  obtain ⟨φ, hφ, L, hLN, D, hD, hsum⟩ := prop_3_1 hΩb hΩc a θ c
  have hconv' : TendstoL1Loc Ω D.total u := by
    refine tendstoL1Loc_congr (un := fun n => un (φ n)) (fun n => ?_)
      (fun K hK hKΩ => (hconv K hK hKΩ).comp hφ.tendsto_atTop)
    filter_upwards [hrep (φ n), ae_restrict_mem hΩo.measurableSet] with x h1 h2
    rw [h1, hsum n x h2]
  have h41 : ∀ k, ∃ A : ℝ, k ∈ D.K Ω → Tendsto (D.P k) atTop (𝓝 (A • zAff (D.θlim k))) := by
    intro k
    by_cases hk : k ∈ D.K Ω
    · obtain ⟨A, hA⟩ := prop_4_1 hΩo D hD u hu hconv' k hk
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using h41
  obtain ⟨l, hl, hform⟩ := prop_5_1 hΩo hΩc.nonempty D hD u hu.1 hconv' A hA
  have hcard : (D.K Ω).card ≤ N :=
    (Finset.card_le_univ _).trans (by simpa using hLN)
  refine mem_NN_of_rep hΩo.measurableSet hΩb (θ 0 ⟨0, hN⟩) (D.K Ω) A D.θlim l ?_ u hform
  rcases hcard.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h.le, ?_⟩
    have h1 : Tendsto (fun n => (D.ℓ n).1) atTop (𝓝 l.1) := (continuous_fst.tendsto l).comp hl
    simp only [hD.const h] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-! ## 6. Weak convergence (the "in particular") -/

/-- Rellich–Kondrachov: `W^{1,1}(B) ↪ L^1(B)` is compact for a ball `B`.
Standard (e.g. Evans, *PDE*, §5.7); not in Mathlib. -/
axiom rellich_kondrachov_ball {d : ℕ} (c : E d) {r : ℝ} (hr : 0 < r)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hf : ∀ n, MemW1p (ball c r) 1 (f n) (g n))
    (M : ℝ≥0∞) (hM : M ≠ (⊤ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (f n) 1 (volume.restrict (ball c r))
      + eLpNorm (g n) 1 (volume.restrict (ball c r)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : E d → ℝ, MemLp h 1 (volume.restrict (ball c r)) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - h) 1 (volume.restrict (ball c r))) atTop (𝓝 0)

lemma weak_restrict_ball {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un gn u g} (h : WeakTendstoW1p Ω p q un gn u g)
    (c : E d) (r : ℝ) (hB : closedBall c r ⊆ Ω) :
    WeakTendstoW1p (ball c r) 1 (⊤ : ℝ≥0∞) un gn u g := by
  sorry

/-- Uniform boundedness principle. -/
lemma weak_L1_bounded {B : Set (E d)} {un gn u g} (h : WeakTendstoW1p B 1 (⊤ : ℝ≥0∞) un gn u g) :
    ∃ M : ℝ≥0∞, M ≠ (⊤ : ℝ≥0∞) ∧ ∀ n, eLpNorm (un n) 1 (volume.restrict B)
      + eLpNorm (gn n) 1 (volume.restrict B) ≤ M := by
  sorry

/-- Boundedness + Rellich + identification of the limit + subsequence principle + covering. -/
lemma tendstoL1Loc_of_weak {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    {un gn u g} (h : WeakTendstoW1p Ω p q un gn u g) :
    TendstoL1Loc Ω un u := by
  -- uses `weak_restrict_ball`, `weak_L1_bounded`, `rellich_kondrachov_ball`
  sorry

lemma memW11loc_of_memW1p {Ω : Set (E d)} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g} (h : MemW1p Ω p u g) : MemW11loc Ω u := by
  sorry

/-- **Theorem 1.1**, second statement (`1 ≤ p ≤ ∞`). -/
theorem theorem_1_1_weak (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (p q : ℝ≥0∞) [p.HolderConjugate q]
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hun : ∀ n, un n ∈ NN N Ω) (hweak : WeakTendstoW1p Ω p q un gn u g) :
    u ∈ NN N Ω :=
  theorem_1_1 hN hΩo hΩb hΩc un u hun (tendstoL1Loc_of_weak hΩo hΩb hweak)
    (memW11loc_of_memW1p hΩo (ENNReal.HolderConjugate.one_le p q) hweak.mem_lim)

/-! ## 7. Guard against a vacuous theorem (not used above) -/

/-- Networks really do satisfy the Sobolev hypotheses of `theorem_1_1_weak`. -/
lemma network_memW1p {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞)
    (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) :
    ∃ g, MemW1p Ω p (network a θ c) g := by
  sorry

end ShallowReLU
