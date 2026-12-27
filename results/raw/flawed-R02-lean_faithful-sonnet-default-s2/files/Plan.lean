import Mathlib
open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- A parametrised network (1.1), `‖w i‖ = 1`. -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  unit : ∀ i, ‖w i‖ = 1

def Net.eval {d N} (θ : Net d N) (x : E d) : ℝ :=
  ∑ i, θ.a i * relu (⟪θ.w i, x⟫ + θ.b i) + θ.c

/-- `𝒩_N` on `Ω`: a.e. equal to a function of the form (1.1). -/
def NNset (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ θ : Net d N, u =ᵐ[volume.restrict Ω] θ.eval}

/-- `L¹_loc` convergence on `Ω`. -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- weak derivative in coordinate direction `j` (Mathlib has no Sobolev spaces). -/
def HasWeakPartial {d} (Ω : Set (E d)) (u g : E d → ℝ) (j : Fin d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single j 1)
      = - ∫ x in Ω, g x * φ x

def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧
  ∀ j : Fin d, ∃ g : E d → ℝ, LocallyIntegrableOn g Ω ∧ HasWeakPartial Ω u g j

def InW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
  ∀ j : Fin d, ∃ g : E d → ℝ, MemLp g p (volume.restrict Ω) ∧ HasWeakPartial Ω u g j

/-- weak (weak‑* if `p=∞`) convergence in `W^{1,p}(Ω)`, tested against `L^q`, `q = p'`. -/
def WeakConvW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q →
  (∀ n, InW1p Ω p (u n)) ∧ InW1p Ω p v ∧
  ∀ (f : Fin (d+1) → E d → ℝ), (∀ i, MemLp (f i) q (volume.restrict Ω)) →
   ∀ (gu : ℕ → Fin d → E d → ℝ) (gv : Fin d → E d → ℝ),
    (∀ n j, HasWeakPartial Ω (u n) (gu n j) j) → (∀ j, HasWeakPartial Ω v (gv j) j) →
    Tendsto (fun n => ∫ x in Ω, (u n x * f 0 x + ∑ j : Fin d, gu n j x * f j.succ x))
      atTop (𝓝 (∫ x in Ω, (v x * f 0 x + ∑ j : Fin d, gv j x * f j.succ x)))

/-! ### Preliminaries -/
def zθ {d} (θ : E d × ℝ) (x : E d) : ℝ := ⟪θ.1, x⟫ + θ.2
def Hθ {d} (θ : E d × ℝ) : Set (E d) := {x | zθ θ x = 0}
/-- affine function `x ↦ v·x + q` -/
def aff {d} (ℓ : E d × ℝ) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

lemma relu_sub_neg (t : ℝ) : relu t = relu (-t) + t := by
  sorry

/-- (2.2) -/
lemma affine_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (ℓ : E d × ℝ) :
    ∃ θ : Net d 1, ∀ x ∈ Ω, aff ℓ x = θ.eval x := sorry

/-- Lemma 2.1 -/
lemma lemma21 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := sorry

/-- Lemma 2.2 -/
lemma lemma22 {d} (x₀ : E d) (r : ℝ) (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1)
    (hB : (Hθ θ ∩ Metric.ball x₀ r).Nonempty) (q : E d × ℝ)
    (hq : InW1p (Metric.ball x₀ r) 1 ({x | 0 < zθ θ x}.indicator (aff q))) :
    ∃ A : ℝ, ∀ x, aff q x = A * zθ θ x := sorry

/-! ### Section 3 -/
/-- Output of Proposition 3.1 (after passing to the subsequence `φ`). -/
structure Sorted {d N} (Ω : Set (E d)) (net : ℕ → Net d N) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θ : Fin L → E d × ℝ
  θ_unit : ∀ k, ‖(θ k).1‖ = 1
  θ_ne : ∀ k k', k ≠ k' → Hθ (θ k) ≠ Hθ (θ k')
  sgn : Fin N → ℝ                      -- ±1: the flips of θ_{i,n}
  sgn_pm : ∀ i, sgn i = 1 ∨ sgn i = -1
  ℓ : ℕ → E d × ℝ
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (net (φ n)).eval x =
     ∑ k, ∑ i ∈ C k, (net (φ n)).a i *
        relu (⟪sgn i • (net (φ n)).w i, x⟫ + sgn i * (net (φ n)).b i) + aff (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (sgn i • (net (φ n)).w i,
        sgn i * (net (φ n)).b i)) atTop (𝓝 (θ k))
  neg_of_empty : ∀ k, Hθ (θ k) ∩ Ω = ∅ → ∀ x ∈ Ω, zθ (θ k) x < 0

namespace Sorted
variable {d N} {Ω : Set (E d)} {net : ℕ → Net d N} (S : Sorted Ω net)

def zi (i : Fin N) (n : ℕ) (x : E d) : ℝ :=
  ⟪S.sgn i • (net (S.φ n)).w i, x⟫ + S.sgn i * (net (S.φ n)).b i
def v (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, (net (S.φ n)).a i * relu (S.zi i n x)
def Kset : Set (Fin S.L) := {k | (Hθ (S.θ k) ∩ Ω).Nonempty}
/-- (4.1) as an element of `E d × ℝ` -/
def P (k : Fin S.L) (n : ℕ) : E d × ℝ :=
  (∑ i ∈ S.C k, (net (S.φ n)).a i • (S.sgn i • (net (S.φ n)).w i),
   ∑ i ∈ S.C k, (net (S.φ n)).a i * (S.sgn i * (net (S.φ n)).b i))
end Sorted

/-- Proposition 3.1 -/
theorem prop31 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (net : ℕ → Net d N) : ∃ S : Sorted Ω net,
    (∀ k, k ∉ S.Kset → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
    (Nat.card S.Kset = N → ∀ n, (S.ℓ n).1 = 0) := sorry

/-! ### Section 4–5 -/
section
variable {d N} {Ω : Set (E d)} {net : ℕ → Net d N} (S : Sorted Ω net)
  {u : E d → ℝ}

/-- Proposition 4.1 -/
theorem prop41 (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (hu : TendstoL1loc Ω (fun n => (net (S.φ n)).eval) u) (hW : InW11loc Ω u)
    (k : Fin S.L) (hk : k ∈ S.Kset) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.θ k))) := sorry

/-- Proposition 5.1 -/
theorem prop51 (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (hu : TendstoL1loc Ω (fun n => (net (S.φ n)).eval) u) (hW : InW11loc Ω u)
    (A : Fin S.L → ℝ) (hA : ∀ k ∈ S.Kset, Tendsto (S.P k) atTop (𝓝 (A k • S.θ k))) :
    ∃ ℓ₀ : E d × ℝ, Tendsto S.ℓ atTop (𝓝 ℓ₀) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k, S.Kset.indicator (fun k => A k * relu (zθ (S.θ k) x)) k + aff ℓ₀ x := sorry
end

/-- Theorem 1.1, first statement -/
theorem main {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (u : ℕ → E d → ℝ) (hun : ∀ n, u n ∈ NNset d N Ω) (v : E d → ℝ)
    (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) : v ∈ NNset d N Ω := sorry

/-- Rellich–Kondrachov on a ball (standard, not in Mathlib) -/
axiom rellich_ball {d} (x₀ : E d) (r : ℝ) (hr : 0 < r) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hw : WeakConvW1p (Metric.ball x₀ r) 1 u v) :
    Tendsto (fun n => ∫⁻ x in Metric.ball x₀ r, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- Theorem 1.1, second statement -/
theorem main_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 ≤ p) (u : ℕ → E d → ℝ) (hun : ∀ n, u n ∈ NNset d N Ω)
    (v : E d → ℝ) (hconv : WeakConvW1p Ω p u v) : v ∈ NNset d N Ω := sorry
end ShallowReLU
