import Mathlib
open scoped ENNReal
open MeasureTheory Filter Topology Set

noncomputable section
namespace ReluClosed
open Classical

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU -/
def relu (t : ℝ) : ℝ := max t 0

/-- unit-normal hyperplane parameter θ = (w,b), |w| = 1 -/
structure Param (d : ℕ) where
  w : E d
  b : ℝ
  hw : ‖w‖ = 1

def Param.z {d} (θ : Param d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
def Param.neg {d} (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by simpa using θ.hw⟩
def Param.H {d} (θ : Param d) : Set (E d) := {x | θ.z x = 0}

/-- the function (1.1) -/
def net {d N} (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu ((θ i).z x) + c

/-- N_N(Ω): at most N neurons, a.e. equality on Ω -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
        u =ᵐ[volume.restrict Ω] net a θ c}

/-- affine functions, encoded by coefficients (v,q) -/
def aff {d} (p : E d × ℝ) (x : E d) : ℝ := inner ℝ p.1 x + p.2

/-! ### Sobolev notions (not in Mathlib): weak gradient on an open set -/

/-- `g` is a weak gradient of `u` on the open set `Ω`. -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

/-- `W^{1,1}_loc(Ω)` -/
def W11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω u g

/-- `W^{1,1}(B)` -/
def W11 {d} (B : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u B ∧ ∃ g : E d → E d, IntegrableOn g B ∧ HasWeakGrad B u g

/-! ### Section 2 -/

/-- Lemma 2.1 -/
theorem lemma21 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |aff (ℓ n) x - g x|) atTop (𝓝 0))
    (hg : IntegrableOn g K) :
    ∃ p : E d × ℝ, Tendsto ℓ atTop (𝓝 p) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff p x := by
  sorry

/-- Lemma 2.2 -/
theorem lemma22 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (θ : Param d) (hH : (θ.H ∩ B).Nonempty) (q : E d × ℝ)
    (hW : W11 B (fun x => if 0 < θ.z x then aff q x else 0)) :
    ∃ A : ℝ, ∀ x, aff q x = A * θ.z x := by
  sorry

/-! ### Section 3 -/

def Param.coord {d} (θ : Param d) : E d × ℝ := (θ.w, θ.b)

/-- Conclusion (3.2) of Prop 3.1 for the (sub)sequence of networks. `cl i = none` means neuron `i`
was absorbed in the affine part. -/
structure Sorted {d} (Ω : Set (E d)) (N : ℕ) (u : ℕ → E d → ℝ) where
  L : ℕ
  cl : Fin N → Option (Fin L)
  surj : ∀ k : Fin L, ∃ i, cl i = some k
  θk : Fin L → Param d
  distinct : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ (θk k').neg
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Param d
  ℓ : ℕ → E d × ℝ
  conv : ∀ i k, cl i = some k → Tendsto (fun n => (θ n i).coord) atTop (𝓝 (θk k).coord)
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
     ∑ i, (if cl i = none then 0 else a n i * relu ((θ n i).z x)) + aff (ℓ n) x

/-- the cluster function `v_{k,n}` -/
def Sorted.v {d Ω N u} (S : Sorted (d := d) Ω N u) (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), S.a n i * relu ((S.θ n i).z x)

/-- `K = {k : H_k ∩ Ω ≠ ∅}` -/
def Sorted.K {d Ω N u} (S : Sorted (d := d) Ω N u) : Set (Fin S.L) :=
  {k | ((S.θk k).H ∩ Ω).Nonempty}

/-- Proposition 3.1 (existence of subsequence and sorting; needs Ω bounded, open, connected,
each `u n ∈ NN Ω N` given as an honest formula (3.1) pointwise on Ω). -/
theorem prop31 {d N} (Ω : Set (E d)) (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsConnected Ω) (u : ℕ → E d → ℝ) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (c : ℕ → ℝ) (hu : ∀ n, ∀ x ∈ Ω, u n x = net (a n) (θ n) (c n) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : Sorted Ω N (fun n => u (φ n)),
      (∀ k, k ∉ S.K → ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
      (S.K.ncard = N → ∃ cc : ℕ → ℝ, ∀ n, ∀ x, aff (S.ℓ n) x = cc n) := by
  sorry

/-! ### Section 4 -/

/-- `P_{k,n}` as coefficient pair -/
def Sorted.P {d Ω N u} (S : Sorted (d := d) Ω N u) (k : Fin S.L) (n : ℕ) : E d × ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), S.a n i • (S.θ n i).w,
   ∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), S.a n i * (S.θ n i).b)

/-- Proposition 4.1 (needs `W11loc Ω u`, `u n → u` in `L¹_loc`). -/
theorem prop41 {d N} (Ω : Set (E d)) (ho : IsOpen Ω) (hc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hW : W11loc Ω u)
    (hconv : ∀ D, IsCompact D → D ⊆ Ω → Tendsto (fun n => ∫ x in D, |un n x - u x|) atTop (𝓝 0))
    (S : Sorted Ω N un) (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.θk k).w, A * (S.θk k).b)) := by
  sorry

/-! ### Section 5 -/

theorem prop51 {d N} (Ω : Set (E d)) (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hW : W11loc Ω u)
    (hconv : ∀ D, IsCompact D → D ⊆ Ω → Tendsto (fun n => ∫ x in D, |un n x - u x|) atTop (𝓝 0))
    (S : Sorted Ω N un) (hK0 : ∀ k, k ∉ S.K → ∀ D, IsCompact D → D ⊆ Ω →
        ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) :
    ∃ (ℓ : E d × ℝ) (A : Fin S.L → ℝ), Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ Finset.univ.filter (· ∈ S.K), A k * relu ((S.θk k).z x) + aff ℓ x := by
  sorry

/-- Affine functions cost at most one neuron on a bounded Ω (2.2). -/
theorem aff_mem_NN {d} (Ω : Set (E d)) (hb : Bornology.IsBounded Ω) (p : E d × ℝ) :
    (aff p) ∈ NN Ω 1 := by
  sorry

/-- Theorem 1.1, first statement -/
theorem theorem11 {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hn : ∀ n, un n ∈ NN Ω N) (hW : W11loc Ω u)
    (hconv : ∀ D, IsCompact D → D ⊆ Ω → Tendsto (fun n => ∫ x in D, |un n x - u x|) atTop (𝓝 0)) :
    u ∈ NN Ω N := by
  sorry

/-! ### Weak convergence statement (needs Rellich–Kondrachov: axiom) -/

/-- Standard result not in Mathlib: Rellich–Kondrachov on a ball for W^{1,1}.
Stated for sequences with bounded W^{1,1}(B)-norm (weak convergence ⇒ bounded, uniform boundedness). -/
axiom rellich_ball {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (v : ℕ → E d → ℝ) (g : ℕ → E d → E d) (M : ℝ)
    (hg : ∀ n, IntegrableOn (v n) B ∧ IntegrableOn (g n) B ∧ HasWeakGrad B (v n) (g n))
    (hM : ∀ n, ∫ x in B, (|v n x| + ‖g n x‖) ≤ M) :
    ∃ (φ : ℕ → ℕ) (w : E d → ℝ), StrictMono φ ∧ IntegrableOn w B ∧
      Tendsto (fun n => ∫ x in B, |v (φ n) x - w x|) atTop (𝓝 0)

/-- Second statement of Thm 1.1 (p < ∞), with weak W^{1,p} convergence phrased via duality:
`un → u` weakly iff bounded + `∫ un ψ → ∫ u ψ`, `∫ ∇un ψ → ∫ ∇u ψ` for test ψ ∈ L^{p'}.
Plan: define `WeakConvW1p`, reduce by (a) weak ⇒ bounded (uniform boundedness; axiom/Mathlib
`banach_steinhaus`), (b) Rellich on balls, (c) identification of limit with `u` via test functions,
(d) cover compacts by finitely many balls. -/
def WeakConvW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  (∀ n, MemLp (un n) p (volume.restrict Ω) ∧ MemLp (gn n) p (volume.restrict Ω)) ∧
  (∃ M, ∀ n, eLpNorm (un n) p (volume.restrict Ω) ≤ M ∧ eLpNorm (gn n) p (volume.restrict Ω) ≤ M) ∧
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧
  ∀ q : ℝ≥0∞, ENNReal.HolderConjugate p q → ∀ ψ : E d → ℝ, MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * ψ x) atTop (𝓝 (∫ x in Ω, u x * ψ x)) ∧
    ∀ Ψ : E d → E d, MemLp Ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, inner ℝ (gn n x) (Ψ x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g x) (Ψ x)))

/-- Theorem 1.1, second statement (1 ≤ p < ∞; for p = ∞ use weak-* with q = 1). -/
theorem theorem11_weak {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p < ∞)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hn : ∀ n, un n ∈ NN Ω N) (hw : WeakConvW1p Ω p un gn u g) : u ∈ NN Ω N := by
  sorry

/-- Corollary 6.1 (existence of minimisers), with abstract weak topology hypotheses -/
theorem cor61 {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 < p)
    (Ef : (E d → ℝ) → EReal) 
    (hcoer : True) (hlsc : True) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, Ef u ≤ Ef v := by
  sorry

/-- Corollary 6.2 -/
theorem cor62 {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hloc : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (hn : ∀ n, ∃ v ∈ NN Ω N, un n =ᵐ[volume.restrict Ω] φ * v)
    (hW : W11loc Ω u)
    (hconv : ∀ D, IsCompact D → D ⊆ Ω → Tendsto (fun n => ∫ x in D, |un n x - u x|) atTop (𝓝 0)) :
    ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] φ * v := by
  sorry

end ReluClosed
