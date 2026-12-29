import Mathlib
open MeasureTheory Set Filter Topology NNReal Classical
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU activation σ. -/
def relu (t : ℝ) : ℝ := max t 0

/-- A hyperplane parameter θ = (w,b), |w| = 1 (Section 2). -/
structure Theta (d : ℕ) where
  w : E d
  b : ℝ
  hw : ‖w‖ = 1

/-- z_θ(x) = w·x + b. -/
def Theta.z {d} (θ : Theta d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
/-- H_θ = zero set. -/
def Theta.H {d} (θ : Theta d) : Set (E d) := {x | θ.z x = 0}
instance {d} : TopologicalSpace (Theta d) :=
  TopologicalSpace.induced (fun θ => (θ.w, θ.b)) inferInstance

/-- -θ. -/
def Theta.neg {d} (θ : Theta d) : Theta d := ⟨-θ.w, -θ.b, by simpa using θ.hw⟩

/-- Parameters of a network (1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Theta d
  c : ℝ

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu ((p.θ i).z x) + p.c

/-- The class 𝒩_N on Ω: a.e. equal on Ω to a function of the form (1.1). -/
def NN (d : ℕ) (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, u =ᵐ[volume.restrict Ω] p.eval}

/-- Affine functions A ≅ E d × ℝ (v,q) ↦ v·x + q; convergence in A is convergence in this
finite-dimensional topology (coefficientwise). -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d} (ℓ : Aff d) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-! ### Sobolev notions (not in Mathlib) -/

/-- `g` is a weak gradient of `u` on the open set `Ω`. -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

/-- u ∈ W^{1,1}_loc(Ω). -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- u ∈ W^{1,p}(Ω) with weak gradient g. -/
def InW1p {d} (p : ENNReal) (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

/-- W^{1,p} norm (u ↦ ‖u‖_p + ‖∇u‖_p), as an infimum over weak gradients. -/
def W1pNorm {d} (p : ENNReal) (Ω : Set (E d)) (u : E d → ℝ) : ENNReal :=
  ⨅ (g : E d → E d) (_ : HasWeakGrad Ω u g),
    eLpNorm u p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω)

/-- Weak convergence in W^{1,p} (weak-* when p = ∞, q = 1), by duality with L^q:
tested against `(g₀, g)` ∈ L^q × L^q(ℝ^d). -/
def WeakConvW1p {d} (p q : ENNReal) (Ω : Set (E d)) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ (h₀ : E d → ℝ) (h : E d → E d), MemLp h₀ q (volume.restrict Ω) →
    MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, (un n x * h₀ x + inner ℝ (gn n x) (h x))) atTop
      (𝓝 (∫ x in Ω, (u x * h₀ x + inner ℝ (g x) (h x))))

/-! ### Standard results used as axioms -/

/-- Rellich–Kondrachov on a ball + weak compactness: weak convergence in W^{1,p}(Ω), 1 ≤ p ≤ ∞
(weak-* if p = ∞), of a bounded domain implies L¹_loc convergence. (Standard.) -/
axiom rellich {d} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q : ENNReal} (hpq : p.HolderConjugate q)
    {un : ℕ → E d → ℝ} {gn : ℕ → E d → E d} {u : E d → ℝ} {g : E d → E d}
    (hn : ∀ n, InW1p p Ω (un n) (gn n)) (hu : InW1p p Ω u g)
    (hw : WeakConvW1p p q Ω un gn u g) :
    ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)

/-- Weak sequential compactness of bounded sets in W^{1,p}, 1<p≤∞ (reflexivity / Banach–Alaoglu),
for Ω bounded open. -/
axiom w1p_weak_compact {d} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q : ENNReal} (hpq : p.HolderConjugate q) (hp : 1 < p)
    {un : ℕ → E d → ℝ} {gn : ℕ → E d → E d} (hn : ∀ n, InW1p p Ω (un n) (gn n))
    (hbd : ∃ R : ℝ≥0, ∀ n, eLpNorm (un n) p (volume.restrict Ω) + eLpNorm (gn n) p (volume.restrict Ω) ≤ R) :
    ∃ (φ : ℕ → ℕ) (u : E d → ℝ) (g : E d → E d), StrictMono φ ∧ InW1p p Ω u g ∧
      WeakConvW1p p q Ω (un ∘ φ) (gn ∘ φ) u g

/-! ### Section 2: Preliminaries -/

/-- (2.1) -/
lemma relu_neg_identity (a t : ℝ) : a * relu t = a * relu (-t) + a * t := by
  sorry

/-- (2.2): an affine function with v ≠ 0 costs one neuron on Ω (ρ = sup_{Ω} |x|). -/
lemma affine_one_neuron {d} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (q : ℝ) (hv : v ≠ 0) :
    ∀ x ∈ Ω, inner ℝ v x + q = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-- Lemma 2.1. -/
lemma affine_L1_limit {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ₀.eval x := by
  sorry

/-- Lemma 2.2. -/
lemma halfspace_affine_Sobolev {d} {B : Set (E d)} {c : E d} {r : ℝ}
    (hB : B = Metric.ball c r) (θ : Theta d) (hHB : (θ.H ∩ B).Nonempty) (q : Aff d)
    (hq : InW11loc B (fun x => if 0 < θ.z x then q.eval x else 0))
    (hq' : IntegrableOn (fun x => if 0 < θ.z x then q.eval x else 0) B) :
    ∃ A : ℝ, ∀ x, q.eval x = A * θ.z x := by
  sorry

/-! ### Section 3: Sorting the neurons -/

/-- Conclusion of Proposition 3.1.  `p n` are the original parameters; the new parameters `p' n`
(obtained by flipping signs θ ↦ -θ together with moving the correction into ℓ n). -/
structure Sorting {d N : ℕ} (Ω : Set (E d)) (p : ℕ → Params d N) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  L_le : L ≤ N
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun k l => Disjoint (C k) (C l)
  θ : Fin L → Theta d                       -- θ^{(k)}
  H_ne : Pairwise fun k l => (θ k).H ≠ (θ l).H
  θ' : ℕ → Fin N → Theta d                  -- θ_{i,n} after sign changes
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, (p (φ n)).eval x =
      ∑ k, (∑ i ∈ C k, (p (φ n)).a i * relu ((θ' n i).z x)) + (ℓ n).eval x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θ k)) -- topology on Theta via (w,b)

/-- v_{k,n} -/
def Sorting.v {d N} {Ω : Set (E d)} {p : ℕ → Params d N} (S : Sorting Ω p) (k : Fin S.L) (n : ℕ)
    (x : E d) : ℝ := ∑ i ∈ S.C k, (p (S.φ n)).a i * relu ((S.θ' n i).z x)

/-- K = {k : H_{θ(k)} ∩ Ω ≠ ∅} -/
def Sorting.K {d N} {Ω : Set (E d)} {p : ℕ → Params d N} (S : Sorting Ω p) : Finset (Fin S.L) :=
  Finset.univ.filter (fun k => ((S.θ k).H ∩ Ω).Nonempty)

/-- Proposition 3.1 (with (i), (ii)). Ω bounded, open, connected. -/
theorem sorting_neurons {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ S : Sorting Ω p,
      (∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
      (S.K.card = N → ∀ n, ∃ c : ℝ, ∀ x, (S.ℓ n).eval x = c) := by
  sorry

/-! ### Section 4 -/

/-- P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n} ∈ A, as an element of `Aff d`. -/
def Sorting.P {d N} {Ω : Set (E d)} {p : ℕ → Params d N} (S : Sorting Ω p) (k : Fin S.L) (n : ℕ) :
    Aff d :=
  (∑ i ∈ S.C k, (p (S.φ n)).a i • (S.θ' n i).w, ∑ i ∈ S.C k, (p (S.φ n)).a i * (S.θ' n i).b)

/-- Proposition 4.1. -/
theorem cluster_affine_limit {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) {p : ℕ → Params d N}
    (S : Sorting Ω p) {u : E d → ℝ}
    (hL1 : ∀ K ⊆ Ω, IsCompact K →
      Tendsto (fun n => ∫ x in K, |(p (S.φ n)).eval x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (A • ((S.θ k).w, (S.θ k).b))) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1. -/
theorem limit_decomposition {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) {p : ℕ → Params d N}
    (S : Sorting Ω p) {u : E d → ℝ}
    (hL1 : ∀ K ⊆ Ω, IsCompact K →
      Tendsto (fun n => ∫ x in K, |(p (S.φ n)).eval x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u)
    (A : Fin S.L → ℝ) (hA : ∀ k ∈ S.K, Tendsto (fun n => S.P k n) atTop
        (𝓝 (A k • ((S.θ k).w, (S.θ k).b)))) :
    ∃ ℓ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ S.K, A k * relu ((S.θ k).z x) + ℓ.eval x := by
  sorry

/-- Theorem 1.1, first statement. -/
theorem main_closedness {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    {un : ℕ → E d → ℝ} (hun : ∀ n, un n ∈ NN d Ω N) {u : E d → ℝ}
    (hL1 : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : u ∈ NN d Ω N := by
  sorry

/-- Theorem 1.1, second statement. -/
theorem main_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {p q : ENNReal} (hpq : p.HolderConjugate q)
    {un : ℕ → E d → ℝ} (hun : ∀ n, un n ∈ NN d Ω N) {gn : ℕ → E d → E d}
    (hn : ∀ n, InW1p p Ω (un n) (gn n)) {u : E d → ℝ} {g : E d → E d} (hu : InW1p p Ω u g)
    (hw : WeakConvW1p p q Ω un gn u g) : u ∈ NN d Ω N := by
  sorry

/-! ### Section 6 -/

/-- networks are Lipschitz, hence in W^{1,p}(Ω) -/
lemma NN_subset_W1p {d N} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : ENNReal) {u} (hu : u ∈ NN d Ω N) : ∃ g, InW1p p Ω u g := by
  sorry

/-- Corollary 6.1 (existence of minimisers). -/
theorem exists_minimiser {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {p q : ENNReal} (hpq : p.HolderConjugate q)
    (hp : 1 < p) (F : (E d → ℝ) → EReal)
    (hcoer : ∀ M : ℝ, ∃ R : ENNReal, R < ⊤ ∧ ∀ u g, InW1p p Ω u g → F u ≤ M → W1pNorm p Ω u ≤ R)
    (hlsc : ∀ (un : ℕ → E d → ℝ) (gn) (u : E d → ℝ) (g), (∀ n, InW1p p Ω (un n) (gn n)) →
      InW1p p Ω u g → WeakConvW1p p q Ω un gn u g → F u ≤ liminf (fun n => F (un n)) atTop) :
    ∃ u ∈ NN d Ω N, ∀ v ∈ NN d Ω N, F u ≤ F v := by
  sorry

/-- φ𝒩_N -/
def phiNN {d} (Ω : Set (E d)) (φ : E d → ℝ) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ v ∈ NN d Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x}

/-- Corollary 6.2. -/
theorem phiNN_closed {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {φ : E d → ℝ}
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hφl : LocallyLipschitzOn Ω φ)  -- LocallyLipschitzOn may need a name check
    {un : ℕ → E d → ℝ} (hun : ∀ n, un n ∈ phiNN Ω φ N) {u : E d → ℝ}
    (hL1 : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : u ∈ phiNN Ω φ N := by
  sorry

/-- Example 6.3 / 6.4 (sharpness): Ω = (-1,1), N = 2, n σ(x+1/n) - n σ(x) → 1_{x>0}, not in any 𝒩_M. -/
theorem example_6_3 :
    (∀ x : ℝ, Tendsto (fun n : ℕ => (n:ℝ) * relu (x + 1/n) - n * relu x) atTop
        (𝓝 (if 0 < x then 1 else 0))) ∧
    (∀ M, ¬ ∃ v ∈ NN 1 (Metric.ball (0 : E 1) 1) M,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E 1) 1)), v x = if 0 < x 0 then 1 else 0) := by
  sorry

end ShallowReLU
