import Mathlib
open MeasureTheory Set Filter Topology

noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- parameters of a width-N network (1.1) with unit weights -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- `u ∈ 𝒩_N` : a.e. on Ω equal to a network. -/
def IsNN {d} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ p : Params d N, u =ᵐ[volume.restrict Ω] p.eval

/-- weak gradient on Ω (test functions: smooth, compactly supported in Ω) -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i, ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x, g i x * φ x

def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω volume ∧
  ∃ g : Fin d → E d → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω volume) ∧ HasWeakGrad Ω u g

/-- hyperplane data: θ = (w,b), z_θ(x) = w·x + b -/
def z {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b
def A {d} : Submodule ℝ (E d → ℝ) :=      -- affine functions
  Submodule.span ℝ (range (fun i : Option (Fin d) =>
    match i with | none => fun _ => (1:ℝ) | some j => fun x => x j))
def IsAffine {d} (f : E d → ℝ) : Prop := ∃ (v : E d) (q : ℝ), ∀ x, f x = inner ℝ v x + q

/-! ### Preliminaries -/
theorem relu_sub_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right]

/-- (2.2) -/
theorem affine_cost {d} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (ρ : ℝ)
    (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) (v : E d) (q : ℝ) (hv : v ≠ 0) :
    ∀ x ∈ Ω, inner ℝ v x + q = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := sorry

/-- Lemma 2.1 (stated for sequences of affine maps given by coefficients). -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (v : ℕ → E d) (q : ℕ → ℝ) (g : E d → ℝ)
    (hg : Tendsto (fun n => ∫ x in K, |inner ℝ (v n) x + q n - g x|) atTop (𝓝 0)) :
    ∃ (v₀ : E d) (q₀ : ℝ), Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = inner ℝ v₀ x + q₀ := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (hHB : ∃ x ∈ B, z w b x = 0)
    (v : E d) (q : ℝ)
    (h : InW11loc B (fun x => if 0 < z w b x then inner ℝ v x + q else 0)
         ∧ IntegrableOn (fun x => if 0 < z w b x then inner ℝ v x + q else 0) B) :
    ∃ α : ℝ, ∀ x, inner ℝ v x + q = α * z w b x := sorry

/-! ### Section 3: sorting neurons -/

structure Cluster (d : ℕ) where
  θ : E d × ℝ     -- (w,b) limiting hyperplane

/-- Conclusion of Prop 3.1, packaged. `σ k` records the sign flips; `C : Fin N → Option (Fin L)` the
cluster of each neuron (`none` = absorbed in ℓₙ). -/
structure Sorting {d N} (Ω : Set (E d)) (p : ℕ → Params d N) (L : ℕ) where
  C : Fin N → Option (Fin L)
  θ : Fin L → E d × ℝ
  θunit : ∀ k, ‖(θ k).1‖ = 1
  distinct : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ (-(θ k').1, -(θ k').2)
  nonempty : ∀ k, ∃ i, C i = some k
  sgn : ℕ → Fin N → Bool                      -- flipped neurons (after reindexing)
  ℓ : ℕ → E d → ℝ
  ℓ_affine : ∀ n, IsAffine (ℓ n)
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (p n).eval x =
     ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => C i = some k),
        (p n).a i * relu (z ((if sgn n i then -1 else 1) • (p n).w i) ((if sgn n i then -1 else 1) * (p n).b i) x)
     + ℓ n x
  conv : ∀ i k, C i = some k →
     Tendsto (fun n => (((if sgn n i then -1 else 1) • (p n).w i), (if sgn n i then -1 else 1) * (p n).b i))
       atTop (𝓝 (θ k))

/-- Proposition 3.1 (i),(ii) are then separate fields/lemmas about `Sorting`. -/
def Sorting.K {d N Ω p L} (S : Sorting (d := d) (N := N) Ω p L) : Set (Fin L) :=
  {k | ∃ x ∈ Ω, z (S.θ k).1 (S.θ k).2 x = 0}

theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (S : Sorting Ω (p ∘ φ) L), L ≤ N ∧
      -- (i)
      (∀ k ∉ S.K, ∀ D, IsCompact D → D ⊆ Ω → ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => S.C i = some k),
            (p (φ n)).a i * relu (z ((if S.sgn n i then -1 else 1) • (p (φ n)).w i)
                                    ((if S.sgn n i then -1 else 1) * (p (φ n)).b i) x) = 0) ∧
      -- (ii)
      (S.K.ncard = N → ∀ n, ∃ c, ∀ x, S.ℓ n x = c) := sorry

/-! ### Section 4 -/

/-- `P_{k,n}` of (4.1) -/
def Sorting.P {d N Ω p L} (S : Sorting (d := d) (N := N) Ω p L) (k : Fin L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.C i = some k),
    (p n).a i * z ((if S.sgn n i then -1 else 1) • (p n).w i) ((if S.sgn n i then -1 else 1) * (p n).b i) x

/-- Real statement of Prop 4.1: hypotheses `un → u` in `L¹loc(Ω)` and `u ∈ W^{1,1}_loc`. -/
def L1locConv {d} (Ω : Set (E d)) (f : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ D, IsCompact D → D ⊆ Ω → Tendsto (fun n => ∫ x in D, |f n x - u x|) atTop (𝓝 0)

theorem prop_4_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (p : ℕ → Params d N) {L} (S : Sorting Ω p L) (u : E d → ℝ)
    (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : InW11loc Ω u) (k : Fin L) (hk : k ∈ S.K) :
    ∃ Ak : ℝ, ∀ x,   -- pointwise convergence of affine maps = coefficientwise convergence
      Tendsto (fun n => S.P k n x) atTop (𝓝 (Ak * z (S.θ k).1 (S.θ k).2 x)) := sorry

/-! ### Section 5 -/

open Classical in
theorem prop_5_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (p : ℕ → Params d N) {L} (S : Sorting Ω p L) (u : E d → ℝ)
    (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : InW11loc Ω u) :
    ∃ (Ak : Fin L → ℝ) (ℓ : E d → ℝ), IsAffine ℓ ∧
      (∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ (Finset.univ.filter (fun k => k ∈ S.K)), Ak k * relu (z (S.θ k).1 (S.θ k).2 x) + ℓ x)
      ∧ (S.K.ncard = N → ∃ c, ∀ x, ℓ x = c) := sorry

/-- Theorem 1.1, first part -/
theorem main {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, IsNN Ω N (un n)) (hconv : L1locConv Ω un u) (hu : InW11loc Ω u) :
    IsNN Ω N u := sorry

/-! ### Weak convergence and the second statement of Theorem 1.1 -/

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g`, and `L^p` bounds. -/
def InW1p {d} (Ω : Set (E d)) (p : ENNReal) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  IsOpen Ω ∧ HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ ∀ i, MemLp (g i) p (volume.restrict Ω)

/-- weak convergence in `W^{1,p}(Ω)`, 1 ≤ p < ∞: it is weak convergence of `(u, ∇u)` in `L^p`
(by Hahn–Banach / Riesz representation this is equivalent to weak convergence in the Banach space).
For `p = ∞` the same formula with `q = 1` is the weak-* convergence. -/
def WeakConvW1p {d} (Ω : Set (E d)) (p q : ENNReal) (_ : p.HolderConjugate q)
    (un : ℕ → E d → ℝ) (gn : ℕ → Fin d → E d → ℝ) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x)) ∧
    ∀ i, Tendsto (fun n => ∫ x in Ω, gn n i x * h x) atTop (𝓝 (∫ x in Ω, g i x * h x))

/-- AXIOM (Rellich–Kondrachov, in the form "the embedding W^{1,1}(B) ↪ L¹(B) is compact", hence maps
weakly convergent sequences to norm convergent ones). `B` is a ball, `W^{1,1}(B)`-weak convergence is
`WeakConvW1p B 1 ∞`. -/
axiom rellich_weak {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (un : ℕ → E d → ℝ) (gn : ℕ → Fin d → E d → ℝ) (u : E d → ℝ) (g : Fin d → E d → ℝ)
    (hn : ∀ n, InW1p B 1 (un n) (gn n)) (hu : InW1p B 1 u g)
    (hw : WeakConvW1p B 1 ⊤ ENNReal.HolderConjugate.one_top un gn u g) :
    Tendsto (fun n => ∫ x in B, |un n x - u x|) atTop (𝓝 0)

/-- Theorem 1.1, second part. Needs: restriction W^{1,p}(Ω) → W^{1,1}(B) is weak-weak continuous
(a lemma to prove: test against `h·1_B`), and a finite-cover argument for compacts. -/
theorem main_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p q : ENNReal) (hpq : p.HolderConjugate q) (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (gn : ℕ → Fin d → E d → ℝ) (u : E d → ℝ) (g : Fin d → E d → ℝ)
    (hn : ∀ n, IsNN Ω N (un n) ∧ InW1p Ω p (un n) (gn n)) (hu : InW1p Ω p u g)
    (hw : WeakConvW1p Ω p q hpq un gn u g) : IsNN Ω N u := sorry

end ShallowReLU
