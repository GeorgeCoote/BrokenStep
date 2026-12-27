import Mathlib
open MeasureTheory Filter Topology Set ENNReal
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- Hyperplane parameters θ = (w,b), |w| = 1, with z_θ(x) = w·x + b. -/
structure Hyp (d : ℕ) where
  w : E d
  b : ℝ
  norm_w : ‖w‖ = 1
def Hyp.z {d} (θ : Hyp d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
def Hyp.neg {d} (θ : Hyp d) : Hyp d := ⟨-θ.w, -θ.b, by simp [θ.norm_w]⟩
def Hyp.H {d} (θ : Hyp d) : Set (E d) := {x | θ.z x = 0}
/-- topology on Hyp via the embedding (w,b) -/
instance {d} : TopologicalSpace (Hyp d) := TopologicalSpace.induced (fun θ => (θ.w, θ.b)) inferInstance

/-- Parameters of a width-N shallow network (1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Hyp d
  c : ℝ
def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu ((p.θ i).z x) + p.c

/-- N_N : functions a.e. equal on Ω to a network with at most N neurons. -/
def netSet {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x}

/-- affine functions x ↦ v·x + q, identified with E d × ℝ (the space A, convergence = coefficientwise) -/
def affEval {d} (m : E d × ℝ) (x : E d) : ℝ := inner ℝ m.1 x + m.2

/-- Weak gradient on an open set U (tested against C_c^∞(U)). -/
def HasWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ v : E d,
    ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, φ x * inner ℝ (g x) v

/-- u ∈ W^{1,1}_loc(Ω) -/
def MemW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω u g
/-- u ∈ W^{1,1}(U) -/
def MemW11 {d} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u U ∧ ∃ g : E d → E d, IntegrableOn g U ∧ HasWeakGrad U u g
/-- u ∈ W^{1,p}(Ω) -/
def MemW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ ∃ g : E d → E d, MemLp g p (volume.restrict Ω) ∧ HasWeakGrad Ω u g

/-- weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω), tested against L^q, q the dual exponent -/
def WeakConvW1p {d} (Ω : Set (E d)) (p q : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ ψ : E d → ℝ, MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * ψ x) atTop (𝓝 (∫ x in Ω, u x * ψ x)) ∧
    ∀ v : E d, Tendsto (fun n => ∫ x in Ω, inner ℝ (gn n x) v * ψ x) atTop
      (𝓝 (∫ x in Ω, inner ℝ (g x) v * ψ x))

def L1locConv {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)

/-! ## Standard results taken as axioms -/

/-- Rellich–Kondrachov on a ball: bounded in W^{1,1}(B) ⇒ L¹(B)-convergent subsequence. -/
axiom rellich_ball {d} (B : Set (E d)) (hB : ∃ c r, 0 < r ∧ B = Metric.ball c r)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (hg : ∀ n, HasWeakGrad B (un n) (gn n))
    (hb : ∃ C, ∀ n, ∫ x in B, (|un n x| + ‖gn n x‖) ≤ C) (hint : ∀ n, IntegrableOn (un n) B)
    (hgi : ∀ n, IntegrableOn (gn n) B) :
    ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧ IntegrableOn v B ∧
      Tendsto (fun n => ∫ x in B, |un (φ n) x - v x|) atTop (𝓝 0)
/- (Also used, but available in Mathlib/standard: divergence theorem on half-spaces
   [or Fubini + FTC], dominated convergence, Banach–Alaoglu/reflexivity of W^{1,p}.) -/

/-! ## Section 2 -/

lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2): an affine function costs at most one neuron on bounded Ω -/
lemma affine_is_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (v : E d) (hv : v ≠ 0) (q : ℝ) :
    ∃ (θ : Hyp d) (a c : ℝ), ∀ x ∈ Ω, inner ℝ v x + q = a * relu (θ.z x) + c := sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |affEval (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ m : E d × ℝ, Tendsto ℓ atTop (𝓝 m) ∧ ∀ᵐ x ∂(volume.restrict K), g x = affEval m x := sorry

/-- Lemma 2.2 -/
lemma halfspace_W11 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (θ : Hyp d) (hH : (θ.H ∩ B).Nonempty) (q : E d × ℝ)
    (hW : MemW11 B (fun x => if 0 < θ.z x then affEval q x else 0)) :
    ∃ A : ℝ, ∀ x, affEval q x = A * θ.z x := sorry

/-! ## Section 3 -/

/-- The data of Proposition 3.1 (after passing to a subsequence). `a n i` are the output weights of u_n,
`θ' n i` the (possibly sign–flipped) hyperplanes, `C k` the clusters, `ℓ n` the affine remainder. -/
structure Decomp {d} (N : ℕ) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (a : ℕ → Fin N → ℝ) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  θ : Fin L → Hyp d
  θ' : ℕ → Fin N → Hyp d
  ℓ : ℕ → E d × ℝ
  disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  nonempty : ∀ k, (C k).Nonempty
  distinct : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ (θ k').neg
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ k, ∑ i ∈ C k, a n i * relu ((θ' n i).z x) + affEval (ℓ n) x
  tendsto : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θ k))

/-- K = indices of limiting hyperplanes meeting Ω -/
def Decomp.K {d N Ω u a} (D : Decomp (d := d) N Ω u a) : Set (Fin D.L) := {k | (D.θ k).H ∩ Ω ≠ ∅}

/-- Proposition 3.1 -/
theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ D : Decomp N Ω (fun n => (p (φ n)).eval) (fun n i => (p (φ n)).a i),
        (∀ k, k ∉ D.K → ∀ Dc : Set (E d), IsCompact Dc → Dc ⊆ Ω → ∀ᶠ n in atTop,
            ∀ x ∈ Dc, ∑ i ∈ D.C k, (p (φ n)).a i * relu ((D.θ' n i).z x) = 0) ∧
        (Nat.card D.K = N → ∀ n, (D.ℓ n).1 = 0) := sorry

/-! ## Section 4 -/

/-- Proposition 4.1 -/
theorem prop_4_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (a : ℕ → Fin N → ℝ) (D : Decomp N Ω u a)
    (hu : L1locConv Ω u v) (hv : MemW11loc Ω v) (k : Fin D.L) (hk : k ∈ D.K) :
    ∃ A : ℝ, Tendsto (fun n => (∑ i ∈ D.C k, a n i • ((D.θ' n i).w, (D.θ' n i).b) : E d × ℝ))
      atTop (𝓝 (A • ((D.θ k).w, (D.θ k).b))) := sorry

/-! ## Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (a : ℕ → Fin N → ℝ) (D : Decomp N Ω u a)
    (hu : L1locConv Ω u v) (hv : MemW11loc Ω v) :
    ∃ (A : Fin D.L → ℝ) (ℓ : E d × ℝ), Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), v x = ∑ k ∈ D.K.toFinite.toFinset, A k * relu ((D.θ k).z x) + affEval ℓ x := sorry

/-- Theorem 1.1, first statement -/
theorem main_theorem {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ netSet Ω N) (u : E d → ℝ)
    (hconv : L1locConv Ω un u) (hu : MemW11loc Ω u) : u ∈ netSet Ω N := sorry

/-- Theorem 1.1, second statement (1 ≤ p ≤ ∞, q dual exponent) -/
theorem main_theorem_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p q : ℝ≥0∞) (hpq : p.HolderConjugate q)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ netSet Ω N) (gn : ℕ → E d → E d)
    (hgn : ∀ n, HasWeakGrad Ω (un n) (gn n)) (u : E d → ℝ) (g : E d → E d)
    (hu : MemW1p Ω p u) (hg : HasWeakGrad Ω u g) (hw : WeakConvW1p Ω p q un gn u g) :
    u ∈ netSet Ω N := sorry

/-! ## Section 6 -/
theorem corollary_6_1 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p q : ℝ≥0∞) (hp : 1 < p) (hpq : p.HolderConjugate q)
    (Eg : (E d → ℝ) → EReal) (W1p_norm : (E d → ℝ) → ℝ) 
    (coercive : ∀ M : ℝ, ∃ R, ∀ u, MemW1p Ω p u → Eg u ≤ M → W1p_norm u ≤ R)
    (wlsc : ∀ (un : ℕ → E d → ℝ) (gn) (u) (g), (∀ n, MemW1p Ω p (un n)) → MemW1p Ω p u →
        (∀ n, HasWeakGrad Ω (un n) (gn n)) → HasWeakGrad Ω u g → WeakConvW1p Ω p q un gn u g →
        Eg u ≤ liminf (fun n => Eg (un n)) atTop) :
    ∃ u ∈ netSet Ω N, ∀ v ∈ netSet Ω N, Eg u ≤ Eg v := sorry

theorem corollary_6_2 {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (φ : E d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v ∈ netSet Ω N, ∀ x ∈ Ω, un n x = φ x * v x) (u : E d → ℝ)
    (hconv : L1locConv Ω un u) (hu : MemW11loc Ω u) :
    ∃ v ∈ netSet Ω N, ∀ x ∈ Ω, u x = φ x * v x := sorry

end ShallowReLU
