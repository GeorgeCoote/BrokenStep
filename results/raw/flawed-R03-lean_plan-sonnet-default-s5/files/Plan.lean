import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU -/
def relu (t : ℝ) : ℝ := max t 0

/-- `z_θ(x) = w·x + b` -/
def z {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b

/-- Affine function `x ↦ v·x + q`. -/
def aff {d} (v : E d) (q : ℝ) (x : E d) : ℝ := inner ℝ v x + q

/-- Pointwise network (1.1) with `N` neurons, unit weights. -/
def netFun {d N} (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (w i) (b i) x) + c

/-- `NN_N(Ω)`: a.e. on `Ω` equal to a network. -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ),
      (∀ i, ‖w i‖ = 1) ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = netFun a w b c x}

/-! ### Sobolev notions (not in Mathlib) -/

/-- `g` is the weak `i`-th partial derivative of `u` on the open set `Ω`. -/
def HasWeakDeriv {d} (Ω : Set (E d)) (i : Fin d) (u g : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x in Ω, g x * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g : Fin d → E d → ℝ, ∀ i, HasWeakDeriv Ω i u (g i)

/-- `u ∈ W^{1,p}(Ω)`, `p ∈ [1,∞]`. -/
def InW1p {d} (p : ENNReal) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g : Fin d → E d → ℝ, MemLp u p (volume.restrict Ω) ∧
    ∀ i, MemLp (g i) p (volume.restrict Ω) ∧ HasWeakDeriv Ω i u (g i)

/-- Weak (p<∞) / weak-* (p=∞) convergence in `W^{1,p}`, expressed through the pairing with
`L^q × (L^q)^d`, `q` the conjugate exponent (these functionals represent the dual). -/
def WeakConvW1p {d} (p : ENNReal) (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ q : ENNReal, p.HolderConjugate q →
  ∀ (h : Fin (d+1) → E d → ℝ), (∀ j, MemLp (h j) q (volume.restrict Ω)) →
  ∀ (gn : ℕ → Fin d → E d → ℝ) (g : Fin d → E d → ℝ),
    (∀ n i, HasWeakDeriv Ω i (un n) (gn n i)) → (∀ i, HasWeakDeriv Ω i u (g i)) →
    Tendsto (fun n => ∫ x in Ω, (un n x * h 0 x + ∑ i, gn n i x * h i.succ x)) atTop
      (𝓝 (∫ x in Ω, (u x * h 0 x + ∑ i, g i x * h i.succ x)))

/-- `L¹_loc` convergence. -/
def TendstoL1loc {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)

/-- `‖u‖_{W^{1,p}} ≤ R` (each of `u`, `∂ᵢu` has `L^p(Ω)` norm ≤ R). -/
def W1pBdd {d} (p : ENNReal) (Ω : Set (E d)) (R : ℝ) (u : E d → ℝ) : Prop :=
  ∃ g : Fin d → E d → ℝ, (∀ i, HasWeakDeriv Ω i u (g i)) ∧
    eLpNorm u p (volume.restrict Ω) ≤ ENNReal.ofReal R ∧
    ∀ i, eLpNorm (g i) p (volume.restrict Ω) ≤ ENNReal.ofReal R

/-! ### Standard results admitted -/

/-- Reflexivity / Banach–Alaoglu (weak-* for `p=∞`) for `W^{1,p}(Ω)`, `1<p≤∞`. -/
axiom W1p_weak_compact {d} (p : ENNReal) (hp : 1 < p) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (R : ℝ) (un : ℕ → E d → ℝ) (h : ∀ n, W1pBdd p Ω R (un n)) :
    ∃ (φ : ℕ → ℕ) (u : E d → ℝ), StrictMono φ ∧ InW1p p Ω u ∧ WeakConvW1p p Ω (un ∘ φ) u


/-- Rellich–Kondrachov on a ball, `W^{1,1}(B) ↪↪ L¹(B)`, in the form we need:
weak convergence in `W^{1,1}(B)` implies strong `L¹(B)` convergence. -/
axiom rellich_ball {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : WeakConvW1p 1 B un u) :
    Tendsto (fun n => ∫ x in B, |un n x - u x|) atTop (𝓝 0)

/-! ### Preliminaries -/

lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [max_eq_left, max_eq_right, h]

/-- (2.2): an affine function costs one neuron on a bounded Ω. -/
lemma aff_eq_relu {d} (v : E d) (hv : v ≠ 0) (q ρ : ℝ) (Ω : Set (E d))
    (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) :
    ∀ x ∈ Ω, aff v q x = ‖v‖ * relu (z (‖v‖⁻¹ • v) ρ x) + (q - ‖v‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (v : ℕ → E d) (q : ℕ → ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |aff (v n) (q n) x - g x|) atTop (𝓝 0)) :
    ∃ (v₀ : E d) (q₀ : ℝ), Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = aff v₀ q₀ x := by
  sorry

/-- Lemma 2.2 -/
lemma halfspace_affine {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (hHB : ∃ x ∈ B, z w b x = 0) (v : E d) (q : ℝ)
    (hW : InW11loc B (fun x => if 0 < z w b x then aff v q x else 0)) :
    ∃ A : ℝ, ∀ x, aff v q x = A * z w b x := by
  sorry

/-! ### Section 3: sorting neurons -/

/-- Output of Prop. 3.1 (after passing to the subsequence `φ`).  Neurons with `i ∈ I` are
clustered by `κ : Fin N → Fin L`; the rest are absorbed into the affine part. -/
structure Clustering {d} (N : ℕ) (Ω : Set (E d))
    (a : ℕ → Fin N → ℝ) (w : ℕ → Fin N → E d) (b : ℕ → Fin N → ℝ) (c : ℕ → ℝ)
    (u : ℕ → E d → ℝ) where
  L : ℕ
  hL : L ≤ N
  I : Finset (Fin N)
  κ : Fin N → Fin L
  κ_surj : ∀ k, ∃ i ∈ I, κ i = k
  wθ : Fin L → E d
  bθ : Fin L → ℝ
  wθ_unit : ∀ k, ‖wθ k‖ = 1
  distinct : ∀ k k', k ≠ k' → ¬ (wθ k = wθ k' ∧ bθ k = bθ k') ∧ ¬ (wθ k = -wθ k' ∧ bθ k = -bθ k')
  /- new (sign-flipped) parameters -/
  a' : ℕ → Fin N → ℝ
  w' : ℕ → Fin N → E d
  b' : ℕ → Fin N → ℝ
  w'_unit : ∀ n i, ‖w' n i‖ = 1
  conv_w : ∀ i ∈ I, Tendsto (fun n => w' n i) atTop (𝓝 (wθ (κ i)))
  conv_b : ∀ i ∈ I, Tendsto (fun n => b' n i) atTop (𝓝 (bθ (κ i)))
  vℓ : ℕ → E d
  qℓ : ℕ → ℝ
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ i ∈ I, a' n i * relu (z (w' n i) (b' n i) x) + aff (vℓ n) (qℓ n) x

/-- `K = {k | H_k ∩ Ω ≠ ∅}` -/
def Clustering.K {d N Ω a w b c u} (C : @Clustering d N Ω a w b c u) : Set (Fin C.L) :=
  {k | ∃ x ∈ Ω, z (C.wθ k) (C.bθ k) x = 0}

/-- Proposition 3.1 -/
theorem prop_sorting {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω)
    (a : ℕ → Fin N → ℝ) (w : ℕ → Fin N → E d) (b : ℕ → Fin N → ℝ) (c : ℕ → ℝ)
    (hw : ∀ n i, ‖w n i‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ C : Clustering N Ω (a ∘ φ) (w ∘ φ) (b ∘ φ) (c ∘ φ)
          (fun n => netFun (a n) (w n) (b n) (c n)),
        -- (i)
        (∀ k ∉ C.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
            ∑ i ∈ C.I.filter (fun i => C.κ i = k), C.a' n i * relu (z (C.w' n i) (C.b' n i) x) = 0) ∧
        -- (ii)
        (C.K.ncard = N → ∀ n, C.vℓ n = 0) := by
  sorry

/-! ### Section 4 -/

/-- `P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n}` as an affine function (coefficients). -/
def Pcoef {d N} (C : Finset (Fin N)) (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) :
    E d × ℝ := (∑ i ∈ C, a i • w i, ∑ i ∈ C, a i * b i)

/-- Proposition 4.1 (stated for a general cluster sequence). -/
theorem prop_cluster_affine {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω)
    {a : ℕ → Fin N → ℝ} {w : ℕ → Fin N → E d} {b : ℕ → Fin N → ℝ} {u : ℕ → E d → ℝ}
    {u₀ : E d → ℝ}
    (C : @Clustering d N Ω a w b (fun _ => 0) u) (k : Fin C.L) (hk : k ∈ C.K)
    (hu : TendstoL1loc Ω u u₀) (hu₀ : InW11loc Ω u₀) :
    ∃ A : ℝ, Tendsto (fun n => (Pcoef (C.I.filter (fun i => C.κ i = k)) (C.a' n) (C.w' n) (C.b' n)))
      atTop (𝓝 (A • C.wθ k, A * C.bθ k)) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop_limit_decomposition {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {a : ℕ → Fin N → ℝ} {w : ℕ → Fin N → E d} {b : ℕ → Fin N → ℝ}
    {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (C : @Clustering d N Ω a w b (fun _ => 0) u)
    (hu : TendstoL1loc Ω u u₀) (hu₀ : InW11loc Ω u₀) :
    ∃ (A : Fin C.L → ℝ) (v₀ : E d) (q₀ : ℝ),
      Tendsto C.vℓ atTop (𝓝 v₀) ∧ Tendsto C.qℓ atTop (𝓝 q₀) ∧
      (∀ᵐ x ∂(volume.restrict Ω), u₀ x =
        ∑ᶠ k ∈ C.K, A k * relu (z (C.wθ k) (C.bθ k) x) + aff v₀ q₀ x) := by
  sorry

/-- **Theorem 1.1**, first part. -/
theorem main {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, un n ∈ NN N Ω) (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    u ∈ NN N Ω := by
  sorry

/-- **Theorem 1.1**, second part. -/
theorem main_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p : ENNReal) (hp : 1 ≤ p)
    (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, un n ∈ NN N Ω) (hW : WeakConvW1p p Ω un u) (hu : InW1p p Ω u) :
    u ∈ NN N Ω := by
  sorry

/-! ### Section 6 -/

theorem exists_minimiser {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p : ENNReal) (hp : 1 < p)
    (Ener : (E d → ℝ) → EReal)
    (coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u, InW1p p Ω u → Ener u ≤ M → W1pBdd p Ω R u)
    (lsc : ∀ (un : ℕ → E d → ℝ) u, WeakConvW1p p Ω un u →
        Ener u ≤ liminf (fun n => Ener (un n)) atTop) :
    ∃ u ∈ NN N Ω, ∀ v ∈ NN N Ω, Ener u ≤ Ener v := by
  sorry

theorem main_weighted {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hφl : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, ∃ v ∈ NN N Ω, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v ∈ NN N Ω, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

end ShallowReLU
