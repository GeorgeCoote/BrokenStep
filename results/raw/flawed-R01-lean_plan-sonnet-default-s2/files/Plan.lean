import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
open Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- Network parameters: N neurons, unit weights. -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  unit : ∀ i, ‖w i‖ = 1

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- (1.1) up to a.e. equality: the set 𝒩_N. -/
def IsNet {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x

/-- Convergence in L¹_loc(Ω). -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫ x in K, ‖u n x - v x‖) atTop (𝓝 0)

/-- `g` is a weak gradient of `u` on the open set `U` (test functions C¹_c(U)). -/
def HasWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, inner ℝ (g x) v * φ x

/-- u ∈ W^{1,1}_loc(Ω). -/
def W11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
  ∃ g : E d → E d, LocallyIntegrableOn g Ω volume ∧ HasWeakGrad Ω u g

/-- u ∈ W^{1,p}(U). -/
def InW1p {d} (p : ENNReal) (U : Set (E d)) (u : E d → ℝ) : Prop :=
  MemLp u p (volume.restrict U) ∧
  ∃ g : E d → E d, MemLp g p (volume.restrict U) ∧ HasWeakGrad U u g

/-- Weak convergence in W^{1,p}(U), 1 ≤ p < ∞, via the representation by
duality with L^{p'} (value and gradient tested against L^{p'} functions). -/
def WeakW1p {d} (p : ENNReal) (U : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  (∀ n, InW1p p U (u n)) ∧ InW1p p U v ∧
  ∃ (gn : ℕ → E d → E d) (g : E d → E d),
    (∀ n, HasWeakGrad U (u n) (gn n)) ∧ HasWeakGrad U v g ∧
    ∀ q : ENNReal, p.HolderConjugate q → ∀ ψ : E d → ℝ, MemLp ψ q (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, u n x * ψ x) atTop (𝓝 (∫ x in U, v x * ψ x)) ∧
      ∀ e : E d, Tendsto (fun n => ∫ x in U, inner ℝ (gn n x) e * ψ x) atTop
        (𝓝 (∫ x in U, inner ℝ (g x) e * ψ x))

/-! ### Hyperplane data -/

/-- z_θ(x) = w·x + b with θ = (w,b), |w| = 1. -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def neg {d} (θ : E d × ℝ) : E d × ℝ := (-θ.1, -θ.2)
def H {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- affine functions x ↦ v·x + q. -/
def IsAffine {d} (f : E d → ℝ) : Prop := ∃ (v : E d) (q : ℝ), ∀ x, f x = inner ℝ v x + q

/-- A as a (d+1)-dim space: coefficient pairs, so "convergence in A" is convergence in E d × ℝ. -/
def affFun {d} (l : E d × ℝ) (x : E d) : ℝ := inner ℝ l.1 x + l.2

/-! ### Section 2 -/

/-- (2.1) -/
theorem relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right] <;> linarith

/-- (2.2): an affine function on a set inside the ball of radius ρ costs one neuron. -/
theorem affine_one_neuron {d} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (q : ℝ) (hv : v ≠ 0) :
    ∀ x ∈ Ω, inner ℝ v x + q
      = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} (hd : 0 < d) {K : Set (E d)} (hK : IsCompact K)
    (hint : (interior K).Nonempty) (l : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖affFun (l n) x - g x‖) atTop (𝓝 0)) :
    ∃ l₀ : E d × ℝ, Tendsto l atTop (𝓝 l₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = affFun l₀ x := by
  sorry

/-- Lemma 2.2 (the only place where the boundary integral / trace argument is needed;
   can be replaced by a 1-D argument along lines in direction w). -/
theorem lemma_2_2 {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hHB : (H θ ∩ B).Nonempty) (q : E d × ℝ)
    (hW : InW1p 1 B (fun x => (if 0 < z θ x then (1:ℝ) else 0) * affFun q x)) :
    ∃ A : ℝ, ∀ x, affFun q x = A * z θ x := by
  sorry

/-! ### Section 3 -/

/-- Conclusion of Proposition 3.1 (after passing to a subsequence). -/
structure Clustering {d} (N : ℕ) (Ω : Set (E d)) (P : ℕ → Params d N) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  θ : Fin L → E d × ℝ
  disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  nonempty : ∀ k, (C k).Nonempty
  unit : ∀ k, ‖(θ k).1‖ = 1
  distinct : ∀ k k', k ≠ k' → H (θ k) ≠ H (θ k')
  /-- the (sign-corrected) neuron parameters -/
  θn : ℕ → Fin N → E d × ℝ
  a' : ℕ → Fin N → ℝ
  ℓ : ℕ → E d × ℝ            -- affine part (coefficients)
  repr : ∀ n, ∀ x ∈ Ω, (P n).eval x =
      ∑ k, ∑ i ∈ C k, a' n i * relu (z (θn n i) x) + affFun (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θn n i) atTop (𝓝 (θ k))

/-- Proposition 3.1 -/
theorem prop_3_1 {d} (N : ℕ) (Ω : Set (E d)) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (P : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (S : Clustering N Ω (P ∘ φ)),
      (∀ k, (H (S.θ k) ∩ Ω) = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop,
          ∀ x ∈ D, ∑ i ∈ S.C k, S.a' n i * relu (z (S.θn n i) x) = 0) ∧
      (Set.ncard {k | (H (S.θ k) ∩ Ω).Nonempty} = N → ∀ n, (S.ℓ n).1 = 0) := by
  sorry

/-! ### Section 4 -/

/-- P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} as coefficient pair in E d × ℝ. -/
def Pkn {d N Ω P} (S : Clustering (d := d) N Ω P) (k : Fin S.L) (n : ℕ) : E d × ℝ :=
  ∑ i ∈ S.C k, (S.a' n i • (S.θn n i))

/-- Proposition 4.1 -/
theorem prop_4_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) {P : ℕ → Params d N}
    (S : Clustering N Ω P) {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), u n x = (P n).eval x)
    (hconv : TendstoL1loc Ω u v) (hv : W11loc Ω v)
    (k : Fin S.L) (hk : (H (S.θ k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => Pkn S k n) atTop (𝓝 (A • S.θ k)) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) {P : ℕ → Params d N}
    (S : Clustering N Ω P) {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), u n x = (P n).eval x)
    (hconv : TendstoL1loc Ω u v) (hv : W11loc Ω v) :
    ∃ (l : E d × ℝ) (A : Fin S.L → ℝ),
      Tendsto S.ℓ atTop (𝓝 l) ∧
      ∀ᵐ x ∂(volume.restrict Ω), v x =
        ∑ k with (H (S.θ k) ∩ Ω).Nonempty, A k * relu (z (S.θ k) x) + affFun l x := by
  sorry

/-- Theorem 1.1, first part. -/
theorem main {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, IsNet N Ω (u n)) (hconv : TendstoL1loc Ω u v) (hv : W11loc Ω v) :
    IsNet N Ω v := by
  sorry

/-- Standard result not in Mathlib (Rellich–Kondrachov on a ball, W^{1,1}). -/
axiom rellich_ball {d : ℕ} (c : E d) (r : ℝ) (hr : 0 < r) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (h : WeakW1p 1 (Metric.ball c r) u v) :
    Tendsto (fun n => ∫ x in Metric.ball c r, ‖u n x - v x‖) atTop (𝓝 0)

/-- Weak W^{1,p}(Ω) convergence ⇒ weak W^{1,1}(B) convergence (Hölder; provable). -/
theorem weak_restrict {d} {p : ENNReal} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {Ω : Set (E d)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (h : WeakW1p p Ω u v) {c : E d} {r : ℝ} (hB : Metric.closedBall c r ⊆ Ω) :
    WeakW1p 1 (Metric.ball c r) u v := by
  sorry

/-- Theorem 1.1, second part (p < ∞). -/
theorem main_weak {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) {p : ENNReal} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, IsNet N Ω (u n)) (h : WeakW1p p Ω u v) : IsNet N Ω v := by
  sorry

/-! ### Section 6 -/

theorem cor_6_2 {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (φ : E d → ℝ)
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K : NNReal, LipschitzOnWith K φ U)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, ∃ w, IsNet N Ω w ∧ ∀ x ∈ Ω, u n x = φ x * w x)
    (hconv : TendstoL1loc Ω u v) (hv : W11loc Ω v) :
    ∃ w, IsNet N Ω w ∧ ∀ᵐ x ∂(volume.restrict Ω), v x = φ x * w x := by
  sorry

end ShallowReLU
