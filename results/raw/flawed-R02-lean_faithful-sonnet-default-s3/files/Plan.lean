import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
open Classical
namespace ShallowReLU

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

/-! ## Basic definitions -/
def relu (t : ℝ) : ℝ := max t 0

/-- A unit-normal hyperplane parameter θ = (w,b), |w| = 1. -/
structure Theta (d : ℕ) where
  w : Eu d
  b : ℝ
  norm_w : ‖w‖ = 1

instance : TopologicalSpace (Theta d) :=
  TopologicalSpace.induced (fun θ => (θ.w, θ.b)) inferInstance

def Theta.neg (θ : Theta d) : Theta d := ⟨-θ.w, -θ.b, by simpa using θ.norm_w⟩
instance : Neg (Theta d) := ⟨Theta.neg⟩
/-- z_θ(x) = w·x + b -/
def Theta.z (θ : Theta d) (x : Eu d) : ℝ := inner ℝ θ.w x + θ.b
/-- H_θ -/
def Theta.H (θ : Theta d) : Set (Eu d) := {x | θ.z x = 0}

/-- Affine functions: A ≅ Eu d × ℝ  (finite-dimensional, dim d+1). -/
def aff (ℓ : Eu d × ℝ) (x : Eu d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- Parameters of a network of width N, (1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Theta d
  c : ℝ

def Params.eval {N} (p : Params d N) (x : Eu d) : ℝ :=
  ∑ i, p.a i * relu ((p.θ i).z x) + p.c

/-- Exact networks N_N (everywhere-defined). -/
def Net (d N : ℕ) : Set (Eu d → ℝ) := {f | ∃ p : Params d N, f = p.eval}

/-- Membership in N_N modulo null sets of Ω (the paper's convention). -/
def InNN (Ω : Set (Eu d)) (N : ℕ) (u : Eu d → ℝ) : Prop :=
  ∃ f ∈ Net d N, u =ᵐ[volume.restrict Ω] f

/-! ## Function spaces (not in Mathlib: defined by hand) -/

/-- L¹_loc convergence on Ω. -/
def TendstoL1loc (Ω : Set (Eu d)) (u : ℕ → Eu d → ℝ) (u₀ : Eu d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- g is the weak gradient of u on the open set U (test functions C_c^∞(U)). -/
def HasWeakGrad (U : Set (Eu d)) (u : Eu d → ℝ) (g : Eu d → Eu d) : Prop :=
  ∀ φ : Eu d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : Eu d, ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, inner ℝ (g x) v * φ x

def W11loc (Ω : Set (Eu d)) (u : Eu d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : Eu d → Eu d, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω u g

/-- W^{1,p}(U) membership, with weak gradient g. -/
def IsW1p (p : ENNReal) (U : Set (Eu d)) (u : Eu d → ℝ) (g : Eu d → Eu d) : Prop :=
  MemLp u p (volume.restrict U) ∧ MemLp g p (volume.restrict U) ∧ HasWeakGrad U u g

def W11 (U : Set (Eu d)) (u : Eu d → ℝ) : Prop := ∃ g, IsW1p 1 U u g

/-- (Equivalent) W^{1,p} norm. -/
def w1pNorm (p : ENNReal) (U : Set (Eu d)) (u : Eu d → ℝ) (g : Eu d → Eu d) : ℝ :=
  (eLpNorm u p (volume.restrict U)).toReal + (eLpNorm g p (volume.restrict U)).toReal

/-- weak convergence in W^{1,p}(Ω) (weak-* if p = ∞): u_n ⇀ u and ∇u_n ⇀ ∇u, tested against
L^q, q the conjugate exponent. -/
def WeakW1p (p : ENNReal) (Ω : Set (Eu d)) (u : ℕ → Eu d → ℝ) (g : ℕ → Eu d → Eu d)
    (u₀ : Eu d → ℝ) (g₀ : Eu d → Eu d) : Prop :=
  ∀ q : ENNReal, p.HolderConjugate q →
    (∀ ψ : Eu d → ℝ, MemLp ψ q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * ψ x) atTop (𝓝 (∫ x in Ω, u₀ x * ψ x))) ∧
    (∀ ψ : Eu d → Eu d, MemLp ψ q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (ψ x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g₀ x) (ψ x))))

/-! ## Standard results used as axioms (not proved in the paper) -/

/-- Rellich–Kondrachov (W^{1,1}(B) ↪↪ L¹(B)), in the form: weak W^{1,1}(B) ⇒ strong L¹(B). -/
axiom rellich_ball (B : Set (Eu d)) (hB : ∃ c r, B = Metric.ball c r)
    (u : ℕ → Eu d → ℝ) (g : ℕ → Eu d → Eu d) (u₀ : Eu d → ℝ) (g₀ : Eu d → Eu d)
    (hu : ∀ n, IsW1p 1 B (u n) (g n)) (hu₀ : IsW1p 1 B u₀ g₀)
    (hw : WeakW1p 1 B u g u₀ g₀) :
    Tendsto (fun n => ∫⁻ x in B, ‖u n x - u₀ x‖ₑ) atTop (𝓝 0)

/-- Banach–Alaoglu + reflexivity/separability: bounded sequences in W^{1,p}, 1<p≤∞,
have weakly(-*) convergent subsequences. -/
axiom w1p_bounded_weak_compact (p : ENNReal) (hp : 1 < p) (Ω : Set (Eu d)) (hΩ : IsOpen Ω)
    (u : ℕ → Eu d → ℝ) (g : ℕ → Eu d → Eu d) (R : ℝ)
    (hu : ∀ n, IsW1p p Ω (u n) (g n)) (hR : ∀ n, w1pNorm p Ω (u n) (g n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (u₀ : Eu d → ℝ) (g₀ : Eu d → Eu d), StrictMono φ ∧ IsW1p p Ω u₀ g₀ ∧
      WeakW1p p Ω (u ∘ φ) (g ∘ φ) u₀ g₀

/-- Weak convergence in W^{1,p}(Ω) restricts to weak convergence in W^{1,1}(B), B ⊂ Ω bounded
(Hölder; test functions in L^∞(B) extended by 0 lie in L^q(Ω)). -/
lemma weakW1p_restrict_ball {p : ENNReal} (hp : 1 ≤ p) {Ω B : Set (Eu d)}
    (hB : ∃ c r, B = Metric.ball c r) (hBΩ : B ⊆ Ω)
    {u : ℕ → Eu d → ℝ} {g : ℕ → Eu d → Eu d} {u₀ g₀}
    (h : WeakW1p p Ω u g u₀ g₀) : WeakW1p 1 B u g u₀ g₀ := by sorry

/-- W^{1,p}(Ω) ⊂ W^{1,1}_loc(Ω) for Ω bounded. -/
lemma W11loc_of_IsW1p {p : ENNReal} (hp : 1 ≤ p) {Ω : Set (Eu d)} (hΩ : Bornology.IsBounded Ω)
    {u g} (h : IsW1p p Ω u g) : W11loc Ω u := by sorry

/-- Restriction of W^{1,1}_loc to a ball with closure in Ω. -/
lemma W11_of_W11loc {Ω B : Set (Eu d)} (hB : ∃ c r, B = Metric.ball c r)
    (hcl : closure B ⊆ Ω) {u} (h : W11loc Ω u) : W11 B u := by sorry

/-! ## Section 2 -/

/-- (2.1) -/
lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right]

/-- (2.2): an affine function with nonzero slope costs one neuron on Ω ⊆ closedBall 0 ρ. -/
lemma aff_eq_neuron {Ω : Set (Eu d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) (ℓ : Eu d × ℝ) (hv : ℓ.1 ≠ 0) :
    ∃ θ : Theta d, ∀ x ∈ Ω, aff ℓ x = ‖ℓ.1‖ * relu (θ.z x) + (ℓ.2 - ‖ℓ.1‖ * ρ) := by sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {K : Set (Eu d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Eu d × ℝ) (g : Eu d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Eu d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := by sorry

/-- Lemma 2.2 -/
lemma halfspace_W11 {B : Set (Eu d)} (hB : ∃ c r, B = Metric.ball c r) (θ : Theta d)
    (hne : (θ.H ∩ B).Nonempty) (q : Eu d × ℝ)
    (h : W11 B (fun x => if 0 < θ.z x then aff q x else 0)) :
    ∃ A : ℝ, ∀ x, aff q x = A * θ.z x := by sorry

/-! ## Section 3 -/

/-- The output data of Proposition 3.1 (after passing to a subsequence, which we build in:
`p ∘ φ`). `θ' n i` is `±(p (φ n)).θ i`, the modified parameters. -/
structure Decomp (Ω : Set (Eu d)) {N : ℕ} (p : ℕ → Params d N) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun k j => Disjoint (C k) (C j)
  θk : Fin L → Theta d
  θk_ne : Pairwise fun k j => θk k ≠ θk j ∧ θk k ≠ -θk j      -- distinct hyperplanes
  θ' : ℕ → Fin N → Theta d
  θ'_eq : ∀ n i, θ' n i = (p (φ n)).θ i ∨ θ' n i = -(p (φ n)).θ i
  ℓ : ℕ → Eu d × ℝ
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (p (φ n)).eval x =
    ∑ k, ∑ i ∈ C k, (p (φ n)).a i * relu ((θ' n i).z x) + aff (ℓ n) x
  tendsto_θ : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θk k))

namespace Decomp
variable {Ω : Set (Eu d)} {N : ℕ} {p : ℕ → Params d N}
/-- cluster function v_{k,n} -/
def v (D : Decomp Ω p) (k : Fin D.L) (n : ℕ) (x : Eu d) : ℝ :=
  ∑ i ∈ D.C k, (p (D.φ n)).a i * relu ((D.θ' n i).z x)
/-- the index set K -/
def K (D : Decomp Ω p) : Set (Fin D.L) := {k | ((D.θk k).H ∩ Ω).Nonempty}
/-- P_{k,n} ∈ A, (4.1) : coefficients (Σ aᵢ wᵢ, Σ aᵢ bᵢ) -/
def P (D : Decomp Ω p) (k : Fin D.L) (n : ℕ) : Eu d × ℝ :=
  (∑ i ∈ D.C k, (p (D.φ n)).a i • (D.θ' n i).w, ∑ i ∈ D.C k, (p (D.φ n)).a i * (D.θ' n i).b)
end Decomp

/-- Proposition 3.1 (purely about parameters). -/
theorem prop_3_1 {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) {N : ℕ} (p : ℕ → Params d N) :
    ∃ D : Decomp Ω p,
      -- (i)
      (∀ k, k ∉ D.K → ∀ Dc ⊆ Ω, IsCompact Dc → ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0) ∧
      -- (ii)
      (D.K.ncard = N → ∀ n, (D.ℓ n).1 = 0) := by sorry

/-! ## Section 4 -/

/-- Proposition 4.1 -/
theorem prop_4_1 {Ω : Set (Eu d)} (hΩ : IsOpen Ω) {N : ℕ} {p : ℕ → Params d N}
    (D : Decomp Ω p) {u : ℕ → Eu d → ℝ} {u₀ : Eu d → ℝ}
    (hu : ∀ n, ∀ x ∈ Ω, u n x = (p n).eval x)
    (hconv : TendstoL1loc Ω u u₀) (hW : W11loc Ω u₀) (k : Fin D.L) (hk : k ∈ D.K) :
    ∃ A : ℝ, Tendsto (fun n => D.P k n) atTop (𝓝 (A • ((D.θk k).w, (D.θk k).b))) := by sorry
-- (the subsequence: use `u ∘ D.φ`; convergence of subsequence inherited.)

/-! ## Section 5 -/

theorem prop_5_1 {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {N : ℕ}
    {p : ℕ → Params d N} (D : Decomp Ω p) {u : ℕ → Eu d → ℝ} {u₀ : Eu d → ℝ}
    (hu : ∀ n, ∀ x ∈ Ω, u n x = (p n).eval x)
    (hconv : TendstoL1loc Ω u u₀) (hW : W11loc Ω u₀)
    (A : Fin D.L → ℝ)
    (hA : ∀ k ∈ D.K, Tendsto (fun n => D.P k n) atTop (𝓝 (A k • ((D.θk k).w, (D.θk k).b)))) :
    ∃ ℓ₀ : Eu d × ℝ, Tendsto D.ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u₀ x = ∑ k ∈ (Finset.univ.filter (· ∈ D.K)), A k * relu ((D.θk k).z x) + aff ℓ₀ x := by
  sorry

/-- **Theorem 1.1**, first statement. -/
theorem theorem_1_1 {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N)
    {u : ℕ → Eu d → ℝ} {u₀ : Eu d → ℝ}
    (hu : ∀ n, InNN Ω N (u n)) (hconv : TendstoL1loc Ω u u₀) (hW : W11loc Ω u₀) :
    InNN Ω N u₀ := by sorry

/-- **Theorem 1.1**, second statement (weak W^{1,p}, 1 ≤ p < ∞, or weak-* for p = ∞). -/
theorem theorem_1_1_weak {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N) {p : ENNReal} (hp : 1 ≤ p)
    {u : ℕ → Eu d → ℝ} {g : ℕ → Eu d → Eu d} {u₀ : Eu d → ℝ} {g₀ : Eu d → Eu d}
    (hu : ∀ n, InNN Ω N (u n)) (hw : IsW1p p Ω u₀ g₀) (hg : ∀ n, IsW1p p Ω (u n) (g n))
    (hweak : WeakW1p p Ω u g u₀ g₀) : InNN Ω N u₀ := by sorry

/-! ## Section 6 -/

/-- Corollary 6.1 -/
theorem cor_6_1 {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) {p : ENNReal} (hp : 1 < p) (N : ℕ) (hN : 1 ≤ N)
    (E : (Eu d → ℝ) → WithTop ℝ)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ u g, IsW1p p Ω u g → E u ≤ M → w1pNorm p Ω u g ≤ R)
    (hlsc : ∀ (u : ℕ → Eu d → ℝ) (g) (u₀ g₀), (∀ n, IsW1p p Ω (u n) (g n)) → IsW1p p Ω u₀ g₀ →
      WeakW1p p Ω u g u₀ g₀ → E u₀ ≤ liminf (fun n => E (u n)) atTop) :
    ∃ u ∈ Net d N, ∀ v ∈ Net d N, E u ≤ E v := by sorry

/-- Corollary 6.2 -/
theorem cor_6_2 {Ω : Set (Eu d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (N : ℕ) (φ : Eu d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hloc : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K φ U)
    {u : ℕ → Eu d → ℝ} {u₀ : Eu d → ℝ}
    (hu : ∀ n, ∃ v ∈ Net d N, u n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : TendstoL1loc Ω u u₀) (hW : W11loc Ω u₀) :
    ∃ v ∈ Net d N, u₀ =ᵐ[volume.restrict Ω] fun x => φ x * v x := by sorry

end ShallowReLU
