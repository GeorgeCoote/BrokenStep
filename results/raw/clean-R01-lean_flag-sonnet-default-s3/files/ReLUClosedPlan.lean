import Mathlib
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-! ### Parameters, hyperplanes, networks -/
/-- θ = (w,b) with |w| = 1 -/
abbrev Theta (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}
def Theta.neg {d} (θ : Theta d) : Theta d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩
def z {d} (θ : Theta d) (x : E d) : ℝ := inner ℝ θ.1.1 x + θ.1.2
def hyp {d} (θ : Theta d) : Set (E d) := {x | z θ x = 0}

/-- affine functions x ↦ v·x + q, coded by their coefficients (the space A) -/
def aff {d} (ℓ : E d × ℝ) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- the network (1.1) -/
def net {d N} (a : Fin N → ℝ) (θ : Fin N → Theta d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- N_N, as a set of functions, "agrees a.e. on Ω with a function of the form (1.1)" -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Theta d) (c : ℝ),
        ∀ᵐ x ∂(volume.restrict Ω), u x = net a θ c x}

/-! ### Sobolev notions (not in Mathlib): weak gradient via test functions -/
def IsTest {d} (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- g is a weak gradient of u on the open set U -/
def IsWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ, IsTest U φ → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

/-- W^{1,1}(U) (U bounded open) -/
def InW11 {d} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u U ∧ ∃ g, IntegrableOn g U ∧ IsWeakGrad U u g
/-- W^{1,1}_loc(Ω) -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ IsWeakGrad Ω u g

/-- convergence in L¹_loc(Ω) -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |u n x - v x|) atTop (𝓝 0)

/-! ### Section 2 -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right, *] <;> linarith

lemma neuron_neg {d} (a : ℝ) (θ : Theta d) (x : E d) :
    a * relu (z θ x) = a * relu (z θ.neg x) + a * z θ x := by
  sorry -- (2.1)

/-- (2.2): an affine function costs one neuron on Ω (here ρ is a bound for ‖x‖ on Ω) -/
lemma affine_one_neuron {d} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (ℓ : E d × ℝ) (hℓ : ℓ.1 ≠ 0) :
    ∃ (θ : Theta d) (a c : ℝ), ∀ x ∈ Ω, aff ℓ x = a * relu (z θ x) + c := by
  sorry

/-- Lemma 2.1 -/
lemma affine_limit {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |aff (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff ℓ₀ x := by
  sorry -- ‖·‖_{L¹(K)} is a norm on the finite-dim. space E d × ℝ; Cauchy ⇒ convergent

/-- Lemma 2.2 -/
lemma half_space_sobolev {d} {B : Set (E d)} {x₀ : E d} {r : ℝ} (hB : B = Metric.ball x₀ r)
    (θ : Theta d) (hH : (hyp θ ∩ B).Nonempty) (q : E d × ℝ)
    (hq : InW11 B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = (A • θ.1.1, A * θ.1.2) := by
  sorry

/-! ### Section 3: sorting the neurons -/

/-- the output of Proposition 3.1 -/
structure Sorted {d N : ℕ} (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Theta d)
    (c : ℕ → ℝ) where
  φ : ℕ → ℕ                      -- subsequence
  φ_mono : StrictMono φ
  L : ℕ
  L_le : L ≤ N
  C : Fin L → Finset (Fin N)     -- clusters
  C_ne : ∀ k, (C k).Nonempty
  C_disj : Pairwise fun k k' => Disjoint (C k) (C k')
  θ' : ℕ → Fin N → Theta d       -- parameters after the sign changes
  θlim : Fin L → Theta d
  θlim_ne : Pairwise fun k k' => hyp (θlim k) ≠ hyp (θlim k')
  ℓ : ℕ → E d × ℝ
  decomp : ∀ n, ∀ x ∈ Ω, net (a (φ n)) (θ (φ n)) (c (φ n)) x
      = ∑ k, ∑ i ∈ C k, a (φ n) i * relu (z (θ' n i) x) + aff (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))
  -- (i)
  vanish : ∀ k, hyp (θlim k) ∩ Ω = ∅ → ∀ D, IsCompact D → D ⊆ Ω →
      ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, a (φ n) i * relu (z (θ' n i) x) = 0
  -- (ii)
  const_of_full : {k | (hyp (θlim k) ∩ Ω).Nonempty}.ncard = N → ∀ n, (ℓ n).1 = 0

theorem sorting {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ IsConnected Ω) (hb : Bornology.IsBounded Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Theta d) (c : ℕ → ℝ) :
    Nonempty (Sorted Ω a θ c) := by
  sorry -- Prop 3.1 (needs connectedness; compactness of bounded b's)

/-! ### Section 4 -/
/-- P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n} -/
def P {d N : ℕ} {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Theta d} {c : ℕ → ℝ} (S : Sorted Ω a θ c) (k : Fin S.L) (n : ℕ) : E d × ℝ :=
  ((∑ i ∈ S.C k, a (S.φ n) i • (S.θ' n i).1.1), ∑ i ∈ S.C k, a (S.φ n) i * (S.θ' n i).1.2)

/-- Proposition 4.1 -/
theorem cluster_affine {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ IsConnected Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Theta d} {c : ℕ → ℝ} (S : Sorted Ω a θ c) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => net (a (S.φ n)) (θ (S.φ n)) (c (S.φ n))) u)
    (hu : InW11loc Ω u) (k : Fin S.L) (hk : (hyp (S.θlim k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (P S k) atTop
      (𝓝 (A • (S.θlim k).1.1, A * (S.θlim k).1.2)) := by
  sorry

/-! ### Section 5 -/
theorem limit_formula {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ IsConnected Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Theta d} {c : ℕ → ℝ} (S : Sorted Ω a θ c) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => net (a (S.φ n)) (θ (S.φ n)) (c (S.φ n))) u)
    (hu : InW11loc Ω u) :
    ∃ (A : Fin S.L → ℝ) (ℓ₀ : E d × ℝ), Tendsto S.ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ Finset.univ.filter (fun k => (hyp (S.θlim k) ∩ Ω).Nonempty),
                A k * relu (z (S.θlim k) x) + aff ℓ₀ x := by
  sorry

/-- **Theorem 1.1 (first part)** -/
theorem main {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N)
    (v : E d → ℝ) (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) : v ∈ NN Ω N := by
  sorry

/-! ### Second part: standard facts as axioms -/
/-- Rellich–Kondrachov on a ball for W^{1,1}: bounded sequences in W^{1,1}(B) have
    L¹(B)-convergent subsequences. -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r)
  (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hf : ∀ n, IsWeakGrad B (f n) (g n))
  (hbd : ∃ M, ∀ n, ∫ x in B, (|f n x| + ‖g n x‖) ≤ M) :
  ∃ (φ : ℕ → ℕ) (h : E d → ℝ), StrictMono φ ∧
    Tendsto (fun n => ∫ x in B, |f (φ n) x - h x|) atTop (𝓝 0)

/-- weak convergence in W^{1,p}(Ω), 1 ≤ p < ∞: u_n ⇀ u and ∇u_n ⇀ g in L^p, tested
    against L^{p'} functions; for p=∞ test against L¹ (weak-*). -/
def WeakW1p {d} (Ω : Set (E d)) (p : ENNReal) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) : Prop :=
  ∃ (g : ℕ → E d → E d) (g₀ : E d → E d),
    (∀ n, IsWeakGrad Ω (u n) (g n)) ∧ IsWeakGrad Ω u₀ g₀ ∧
    (∀ ψ : E d → ℝ, (p = ⊤ → Integrable ψ (volume.restrict Ω)) →
        (p ≠ ⊤ → MemLp ψ (ENNReal.conjExponent p) (volume.restrict Ω)) →
        Tendsto (fun n => ∫ x in Ω, u n x * ψ x) atTop (𝓝 (∫ x in Ω, u₀ x * ψ x))) ∧
    (∀ ψ : E d → E d, (p = ⊤ → Integrable ψ (volume.restrict Ω)) →
        (p ≠ ⊤ → MemLp ψ (ENNReal.conjExponent p) (volume.restrict Ω)) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (ψ x)) atTop
          (𝓝 (∫ x in Ω, inner ℝ (g₀ x) (ψ x))))

theorem weak_implies_L1loc {d} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ENNReal} (hp : 1 ≤ p) {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (h : WeakW1p Ω p u u₀) : TendstoL1loc Ω u u₀ := by
  sorry -- weak ⇒ weak in W^{1,1}(B); compact operator (axiom) ⇒ strong L¹(B); finite cover

/-- **Theorem 1.1 (second part)** -/
theorem main_weak {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {p : ENNReal} (hp : 1 ≤ p) (u : ℕ → E d → ℝ)
    (hu : ∀ n, u n ∈ NN Ω N) (u₀ : E d → ℝ) (h : WeakW1p Ω p u u₀) : u₀ ∈ NN Ω N := by
  sorry

/-! ### Section 6 -/
/-- (u, g) has W^{1,p}(Ω)-norm ≤ M (p = ⊤ meaning ess-sup bounds) -/
def W1pBdd {d} (Ω : Set (E d)) (p : ENNReal) (M : ℝ) (u : E d → ℝ) : Prop :=
  ∃ g, IsWeakGrad Ω u g ∧
    (p ≠ ⊤ → ∫ x in Ω, (|u x| ^ p.toReal + ‖g x‖ ^ p.toReal) ≤ M ^ p.toReal) ∧
    (p = ⊤ → ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M ∧ ‖g x‖ ≤ M)

/-- standard: bounded sequences in W^{1,p}(Ω) (1<p<∞ reflexive; p=∞ weak-* with separable
    predual) have weakly(-*) convergent subsequences. -/
axiom W1p_seq_compact {d} (Ω : Set (E d)) (p : ENNReal) (hp : 1 < p) (M : ℝ)
  (u : ℕ → E d → ℝ) (hu : ∀ n, W1pBdd Ω p M (u n)) :
  ∃ (φ : ℕ → ℕ) (u₀ : E d → ℝ), StrictMono φ ∧ WeakW1p Ω p (u ∘ φ) u₀ ∧ W1pBdd Ω p M u₀

/-- networks are Lipschitz, hence in W^{1,p}(Ω) -/
lemma NN_mem_W1p {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : ENNReal) {u : E d → ℝ} (hu : u ∈ NN Ω N) : ∃ M, W1pBdd Ω p M u := by sorry

/-- Corollary 6.1 -/
theorem exists_minimiser {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {p : ENNReal} (hp : 1 < p)
    (Ef : (E d → ℝ) → EReal)
    (hcoer : ∀ C : ℝ, ∃ M, ∀ u, (∃ M', W1pBdd Ω p M' u) → Ef u ≤ C → W1pBdd Ω p M u)
    (hlsc : ∀ (u : ℕ → E d → ℝ) (u₀ : E d → ℝ), WeakW1p Ω p u u₀ →
        Ef u₀ ≤ liminf (fun n => Ef (u n)) atTop)
    (hne : ∃ u ∈ NN Ω N, Ef u ≠ ⊤) :
    ∃ u₀ ∈ NN Ω N, ∀ u ∈ NN Ω N, Ef u₀ ≤ Ef u := by
  sorry

/-- product of W^{1,1}_loc with a locally Lipschitz function (standard; axiom) -/
axiom W11loc_mul_lipschitz {d} {Ω : Set (E d)} {f ψ : E d → ℝ} (hf : InW11loc Ω f)
  (hψ : ∀ K, IsCompact K → K ⊆ Ω → ∃ L, LipschitzOnWith L ψ K) : InW11loc Ω (fun x => ψ x * f x)

/-- Corollary 6.2 -/
theorem hard_constraint {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφL : ∀ K, IsCompact K → K ⊆ Ω → ∃ L, LipschitzOnWith L φ K)
    (u : ℕ → E d → ℝ) (hu : ∀ n, ∃ v ∈ NN Ω N, ∀ x ∈ Ω, u n x = φ x * v x)
    (v : E d → ℝ) (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) :
    ∃ w ∈ NN Ω N, ∀ᵐ x ∂(volume.restrict Ω), v x = φ x * w x := by
  sorry

/-- Remark 5.2 (sharpness) / Examples 6.3, 6.4 as counterexample lemmas -/
example : ¬ (fun x : E 1 => if 0 < x 0 then (1:ℝ) else 0) ∈ NN (Metric.ball 0 1) 2 := by sorry
end ReLUClosed
