import Mathlib
open MeasureTheory Filter Topology Set Classical
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters θ = (w,b) with |w| = 1. -/
abbrev Theta (d : ℕ) := {p : E d × ℝ // ‖p.1‖ = 1}

namespace Theta
variable {d : ℕ}
/-- z_θ(x) = w·x + b -/
def z (θ : Theta d) (x : E d) : ℝ := inner ℝ θ.1.1 x + θ.1.2
/-- −θ -/
def neg (θ : Theta d) : Theta d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩
instance : Neg (Theta d) := ⟨neg⟩
/-- H_θ -/
def hyperplane (θ : Theta d) : Set (E d) := {x | θ.z x = 0}
end Theta

/-- Affine functions: the space A ≅ E d × ℝ (coefficients (v,q)); convergence in A is
convergence in this finite-dimensional product topology. -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d} (ℓ : Aff d) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2
/-- z_θ as an element of A. -/
def Theta.toAff {d} (θ : Theta d) : Aff d := θ.1

variable {d : ℕ}

/-- N_N : functions of the form (1.1) on Ω. -/
def Net (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Theta d) (c : ℝ),
        ∀ x ∈ Ω, u x = ∑ i, a i * relu ((θ i).z x) + c}

/-- Membership "up to a.e. equality" in N_N, as in the paper. -/
def NetAE (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ v ∈ Net N Ω, u =ᵐ[volume.restrict Ω] v

/-! ### Sobolev notions (not in Mathlib): via weak derivatives against C_c^∞(Ω) -/

/-- ∂_i φ -/
def pd (i : Fin d) (φ : E d → ℝ) (x : E d) : ℝ := fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- g is the weak gradient of f on U. -/
def HasWeakGrad (U : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i, ∫ x, f x * pd i φ x = - ∫ x, g x i * φ x

/-- f ∈ W^{1,1}_loc(U). -/
def IsW11loc (U : Set (E d)) (f : E d → ℝ) : Prop :=
  LocallyIntegrableOn f U ∧ ∃ g : E d → E d, (∀ i, LocallyIntegrableOn (fun x => g x i) U) ∧ HasWeakGrad U f g

/-- f ∈ W^{1,p}(U). -/
def IsW1p (p : ENNReal) (U : Set (E d)) (f : E d → ℝ) : Prop :=
  MemLp f p (volume.restrict U) ∧
  ∃ g : E d → E d, (∀ i, MemLp (fun x => g x i) p (volume.restrict U)) ∧ HasWeakGrad U f g

/-- L¹_loc(Ω) convergence. -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |u n x - v x|) atTop (𝓝 0)

/-- Weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω): value and gradient converge against
all test functions in L^q, 1/p+1/q=1. -/
def WeakConvW1p (p q : ENNReal) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  p.HolderConjugate q ∧ (∀ n, IsW1p p Ω (u n)) ∧ IsW1p p Ω v ∧
  ∃ (gn : ℕ → E d → E d) (g : E d → E d),
    (∀ n, HasWeakGrad Ω (u n) (gn n)) ∧ HasWeakGrad Ω v g ∧
    ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, v x * h x)) ∧
      ∀ i, Tendsto (fun n => ∫ x in Ω, gn n x i * h x) atTop (𝓝 (∫ x in Ω, g x i * h x))

/-! ### Standard facts not in Mathlib (allowed as axioms / or to be proved separately) -/

/-- Rellich–Kondrachov on a ball for p = 1: weak W^{1,1}(B) convergence ⇒ strong L¹(B). -/
axiom rellich_ball (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r) (u : ℕ → E d → ℝ) (v : E d → ℝ)
  (h : WeakConvW1p 1 ⊤ B u v) : Tendsto (fun n => ∫ x in B, |u n x - v x|) atTop (𝓝 0)

/-- Weak compactness in W^{1,p}, 1<p≤∞ (reflexivity / Banach–Alaoglu + Sobolev completeness). -/
axiom weak_compact_W1p (p q : ENNReal) (hpq : p.HolderConjugate q) (hp : 1 < p) (Ω : Set (E d))
  (hΩ : IsOpen Ω) (u : ℕ → E d → ℝ) (M : ℝ) (hu : ∀ n, IsW1p p Ω (u n))
  (hb : ∀ n : ℕ, True /- ‖u n‖_{W^{1,p}} ≤ M -/) :
  ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧ WeakConvW1p p q Ω (u ∘ φ) v

/-- Product/quotient rule: u ∈ W^{1,1}_loc, φ>0 locally Lipschitz ⇒ u/φ ∈ W^{1,1}_loc. -/
axiom W11loc_div_lip (Ω : Set (E d)) (hΩ : IsOpen Ω) (φ u : E d → ℝ)
  (hφ : ∀ x ∈ Ω, 0 < φ x) (hlip : ∀ x ∈ Ω, ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K φ s)
  (hu : IsW11loc Ω u) : IsW11loc Ω (fun x => u x / φ x)

/-- Elements of N_N are Lipschitz, hence in W^{1,p}(Ω) for bounded Ω. -/
theorem Net_subset_W1p (N : ℕ) (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : ENNReal) {u} (hu : u ∈ Net N Ω) : IsW1p p Ω u := sorry

/-- Restriction of weak convergence from Ω to a ball B ⋐ Ω (test functions extended by 0). -/
theorem WeakConv_restrict (p q : ENNReal) (Ω B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r)
    (hBΩ : closure B ⊆ Ω) (hΩ : Bornology.IsBounded Ω) (u : ℕ → E d → ℝ) (v) 
    (h : WeakConvW1p p q Ω u v) (hp : p ≠ ⊤ ∨ p = ⊤) : WeakConvW1p 1 ⊤ B u v := sorry

/-! ### Section 2 -/

/-- Lemma 2.1. -/
theorem lemma_2_1 (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ' : Aff d, Tendsto ℓ atTop (𝓝 ℓ') ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ'.eval x := sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r) (θ : Theta d)
    (hθ : (θ.hyperplane ∩ B).Nonempty) (q : Aff d)
    (hW : ∃ f, (f =ᵐ[volume.restrict B] fun x => if 0 < θ.z x then q.eval x else 0) ∧
            IsW1p 1 B f) :
    ∃ A : ℝ, q = A • θ.toAff := sorry

/-- Equation (2.2): an affine function costs ≤ 1 neuron on bounded Ω. -/
theorem affine_one_neuron (Ω : Set (E d)) (hb : Bornology.IsBounded Ω) (ℓ : Aff d) (hv : ℓ.1 ≠ 0) :
    ∃ (a : ℝ) (θ : Theta d) (c : ℝ), ∀ x ∈ Ω, ℓ.eval x = a * relu (θ.z x) + c := sorry

/-- (2.1) -/
theorem relu_neg (a : ℝ) (θ : Theta d) (x : E d) :
    a * relu (θ.z x) = a * relu ((-θ).z x) + a * θ.z x := sorry

/-! ### Section 3: sorting the neurons -/

/-- Data of the decomposition (3.2). `θ' i n` are the sign-adjusted parameters. -/
structure Clustering (N : ℕ) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (a : Fin N → ℕ → ℝ) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  θ' : Fin N → ℕ → Theta d            -- θ_{i,n} after sign changes
  θk : Fin L → Theta d                -- θ^{(k)}
  ℓ : ℕ → Aff d
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  hyp_ne : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ θk k ≠ -θk k'   -- H_{θ(k)} pairwise different
  conv : ∀ k, ∀ i ∈ C k, Tendsto (θ' i) atTop (𝓝 (θk k))
  decomp : ∀ n, ∀ x ∈ Ω, u n x = ∑ k, ∑ i ∈ C k, a i n * relu ((θ' i n).z x) + (ℓ n).eval x

namespace Clustering
variable {N : ℕ} {Ω : Set (E d)} {u : ℕ → E d → ℝ} {a : Fin N → ℕ → ℝ}
/-- v_{k,n} -/
def v (c : Clustering N Ω u a) (k : Fin c.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ c.C k, a i n * relu ((c.θ' i n).z x)
/-- K = {k : H_{θ(k)} ∩ Ω ≠ ∅} -/
def Kset (c : Clustering N Ω u a) : Set (Fin c.L) := {k | ((c.θk k).hyperplane ∩ Ω).Nonempty}
/-- P_{k,n} (4.1) -/
def P (c : Clustering N Ω u a) (k : Fin c.L) (n : ℕ) : Aff d :=
  (∑ i ∈ c.C k, a i n • (c.θ' i n).1.1, ∑ i ∈ c.C k, a i n * (c.θ' i n).1.2)
end Clustering

/-- Proposition 3.1 (hypotheses: u_n ∈ N_N with explicit parameters, as in (3.1)). -/
theorem prop_3_1 (N : ℕ) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (u : ℕ → E d → ℝ) (a : Fin N → ℕ → ℝ) (θ : Fin N → ℕ → Theta d)
    (cst : ℕ → ℝ)
    (hu : ∀ n, ∀ x ∈ Ω, u n x = ∑ i, a i n * relu ((θ i n).z x) + cst n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : Clustering N Ω (u ∘ φ) (fun i n => a i (φ n)),
      -- (i)
      (∀ k, k ∉ c.Kset → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, c.v k n x = 0) ∧
      -- (ii)
      (Nat.card c.Kset = N → ∃ r : ℕ → ℝ, ∀ n, c.ℓ n = (0, r n)) := sorry

/-! ### Section 4 -/

/-- Proposition 4.1. -/
theorem prop_4_1 (N : ℕ) (Ω : Set (E d)) (hΩo : IsOpen Ω) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (a : Fin N → ℕ → ℝ) (c : Clustering N Ω u a)
    (hconv : TendstoL1loc Ω u u₀) (hW : IsW11loc Ω u₀) (k : Fin c.L) (hk : k ∈ c.Kset) :
    ∃ A : ℝ, Tendsto (c.P k) atTop (𝓝 (A • (c.θk k).toAff)) := sorry

/-! ### Section 5 -/

/-- Proposition 5.1. -/
theorem prop_5_1 (N : ℕ) (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (a : Fin N → ℕ → ℝ) (c : Clustering N Ω u a)
    (hconv : TendstoL1loc Ω u u₀) (hW : IsW11loc Ω u₀)
    (A : Fin c.L → ℝ) (hA : ∀ k ∈ c.Kset, Tendsto (c.P k) atTop (𝓝 (A k • (c.θk k).toAff)))
    (hfar : ∀ k, k ∉ c.Kset → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, c.v k n x = 0) :
    ∃ ℓ : Aff d, Tendsto c.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u₀ x = ∑ k ∈ (Set.toFinset c.Kset : Finset _), A k * relu ((c.θk k).z x) + ℓ.eval x := sorry
-- (Set.toFinset needs Fintype instance on Kset; use classical in the actual development.)

/-- Theorem 1.1, first part. -/
theorem theorem_1_1 (N : ℕ) (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ Net N Ω) (u₀ : E d → ℝ)
    (hconv : TendstoL1loc Ω u u₀) (hW : IsW11loc Ω u₀) : NetAE N Ω u₀ := sorry

/-- Theorem 1.1, second part (weak W^{1,p}, 1 ≤ p < ∞, and weak-* for p = ∞). -/
theorem theorem_1_1_weak (N : ℕ) (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p q : ENNReal) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ Net N Ω) (u₀ : E d → ℝ)
    (hconv : WeakConvW1p p q Ω u u₀) : NetAE N Ω u₀ := sorry

/-! ### Section 6 -/

theorem corollary_6_1 (N : ℕ) (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p q : ENNReal) (hp : 1 < p)
    (hpq : p.HolderConjugate q) (Ene : (E d → ℝ) → EReal)
    (coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ f, IsW1p p Ω f → Ene f ≤ M → True /- ‖f‖_{W^{1,p}} ≤ R -/)
    (lsc : ∀ (u : ℕ → E d → ℝ) v, WeakConvW1p p q Ω u v → Ene v ≤ liminf (fun n => Ene (u n)) atTop) :
    ∃ u ∈ {f | NetAE N Ω f ∧ f ∈ Net N Ω}, ∀ f ∈ Net N Ω, Ene u ≤ Ene f := sorry

theorem corollary_6_2 (N : ℕ) (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (φ : E d → ℝ)
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hlip : ∀ x ∈ Ω, ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K φ s)
    (u : ℕ → E d → ℝ) (hu : ∀ n, ∃ v ∈ Net N Ω, ∀ x ∈ Ω, u n x = φ x * v x) (u₀ : E d → ℝ)
    (hconv : TendstoL1loc Ω u u₀) (hW : IsW11loc Ω u₀) :
    ∃ v, NetAE N Ω v ∧ ∀ᵐ x ∂(volume.restrict Ω), u₀ x = φ x * v x := sorry

end ShallowReLU
