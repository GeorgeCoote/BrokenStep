import Mathlib
open MeasureTheory Set Filter Topology

noncomputable section
open Classical
namespace ReluClosed
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0
/-- z_θ(x) = w·x + b, θ = (w,b) -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def Hyp {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}
def Theta (d : ℕ) : Set (E d × ℝ) := {θ | ‖θ.1‖ = 1}

/-- (1.1) -/
def net {d N} (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c
def NNfun (d N : ℕ) : Set (E d → ℝ) :=
  {f | ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ), (∀ i, θ i ∈ Theta d) ∧ f = net a θ c}
/-- N_N(Ω): a.e. on Ω equal to a network -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ f ∈ NNfun d N, u =ᵐ[volume.restrict Ω] f}

/-- affine functions A -/
def affine' (d : ℕ) : Submodule ℝ (E d → ℝ) :=
  { carrier := {f | ∃ (v : E d) (q : ℝ), f = fun x => inner ℝ v x + q}
    add_mem' := by rintro _ _ ⟨v,q,rfl⟩ ⟨v',q',rfl⟩; exact ⟨v+v',q+q',by ext; simp [inner_add_left]; ring⟩
    zero_mem' := ⟨0,0,by ext; simp⟩
    smul_mem' := by rintro c _ ⟨v,q,rfl⟩; exact ⟨c•v,c*q,by ext; simp [inner_smul_left]; ring⟩ }
/-- convergence in A: coefficientwise -/
def AffTendsto {d} (ℓ : ℕ → E d → ℝ) (ℓ₀ : E d → ℝ) : Prop :=
  ∃ (v : ℕ → E d) (q : ℕ → ℝ) (v₀ : E d) (q₀ : ℝ),
    (∀ n, ℓ n = fun x => inner ℝ (v n) x + q n) ∧ ℓ₀ = (fun x => inner ℝ v₀ x + q₀) ∧
    Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀)

/-- L¹_loc convergence on Ω -/
def L1locTendsto {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- g is the weak gradient of u on Ω -/
def IsWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E d,
    ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x
/-- W^{1,1}_loc(Ω) -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ IsWeakGrad Ω u g
/-- W^{1,1}(B) -/
def InW11 {d} (B : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u B ∧ ∃ g, IntegrableOn g B ∧ IsWeakGrad B u g

/-- Lemma 2.1 -/
theorem lemma21 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d → ℝ) (hℓ : ∀ n, ℓ n ∈ affine' d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖ℓ n x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ ∈ affine' d, AffTendsto ℓ ℓ₀ ∧ g =ᵐ[volume.restrict K] ℓ₀ := sorry

/-- Lemma 2.2 -/
theorem lemma22 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (θ : E d × ℝ) (hθ : θ ∈ Theta d) (hne : (B ∩ Hyp θ).Nonempty)
    (q : E d → ℝ) (hq : q ∈ affine' d)
    (hW : InW11 B (fun x => if 0 < z θ x then q x else 0)) :
    ∃ A : ℝ, q = fun x => A * z θ x := sorry

/-- Proposition 3.1 (data) -/
structure Sorting {d N} (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ)
    (c : ℕ → ℝ) (L : ℕ) where
  cls : Fin N → Option (Fin L)           -- i ↦ cluster index (none: absorbed in ℓₙ)
  surj : ∀ k, ∃ i, cls i = some k
  θlim : Fin L → E d × ℝ
  θlim_mem : ∀ k, θlim k ∈ Theta d
  distinct : ∀ k k', k ≠ k' → Hyp (θlim k) ≠ Hyp (θlim k')
  θ' : ℕ → Fin N → E d × ℝ              -- sign-changed parameters
  ℓ : ℕ → E d → ℝ
  ℓ_aff : ∀ n, ℓ n ∈ affine' d
  decomp : ∀ n, ∀ x ∈ Ω, net (a n) (θ n) (c n) x =
      ∑ k, (∑ i with cls i = some k, a n i * relu (z (θ' n i) x)) + ℓ n x
  conv : ∀ i k, cls i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))

def Sorting.K {d N Ω a θ c L} (S : @Sorting d N Ω a θ c L) : Set (Fin L) :=
  {k | (Hyp (S.θlim k) ∩ Ω).Nonempty}
def Sorting.v {d N Ω a θ c L} (S : @Sorting d N Ω a θ c L) (k : Fin L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i with S.cls i = some k, a n i * relu (z (S.θ' n i) x)

theorem prop31 {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (N : ℕ) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ) (c : ℕ → ℝ)
    (hθ : ∀ n i, θ n i ∈ Theta d) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (S : Sorting Ω (a ∘ φ) (θ ∘ φ) (c ∘ φ) L),
      (∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
      (S.K.ncard = N → ∀ n, ∃ r, S.ℓ n = fun _ => r) := sorry

/-- P_{k,n} -/
def Sorting.P {d N Ω a θ c L} (S : @Sorting d N Ω a θ c L) (k : Fin L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i with S.cls i = some k, a n i * z (S.θ' n i) x

/-- Prop 4.1 -/
theorem prop41 {d N : ℕ} {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → E d × ℝ} {c : ℕ → ℝ} {L : ℕ} (hΩ : IsOpen Ω ∧ IsConnected Ω)
    (S : Sorting Ω a θ c L) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : L1locTendsto Ω (fun n => net (a n) (θ n) (c n)) u) (k : Fin L) (hk : k ∈ S.K) :
    ∃ A : ℝ, AffTendsto (fun n => S.P k n) (fun x => A * z (S.θlim k) x) := sorry

/-- Prop 5.1 -/
theorem prop51 {d N : ℕ} {Ω : Set (E d)} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → E d × ℝ} {c : ℕ → ℝ} {L : ℕ} (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (S : Sorting Ω a θ c L) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : L1locTendsto Ω (fun n => net (a n) (θ n) (c n)) u)
    (A : Fin L → ℝ) (hA : ∀ k ∈ S.K, AffTendsto (fun n => S.P k n) (fun x => A k * z (S.θlim k) x)) :
    ∃ ℓ ∈ affine' d, AffTendsto S.ℓ ℓ ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ Finset.univ.filter (· ∈ S.K), A k * relu (z (S.θlim k) x) + ℓ x := sorry

/-- Theorem 1.1, first part -/
theorem main {d : ℕ} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NNfun d N) (u : E d → ℝ)
    (h : L1locTendsto Ω un u) (hu : InW11loc Ω u) : u ∈ NN N Ω := sorry

/-- Rellich–Kondrachov on a ball (axiom: standard, not in Mathlib) -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) :
  ∀ (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (C : ℝ), (∀ n, IsWeakGrad B (f n) (g n)) →
    (∀ n, ∫ x in B, ‖f n x‖ + ‖g n x‖ ≤ C) →
    ∃ (φ : ℕ → ℕ) (u : E d → ℝ), StrictMono φ ∧ L1locTendsto B (f ∘ φ) u
end ReluClosed
