import Mathlib
open MeasureTheory Filter Topology
noncomputable section
open scoped Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- z_θ(x) = w·x + b, θ = (w,b). -/
def z {d : ℕ} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def Hyp {d : ℕ} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}
def UnitParam {d : ℕ} (θ : E d × ℝ) : Prop := ‖θ.1‖ = 1

/-- Genuine function (1.1) on all of ℝ^d. -/
def IsNetFun {d : ℕ} (N : ℕ) (f : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ),
    (∀ i, UnitParam (θ i)) ∧ ∀ x, f x = ∑ i, a i * relu (z (θ i) x) + c

/-- N_N: a.e. on Ω equal to a function (1.1). -/
def NN {d : ℕ} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ f, IsNetFun N f ∧ u =ᵐ[volume.restrict Ω] f

/-- affine functions: coefficient pairs (v,q) -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d : ℕ} (l : Aff d) (x : E d) : ℝ := inner ℝ l.1 x + l.2
-- A = Aff d with product topology ("convergence in A")

/-- weak partial derivative in direction e -/
def HasWeakDerivOn {d : ℕ} (Ω : Set (E d)) (e : E d) (u g : E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fderiv ℝ φ x e = - ∫ x in Ω, g x * φ x

/-- u ∈ W^{1,1}_loc(Ω) -/
def InW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
  ∀ i : Fin d, ∃ g : E d → ℝ, LocallyIntegrableOn g Ω volume ∧
    HasWeakDerivOn Ω (EuclideanSpace.single i 1) u g

def ConnectedDomain {d : ℕ} (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω

/-- Convergence in L¹_loc(Ω). -/
def TendstoL1loc {d : ℕ} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)

/-! ### §2 -/

/-- (2.1) -/
lemma relu_symm (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right] <;> linarith

/-- (2.2): an affine function costs at most one neuron on bounded Ω. -/
lemma affine_one_neuron {d : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    (l : Aff d) : ∃ (a : ℝ) (θ : E d × ℝ) (c : ℝ), UnitParam θ ∧
      ∀ x ∈ Ω, l.eval x = a * relu (z θ x) + c := sorry

/-- Lemma 2.1 (finite-dim. norm equivalence; Mathlib: `LinearMap.continuous_of_finiteDimensional`,
 or `FiniteDimensional` + `IsCompact`/`Metric.cauchySeq` ). -/
lemma lemma21 {d : ℕ} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ l : Aff d, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict K] l.eval := sorry

/-- Lemma 2.2, stated without surface measure (proof: coordinates (z,y), Fubini). -/
lemma lemma22 {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (θ : E d × ℝ) (hθ : UnitParam θ) (hmeet : (B ∩ Hyp θ).Nonempty) (q : Aff d)
    (h : InW11loc B (fun x => if 0 < z θ x then q.eval x else 0)) -- (W^{1,1}(B) ⇐ locally + L¹ bounds)
    : ∃ A : ℝ, ∀ x, q.eval x = A * z θ x := sorry

/-! ### §3 -/

/-- Data (3.1). -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → E d × ℝ
  c : ℝ
  unit : ∀ i, UnitParam (θ i)
def Net.eval {d N : ℕ} (n : Net d N) (x : E d) : ℝ := ∑ i, n.a i * relu (z (n.θ i) x) + n.c

/-- Proposition 3.1. κ i = none : neuron absorbed in ℓₙ; κ i = some k : i ∈ C_k.
 θ' is θ after sign changes. -/
theorem prop31 {d N : ℕ} {Ω : Set (E d)} (hΩ : ConnectedDomain Ω) (net : ℕ → Net d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (κ : Fin N → Option (Fin L))
      (θinf : Fin L → E d × ℝ) (θ' : ℕ → Fin N → E d × ℝ) (ℓ : ℕ → Aff d),
      L ≤ N ∧
      (∀ k, ∃ i, κ i = some k) ∧                                     -- C_k nonempty
      (∀ k, UnitParam (θinf k)) ∧
      (∀ k k', k ≠ k' → Hyp (θinf k) ≠ Hyp (θinf k')) ∧
      (∀ n i, UnitParam (θ' n i)) ∧
      (∀ n x, x ∈ Ω → (net (φ n)).eval x =
          ∑ i, (if κ i ≠ none then (net (φ n)).a i * relu (z (θ' n i) x) else 0) + (ℓ n).eval x) ∧
      (∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θinf k))) ∧
      -- (i)
      (∀ k, (Hyp (θinf k) ∩ Ω = ∅) → ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i with κ i = some k, (net (φ n)).a i * relu (z (θ' n i) x) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k => (Hyp (θinf k) ∩ Ω).Nonempty)).card = N →
          ∀ n, ∃ c, ∀ x, (ℓ n).eval x = c) := sorry

/-! ### §4 -/

def vk {d N L : ℕ} (a : Fin N → ℝ) (κ : Fin N → Option (Fin L)) (θ' : Fin N → E d × ℝ)
    (k : Fin L) (x : E d) : ℝ := ∑ i with κ i = some k, a i * relu (z (θ' i) x)

def Pk {d N L : ℕ} (a : Fin N → ℝ) (κ : Fin N → Option (Fin L)) (θ' : Fin N → E d × ℝ)
    (k : Fin L) : Aff d :=   -- (4.1)
  (∑ i with κ i = some k, a i • (θ' i).1, ∑ i with κ i = some k, a i * (θ' i).2)

/-- Proposition 4.1 (hypotheses: output of Prop 3.1 along the subsequence, un → u in L¹loc,
u ∈ W^{1,1}_loc). -/
theorem prop41 {d N L : ℕ} {Ω : Set (E d)} (hΩ : ConnectedDomain Ω)
    (a : ℕ → Fin N → ℝ) (κ : Fin N → Option (Fin L)) (θinf : Fin L → E d × ℝ)
    (θ' : ℕ → Fin N → E d × ℝ) (ℓ : ℕ → Aff d) (u : E d → ℝ)
    (un : ℕ → E d → ℝ)
    (hun : ∀ n x, x ∈ Ω → un n x = ∑ k, vk (a n) κ (θ' n) k x + (ℓ n).eval x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u)
    (hθ : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θinf k)))
    (hdist : ∀ k k', k ≠ k' → Hyp (θinf k) ≠ Hyp (θinf k'))
    (hunit : ∀ k, UnitParam (θinf k))
    (k : Fin L) (hk : (Hyp (θinf k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => Pk (a n) κ (θ' n) k) atTop
      (𝓝 (A • ((θinf k).1, (θinf k).2))) := sorry

/-! ### §5 -/

/-- Proposition 5.1 (conclusion). NOTE: the paper's proof of (5.2) (uniform convergence of v_{k,n}
on D) is flawed, see report; the statement itself is only needed in L¹_loc. -/
theorem prop51 {d N L : ℕ} {Ω : Set (E d)} (hΩ : ConnectedDomain Ω)
    (a : ℕ → Fin N → ℝ) (κ : Fin N → Option (Fin L)) (θinf : Fin L → E d × ℝ)
    (θ' : ℕ → Fin N → E d × ℝ) (ℓ : ℕ → Aff d) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n x, x ∈ Ω → un n x = ∑ k, vk (a n) κ (θ' n) k x + (ℓ n).eval x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u)
    (A : Fin L → ℝ)
    (hA : ∀ k, (Hyp (θinf k) ∩ Ω).Nonempty →
       Tendsto (fun n => Pk (a n) κ (θ' n) k) atTop (𝓝 (A k • ((θinf k).1, (θinf k).2)))) :
    ∃ l : Aff d, Tendsto ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k with (Hyp (θinf k) ∩ Ω).Nonempty, A k * relu (z (θinf k) x) + l.eval x := sorry

/-- Theorem 1.1, first statement. -/
theorem main {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : ConnectedDomain Ω)
    (un : ℕ → E d → ℝ) (hun : ∀ n, NN N Ω (un n)) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) : NN N Ω u := sorry

/-! ### second statement (axiom: Rellich–Kondrachov for W^{1,1}(ball); not in Mathlib) -/
def InW1p {d : ℕ} (p : ENNReal) (Ω : Set (E d)) (u : E d → ℝ) : Prop := sorry -- W^{1,p}(Ω)
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
  (v : ℕ → E d → ℝ) (u : E d → ℝ) : True -- weak W^{1,1}(B) conv ⇒ L¹(B) conv (statement to be fleshed out)

theorem main_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : ConnectedDomain Ω)
    (p : ENNReal) (hp : 1 ≤ p) (un : ℕ → E d → ℝ) (hun : ∀ n, NN N Ω (un n))
    (u : E d → ℝ) (hu : InW1p p Ω u) (hw : True /- weak (p<∞) / weak-* (p=∞) convergence -/) :
    NN N Ω u := sorry

/-! ### §6 -/
theorem cor62 {d N : ℕ} {Ω : Set (E d)} (hΩ : ConnectedDomain Ω) (φ : E d → ℝ)
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v, NN N Ω v ∧ ∀ x ∈ Ω, un n x = φ x * v x)
    (u : E d → ℝ) (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v, NN N Ω v ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := sorry

end ShallowReLU
