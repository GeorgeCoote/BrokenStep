import Mathlib
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- θ = (w,b), |w| = 1 -/
structure Param (d : ℕ) where
  w : E d
  b : ℝ
  hw : ‖w‖ = 1

namespace Param
variable {d : ℕ}
def z (θ : Param d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
def H (θ : Param d) : Set (E d) := {x | θ.z x = 0}
def neg (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by simpa using θ.hw⟩
lemma z_neg (θ : Param d) (x : E d) : θ.neg.z x = - θ.z x := by
  simp [z, neg]; ring
lemma H_eq_iff (θ θ' : Param d) : θ.H = θ'.H ↔ θ' = θ ∨ θ' = θ.neg := sorry
end Param

/-- network with N neurons: a_i, θ_i, c -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Param d
  c : ℝ

def Net.eval {d N} (p : Net d N) (x : E d) : ℝ := ∑ i, p.a i * relu ((p.θ i).z x) + p.c

/-- 𝒩_N (a.e. on Ω) -/
def NN {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Net d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x}

def affSet (d : ℕ) : Set (E d → ℝ) := {f | ∃ (v : E d) (q : ℝ), ∀ x, f x = inner ℝ v x + q}

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- weak derivative on an open set U (test functions: C^∞_c(U)) -/
def HasWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, inner ℝ (g x) v * φ x

def W11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω u g

def W11 {d} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u U ∧ ∃ g : E d → E d, IntegrableOn g U ∧ HasWeakGrad U u g

section lemmas
variable {d : ℕ}

theorem lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d → ℝ) (hℓ : ∀ n, ℓ n ∈ affSet d) (g : E d → ℝ)
    (hconv : Tendsto (fun n => ∫⁻ x in K, ‖ℓ n x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ (v : E d) (q : ℝ), (∃ vn qn, ∀ n x, ℓ n x = inner ℝ (vn n) x + qn n ∧
        Tendsto vn atTop (𝓝 v) ∧ Tendsto qn atTop (𝓝 q)) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = inner ℝ v x + q := sorry

theorem lemma_2_2 {B : Set (E d)} {c : E d} {r : ℝ} (hB : B = Metric.ball c r)
    (θ : Param d) (hH : (θ.H ∩ B).Nonempty) (q : E d → ℝ) (hq : q ∈ affSet d)
    (hW : W11 B (fun x => if 0 < θ.z x then q x else 0)) :
    ∃ A : ℝ, ∀ x, q x = A * θ.z x := sorry


/-- data of Prop 3.1 for the (sub)sequence `p`; `θ' n i` are the parameters after sign changes -/
structure Decomp (Ω : Set (E d)) (N : ℕ) (p : ℕ → Net d N) where
  L : ℕ
  cl : Fin N → Option (Fin L)           -- `none` : neuron absorbed into ℓ_n
  surj : ∀ k : Fin L, ∃ i, cl i = some k
  θlim : Fin L → Param d
  distinct : ∀ k k', k ≠ k' → (θlim k).H ≠ (θlim k').H
  ℓ : ℕ → E d → ℝ
  hℓ : ∀ n, ℓ n ∈ affSet d
  θ' : ℕ → Fin N → Param d
  tend : ∀ i k, cl i = some k →
    Tendsto (fun n => (θ' n i).w) atTop (𝓝 (θlim k).w) ∧
    Tendsto (fun n => (θ' n i).b) atTop (𝓝 (θlim k).b)
  /-- (3.2) -/
  repr : ∀ n, ∀ x ∈ Ω, (p n).eval x =
    ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cl i = some k), (p n).a i * relu ((θ' n i).z x) + ℓ n x

namespace Decomp
variable {Ω : Set (E d)} {N : ℕ} {p : ℕ → Net d N} (D : Decomp Ω N p)
def v (k : Fin D.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.cl i = some k), (p n).a i * relu ((D.θ' n i).z x)
def K : Set (Fin D.L) := {k | ((D.θlim k).H ∩ Ω).Nonempty}
/-- P_{k,n} (4.1) -/
def P (k : Fin D.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.cl i = some k), (p n).a i * (D.θ' n i).z x
end Decomp



theorem prop_3_1 {Ω : Set (E d)} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hb : Bornology.IsBounded Ω)
    {N : ℕ} (p : ℕ → Net d N) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ D : Decomp Ω N (p ∘ φ),
      (∀ k ∉ D.K, ∀ C : Set (E d), IsCompact C → C ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ C, D.v k n x = 0) ∧
      (Nat.card D.K = N → ∀ n, ∃ c, ∀ x, D.ℓ n x = c) := sorry

theorem prop_4_1 {Ω : Set (E d)} {N : ℕ} {p : ℕ → Net d N} (D : Decomp Ω N p)
    (hΩ : IsOpen Ω) (u : E d → ℝ) (hu : W11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (p n).eval) u) (k : Fin D.L) (hk : k ∈ D.K) :
    ∃ A : ℝ, ∃ vn qn, (∀ n x, D.P k n x = inner ℝ (vn n) x + qn n) ∧
      ∃ v q, Tendsto vn atTop (𝓝 v) ∧ Tendsto qn atTop (𝓝 q) ∧
        ∀ x, inner ℝ v x + q = A * (D.θlim k).z x := sorry

theorem prop_5_1 {Ω : Set (E d)} {N : ℕ} {p : ℕ → Net d N} (D : Decomp Ω N p)
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (u : E d → ℝ) (hu : W11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (p n).eval) u)
    (hP : ∀ k ∈ D.K, ∃ A : ℝ, ∃ vn qn, (∀ n x, D.P k n x = inner ℝ (vn n) x + qn n) ∧
      ∃ v q, Tendsto vn atTop (𝓝 v) ∧ Tendsto qn atTop (𝓝 q) ∧
        ∀ x, inner ℝ v x + q = A * (D.θlim k).z x) :
    ∃ (A : Fin D.L → ℝ) (ℓ : E d → ℝ), ℓ ∈ affSet d ∧
      (∃ vn qn, (∀ n x, D.ℓ n x = inner ℝ (vn n) x + qn n) ∧ ∃ v q, Tendsto vn atTop (𝓝 v) ∧ Tendsto qn atTop (𝓝 q) ∧ ∀ x, ℓ x = inner ℝ v x + q) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ D.K.toFinset, A k * relu ((D.θlim k).z x) + ℓ x := sorry

end lemmas

theorem main {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω un u) (hu : W11loc Ω u) : u ∈ NN Ω N := sorry

end ShallowReLU
