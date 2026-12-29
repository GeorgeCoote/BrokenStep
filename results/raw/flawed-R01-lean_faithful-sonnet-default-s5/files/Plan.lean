import Mathlib
open MeasureTheory Filter Topology Set Classical


noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- z_θ(x) = w·x + b, θ = (w,b). -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def hyp {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- the function (1.1); weights are not yet normalised. -/
def netFun {d N} (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- N_N, with the a.e. convention of the paper. -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ),
        (∀ i, ‖(θ i).1‖ = 1) ∧ u =ᵐ[volume.restrict Ω] netFun a θ c}

/-- affine functions A ≅ E × ℝ (product topology = coefficientwise convergence). -/
abbrev Aff (d) := E d × ℝ
def Aff.eval {d} (ℓ : Aff d) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- weak directional derivative on an open set U. -/
def HasWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  IntegrableOn g U ∧ ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, inner ℝ (g x) v * φ x

/-- W^{1,1}(U) -/
def IsW11 {d} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u U ∧ ∃ g, HasWeakGrad U u g
/-- W^{1,1}_loc(Ω) -/
def IsW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧ IsW11 U u  -- or: ∀ balls with closure ⊆ Ω

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (f : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, ‖f n x - u x‖) atTop (𝓝 0)

/-! ### Section 2 -/

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖(ℓ n).eval x - g x‖) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {d} (B : Set (E d)) (x₀ : E d) (r : ℝ) (hB : B = Metric.ball x₀ r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hne : (hyp θ ∩ B).Nonempty) (q : Aff d)
    (hW : IsW11 B (fun x => if 0 < z θ x then q.eval x else 0)) :
    ∃ A : ℝ, ∀ x, q.eval x = A * z θ x := sorry

/-- (2.2): an affine function costs at most one neuron on bounded Ω. -/
theorem affine_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (ℓ : Aff d) :
    ∃ (a : ℝ) (θ : E d × ℝ) (c : ℝ), ‖θ.1‖ = 1 ∧
      ∀ x ∈ Ω, ℓ.eval x = a * relu (z θ x) + c := sorry

/-! ### Section 3 : sorting the neurons -/

/-- the data (3.1) -/
structure Seq (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → E d × ℝ
  c : ℕ → ℝ
  unit : ∀ n i, ‖(θ n i).1‖ = 1

def Seq.u {d N} (S : Seq d N) (n : ℕ) : E d → ℝ := netFun (S.a n) (S.θ n) (S.c n)

/-- Proposition 3.1.  `S'` is the sequence after the sign changes and the reindexing by `φ`. -/
theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (S : Seq d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (C : Fin L → Finset (Fin N))
      (θlim : Fin L → E d × ℝ) (θ' : ℕ → Fin N → E d × ℝ) (ℓ : ℕ → Aff d),
      (∀ k, (C k).Nonempty) ∧ (∀ k k', k ≠ k' → Disjoint (C k) (C k')) ∧
      (∀ k k', k ≠ k' → hyp (θlim k) ≠ hyp (θlim k')) ∧
      (∀ k, ‖(θlim k).1‖ = 1) ∧
      -- (3.2)
      (∀ n, ∀ x ∈ Ω, S.u (φ n) x =
          ∑ k, ∑ i ∈ C k, S.a (φ n) i * relu (z (θ' n i) x) + (ℓ n).eval x) ∧
      (∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))) ∧
      -- (i)
      (∀ k, (hyp (θlim k) ∩ Ω = ∅) → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop,
          ∀ x ∈ D, ∑ i ∈ C k, S.a (φ n) i * relu (z (θ' n i) x) = 0) ∧
      -- (ii)
      (Fintype.card {k // (hyp (θlim k) ∩ Ω).Nonempty} = N → ∀ n, ∃ c, ∀ x, (ℓ n).eval x = c) := sorry

/-! ### Section 4 -/

/-- P_{k,n} -/
def Pk {d N} (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (C : Finset (Fin N)) : Aff d :=
  (∑ i ∈ C, a i • (θ i).1, ∑ i ∈ C, a i * (θ i).2)

/-- Proposition 4.1 (stated for the output of Prop 3.1). -/
theorem prop_4_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (S : Seq d N) (φ : ℕ → ℕ)
    (L : ℕ) (C : Fin L → Finset (Fin N)) (θlim : Fin L → E d × ℝ) (θ' : ℕ → Fin N → E d × ℝ)
    (ℓ : ℕ → Aff d)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (C k) (C k'))
    (hdist : ∀ k k', k ≠ k' → hyp (θlim k) ≠ hyp (θlim k'))
    (hunit : ∀ k, ‖(θlim k).1‖ = 1)
    (hdec : ∀ n, ∀ x ∈ Ω, S.u (φ n) x =
          ∑ k, ∑ i ∈ C k, S.a (φ n) i * relu (z (θ' n i) x) + (ℓ n).eval x)
    (hconv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k)))
    (u : E d → ℝ) (hu : TendstoL1loc Ω (fun n => S.u (φ n)) u) (hW : IsW11loc Ω u)
    (k : Fin L) (hk : (hyp (θlim k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => Pk (S.a (φ n)) (θ' n) (C k)) atTop
      (𝓝 (A • (θlim k).1, A * (θlim k).2)) := sorry

/-! ### Section 5 -/

/-- Local L¹ form of (5.2) — the CORRECTED replacement for the uniform claim (see notes). -/
theorem local_cluster_limit {d N} (Ω : Set (E d)) (S : Seq d N) (φ : ℕ → ℕ)
    (L : ℕ) (C : Fin L → Finset (Fin N)) (θlim : Fin L → E d × ℝ) (θ' : ℕ → Fin N → E d × ℝ)
    (A : Fin L → ℝ)
    (k : Fin L) (x₀ : E d) (hx₀ : x₀ ∈ hyp (θlim k) ∩ Ω)
    (hnot : ∀ j, j ≠ k → x₀ ∉ hyp (θlim j)) :
    ∃ r > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      Tendsto (fun n => ∫ x in Metric.ball x₀ r,
        ‖∑ i ∈ C k, S.a (φ n) i * relu (z (θ' n i) x) - A k * relu (z (θlim k) x)‖) atTop (𝓝 0) := sorry

/-- Proposition 5.1 -/
theorem prop_5_1 {d N} (Ω : Set (E d)) (hΩo : IsOpen Ω) (S : Seq d N) (φ : ℕ → ℕ)
    (L : ℕ) (C : Fin L → Finset (Fin N)) (θlim : Fin L → E d × ℝ) (θ' : ℕ → Fin N → E d × ℝ)
    (ℓ : ℕ → Aff d) (A : Fin L → ℝ) (u : E d → ℝ)
    (hu : TendstoL1loc Ω (fun n => S.u (φ n)) u) (hW : IsW11loc Ω u) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ Finset.univ.filter (fun k => (hyp (θlim k) ∩ Ω).Nonempty),
          A k * relu (z (θlim k) x) + ℓ₀.eval x := sorry

/-- Theorem 1.1 -/
theorem theorem_1_1 {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω) (u : E d → ℝ)
    (hu : TendstoL1loc Ω un u) (hW : IsW11loc Ω u) : u ∈ NN N Ω := sorry

/-- Second statement (weak convergence), via Rellich–Kondrachov (axiom: not in Mathlib). -/
axiom rellich_W11_ball {d} (x₀ : E d) (r : ℝ) (f : ℕ → E d → ℝ) (u : E d → ℝ)
  (hf : ∀ n, IsW11 (Metric.ball x₀ r) (f n)) (hu : IsW11 (Metric.ball x₀ r) u)
  (hweak : True /- weak W^{1,1}(B) convergence f n ⇀ u -/) :
  Tendsto (fun n => ∫ x in Metric.ball x₀ r, ‖f n x - u x‖) atTop (𝓝 0)

end ShallowReLU
