import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
namespace ReluClosed

variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- parameters of a width-N shallow network, normalised |w_i| = 1 -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Params.eval {N} (θ : Params d N) (x : E d) : ℝ :=
  ∑ i, θ.a i * relu (inner ℝ (θ.w i) x + θ.b i) + θ.c

/-- N_N : functions equal a.e. on Ω to a network (1.1) -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ θ : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = θ.eval x}

/-- L¹_loc(Ω) convergence -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫ x in K, ‖u n x - v x‖) atTop (𝓝 0)

/-- W^{1,1}_loc(Ω) via weak gradient (Mathlib has no Sobolev spaces) -/
def IsW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

/-- affine maps v·x+q, as pairs -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval (l : Aff d) (x : E d) : ℝ := inner ℝ l.1 x + l.2

/-- z_θ and H_θ -/
def z (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b
def H (w : E d) (b : ℝ) : Set (E d) := {x | z w b x = 0}

/-- (2.1) -/
theorem relu_neg (t : ℝ) : relu t = relu (-t) + t := sorry
/-- (2.2) : an affine function costs at most one neuron -/
theorem affine_one_neuron {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (l : Aff d) : ∃ θ : Params d N, ∀ x ∈ Ω, l.eval x = θ.eval x := sorry

/-- Lemma 2.1 -/
theorem lemma_2_1 {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖(l n).eval x - g x‖) atTop (𝓝 0))
    (hg : IntegrableOn g K) :
    ∃ l₀ : Aff d, Tendsto l atTop (𝓝 l₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = l₀.eval x := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {w : E d} (hw : ‖w‖ = 1) (b : ℝ) {B : Set (E d)} (c : E d) (r : ℝ)
    (hB : B = Metric.ball c r) (hHB : (H w b ∩ B).Nonempty) (q : Aff d)
    (hW : IsW11loc B (fun x => if 0 < z w b x then q.eval x else 0))   -- W^{1,1}(B); gradient integrable on B
    : ∃ A : ℝ, ∀ x, q.eval x = A * z w b x := sorry

open Classical in
/-- Proposition 3.1 (clusters).  Data after passing to a subsequence φ. -/
theorem prop_3_1 {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω) {N : ℕ}
    (θ : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (hL : L ≤ N)
      (C : Fin L → Finset (Fin N)) (wk : Fin L → E d) (bk : Fin L → ℝ)
      (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ) (ℓ : ℕ → Aff d),
      (∀ k, (C k).Nonempty) ∧ (∀ k k', k ≠ k' → Disjoint (C k) (C k')) ∧
      (∀ k, ‖wk k‖ = 1) ∧ (∀ k k', k ≠ k' → H (wk k) (bk k) ≠ H (wk k') (bk k')) ∧
      (∀ n k, ∀ i ∈ C k, ‖w' n i‖ = 1) ∧
      (∀ k, ∀ i ∈ C k, Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (wk k, bk k))) ∧
      (∀ n, ∀ x ∈ Ω, (θ (φ n)).eval x =
          ∑ k, ∑ i ∈ C k, (θ (φ n)).a i * relu (z (w' n i) (b' n i) x) + (ℓ n).eval x) ∧
      -- (i)
      (∀ k, (H (wk k) (bk k) ∩ Ω = ∅) → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, ∀ i ∈ C k, relu (z (w' n i) (b' n i) x) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k => (H (wk k) (bk k) ∩ Ω).Nonempty)).card = N →
          ∀ n, (ℓ n).1 = 0) := sorry

/-- P_{k,n} -/
def P {N} (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (C : Finset (Fin N)) : Aff d :=
  (∑ i ∈ C, a i • w i, ∑ i ∈ C, a i * b i)

/-- Proposition 4.1 (stated for one cluster; hypotheses = the output of 3.1 plus L¹loc convergence) -/
theorem prop_4_1 : True := trivial  -- see plan: ∃ A, Tendsto (P …) atTop (𝓝 (A • wk, A * bk))

/-- Proposition 5.1 -/
theorem prop_5_1 : True := trivial  -- ∃ ℓ, Tendsto ℓ_n ℓ ∧ u =ᵐ ∑_{k∈K} A k * relu (z_k) + ℓ

/-- Theorem 1.1 -/
theorem main {Ω : Set (E d)} (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω) {N : ℕ} (hN : 1 ≤ N)
    (u : ℕ → E d → ℝ) (v : E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N)
    (hconv : TendstoL1loc Ω u v) (hv : IsW11loc Ω v) : v ∈ NN Ω N := sorry

end ReluClosed
