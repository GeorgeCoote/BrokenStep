import Mathlib
open MeasureTheory Set Filter Topology
noncomputable section
open Classical
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- explicit network (1.1) with unit weights -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  b : Fin N → ℝ
  w : Fin N → E d
  c : ℝ
  unit : ∀ i, ‖w i‖ = 1

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- N_N : a.e. on Ω equal to an explicit network -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x}

/-- Sobolev W^{1,1}_loc via weak gradients (Mathlib has no Sobolev spaces). -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧
  ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |u n x - f x|) atTop (𝓝 0)

/-- hyperplane data and affine functions -/
def zθ {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b
def Hyp {d} (w : E d) (b : ℝ) : Set (E d) := {x | zθ w b x = 0}
def affine {d} (v : E d) (q : ℝ) : E d → ℝ := fun x => inner ℝ v x + q

/-! ### Preliminaries -/

lemma relu_eq_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [max_eq_left, max_eq_right, h]

/-- (2.2) one neuron realises an affine function on bounded Ω -/
lemma affine_one_neuron {d} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (hv : v ≠ 0) (q : ℝ) :
    ∀ x ∈ Ω, affine v q x = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := sorry

/-- Lemma 2.1: affine functions converging in L¹(K), K compact with interior -/
lemma affine_L1_converges {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (v : ℕ → E d) (q : ℕ → ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |affine (v n) (q n) x - g x|) atTop (𝓝 0))
    (hg : IntegrableOn g K) :
    ∃ v₀ q₀, Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = affine v₀ q₀ x := sorry

/-- Lemma 2.2 -/
lemma halfspace_affine_W11 {d} (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (B : Set (E d))
    (x₀ : E d) (r : ℝ) (hB : B = Metric.ball x₀ r) (hmeet : (Hyp w b ∩ B).Nonempty)
    (v : E d) (q : ℝ)
    (hW : InW11loc B (fun x => if 0 < zθ w b x then affine v q x else 0))
    (hint : IntegrableOn (fun x => if 0 < zθ w b x then affine v q x else 0) B) :
    ∃ A : ℝ, affine v q = fun x => A * zθ w b x := sorry

/-! ### Section 3: sorting the neurons -/

/-- Output of Proposition 3.1 (after passing to a subsequence).  `C : Fin L → Finset (Fin N)`,
`θ k = (w k, b k)`, `ℓ n = (vℓ n, qℓ n)`; `p n` are the *modified* parameters. -/
structure Clustering (d N : ℕ) (Ω : Set (E d)) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  C_ne : ∀ k, (C k).Nonempty
  C_disj : Pairwise fun k k' => Disjoint (C k) (C k')
  w : Fin L → E d
  b : Fin L → ℝ
  w_unit : ∀ k, ‖w k‖ = 1
  distinct : ∀ k k', k ≠ k' → Hyp (w k) (b k) ≠ Hyp (w k') (b k')
  p : ℕ → Params d N          -- re-signed parameters
  vℓ : ℕ → E d
  qℓ : ℕ → ℝ
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => ((p n).w i, (p n).b i)) atTop (𝓝 (w k, b k))

/-- Proposition 3.1 -/
theorem prop_3_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (S : Clustering d N Ω),
      -- (3.2): u_{φ n} = Σ_k v_{k,n} + ℓ_n on Ω, with v_{k,n} = Σ_{i∈C_k} a_i relu(z_{i,n})
      (∀ n, ∀ x ∈ Ω, (p (φ n)).eval x =
        ∑ k, ∑ i ∈ S.C k, (S.p n).a i * relu (inner ℝ ((S.p n).w i) x + (S.p n).b i)
          + affine (S.vℓ n) (S.qℓ n) x) ∧
      -- (i)
      (∀ k, Hyp (S.w k) (S.b k) ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
        ∑ i ∈ S.C k, (S.p n).a i * relu (inner ℝ ((S.p n).w i) x + (S.p n).b i) = 0) ∧
      -- (ii)
      ((Finset.univ.filter fun k => (Hyp (S.w k) (S.b k) ∩ Ω).Nonempty).card = N →
        ∀ n, S.vℓ n = 0) := sorry

/-! ### Section 4 -/

/-- P_{k,n} = Σ_{i∈C_k} a_i z_{i,n} -/
def Pk {d N} (p : Params d N) (C : Finset (Fin N)) : E d × ℝ :=
  (∑ i ∈ C, p.a i • p.w i, ∑ i ∈ C, p.a i * p.b i)

/-- Proposition 4.1 -/
theorem prop_4_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (S : Clustering d N Ω)
    (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : TendstoL1loc Ω (fun (n : ℕ) (x : E d) => ∑ k, ∑ i ∈ S.C k, (S.p n).a i *
        relu (inner ℝ ((S.p n).w i) x + (S.p n).b i) + affine (S.vℓ n) (S.qℓ n) x) u)
    (k : Fin S.L) (hk : (Hyp (S.w k) (S.b k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n : ℕ => Pk (S.p n) (S.C k)) atTop (𝓝 (A • S.w k, A * S.b k)) := sorry

/-! ### Section 5 -/

/-- (5.2) uniform convergence of a cluster -/
theorem cluster_uniform {d N : ℕ} {Ω : Set (E d)} (S : Clustering d N Ω)
    (k : Fin S.L) (A : ℝ)
    (hP : Tendsto (fun n : ℕ => Pk (S.p n) (S.C k)) atTop (𝓝 (A • S.w k, A * S.b k)))
    (D : Set (E d)) (hD : D ⊆ Ω) (hDc : IsCompact D) (hΩ : IsOpen Ω) :
    TendstoUniformlyOn (fun n x => ∑ i ∈ S.C k, (S.p n).a i *
        relu (inner ℝ ((S.p n).w i) x + (S.p n).b i))
      (fun x => A * relu (zθ (S.w k) (S.b k) x)) atTop D := sorry

/-- Proposition 5.1 -/
theorem prop_5_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (S : Clustering d N Ω) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : TendstoL1loc Ω (fun (n : ℕ) (x : E d) => ∑ k, ∑ i ∈ S.C k, (S.p n).a i *
        relu (inner ℝ ((S.p n).w i) x + (S.p n).b i) + affine (S.vℓ n) (S.qℓ n) x) u) :
    ∃ (A : Fin S.L → ℝ) (v₀ : E d) (q₀ : ℝ), Tendsto S.vℓ atTop (𝓝 v₀) ∧ Tendsto S.qℓ atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ Finset.univ.filter
          (fun k => (Hyp (S.w k) (S.b k) ∩ Ω).Nonempty), A k * relu (zθ (S.w k) (S.b k) x)
          + affine v₀ q₀ x := sorry

/-- Theorem 1.1, first statement -/
theorem main {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hN : 1 ≤ N) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, un n ∈ NN d N Ω) (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    u ∈ NN d N Ω := sorry

/-! ### Section 6 -/

/-- Rellich–Kondrachov on balls (axiom: standard, not in Mathlib) -/
axiom rellich_ball {d : ℕ} (x₀ : E d) (r : ℝ) (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (u : E d → ℝ)
    (hf : ∀ n, IntegrableOn (f n) (Metric.ball x₀ r)) (hu : IntegrableOn u (Metric.ball x₀ r))
    (hg : ∀ n, IntegrableOn (g n) (Metric.ball x₀ r))
    (hweak : ∀ n, ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball x₀ r → ∀ v : E d,
        ∫ x, f n x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g n x) v * φ x)
    (hbdd : ∃ M, ∀ n, ∫ x in Metric.ball x₀ r, ‖g n x‖ ≤ M)
    -- weak L¹ convergence (the weak W^{1,1} convergence implies this)
    (hw : ∀ ψ : E d → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
      Tendsto (fun n => ∫ x in Metric.ball x₀ r, f n x * ψ x) atTop
        (𝓝 (∫ x in Metric.ball x₀ r, u x * ψ x))) :
    Tendsto (fun n => ∫ x in Metric.ball x₀ r, |f n x - u x|) atTop (𝓝 0)

/-- Corollary 6.2 -/
theorem cor_6_2 {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ L, LipschitzOnWith L φ K)
    (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, ∃ v ∈ NN d N Ω, ∀ x ∈ Ω, un n x = φ x * v x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v ∈ NN d N Ω, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * v x := sorry

end ReLUClosed
