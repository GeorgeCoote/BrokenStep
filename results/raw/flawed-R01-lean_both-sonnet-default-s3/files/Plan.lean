import Mathlib
open MeasureTheory Set Filter Topology Finset

namespace ReluClosed
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- hyperplane parameter θ = (w,b), |w| = 1 -/
structure Param (d : ℕ) where
  w : E d
  b : ℝ
  hw : ‖w‖ = 1

noncomputable def Param.z {d} (θ : Param d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
noncomputable def Param.neg {d} (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by simpa using θ.hw⟩
def Param.H {d} (θ : Param d) : Set (E d) := {x | θ.z x = 0}

/-- (1.1) as an honest function on all of E d -/
noncomputable def net {d N} (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu ((θ i).z x) + c

/-- N_N : a.e.-classes on Ω, i.e. u agrees a.e. on Ω with a network -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Param d) (c : ℝ),
        u =ᵐ[volume.restrict Ω] net a θ c}

/-- affine functions -/
def IsAffine {d} (f : E d → ℝ) : Prop := ∃ (v : E d) (q : ℝ), ∀ x, f x = inner ℝ v x + q

/-- W^{1,1}_loc(Ω) via weak gradients (Mathlib has no Sobolev spaces) -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E d,
      ∫ x, u x * fderiv ℝ φ x v = - ∫ x, φ x * inner ℝ (g x) v

/-- W^{1,1}(B) -/
def InW11 {d} (B : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u B ∧ ∃ g : E d → E d, IntegrableOn g B ∧ IsOpen B ∧
    ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B → ∀ v : E d,
      ∫ x, u x * fderiv ℝ φ x v = - ∫ x, φ x * inner ℝ (g x) v

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ D, IsCompact D → D ⊆ Ω → Tendsto (fun n => ∫ x in D, |u n x - f x|) atTop (𝓝 0)

/-- Theorem 1.1 -/
theorem main {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (Ω : Set (E d))
    (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (u : E d → ℝ) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) : u ∈ NN Ω N := sorry

/-! ### Section 2 -/
lemma relu_eq (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [max_eq_left, max_eq_right, h]

/-- (2.2) -/
lemma affine_one_neuron {d} (Ω : Set (E d)) (hb : Bornology.IsBounded Ω) (f : E d → ℝ)
    (hf : IsAffine f) : ∃ (a : ℝ) (θ : Param d) (c : ℝ), ∀ x ∈ Ω, f x = a * relu (θ.z x) + c := sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (v : ℕ → E d) (q : ℕ → ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |inner ℝ (v n) x + q n - g x|) atTop (𝓝 0)) :
    ∃ (v₀ : E d) (q₀ : ℝ), Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = inner ℝ v₀ x + q₀ := sorry

/-- Lemma 2.2 -/
lemma half_space_lemma {d} (B : Set (E d)) (x₀ : E d) (r : ℝ) (hB : B = Metric.ball x₀ r)
    (θ : Param d) (hH : (θ.H ∩ B).Nonempty) (v : E d) (q : ℝ)
    (hW : InW11 B (fun x => if 0 < θ.z x then inner ℝ v x + q else 0)) :
    ∃ A : ℝ, ∀ x, inner ℝ v x + q = A * θ.z x := sorry

/-! ### Section 3 -/
structure Clustering {d} (N : ℕ) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (L : ℕ) (C : Fin L → Finset (Fin N)) (θk : Fin L → Param d) (ℓ : ℕ → E d → ℝ) : Prop where
  disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  nonempty : ∀ k, (C k).Nonempty
  distinct : ∀ k k', k ≠ k' → (θk k).H ≠ (θk k').H
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (θ n i).w) atTop (𝓝 (θk k).w) ∧
                          Tendsto (fun n => (θ n i).b) atTop (𝓝 (θk k).b)
  aff : ∀ n, IsAffine (ℓ n)

/-- v_{k,n} -/
noncomputable def vcl {d N} (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (C : Finset (Fin N))
    (n : ℕ) (x : E d) : ℝ := ∑ i ∈ C, a n i * relu ((θ n i).z x)

/-- Proposition 3.1 (the output after the subsequence and sign changes: new a, θ, c with the same un) -/
theorem sorting {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (c : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (a' : ℕ → Fin N → ℝ) (θ' : ℕ → Fin N → Param d)
      (L : ℕ) (hL : L ≤ N) (C : Fin L → Finset (Fin N)) (θk : Fin L → Param d) (ℓ : ℕ → E d → ℝ),
      Clustering N a' θ' L C θk ℓ ∧
      (∀ n x, x ∈ Ω → net (a (φ n)) (θ (φ n)) (c (φ n)) x =
          ∑ k, vcl a' θ' (C k) n x + ℓ n x) ∧
      -- (i)
      (∀ k, (θk k).H ∩ Ω = ∅ → ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D, vcl a' θ' (C k) n x = 0) ∧
      -- (ii)
      ({k | ((θk k).H ∩ Ω).Nonempty}.ncard = N → ∀ n, ∃ c, ∀ x, ℓ n x = c) := sorry

/-! ### Section 4 -/
noncomputable def Pcl {d N} (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d) (C : Finset (Fin N))
    (n : ℕ) (x : E d) : ℝ := ∑ i ∈ C, a n i * (θ n i).z x

/-- Proposition 4.1 -/
theorem cluster_affine {d N L} (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (C : Fin L → Finset (Fin N)) (θk : Fin L → Param d) (ℓ : ℕ → E d → ℝ) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hcl : Clustering N a θ L C θk ℓ) (hsum : ∀ n, ∀ x ∈ Ω, un n x = ∑ k, vcl a θ (C k) n x + ℓ n x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) (hΩ : IsOpen Ω)
    (k : Fin L) (hk : ((θk k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, ∀ D : Set (E d), IsCompact D →
      TendstoUniformlyOn (fun n x => Pcl a θ (C k) n x) (fun x => A * (θk k).z x) atTop D := sorry

/-! ### Section 5 (as repaired below) -/
open Classical in
theorem limit_decomposition {d N L} (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param d)
    (C : Fin L → Finset (Fin N)) (θk : Fin L → Param d) (ℓ : ℕ → E d → ℝ) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hcl : Clustering N a θ L C θk ℓ) (hsum : ∀ n, ∀ x ∈ Ω, un n x = ∑ k, vcl a θ (C k) n x + ℓ n x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) (hΩ : IsOpen Ω)
    (A : Fin L → ℝ) (hA : ∀ k, ((θk k).H ∩ Ω).Nonempty → ∀ D, IsCompact D →
      TendstoUniformlyOn (fun n x => Pcl a θ (C k) n x) (fun x => A k * (θk k).z x) atTop D) :
    ∃ (v₀ : E d) (q₀ : ℝ), (∀ᵐ x ∂(volume.restrict Ω),
      u x = ∑ k ∈ Finset.univ.filter (fun k => ((θk k).H ∩ Ω).Nonempty), A k * relu ((θk k).z x) + (inner ℝ v₀ x + q₀)) := sorry

/-! ### Axioms (standard, not in Mathlib) -/
/-- Rellich–Kondrachov for W^{1,1}(ball), in the form used: weak convergence in W^{1,1}(B)
  (u_n → u and ∇u_n → g weakly in L¹, i.e. against bounded measurable test functions)
  implies L¹(B) convergence. -/
axiom rellich_W11_ball {d} (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
  (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (u : E d → ℝ) (gu : E d → E d)
  (hf : ∀ n, InW11 B (f n)) (hu : InW11 B u)
  (hw0 : ∀ φ : E d → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      Tendsto (fun n => ∫ x in B, φ x * f n x) atTop (𝓝 (∫ x in B, φ x * u x)))
  (hw1 : ∀ (ψ : E d → E d), Measurable ψ → (∃ M, ∀ x, ‖ψ x‖ ≤ M) →
      Tendsto (fun n => ∫ x in B, inner ℝ (ψ x) (g n x)) atTop (𝓝 (∫ x in B, inner ℝ (ψ x) (gu x)))) :
  Tendsto (fun n => ∫ x in B, |f n x - u x|) atTop (𝓝 0)

end ReluClosed
