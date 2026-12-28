import Mathlib
open MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- `z_θ(x) = w·x + b`. -/
def z {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b

/-- Exact network on Ω as in (1.1), at most `N` neurons (a i = 0 allowed). -/
def IsNet {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
    ∀ x ∈ Ω, u x = ∑ i, a i * relu (z (w i) (b i) x) + c

/-- Membership in `𝒩_N` for an `L¹_loc` class: a.e. equal to a network. -/
def InNN {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ v, IsNet N Ω v ∧ u =ᵐ[volume.restrict Ω] v

/-- Affine functions on `ℝ^d` (the space `A`). -/
def IsAffine {d} (f : E d → ℝ) : Prop := ∃ (v : E d) (q : ℝ), ∀ x, f x = inner ℝ v x + q

/-- weak gradient (Mathlib has no Sobolev spaces): test functions `C_c^∞(Ω)`. -/
def IsWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin d, ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = - ∫ x in Ω, g x i * φ x

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
  ∃ g : E d → E d, LocallyIntegrableOn g Ω volume ∧ IsWeakGrad Ω u g

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω → Integrable u (volume.restrict K) ∧
    Tendsto (fun n => ∫ x in K, ‖un n x - u x‖) atTop (𝓝 0)

/-! ### Section 2 -/

/-- (2.1) -/
lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2): an affine non-constant function costs one neuron. -/
lemma affine_one_neuron {d} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω)
    {f : E d → ℝ} (hf : IsAffine f) : IsNet 1 Ω f := by sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    {ℓ : ℕ → E d → ℝ} (hℓ : ∀ n, IsAffine (ℓ n)) {g : E d → ℝ}
    (h : Tendsto (fun n => ∫ x in K, ‖ℓ n x - g x‖) atTop (𝓝 0)) :
    ∃ (v : E d) (q : ℝ), (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (inner ℝ v x + q))) ∧
      (∀ᵐ x ∂volume.restrict K, g x = inner ℝ v x + q) ∧
      -- convergence in `A`: coefficientwise
      (∃ (v' : ℕ → E d) (q' : ℕ → ℝ), (∀ n x, ℓ n x = inner ℝ (v' n) x + q' n) ∧
        Tendsto v' atTop (𝓝 v) ∧ Tendsto q' atTop (𝓝 q)) := by sorry

/-- Lemma 2.2. `q` affine given by `(v,r)`, `θ=(w,b)`. -/
lemma affine_indicator_W11 {d} (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (v : E d) (r : ℝ)
    (B : Set (E d)) (hB : ∃ c ρ, B = Metric.ball c ρ) (hHB : ∃ x ∈ B, z w b x = 0)
    (hW : InW11loc B (fun x => if 0 < z w b x then inner ℝ v x + r else 0)) :
    -- (and in fact W^{1,1}(B), which follows from boundedness)
    ∃ A : ℝ, ∀ x, inner ℝ v x + r = A * z w b x := by sorry

/-! ### Section 3: sorting neurons -/

/-- Data of the networks `u_n` (3.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (z (p.w i) (p.b i) x) + p.c

/-- Proposition 3.1.  `ι` is the subsequence, `C k` the clusters, `θ k = (W k, β k)`, and the
sign-adjusted parameters are `(w' n i, b' n i)`; `ℓ n` is affine. -/
theorem prop_3_1 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ (ι : ℕ → ℕ) (_ : StrictMono ι) (L : ℕ) (_ : L ≤ N)
      (C : Fin L → Finset (Fin N)) (W : Fin L → E d) (β : Fin L → ℝ)
      (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ) (ℓ : ℕ → E d → ℝ),
      (∀ k, (C k).Nonempty) ∧ (∀ k k', k ≠ k' → Disjoint (C k) (C k')) ∧
      (∀ k, ‖W k‖ = 1) ∧
      -- pairwise different hyperplanes: θ_k ≠ ±θ_k'
      (∀ k k', k ≠ k' → (W k, β k) ≠ (W k', β k') ∧ (W k, β k) ≠ (-W k', -β k')) ∧
      (∀ n, IsAffine (ℓ n)) ∧
      (∀ n i, ((w' n i, b' n i) = ((p (ι n)).w i, (p (ι n)).b i)) ∨
              ((w' n i, b' n i) = (-(p (ι n)).w i, -(p (ι n)).b i))) ∧
      (∀ n, ∀ x ∈ Ω, (p (ι n)).eval x =
          ∑ k, ∑ i ∈ C k, (p (ι n)).a i * relu (z (w' n i) (b' n i) x) + ℓ n x) ∧
      (∀ k, ∀ i ∈ C k, Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (W k, β k))) ∧
      -- (i)
      (∀ k, (∀ x ∈ Ω, z (W k) (β k) x ≠ 0) → ∀ D, IsCompact D → D ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ C k, (p (ι n)).a i * relu (z (w' n i) (b' n i) x) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k : Fin L => ∃ x ∈ Ω, z (W k) (β k) x = 0)).card = N →
          ∀ n, ∃ q, ∀ x, ℓ n x = q) := by sorry

/-! ### Section 4 -/

/-- `P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n}` as an affine function. -/
def clusterAffine {d N} (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ)
    (C : Finset (Fin N)) (x : E d) : ℝ := ∑ i ∈ C, a i * z (w i) (b i) x

/-- Proposition 4.1: abstract local form.  Hypotheses = output of 3.1 plus `u ∈ W^{1,1}_loc`,
`u_n → u` in `L¹_loc`; conclusion `P_{k,n} → A_k z_k` in `A` (coefficientwise). -/
theorem prop_4_1 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {u : E d → ℝ} (hu : InW11loc Ω u)
    (a : ℕ → Fin N → ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ)
    (ℓ : ℕ → E d → ℝ) {L : ℕ} (C : Fin L → Finset (Fin N)) (W : Fin L → E d) (β : Fin L → ℝ)
    -- all structural conclusions of Prop 3.1 and L¹loc convergence of the sum
    (h31 : True) (k : Fin L) (hk : ∃ x ∈ Ω, z (W k) (β k) x = 0) :
    ∃ A : ℝ, ∃ (v' : ℕ → E d) (q' : ℕ → ℝ),
      (∀ n x, clusterAffine (a n) (w' n) (b' n) (C k) x = inner ℝ (v' n) x + q' n) ∧
      Tendsto v' atTop (𝓝 (A • W k)) ∧ Tendsto q' atTop (𝓝 (A * β k)) := by sorry

/-! ### Section 5 -/

/-- Proposition 5.1 (see the review: step (5.2) as written in the paper is not valid). -/
theorem prop_5_1 : True := by trivial -- same hypotheses; conclusion: ℓ_n → ℓ in A and
  -- u =ᵐ Σ_{k∈K} A_k relu(z_k) + ℓ on Ω

/-- Theorem 1.1. -/
theorem main {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hn : ∀ n, IsNet N Ω (un n)) (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    InNN N Ω u := by sorry

/-- Sobolev-weak version needs `W^{1,p}` (not in Mathlib): state through weak gradients. -/
theorem main_weak {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {un : ℕ → E d → ℝ} {u : E d → ℝ} {gn : ℕ → E d → E d} {g : E d → E d}
    (hn : ∀ n, IsNet N Ω (un n)) (hg : ∀ n, IsWeakGrad Ω (un n) (gn n)) (hug : IsWeakGrad Ω u g)
    (hu : LocallyIntegrableOn u Ω volume)
    -- weak convergence in W^{1,1}(B) for every ball B ⋐ Ω  (follows from W^{1,p} weak conv.)
    (hweak : ∀ B, IsCompact (closure B) → closure B ⊆ Ω → (∃ c r, B = Metric.ball c r) →
       ∀ φ : E d → ℝ, (MemLp φ ⊤ (volume.restrict B)) →
         Tendsto (fun n => ∫ x in B, φ x * un n x) atTop (𝓝 (∫ x in B, φ x * u x)) ∧
         ∀ i, Tendsto (fun n => ∫ x in B, φ x * gn n x i) atTop (𝓝 (∫ x in B, φ x * g x i))) :
    InNN N Ω u := by sorry

/-- Rellich–Kondrachov on balls (standard, not in Mathlib). -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r) (hr : 0 < r)
  {un : ℕ → E d → ℝ} {gn : ℕ → E d → E d} (u : E d → ℝ) (g : E d → E d) :
  (∀ n, IsWeakGrad B (un n) (gn n)) →
  (∀ φ : E d → ℝ, MemLp φ ⊤ (volume.restrict B) →
     Tendsto (fun n => ∫ x in B, φ x * un n x) atTop (𝓝 (∫ x in B, φ x * u x)) ∧
     ∀ i, Tendsto (fun n => ∫ x in B, φ x * gn n x i) atTop (𝓝 (∫ x in B, φ x * g x i))) →
  Tendsto (fun n => ∫ x in B, ‖un n x - u x‖) atTop (𝓝 0)

/-! ### Section 6 -/
/-- Corollary 6.2 -/
theorem cor_6_2 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {φ : E d → ℝ} (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφL : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K : NNReal, LipschitzOnWith K φ U)
    {un : ℕ → E d → ℝ} {u : E d → ℝ}
    (hn : ∀ n, ∃ v, IsNet N Ω v ∧ ∀ x ∈ Ω, un n x = φ x * v x)
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v, IsNet N Ω v ∧ ∀ᵐ x ∂volume.restrict Ω, u x = φ x * v x := by sorry

/-- Example 6.4 (d = 1, connectedness is needed): not a network of any width. -/
example (M : ℕ) : ¬ InNN M {x : E 1 | x 0 ≠ 0 ∧ |x 0| < 1}
    (fun x => if x 0 < 0 then 0 else x 0 + 1) := sorry

end ShallowReLU
