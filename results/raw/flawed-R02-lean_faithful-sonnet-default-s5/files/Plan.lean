import Mathlib
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Definitions -/

def relu (t : ℝ) : ℝ := max t 0

/-- `z_θ(x) = w·x + b`, with `θ = (w,b)`, `|w| = 1` -/
def Theta (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}
def Theta.z {d} (θ : Theta d) (x : E d) : ℝ := inner ℝ θ.1.1 x + θ.1.2
def Theta.H {d} (θ : Theta d) : Set (E d) := {x | θ.z x = 0}
def Theta.neg {d} (θ : Theta d) : Theta d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩

/-- a function of the form (1.1) on all of `E d` -/
def netFun {d N} (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- `𝒩_N(Ω)`: a.e. on Ω equal to a function (1.1). -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
        ∀ᵐ x ∂(volume.restrict Ω), u x = netFun a b w c x}

/-- affine functions `x ↦ v·x + q` -/
def Aff (d : ℕ) : Submodule ℝ (E d → ℝ) :=
  Submodule.span ℝ (range fun v : E d × ℝ => fun x => inner ℝ v.1 x + v.2)
-- (concretely `Aff d ≃ E d × ℝ`, finite-dim of dim d+1; convergence in `Aff` = coefficientwise)

/-- `W^{1,1}_loc(Ω)`: `u` locally integrable with weak gradient `g` locally integrable on Ω. -/
def IsWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

def W11loc {d} (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | LocallyIntegrableOn u Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ IsWeakGrad Ω u g}

/-- `W^{1,p}(Ω)` with `u, ∂_i u ∈ L^p(Ω)`. -/
structure Sob {d} (Ω : Set (E d)) (p : ENNReal) [Fact (1 ≤ p)] where
  u : Lp ℝ p (volume.restrict Ω)
  grad : Fin d → Lp ℝ p (volume.restrict Ω)
  weak : IsWeakGrad Ω u (fun x => (WithLp.toLp 2 fun i => (grad i : E d → ℝ) x))

/-- weak convergence in `W^{1,p}` (all `p ∈ [1,∞]`: for `p = ∞` this is weak‑∗ if one uses
`Lp`'s dual; we phrase it by testing against `L^q`, `q` conjugate) -/
def WeakConvSob {d} {Ω : Set (E d)} {p : ENNReal} [Fact (1 ≤ p)]
    (un : ℕ → Sob Ω p) (u : Sob Ω p) : Prop :=
  ∀ (q : ENNReal), p.HolderConjugate q → ∀ f : Lp ℝ q (volume.restrict Ω),
    Tendsto (fun n => ∫ x in Ω, (un n).u x * f x) atTop (𝓝 (∫ x in Ω, u.u x * f x)) ∧
    ∀ i, Tendsto (fun n => ∫ x in Ω, (un n).grad i x * f x) atTop (𝓝 (∫ x in Ω, u.grad i x * f x))

/-! ## Standard results admitted -/

/-- Rellich–Kondrachov on a ball (weak `W^{1,1}(B)` convergence ⇒ strong `L¹(B)`). -/
axiom rellich {d} (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
    (un : ℕ → Sob B 1) (u : Sob B 1) [Fact (1 ≤ (1:ENNReal))] (h : WeakConvSob un u) :
    Tendsto (fun n => eLpNorm ((un n).u - u.u : Lp ℝ 1 (volume.restrict B)) 1 (volume.restrict B))
      atTop (𝓝 0)

/-! ## Section 2 -/

/-- `σ(t) = σ(-t) + t`, (2.1) -/
lemma relu_eq (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right]

/-- (2.2): an affine function costs at most one neuron on bounded Ω. -/
lemma affine_one_neuron {d} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (hv : v ≠ 0) (q : ℝ) :
    ∀ x ∈ Ω, inner ℝ v x + q = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := sorry

/-- Lemma 2.1 -/
lemma aff_L1_converges {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(inner ℝ (ℓ n).1 x + (ℓ n).2) - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = inner ℝ ℓ₀.1 x + ℓ₀.2 := sorry

/-- Lemma 2.2 -/
lemma halfspace_affine {d} (B : Set (E d)) (x0 : E d) (r : ℝ) (hB : B = Metric.ball x0 r)
    (θ : Theta d) (hne : (θ.H ∩ B).Nonempty) (q : E d × ℝ)
    (hW : (fun x => if 0 < θ.z x then inner ℝ q.1 x + q.2 else 0) ∈ W11loc B
          ∧ IntegrableOn (fun x => if 0 < θ.z x then inner ℝ q.1 x + q.2 else 0) B) :
    ∃ A : ℝ, ∀ x, inner ℝ q.1 x + q.2 = A * θ.z x := sorry

/-! ## Section 3 -/

/-- Data of Proposition 3.1 (after passing to a subsequence). -/
structure Clustering {d N} (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Theta d)
    (c : ℕ → ℝ) (L : ℕ) where
  C : Fin L → Finset (Fin N)
  disj : Pairwise fun k k' => Disjoint (C k) (C k')
  nonempty : ∀ k, (C k).Nonempty
  θlim : Fin L → Theta d
  distinct : Pairwise fun k k' => (θlim k).H ≠ (θlim k').H
  ℓ : ℕ → E d × ℝ                     -- affine remainder
  a' : ℕ → Fin N → ℝ                  -- coefficients after sign changes
  θ' : ℕ → Fin N → Theta d            -- parameters after sign changes
  sign : ∀ n i, θ' n i = θ n i ∨ θ' n i = (θ n i).neg
  decomp : ∀ n, ∀ x ∈ Ω,
    ∑ i, a n i * relu ((θ n i).z x) + c n
      = ∑ k, ∑ i ∈ C k, a' n i * relu ((θ' n i).z x) + (inner ℝ (ℓ n).1 x + (ℓ n).2)
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (θ' n i).1) atTop (𝓝 (θlim k).1)

/-- Proposition 3.1 -/
theorem prop_3_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hb : Bornology.IsBounded Ω)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Theta d) (c : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (L : ℕ) (S : Clustering Ω (a ∘ φ) (θ ∘ φ) (c ∘ φ) L),
      StrictMono φ ∧ L ≤ N ∧
      -- (i)
      (∀ k, ¬ ((S.θlim k).H ∩ Ω).Nonempty → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, ∑ i ∈ S.C k, S.a' n i * relu ((S.θ' n i).z x) = 0) ∧
      -- (ii)
      (Nat.card {k // ((S.θlim k).H ∩ Ω).Nonempty} = N → ∀ n, (S.ℓ n).1 = 0) := sorry

/-! ## Section 4 -/

/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` as an element of `E d × ℝ` (coefficients of affine fn) -/
def Pk {d N} (a : Fin N → ℝ) (θ : Fin N → Theta d) (C : Finset (Fin N)) : E d × ℝ :=
  (∑ i ∈ C, a i • (θ i).1.1, ∑ i ∈ C, a i * (θ i).1.2)

/-- Proposition 4.1 -/
theorem prop_4_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hb : Bornology.IsBounded Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Theta d} {c : ℕ → ℝ} {L}
    (S : Clustering Ω a θ c L) (u : E d → ℝ) (hu : u ∈ W11loc Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |(∑ i, a n i * relu ((θ n i).z x) + c n) - u x|) atTop (𝓝 0))
    (k : Fin L) (hk : ((S.θlim k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => Pk (S.a' n) (S.θ' n) (S.C k)) atTop
      (𝓝 (A • (S.θlim k).1.1, A * (S.θlim k).1.2)) := sorry

/-! ## Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hb : Bornology.IsBounded Ω)
    {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Theta d} {c : ℕ → ℝ} {L}
    (S : Clustering Ω a θ c L) (u : E d → ℝ) (hu : u ∈ W11loc Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |(∑ i, a n i * relu ((θ n i).z x) + c n) - u x|) atTop (𝓝 0)) :
    ∃ (A : Fin L → ℝ) (ℓ : E d × ℝ), Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k with ((S.θlim k).H ∩ Ω).Nonempty, A k * relu ((S.θlim k).z x)
              + (inner ℝ ℓ.1 x + ℓ.2) := sorry

/-- Theorem 1.1, first statement -/
theorem main {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN N Ω) (u : E d → ℝ)
    (hu : u ∈ W11loc Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)) :
    u ∈ NN N Ω := sorry

/-- Theorem 1.1, second statement (`1 ≤ p < ∞`; `p = ∞` with weak-∗ is analogous). -/
theorem main_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (un : ℕ → Sob Ω p) (u : Sob Ω p) (hun : ∀ n, ((un n).u : E d → ℝ) ∈ NN N Ω)
    (hw : WeakConvSob un u) : (u.u : E d → ℝ) ∈ NN N Ω := sorry

/-! ## Section 6 -/

theorem exists_min {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (p : ENNReal) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤)
    (hN : 1 ≤ N) (F : Sob Ω p → EReal)
    (coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ s, F s ≤ M → ‖s.u‖ ≤ R ∧ ∀ i, ‖s.grad i‖ ≤ R)
    (lsc : ∀ (un : ℕ → Sob Ω p) u, WeakConvSob un u → F u ≤ liminf (fun n => F (un n)) atTop) :
    ∃ s : Sob Ω p, (s.u : E d → ℝ) ∈ NN N Ω ∧
      ∀ t : Sob Ω p, (t.u : E d → ℝ) ∈ NN N Ω → F s ≤ F t := sorry

theorem main_weighted {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφl : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K φ U)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v ∈ NN N Ω, ∀ x ∈ Ω, un n x = φ x * v x)
    (u : E d → ℝ) (hu : u ∈ W11loc Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)) :
    ∃ v ∈ NN N Ω, ∀ x ∈ Ω, u x = φ x * v x := sorry

end ReLUClosed
