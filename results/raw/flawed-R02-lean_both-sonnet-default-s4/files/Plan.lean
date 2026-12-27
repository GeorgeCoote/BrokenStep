import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
open scoped Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- affine function x ↦ ⟪v,x⟫ + q, the space `A` of the paper is `E d × ℝ` -/
def aff {d} (p : E d × ℝ) (x : E d) : ℝ := inner ℝ p.1 x + p.2

/-- z_θ(x) = w·x + b -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def hyp {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- (1.1): `N` neurons with unit weights; a_i = 0 allowed. -/
def IsNet {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
    ∀ x ∈ Ω, u x = ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- `𝒩_N`, up to a.e. equality on Ω -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ v, IsNet N Ω v ∧ u =ᵐ[volume.restrict Ω] v}

/-- convergence in L¹_loc(Ω) -/
def L1locConv {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `u ∈ W^{1,1}_loc(Ω)` : u ∈ L¹_loc and has locally integrable weak gradient. -/
def IsW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i : Fin d, ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
                    = - ∫ x, g x i * φ x
/- (needs `Ω` open; replace by a `W^{1,p}(Ω)` predicate for the corollaries:
   `IsW1p Ω p u := IsW11loc Ω u ∧ eLpNorm u p .. < ∞ ∧ eLpNorm g p .. < ∞`) -/

/-- (global) W^{1,1}(B) version, used in Lemma 2.2 -/
def IsW11 {d} (B : Set (E d)) (f : E d → ℝ) : Prop :=
  Integrable f (volume.restrict B) ∧ ∃ g : E d → E d, Integrable g (volume.restrict B) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∀ i : Fin d, ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)
                    = - ∫ x, g x i * φ x

/-! ### Section 2 -/

/-- (2.1) -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right] <;> linarith

/-- (2.2) -/
lemma affine_one_neuron {d} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (p : E d × ℝ) :
    ∃ (a b : ℝ) (w : E d), ‖w‖ = 1 ∧ ∃ c, ∀ x ∈ Ω, aff p x = a * relu (inner ℝ w x + b) + c := by
  sorry

/-- Lemma 2.1 -/
lemma lemma21 {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (p : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm (fun x => aff (p n) x - g x) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ p₀ : E d × ℝ, Tendsto p atTop (𝓝 p₀) ∧ g =ᵐ[volume.restrict K] aff p₀ := by
  sorry

/-- Lemma 2.2 -/
lemma lemma22 {d} (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (x₀ : E d) (r : ℝ) (hr : 0 < r)
    (hmeet : (hyp θ ∩ Metric.ball x₀ r).Nonempty) (q : E d × ℝ)
    (hW : IsW11 (Metric.ball x₀ r) ({x | 0 < z θ x}.indicator (aff q))) :
    ∃ A : ℝ, ∀ x, aff q x = A * z θ x := by
  sorry

/-! ### Section 3 : sorting -/

/-- Data of `u_n = ∑ a_{i,n} σ(z_{i,n}) + c_n` as in (3.1). -/
structure Params (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → E d × ℝ
  c : ℕ → ℝ
  unit : ∀ n i, ‖(θ n i).1‖ = 1

def Params.eval {d N} (P : Params d N) (n : ℕ) (x : E d) : ℝ :=
  ∑ i, P.a n i * relu (z (P.θ n i) x) + P.c n

def negθ {d} (θ : E d × ℝ) : E d × ℝ := (-θ.1, -θ.2)

/-- Proposition 3.1 (the sign changes and the regrouping are encoded by new parameters
`a' θ'` and the cluster assignment `κ`; `none` means the neuron was absorbed in `ℓ`). -/
structure Sorting {d N} (Ω : Set (E d)) (P : Params d N) (u : ℕ → E d → ℝ) where
  L : ℕ
  hL : L ≤ N
  κ : Fin N → Option (Fin L)
  a' : ℕ → Fin N → ℝ
  θ' : ℕ → Fin N → E d × ℝ
  θlim : Fin L → E d × ℝ
  ℓ : ℕ → E d × ℝ                                   -- affine functions ℓ_n
  nonempty : ∀ k, ∃ i, κ i = some k                 -- C_k ≠ ∅
  distinct : ∀ k k', k ≠ k' → θlim k ≠ θlim k' ∧ θlim k ≠ negθ (θlim k')
  unit : ∀ n i, ‖(θ' n i).1‖ = 1
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
      ∑ i, (if κ i ≠ none then a' n i * relu (z (θ' n i) x) else 0) + aff (ℓ n) x
  conv : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))

/-- `v_{k,n}` -/
def Sorting.v {d N} {Ω} {P : Params d N} {u} (S : Sorting Ω P u) (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i with S.κ i = some k, S.a' n i * relu (z (S.θ' n i) x)

def Sorting.K {d N} {Ω} {P : Params d N} {u} (S : Sorting Ω P u) : Set (Fin S.L) :=
  {k | (hyp (S.θlim k) ∩ Ω).Nonempty}

theorem prop31 {d N} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (P : Params d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ S : Sorting Ω ⟨fun n => P.a (φ n), fun n => P.θ (φ n), fun n => P.c (φ n), fun n i => P.unit _ _⟩
          (fun n => P.eval (φ n)),
        (∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧   -- (i)
        (S.K.ncard = N → ∀ n, (S.ℓ n).1 = 0) := by                                      -- (ii)
  sorry

/-! ### Section 4 -/

def Sorting.Pkn {d N} {Ω} {P : Params d N} {u} (S : Sorting Ω P u) (k : Fin S.L) (n : ℕ) : E d × ℝ :=
  (∑ i with S.κ i = some k, S.a' n i • (S.θ' n i).1, ∑ i with S.κ i = some k, S.a' n i * (S.θ' n i).2)

/-- Proposition 4.1 -/
theorem prop41 {d N} {Ω : Set (E d)} (hΩo : IsOpen Ω) {P : Params d N} {u : ℕ → E d → ℝ}
    (S : Sorting Ω P u) (U : E d → ℝ) (hU : IsW11loc Ω U) (hconv : L1locConv Ω u U)
    (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.Pkn k n) atTop (𝓝 (A • (S.θlim k).1, A * (S.θlim k).2)) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop51 {d N} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {P : Params d N} {u : ℕ → E d → ℝ} (S : Sorting Ω P u) (U : E d → ℝ)
    (hU : IsW11loc Ω U) (hconv : L1locConv Ω u U) :
    ∃ (A : Fin S.L → ℝ) (ℓ₀ : E d × ℝ), Tendsto S.ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂(volume.restrict Ω), U x = ∑ k ∈ Finset.univ.filter (· ∈ S.K), A k * relu (z (S.θlim k) x) + aff ℓ₀ x := by
  sorry

/-- **Theorem 1.1** -/
theorem main {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (U : E d → ℝ)
    (hu : ∀ n, u n ∈ NN N Ω) (hconv : L1locConv Ω u U) (hU : IsW11loc Ω U) :
    U ∈ NN N Ω := by
  sorry

/-! ### Weak closedness (second statement of Thm 1.1) -/

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g` (norm: ‖u‖_p + ‖|g|‖_p) -/
def W1pNorm {d} (Ω : Set (E d)) (p : ENNReal) (u : E d → ℝ) (g : E d → E d) : ENNReal :=
  eLpNorm u p (volume.restrict Ω) + eLpNorm (fun x => ‖g x‖) p (volume.restrict Ω)

/-- Rellich–Kondrachov on a ball (standard, not in Mathlib; stated in the form used): a sequence
bounded in `W^{1,1}(B)` which converges weakly (in the sense of distributions, with the
gradients) to `U` converges to `U` in `L¹(B)`. -/
axiom rellich_ball {d} (B : Set (E d)) (hB : IsOpen B) (hb : Bornology.IsBounded B)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (U : E d → ℝ)
    (hbdd : ∃ C : ENNReal, C < ⊤ ∧ ∀ n, W1pNorm B 1 (f n) (g n) ≤ C)
    (hweak : ∀ ψ : E d → ℝ, ContDiff ℝ ⊤ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
       Tendsto (fun n => ∫ x, f n x * ψ x) atTop (𝓝 (∫ x, U x * ψ x))) :
    Tendsto (fun n => eLpNorm (f n - U) 1 (volume.restrict B)) atTop (𝓝 0)

/-- Second statement of Theorem 1.1 (1 ≤ p < ∞). Weak convergence in `W^{1,p}(Ω)` is used only
through: boundedness of `‖u_n‖_{W^{1,p}}` (uniform boundedness principle) and convergence against
test functions (hypothesis `hweak`).  `p = ∞` is identical (weak-* gives the same two facts). -/
theorem main_weak {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p : ENNReal) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (U : E d → ℝ) (hU : IsW11loc Ω U)
    (hu : ∀ n, u n ∈ NN N Ω)
    (hbdd : ∃ C : ENNReal, C < ⊤ ∧ ∀ n, W1pNorm Ω p (u n) (g n) ≤ C)
    (hweak : ∀ ψ : E d → ℝ, ContDiff ℝ ⊤ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
       Tendsto (fun n => ∫ x, u n x * ψ x) atTop (𝓝 (∫ x, U x * ψ x))) :
    U ∈ NN N Ω := by
  sorry

/-! ### Section 6 -/
theorem cor62 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hloc : ∀ x ∈ Ω, ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K φ s)
    (u : ℕ → E d → ℝ) (U : E d → ℝ)
    (hu : ∀ n, ∃ v ∈ NN N Ω, u n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (hconv : L1locConv Ω u U) (hU : IsW11loc Ω U) :
    ∃ v ∈ NN N Ω, U =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry
end ShallowReLU
