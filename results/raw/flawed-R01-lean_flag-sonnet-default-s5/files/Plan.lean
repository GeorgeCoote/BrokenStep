import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- network (1.1) on all of ℝ^d, parameters (a,w,b,c) -/
def net {d N : ℕ} (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ) : E d → ℝ :=
  fun x => ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- the set 𝒩_N, as a set of functions Ω → ℝ (here: functions on ℝ^d, only values on Ω matter) -/
def NN {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ) (c : ℝ),
        (∀ i, ‖w i‖ = 1) ∧ ∀ x ∈ Ω, u x = net a w b c x}

/-- membership "up to a.e. equality" -/
def NNae {d : ℕ} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] v

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

def LocInt {d : ℕ} (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → IntegrableOn f K

/-- Mathlib has no Sobolev spaces: weak gradient on an open set U. -/
def HasWeakGrad {d : ℕ} (U : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  LocInt U f ∧ LocInt U (fun x => ‖g x‖) ∧ ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    tsupport φ ⊆ U → ∀ v : E d,
      ∫ x in U, f x * fderiv ℝ φ x v = - ∫ x in U, inner ℝ (g x) v * φ x

/-- W^{1,1}_loc(U) -/
def W11loc {d : ℕ} (U : Set (E d)) (f : E d → ℝ) : Prop := ∃ g, HasWeakGrad U f g
/-- W^{1,1}(U) -/
def W11 {d : ℕ} (U : Set (E d)) (f : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad U f g ∧ IntegrableOn f U ∧ IntegrableOn (fun x => ‖g x‖) U

/-- affine functions, parametrised by (v,q) ∈ ℝ^d × ℝ ≅ A -/
def aff {d : ℕ} (p : E d × ℝ) : E d → ℝ := fun x => inner ℝ p.1 x + p.2

/-- z_θ -/
def z {d : ℕ} (w : E d) (b : ℝ) : E d → ℝ := fun x => inner ℝ w x + b
def hyp {d : ℕ} (w : E d) (b : ℝ) : Set (E d) := {x | z w b x = 0}

/-! ### Preliminaries -/

/-- (2.1) -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right] <;> linarith

/-- (2.2): an affine function on bounded Ω costs ≤ 1 neuron -/
lemma affine_as_neuron {d : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (p : E d × ℝ) (hp : p.1 ≠ 0) :
    ∃ ρ : ℝ, ∀ x ∈ Ω, aff p x = ‖p.1‖ * relu (inner ℝ (‖p.1‖⁻¹ • p.1) x + ρ) + (p.2 - ‖p.1‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
lemma lemma21 {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := by
  sorry

/-- Lemma 2.2 -/
lemma lemma22 {d : ℕ} {w : E d} (hw : ‖w‖ = 1) (b : ℝ) {B : Set (E d)}
    (hB : ∃ c r, B = Metric.ball c r) (hHB : (hyp w b ∩ B).Nonempty) (q : E d × ℝ)
    (hq : W11 B (fun x => if 0 < z w b x then aff q x else 0)) :
    ∃ A : ℝ, ∀ x, aff q x = A * z w b x := by
  sorry

/-! ### Section 3: sorting the neurons -/

/-- Data of Prop 3.1 (after passing to a subsequence, which we encode by `φ`). -/
structure Sorting {d N : ℕ} (Ω : Set (E d)) (a : Fin N → ℕ → ℝ) (w : Fin N → ℕ → E d)
    (b : Fin N → ℕ → ℝ) (c : ℕ → ℝ) (u : ℕ → E d → ℝ) (L : ℕ) where
  /-- cluster of each neuron; `none` = neuron absorbed in ℓₙ -/
  cl : Fin N → Option (Fin L)
  /-- limit parameters θ⁽ᵏ⁾ -/
  W : Fin L → E d
  Bb : Fin L → ℝ
  /-- replaced parameters θ'ᵢ,ₙ (= ± θᵢ,ₙ) -/
  w' : Fin N → ℕ → E d
  b' : Fin N → ℕ → ℝ
  ℓ : ℕ → E d × ℝ
  cl_surj : ∀ k, ∃ i, cl i = some k
  W_unit : ∀ k, ‖W k‖ = 1
  distinct : ∀ k k', k ≠ k' → (W k, Bb k) ≠ (W k', Bb k') ∧ (W k, Bb k) ≠ (-W k', -Bb k')
  sign : ∀ i n, (w' i n, b' i n) = (w i n, b i n) ∨ (w' i n, b' i n) = (-w i n, -b i n)
  conv : ∀ i k, cl i = some k → Tendsto (fun n => (w' i n, b' i n)) atTop (𝓝 (W k, Bb k))
  decomp : ∀ n, ∀ x ∈ Ω, u n x =
    ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cl i = some k),
        a i n * relu (inner ℝ (w' i n) x + b' i n) + aff (ℓ n) x

def Sorting.K {d N : ℕ} {Ω : Set (E d)} {a w b c u} {L : ℕ} (S : Sorting (N := N) Ω a w b c u L) : Set (Fin L) :=
  {k | (hyp (S.W k) (S.Bb k) ∩ Ω).Nonempty}

/-- Proposition 3.1 -/
theorem prop31 {d N : ℕ} {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (a : Fin N → ℕ → ℝ) (w : Fin N → ℕ → E d) (hw : ∀ i n, ‖w i n‖ = 1)
    (b : Fin N → ℕ → ℝ) (c : ℕ → ℝ) (u : ℕ → E d → ℝ)
    (hu : ∀ n x, x ∈ Ω → u n x = net (fun i => a i n) (fun i => w i n) (fun i => b i n) (c n) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (L : ℕ) (S : Sorting (N := N) Ω (fun i n => a i (φ n))
      (fun i n => w i (φ n)) (fun i n => b i (φ n)) (fun n => c (φ n)) (fun n => u (φ n)) L),
      L ≤ N ∧
      -- (i)
      (∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k),
            a i (φ n) * relu (inner ℝ (S.w' i n) x + S.b' i n) = 0) ∧
      -- (ii)
      (S.K.ncard = N → ∀ n, (S.ℓ n).1 = 0) := by
  sorry

/-! ### Section 4 -/

/-- P_{k,n} = Σ_{i∈C_k} aᵢₙ zᵢₙ, as an element of ℝ^d × ℝ -/
def Pkn {d N : ℕ} {Ω : Set (E d)} {a w b c u} {L : ℕ} (S : Sorting (N := N) Ω a w b c u L)
    (k : Fin L) (n : ℕ) : E d × ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), a i n • S.w' i n,
   ∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k), a i n * S.b' i n)

/-- Proposition 4.1 -/
theorem prop41 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) {a w b c u} {L : ℕ}
    (S : Sorting (N := N) Ω a w b c u L) {v : E d → ℝ}
    (hconv : TendstoL1loc Ω u v) (hv : W11loc Ω v) (k : Fin L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (Pkn S k) atTop (𝓝 (A • (S.W k, S.Bb k))) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop51 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) {a w b c u} {L : ℕ}
    (S : Sorting (N := N) Ω a w b c u L) {v : E d → ℝ}
    (hconv : TendstoL1loc Ω u v) (hv : W11loc Ω v)
    (hi : ∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => S.cl i = some k),
            a i n * relu (inner ℝ (S.w' i n) x + S.b' i n) = 0) :
    ∃ (A : Fin L → ℝ) (ℓ : E d × ℝ), Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      v =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ (Set.toFinite S.K).toFinset, A k * relu (z (S.W k) (S.Bb k) x) + aff ℓ x := by
  sorry

/-- Theorem 1.1 -/
theorem theorem11 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩb : Bornology.IsBounded Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hu : ∀ n, u n ∈ NN Ω N) (hconv : TendstoL1loc Ω u v) (hv : W11loc Ω v) :
    NNae Ω N v := by
  sorry
