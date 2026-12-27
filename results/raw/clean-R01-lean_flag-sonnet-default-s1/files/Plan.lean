import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
open Classical
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- affine function `x ↦ v·x + q`, encoded by its coefficients; `A d = E d × ℝ` has the
product topology, so "convergence in A" is `Tendsto` in this type. -/
abbrev A (d : ℕ) := E d × ℝ
def evalAff {d} (ℓ : A d) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- `z_θ(x) = w·x + b` for `θ = (w,b)`. -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def Hyp {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}
/-- unit-normal parameters -/
def Theta (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}

/-- (1.1): a network with at most `N` neurons, defined everywhere. -/
def IsNet {d} (N : ℕ) (f : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Theta d) (c : ℝ),
    ∀ x, f x = ∑ i, a i * relu (z (θ i).1 x) + c

/-- `𝒩_N` on Ω: a.e. equal on Ω to a network. -/
def NN {d} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ f, IsNet N f ∧ u =ᵐ[volume.restrict Ω] f}

/-! ### Sobolev notions (not in Mathlib) -/
/-- `g` is the weak gradient of `u` on the open set `Ω`. -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g
/-- `u ∈ W^{1,p}(Ω)` -/
def InW1p {d} (Ω : Set (E d)) (p : ENNReal) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧
    MemLp g p (volume.restrict Ω)

def L1locConv {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- weak convergence in `W^{1,p}(Ω)`, `1 ≤ p < ∞`, (weak-* if `p = ∞`) tested against
`(h₀,h) ∈ L^q × (L^q)^d`, `q` the dual exponent (`q = 1` for weak-* ). -/
def WeakConvW1p {d} (Ω : Set (E d)) (p : ENNReal) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∃ (gu : ℕ → E d → E d) (gv : E d → E d),
   (∀ n, HasWeakGrad Ω (u n) (gu n)) ∧ HasWeakGrad Ω v gv ∧
   ∀ (h₀ : E d → ℝ) (h : E d → E d), MemLp h₀ (if p = ⊤ then 1 else p.conjExponent) (volume.restrict Ω) →
     MemLp h (if p = ⊤ then 1 else p.conjExponent) (volume.restrict Ω) →
     Tendsto (fun n => ∫ x in Ω, (u n x * h₀ x + inner ℝ (gu n x) (h x))) atTop
       (𝓝 (∫ x in Ω, (v x * h₀ x + inner ℝ (gv x) (h x))))

/-! ### Axioms: standard results not in Mathlib -/
/-- Rellich–Kondrachov on a ball (W^{1,1}(B) ↪ L^1(B) compact), in the form needed. -/
axiom rellich_ball {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (u : ℕ → E d → ℝ)
  (v : E d → ℝ) (h : WeakConvW1p B 1 u v) :
  Tendsto (fun n => ∫⁻ x in B, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-! ### Section 2 -/
lemma lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → A d) (g : E d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖evalAff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : A d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] evalAff ℓ₀ := sorry

lemma lemma_2_2 {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (θ : Theta d)
    (hne : (B ∩ Hyp θ.1).Nonempty) (q : A d)
    (hW : ∃ g, HasWeakGrad B (fun x => if 0 < z θ.1 x then evalAff q x else 0) g ∧
       IntegrableOn (fun x => ‖g x‖) B ∧ IntegrableOn (fun x => |if 0 < z θ.1 x then evalAff q x else 0|) B) :
    ∃ a : ℝ, ∀ x, evalAff q x = a * z θ.1 x := sorry

lemma affine_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (ℓ : A d) :
    ∃ (a : ℝ) (θ : Theta d) (c : ℝ), ∀ x ∈ Ω, evalAff ℓ x = a * relu (z θ.1 x) + c := sorry   -- (2.2)

/-! ### Section 3: clusters -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Theta d
  c : ℝ
def Params.eval {d N} (p : Params d N) (x : E d) : ℝ := ∑ i, p.a i * relu (z (p.θ i).1 x) + p.c

/-- conclusion of Proposition 3.1 -/
structure Clusters {d N} (Ω : Set (E d)) (P : ℕ → Params d N) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  C_ne : ∀ k, (C k).Nonempty
  C_disj : Pairwise fun k l => Disjoint (C k) (C l)
  θ0 : Fin L → Theta d
  θ0_ne : ∀ k l, k ≠ l → (θ0 k).1 ≠ (θ0 l).1 ∧ (θ0 k).1 ≠ (-(θ0 l).1.1, -(θ0 l).1.2) -- distinct hyperplanes
  /-- parameters after the sign changes `θ ↦ -θ` -/
  θ' : Fin N → ℕ → Theta d
  θ'_sign : ∀ i n, (θ' i n).1 = ((P n).θ i).1 ∨ (θ' i n).1 = (-((P n).θ i).1.1, -((P n).θ i).1.2)
  ℓ : ℕ → A d
  decomp : ∀ n, ∀ x ∈ Ω, (P n).eval x =
      ∑ k, ∑ i ∈ C k, (P n).a i * relu (z (θ' i n).1 x) + evalAff (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (θ' i n).1) atTop (𝓝 (θ0 k).1)

def Clusters.K {d N Ω P} (S : Clusters (d := d) (N := N) Ω P) : Set (Fin S.L) :=
  {k | (Hyp (S.θ0 k).1 ∩ Ω).Nonempty}
def Clusters.v {d N Ω P} (S : Clusters (d := d) (N := N) Ω P) (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, (P n).a i * relu (z (S.θ' i n).1 x)

lemma prop_3_1 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (P : ℕ → Params d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Clusters Ω (P ∘ φ)) := sorry
-- (i),(ii) as separate lemmas about any `S : Clusters Ω P` produced by the proof:
lemma prop_3_1_i {d N Ω P} (S : Clusters (d := d) (N := N) Ω P) (k : Fin S.L) (hk : k ∉ S.K)
    (D : Set (E d)) (hD : IsCompact D) (hDΩ : D ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0 := sorry
lemma prop_3_1_ii {d N Ω P} (S : Clusters (d := d) (N := N) Ω P) (h : S.K.ncard = N) :
    ∀ n, ∃ c : ℝ, ∀ x, evalAff (S.ℓ n) x = c := sorry  -- needs the construction, so state inside Prop 3.1 in practice

/-! ### Section 4 -/
def Clusters.P {d N Ω P} (S : Clusters (d := d) (N := N) Ω P) (k : Fin S.L) (n : ℕ) : A d :=
  (∑ i ∈ S.C k, (P n).a i • ((S.θ' i n).1.1), ∑ i ∈ S.C k, (P n).a i * (S.θ' i n).1.2)

lemma prop_4_1 {d N Ω P} (hΩ : IsOpen Ω ∧ IsConnected Ω) (S : Clusters (d := d) (N := N) Ω P)
    (u : E d → ℝ) (hu : InW11loc Ω u) (hconv : L1locConv Ω (fun n => (P n).eval) u)
    (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ Ak : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (Ak • (S.θ0 k).1.1, Ak * (S.θ0 k).1.2)) := sorry

/-! ### Section 5 -/
lemma prop_5_1 {d N Ω P} (hΩ : IsOpen Ω ∧ IsConnected Ω) (S : Clusters (d := d) (N := N) Ω P)
    (u : E d → ℝ) (hu : InW11loc Ω u) (hconv : L1locConv Ω (fun n => (P n).eval) u) :
    ∃ (Ak : Fin S.L → ℝ) (ℓ : A d), Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      (∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ (Finset.univ.filter (· ∈ S.K) : Finset (Fin S.L)), Ak k * relu (z (S.θ0 k).1 x) + evalAff ℓ x) := sorry

/-- Theorem 1.1, first statement. -/
theorem main_L1loc {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (u : ℕ → E d → ℝ) (v : E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N)
    (hconv : L1locConv Ω u v) (hv : InW11loc Ω v) : v ∈ NN Ω N := sorry

/-- Theorem 1.1, second statement. -/
theorem main_weak {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (p : ENNReal) (hp : 1 ≤ p) (u : ℕ → E d → ℝ) (v : E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N)
    (hconv : WeakConvW1p Ω p u v) : v ∈ NN Ω N := sorry

/-! ### Section 6 -/
theorem cor_6_2 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hlip : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K φ U)
    (u : ℕ → E d → ℝ) (v : E d → ℝ) (hu : ∀ n, ∃ f ∈ NN Ω N, u n =ᵐ[volume.restrict Ω] φ * f)
    (hconv : L1locConv Ω u v) (hv : InW11loc Ω v) : ∃ f ∈ NN Ω N, v =ᵐ[volume.restrict Ω] φ * f := sorry

end ReLUClosed
