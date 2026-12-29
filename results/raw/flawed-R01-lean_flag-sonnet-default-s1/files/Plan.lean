import Mathlib
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

namespace ShallowReLU
noncomputable section
open scoped Classical
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- parameters of a network (1.1) with N neurons, |w_i| = 1 -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Net.eval {N} (p : Net d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (⟪p.w i, x⟫ + p.b i) + p.c

/-- N_N : functions agreeing a.e. on Ω with a network -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ p : Net d N, u =ᵐ[volume.restrict Ω] p.eval}

/-- affine functions: (v,q) ↦ x ↦ ⟪v,x⟫+q ; A ≃ E d × ℝ with product topology -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- θ = (w,b), z_θ, H_θ -/
structure Hyp (d : ℕ) where
  w : E d
  b : ℝ
  hw : ‖w‖ = 1
def Hyp.z (θ : Hyp d) (x : E d) : ℝ := ⟪θ.w, x⟫ + θ.b
def Hyp.H (θ : Hyp d) : Set (E d) := {x | θ.z x = 0}
def Hyp.neg (θ : Hyp d) : Hyp d := ⟨-θ.w, -θ.b, by simpa using θ.hw⟩

/-- L¹_loc convergence on Ω -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (f : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - f x‖ₑ) atTop (𝓝 0)

/-- f ∈ W^{1,1}_loc(Ω): weak gradient g locally integrable on Ω -/
def IsW11loc (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn f Ω ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x, f x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫ * φ x

/-- f ∈ W^{1,p}(Ω) with weak gradient g (p : ℝ≥0∞) -/
def IsW1p (p : ℝ≥0∞) (Ω : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  MemLp f p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x, f x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫ * φ x

/-- weak convergence in W^{1,p}, 1 ≤ p < ∞ (weak-* for p = ∞ : replace L^q-duality by L¹-duality) -/
def WeakW1p (p : ℝ≥0∞) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (gu : ℕ → E d → E d)
    (f : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ (h0 : E d → ℝ) (h : E d → E d) (q : ℝ≥0∞), q.HolderConjugate p →   -- or p = ∞, q = 1
    MemLp h0 q (volume.restrict Ω) → MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, (u n x * h0 x + ⟪gu n x, h x⟫)) atTop
      (𝓝 (∫ x in Ω, (f x * h0 x + ⟪g x, h x⟫)))

/-! ### Standard results used as axioms -/
/-- Rellich–Kondrachov on a ball for W^{1,1}: bounded in W^{1,1}(B) ⇒ L¹-precompact. -/
axiom rellich_ball (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
  (u : ℕ → E d → ℝ) (gu : ℕ → E d → E d)
  (hu : ∀ n, IsW1p 1 B (u n) (gu n))
  (hb : ∃ C, ∀ n, ∫ x in B, (‖u n x‖ + ‖gu n x‖) ≤ C) :
  ∃ (φ : ℕ → ℕ) (f : E d → ℝ), StrictMono φ ∧
    Tendsto (fun n => ∫⁻ x in B, ‖u (φ n) x - f x‖ₑ) atTop (𝓝 0)
/- (Also standard, to be used but probably provable/available: reflexivity/Banach–Alaoglu for
   W^{1,p}; Lebesgue-null hyperplanes; Fubini/divergence on half-space.) -/

/-! ### §2 -/
/-- Lemma 2.1 -/
theorem lemma_2_1 (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖(ℓ n).eval x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := sorry

/-- (2.2) -/
theorem affine_one_neuron (N : ℕ) (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω)
    (ℓ : Aff d) : ∃ p : Net d N, ∀ x ∈ Ω, p.eval x = ℓ.eval x := sorry
-- (for N ≥ 1: take a_1 = |v|, a_i = 0 otherwise; if v = 0 use a = 0, c = q)

/-- Lemma 2.2 -/
theorem lemma_2_2 (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
    (θ : Hyp d) (hθ : (θ.H ∩ B).Nonempty) (q : Aff d)
    (h : ∃ g, IsW1p 1 B (fun x => if 0 < θ.z x then q.eval x else 0) g) :
    ∃ A : ℝ, ∀ x, q.eval x = A * θ.z x := sorry

/-! ### §3 sorting neurons -/
structure Net.Seq (d N : ℕ) where  -- sequence of networks
  p : ℕ → Net d N

/-- Output of Prop 3.1 (after subsequence). cluster index set: Fin L; class: Fin N → Option (Fin L) -/
structure Clustering (d N : ℕ) (Ω : Set (E d)) (P : ℕ → Net d N) where
  φ : ℕ → ℕ                    -- subsequence
  hφ : StrictMono φ
  L : ℕ
  hL : L ≤ N
  cls : Fin N → Option (Fin L)     -- none = neuron absorbed in ℓ_n; some k = i ∈ C_k
  θ : Fin L → Hyp d
  θ_inj : ∀ k k', θ k = θ k' ∨ θ k = (θ k').neg → k = k'
  surj : ∀ k, ∃ i, cls i = some k
  -- sign-adjusted parameters θ_{i,n} (i ∈ C_k) and the affine remainder
  θn : ℕ → Fin N → Hyp d
  ℓ : ℕ → Aff d
  a' : ℕ → Fin N → ℝ
  conv : ∀ i k, cls i = some k → Tendsto (fun n => ((θn n i).w, (θn n i).b)) atTop (𝓝 ((θ k).w, (θ k).b))
  decomp : ∀ n, ∀ x ∈ Ω, (P (φ n)).eval x =
    ∑ i, (if cls i = none then 0 else a' n i * relu ((θn n i).z x)) + (ℓ n).eval x
  vanish_off : ∀ k, (θ k).H ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop,
    ∀ i, cls i = some k → ∀ x ∈ D, relu ((θn n i).z x) = 0
  const_if_full : (Finset.univ.filter fun k => ((θ k).H ∩ Ω).Nonempty).card = N → ∀ n, (ℓ n).1 = 0

/-- Proposition 3.1 -/
theorem prop_3_1 (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (N : ℕ) (P : ℕ → Net d N) : Nonempty (Clustering d N Ω P) := sorry

/-! ### §4 -/
/-- Prop 4.1 : P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} → A_k z_k -/
theorem prop_4_1 {Ω : Set (E d)} {N : ℕ} {P : ℕ → Net d N}
    (hΩ : IsOpen Ω) (hc : IsConnected Ω) (C : Clustering d N Ω P)
    (u : E d → ℝ) (hu : IsW11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (P (C.φ n)).eval) u)
    (k : Fin C.L) (hk : ((C.θ k).H ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.univ.filter (fun i => C.cls i = some k),
        C.a' n i • ((C.θn n i).w, (C.θn n i).b) : Aff d)) atTop (𝓝 (A • ((C.θ k).w, (C.θ k).b))) := sorry

/-! ### §5 -/
/-- Prop 5.1 (statement; see the remark on the proof of (5.2)) -/
theorem prop_5_1 {Ω : Set (E d)} {N : ℕ} {P : ℕ → Net d N}
    (hΩ : IsOpen Ω) (hc : IsConnected Ω) (C : Clustering d N Ω P)
    (u : E d → ℝ) (hu : IsW11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (P (C.φ n)).eval) u)
    (A : Fin C.L → ℝ) (hA : ∀ k, ((C.θ k).H ∩ Ω).Nonempty → True /- = prop_4_1 -/) :
    ∃ ℓ : Aff d, Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ Finset.univ.filter (fun k => ((C.θ k).H ∩ Ω).Nonempty), A k * relu ((C.θ k).z x) + ℓ.eval x := sorry

/-- Theorem 1.1, first part -/
theorem main (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN d N Ω)
    (u : E d → ℝ) (hu : IsW11loc Ω u) (h : TendstoL1loc Ω un u) : u ∈ NN d N Ω := sorry

/-- Theorem 1.1, second part -/
theorem main_weak (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p) (un : ℕ → E d → ℝ) (gun : ℕ → E d → E d)
    (hun : ∀ n, un n ∈ NN d N Ω) (hg : ∀ n, IsW1p p Ω (un n) (gun n))
    (u : E d → ℝ) (g : E d → E d) (hug : IsW1p p Ω u g) (hw : WeakW1p p Ω un gun u g) :
    u ∈ NN d N Ω := sorry

/-! ### §6 -/
theorem cor_6_2 (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hlip : LocallyLipschitzOn Ω φ)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v ∈ NN d N Ω, un n =ᵐ[volume.restrict Ω] φ * v)
    (u : E d → ℝ) (hu : IsW11loc Ω u) (h : TendstoL1loc Ω un u) :
    ∃ v ∈ NN d N Ω, u =ᵐ[volume.restrict Ω] φ * v := sorry
end
end ShallowReLU
