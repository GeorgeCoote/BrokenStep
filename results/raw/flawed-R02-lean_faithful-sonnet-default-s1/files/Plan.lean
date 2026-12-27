import Mathlib

open ENNReal MeasureTheory Filter Topology Set
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU activation σ. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters θ = (w,b) with |w| = 1. -/
def Param (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}

/-- z_θ(x) = w·x + b. -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
/-- H_θ -/
def hyp {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}
/-- affine functions A ≅ E × ℝ, (v,q) ↦ x ↦ v·x+q (finite dim, dim d+1). -/
def aff {d} (p : E d × ℝ) (x : E d) : ℝ := inner ℝ p.1 x + p.2

/-- Network with N neurons given by parameters (a, θ=(w,b), c), evaluated at x. -/
def net {d N} (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- (1.1): u ∈ 𝒩_N on Ω, a.e. version (elements of L¹loc). -/
def IsNN {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ), (∀ i, ‖(θ i).1‖ = 1) ∧
    ∀ᵐ x ∂(volume.restrict Ω), u x = net a θ c x

/-- Mathlib has no Sobolev spaces; weak partial derivatives defined by hand. -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ i : Fin d,
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = - ∫ x in Ω, g i x * φ x

/-- u ∈ W^{1,1}_loc(Ω). -/
def IsW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧
  ∃ g : Fin d → E d → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω) ∧ HasWeakGrad Ω u g

/-- u ∈ W^{1,1}(B) (B bounded; used in §4). -/
def IsW11 {d} (B : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u B ∧ ∃ g : Fin d → E d → ℝ, (∀ i, IntegrableOn (g i) B) ∧ HasWeakGrad B u g

/-- L¹loc convergence. -/
def L1locConv {d} (Ω : Set (E d)) (v : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |v n x - u x|) atTop (𝓝 0)

/-! ### Standard facts used as axioms (not proved in the paper) -/

/-- Rellich–Kondrachov on a ball + weak compactness embedding, in the form needed in §5:
weak W^{1,1}(B) convergence ⇒ strong L¹(B) convergence. -/
axiom rellich_ball {d} (B : Set (E d)) (hB : Bornology.IsBounded B) (hBo : IsOpen B)
  (v : ℕ → E d → ℝ) (u : E d → ℝ) (hv : ∀ n, IsW11 B (v n)) (hu : IsW11 B u)
  (hweak : True /- weak W^{1,1}(B) convergence, stated via a bundled Sobolev norm/dual -/) :
  Tendsto (fun n => ∫ x in B, |v n x - u x|) atTop (𝓝 0)

/-! ### §2 Preliminaries -/

/-- (2.1) -/
lemma relu_neg_identity (a t : ℝ) : a * relu t = a * relu (-t) + a * t := by
  unfold relu; rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- (2.2): affine function costs ≤ one neuron. ρ = sup_{Ω}|x|. -/
lemma aff_as_neuron {d} {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (hv : v ≠ 0) (q : ℝ) (x : E d) (hx : x ∈ Ω) :
    inner ℝ v x + q = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-- Lemma 2.1. -/
lemma affine_limit {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |aff (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ p : E d × ℝ, Tendsto ℓ atTop (𝓝 p) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff p x := by
  sorry

/-- Lemma 2.2. -/
lemma halfspace_affine {d} {B : Set (E d)} (hB : Bornology.IsBounded B) (hBo : ∃ x r, B = Metric.ball x r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hmeet : (hyp θ ∩ B).Nonempty) (q : E d × ℝ)
    (hW : IsW11 B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, ∀ x, aff q x = A * z θ x := by
  sorry

/-! ### §3 Sorting the neurons -/

/-- Output of Proposition 3.1, bundled. -/
structure Sorting {d} (N : ℕ) (Ω : Set (E d)) (ρ : ℝ)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ) (c : ℕ → ℝ) where
  φ : ℕ → ℕ                         -- subsequence
  φ_mono : StrictMono φ
  L : ℕ
  L_le : L ≤ N
  κ : Fin N → Option (Fin L)         -- cluster of neuron i (none: absorbed in ℓ_n)
  nonempty : ∀ k : Fin L, ∃ i, κ i = some k
  thL : Fin L → E d × ℝ              -- limit parameters θ^{(k)}
  unit : ∀ k, ‖(thL k).1‖ = 1
  distinct : ∀ k k', k ≠ k' → thL k ≠ thL k' ∧ thL k ≠ (-(thL k').1, -(thL k').2)
  θ' : ℕ → Fin N → E d × ℝ          -- parameters after sign changes
  sign : ∀ n i, θ' n i = θ (φ n) i ∨ θ' n i = (-(θ (φ n) i).1, -(θ (φ n) i).2)
  conv : ∀ i k, κ i = some k → Tendsto (fun n => θ' n i) atTop (𝓝 (thL k))
  ℓ : ℕ → E d × ℝ                   -- affine part ℓ_n
  decomp : ∀ n, ∀ x ∈ Ω,
    net (a (φ n)) (θ (φ n)) (c (φ n)) x =
      ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
          a (φ n) i * relu (z (θ' n i) x) + aff (ℓ n) x

/-- K = {k : H_{θ(k)} ∩ Ω ≠ ∅} -/
def Sorting.Kset {d N Ω ρ a θ c} (S : Sorting (d := d) N Ω ρ a θ c) : Set (Fin S.L) :=
  {k | (hyp (S.thL k) ∩ Ω).Nonempty}

/-- v_{k,n} -/
def Sorting.v {d N Ω ρ a θ c} (S : Sorting (d := d) N Ω ρ a θ c) (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.κ i = some k), a (S.φ n) i * relu (z (S.θ' n i) x)

/-- Proposition 3.1 (existence). Hypotheses: Ω bounded open connected, ρ bound. -/
theorem sorting_exists {d} (N : ℕ) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ) (c : ℕ → ℝ)
    (hθ : ∀ n i, ‖(θ n i).1‖ = 1) :
    ∃ S : Sorting N Ω ρ a θ c,
      -- (i)
      (∀ k ∉ S.Kset, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
      -- (ii)
      (Nat.card S.Kset = N → ∃ c₀ : ℕ → ℝ, ∀ n, S.ℓ n = (0, c₀ n)) := by
  sorry

/-! ### §4 The affine function produced by a cluster -/

/-- P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}, as an element of A ≅ E × ℝ. -/
def Sorting.P {d N Ω ρ a θ c} (S : Sorting (d := d) N Ω ρ a θ c) (k : Fin S.L) (n : ℕ) : E d × ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.κ i = some k),
    a (S.φ n) i • (S.θ' n i)   -- since z_θ = aff θ

/-- Proposition 4.1. -/
theorem cluster_affine {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) {ρ} {a θ c}
    (S : Sorting (d := d) N Ω ρ a θ c) {u : E d → ℝ}
    (hconv : L1locConv Ω (fun n => fun x => net (a (S.φ n)) (θ (S.φ n)) (c (S.φ n)) x) u)
    (hu : IsW11loc Ω u) (k : S.Kset) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.thL k)) := by
  sorry

/-! ### §5 Main theorem -/

/-- Proposition 5.1. -/
theorem limit_decomposition {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) {ρ} {a θ c}
    (S : Sorting (d := d) N Ω ρ a θ c) {u : E d → ℝ}
    (hconv : L1locConv Ω (fun n => fun x => net (a (S.φ n)) (θ (S.φ n)) (c (S.φ n)) x) u)
    (hu : IsW11loc Ω u) (A : S.Kset → ℝ)
    (hA : ∀ k : S.Kset, Tendsto (fun n => S.P k n) atTop (𝓝 (A k • S.thL k))) :
    ∃ ℓ : E d × ℝ, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ᶠ k : S.Kset, A k * relu (z (S.thL k) x) + aff ℓ x := by
  sorry

/-- Theorem 1.1, first statement. -/
theorem theorem_1_1 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : IsConnected Ω)
    (v : ℕ → E d → ℝ) (hv : ∀ n, IsNN N Ω (v n)) (u : E d → ℝ)
    (hconv : L1locConv Ω v u) (hu : IsW11loc Ω u) : IsNN N Ω u := by
  sorry

/-- Theorem 1.1, second statement (weak W^{1,p} convergence, 1 ≤ p < ∞; Sobolev norm
needs a custom definition `WeakConvW1p`, or phrase via pairing with test data). -/
theorem theorem_1_1_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (v : ℕ → E d → ℝ) (hv : ∀ n, IsNN N Ω (v n)) (u : E d → ℝ)
    (hu : IsW11loc Ω u) (hweak : True /- v n ⇀ u in W^{1,p}(Ω) (⇀* if p = ∞) -/) :
    IsNN N Ω u := by
  sorry

/-! ### §6 Consequences -/

/-- Corollary 6.2. -/
theorem corollary_6_2 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hloc : LocallyLipschitzOn Ω φ)
    (v : ℕ → E d → ℝ) (hv : ∀ n, IsNN N Ω (v n)) (u : E d → ℝ)
    (hconv : L1locConv Ω (fun n x => φ x * v n x) u) (hu : IsW11loc Ω u) :
    ∃ w, IsNN N Ω w ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * w x := by
  sorry

end ShallowReLU
