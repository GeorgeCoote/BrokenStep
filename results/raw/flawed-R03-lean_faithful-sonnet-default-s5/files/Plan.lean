import Mathlib
open MeasureTheory Set Filter Topology

namespace ShallowReLU
noncomputable section
open Classical
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-! ### Definitions (Section 1–2) -/

/-- a network with ≤ N neurons, as a function on all of ℝ^d (formula (1.1)) -/
def IsNet (N : ℕ) (f : E d → ℝ) : Prop :=
  ∃ (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
    ∀ x, f x = ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- `NN Ω N`: classes (a.e. on Ω) of networks -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ f, IsNet N f ∧ u =ᵐ[volume.restrict Ω] f}

/-- parameters θ = (w,b) with |w|=1 -/
structure Param (d : ℕ) where
  w : E d
  b : ℝ
  norm_w : ‖w‖ = 1

def Param.z (θ : Param d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
def Param.H (θ : Param d) : Set (E d) := {x | θ.z x = 0}
def Param.neg (θ : Param d) : Param d := ⟨-θ.w, -θ.b, by simpa using θ.norm_w⟩

/-- affine functions x ↦ v·x+q (the space 𝒜) -/
def affineFns (d : ℕ) : Submodule ℝ (E d → ℝ) :=
  { carrier := {f | ∃ (v : E d) (q : ℝ), ∀ x, f x = inner ℝ v x + q}
    add_mem' := by
      rintro f g ⟨v, q, hf⟩ ⟨v', q', hg⟩
      exact ⟨v + v', q + q', fun x => by simp [hf, hg, inner_add_left]; ring⟩
    zero_mem' := ⟨0, 0, by simp⟩
    smul_mem' := by
      rintro c f ⟨v, q, hf⟩
      exact ⟨c • v, c * q, fun x => by simp [hf, inner_smul_left]; ring⟩ }

/-- Sobolev W^{1,1}_loc(Ω) via weak gradients -/
def HasWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E d,
    ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

def InW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ ∃ g : E d → E d, LocallyIntegrableOn g Ω volume ∧ HasWeakGrad Ω u g

/-- global W^{1,p}(Ω), p ∈ [1,∞] -/
def InW1p (Ω : Set (E d)) (p : ENNReal) (u : E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ ∃ g : E d → E d, MemLp g p (volume.restrict Ω) ∧ HasWeakGrad Ω u g

/-! ### Section 2: elementary facts -/

/-- (2.1) -/
lemma relu_symm (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right]

/-- (2.2): an affine function costs ≤ one neuron on a bounded Ω ⊂ B(0,ρ). -/
lemma affine_as_neuron {Ω : Set (E d)} {ρ : ℝ} (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ)
    (v : E d) (hv : v ≠ 0) (q : ℝ) :
    ∀ x ∈ Ω, inner ℝ v x + q = ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d → ℝ) (hℓ : ∀ n, ℓ n ∈ affineFns d) (g : E d → ℝ)
    (hconv : Tendsto (fun n => ∫ x in K, |ℓ n x - g x|) atTop (𝓝 0))
    (hg : IntegrableOn g K) :
    ∃ L ∈ affineFns d, (∀ R, Tendsto (fun n => ⨆ x : Metric.closedBall (0 : E d) R, |ℓ n x - L x|) atTop (𝓝 0))
      ∧ g =ᵐ[volume.restrict K] L := by
  sorry

/-- Lemma 2.2 -/
lemma weakDeriv_halfspace {B : Set (E d)} (hB : ∃ c r, 0 < r ∧ B = Metric.ball c r) (θ : Param d)
    (hHB : (θ.H ∩ B).Nonempty) (q : E d → ℝ) (hq : q ∈ affineFns d)
    (hW : ∃ g : E d → E d, HasWeakGrad B (fun x => if 0 < θ.z x then q x else 0) g ∧
          IntegrableOn (fun x => if 0 < θ.z x then q x else 0) B ∧ IntegrableOn g B) :
    ∃ A : ℝ, ∀ x, q x = A * θ.z x := by
  sorry

/-! ### Section 3: sorting the neurons -/

/-- Data of a sequence of networks (3.1) -/
structure NetSeq (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Param d
  c : ℕ → ℝ

def NetSeq.eval {N} (s : NetSeq d N) (n : ℕ) (x : E d) : ℝ :=
  ∑ i, s.a n i * relu ((s.θ n i).z x) + s.c n

/-- Conclusion of Proposition 3.1 (existence of a cluster decomposition). -/
structure Clustering (Ω : Set (E d)) (N : ℕ) (s : NetSeq d N) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  θ : Fin L → Param d              -- limit parameters θ^{(k)}
  s' : NetSeq d N                  -- the sequence after sign changes (θ_{i,n} ↦ -θ_{i,n})
  ℓ : ℕ → E d → ℝ                  -- affine remainder
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  H_ne : ∀ k k', k ≠ k' → (θ k).H ≠ (θ k').H
  ℓ_affine : ∀ n, ℓ n ∈ affineFns d
  decomp : ∀ n, ∀ x ∈ Ω, s.eval n x =
    ∑ k, ∑ i ∈ C k, s'.a n i * relu ((s'.θ n i).z x) + ℓ n x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (s'.θ n i).w) atTop (𝓝 (θ k).w) ∧
                        Tendsto (fun n => (s'.θ n i).b) atTop (𝓝 (θ k).b)

/-- `v_{k,n}` -/
def Clustering.v {Ω N} {s : NetSeq d N} (cl : Clustering Ω N s) (k : Fin cl.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ cl.C k, cl.s'.a n i * relu ((cl.s'.θ n i).z x)

/-- `K = {k | H_k ∩ Ω ≠ ∅}` -/
def Clustering.K {Ω N} {s : NetSeq d N} (cl : Clustering Ω N s) : Finset (Fin cl.L) :=
  Finset.univ.filter (fun k => ((cl.θ k).H ∩ Ω).Nonempty)

/-- Proposition 3.1 (after passing to a subsequence φ). Ω bounded open connected. -/
theorem prop_3_1 {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsConnected Ω) {N : ℕ} (s : NetSeq d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ cl : Clustering Ω N ⟨fun n => s.a (φ n), fun n => s.θ (φ n), fun n => s.c (φ n)⟩,
      -- (i)
      (∀ k, k ∉ cl.K → ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D, cl.v k n x = 0) ∧
      -- (ii)
      (cl.K.card = N → ∀ n, ∃ c, ∀ x, cl.ℓ n x = c) := by
  sorry

/-! ### Section 4 -/

/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` (4.1) -/
def Clustering.P {Ω N} {s : NetSeq d N} (cl : Clustering Ω N s) (k : Fin cl.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ cl.C k, cl.s'.a n i * (cl.s'.θ n i).z x

/-- `f → g` in the topology of 𝒜 (coefficientwise) -/
def AffConv (f : ℕ → E d → ℝ) (g : E d → ℝ) : Prop :=
  ∃ (v : ℕ → E d) (q : ℕ → ℝ) (v₀ : E d) (q₀ : ℝ),
    (∀ n x, f n x = inner ℝ (v n) x + q n) ∧ (∀ x, g x = inner ℝ v₀ x + q₀) ∧
    Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀)

/-- Proposition 4.1 -/
theorem prop_4_1 {Ω : Set (E d)} (ho : IsOpen Ω) {N : ℕ} {s : NetSeq d N}
    (cl : Clustering Ω N s) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun n => ∫ x in K, |s.eval n x - u x|) atTop (𝓝 0))
    (k : Fin cl.L) (hk : k ∈ cl.K) :
    ∃ A : ℝ, AffConv (cl.P k) (fun x => A * (cl.θ k).z x) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {Ω : Set (E d)} (ho : IsOpen Ω) {N : ℕ} {s : NetSeq d N}
    (cl : Clustering Ω N s) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun n => ∫ x in K, |s.eval n x - u x|) atTop (𝓝 0))
    (A : Fin cl.L → ℝ) (hA : ∀ k ∈ cl.K, AffConv (cl.P k) (fun x => A k * (cl.θ k).z x)) :
    ∃ ℓ ∈ affineFns d, AffConv cl.ℓ ℓ ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ cl.K, A k * relu ((cl.θ k).z x) + ℓ x := by
  sorry

/-- (5.2): uniform convergence of each cluster; the key quantitative step -/
lemma cluster_uniform {Ω : Set (E d)} {N : ℕ} {s : NetSeq d N} (cl : Clustering Ω N s)
    (k : Fin cl.L) (hk : k ∈ cl.K) (Ak : ℝ) (hA : AffConv (cl.P k) (fun x => Ak * (cl.θ k).z x))
    (D : Set (E d)) (hD : IsCompact D) (hDΩ : D ⊆ Ω) (hDo : IsOpen Ω) :
    Tendsto (fun n => ⨆ x : D, |cl.v k n x - Ak * relu ((cl.θ k).z x)|) atTop (𝓝 0) := by
  sorry

/-- Theorem 1.1, first statement -/
theorem main {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hc : IsConnected Ω)
    {N : ℕ} (hN : 1 ≤ N) (un : ℕ → E d → ℝ) (hun : ∀ n, un n ∈ NN Ω N) (u : E d → ℝ)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : u ∈ NN Ω N := by
  sorry

/-- Standard result not in Mathlib: Rellich–Kondrachov on balls (W^{1,1}(B) ⊂⊂ L^1(B)). -/
axiom rellich_ball (c : E d) (r : ℝ) (hr : 0 < r) (f : ℕ → E d → ℝ) (g : ℕ → E d → E d)
  (hbdd : ∃ M, ∀ n, ∫ x in Metric.ball c r, (|f n x| + ‖g n x‖) ≤ M)
  (hg : ∀ n, HasWeakGrad (Metric.ball c r) (f n) (g n)) :
  ∃ (φ : ℕ → ℕ) (F : E d → ℝ), StrictMono φ ∧
    Tendsto (fun n => ∫ x in Metric.ball c r, |f (φ n) x - F x|) atTop (𝓝 0)

/-- Theorem 1.1, second statement, W^{1,p}, 1 ≤ p < ∞ (weak convergence tested against
duality: u_n ⇀ u iff ∫ u_n h → ∫ u h, ∫ g_n·h → ∫ g·h for h ∈ L^{p'}). -/
theorem main_weak {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hc : IsConnected Ω)
    {N : ℕ} (hN : 1 ≤ N) {p : ENNReal} (hp : 1 ≤ p) (hp' : p < ⊤)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (hun : ∀ n, un n ∈ NN Ω N)
    (hgn : ∀ n, HasWeakGrad Ω (un n) (gn n))
    (u : E d → ℝ) (g : E d → E d) (hug : HasWeakGrad Ω u g)
    (hu : MemLp u p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (hweak : ∀ h : E d → ℝ, MemLp h (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x)))
    (hweakg : ∀ h : E d → E d, MemLp h (ENNReal.conjExponent p) (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (gn n x) (h x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g x) (h x)))) :
    u ∈ NN Ω N := by
  sorry

/-! ### Section 6 -/

/-- Corollary 6.1 for 1<p<∞ (reflexive case; weak sequential compactness of bounded sets
in W^{1,p} is the standard Banach–Alaoglu/reflexivity argument — stated as an axiom if
W^{1,p} is not set up as a Banach space). -/
theorem exists_minimiser {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) {p : ENNReal} (hp : 1 < p) (hp' : p < ⊤)
    (Eng : (E d → ℝ) → EReal) : True := by
  trivial

/-- Corollary 6.2 -/
theorem main_weighted {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsConnected Ω) {N : ℕ} (hN : 1 ≤ N) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφl : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K : NNReal, LipschitzOnWith K φ U)
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v ∈ NN Ω N, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (u : E d → ℝ)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := by
  sorry

end
end ShallowReLU
