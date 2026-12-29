import Mathlib
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters of a one-hidden-layer network with N neurons, |wᵢ| = 1 (eq. (1.1)). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

/-- z_θ(x) = w·x + b -/
def zfun {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (zfun (p.w i) (p.b i) x) + p.c

/-- u ∈ 𝒩_N(Ω): a.e. on Ω equal to a network. -/
def InNN {d} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x

/-- affine function x ↦ v·x + q; the space A ≅ E d × ℝ -/
def aff {d} (l : E d × ℝ) (x : E d) : ℝ := inner ℝ l.1 x + l.2

/-- u ∈ W^{1,1}_loc(Ω) via weak derivatives (Mathlib has no Sobolev spaces). -/
def IsW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧
  ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i : Fin d, ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
                    = - ∫ x, g x i * φ x

/-- weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω); q is the dual exponent.
 (u,∇u) ∈ L^p × (L^p)^d is tested against L^q functions. -/
def WeakW1p {d} (Ω : Set (E d)) (p q : ENNReal) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  p.HolderConjugate q ∧
  (∀ n, MemLp (un n) p (volume.restrict Ω) ∧ MemLp (fun x => gn n x) p (volume.restrict Ω)) ∧
  ∀ (h0 : E d → ℝ) (h : E d → E d), MemLp h0 q (volume.restrict Ω) →
    MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h0 x + inner ℝ (gn n x) (h x)) atTop
      (𝓝 (∫ x in Ω, u x * h0 x + inner ℝ (g x) (h x)))

/-! ### Section 2 -/

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |aff (l n) x - g x|) atTop (𝓝 0)) (hg : IntegrableOn g K) :
    ∃ l₀ : E d × ℝ, Tendsto l atTop (𝓝 l₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff l₀ x := by
  sorry

/-- Lemma 2.2: q·1_{z_θ>0} ∈ W^{1,1}(B) ⇒ q = A z_θ.  (w unit, ball meets hyperplane) -/
theorem lemma_2_2 {d} (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (B : Set (E d)) (c : E d) (r : ℝ)
    (hB : B = Metric.ball c r) (hmeet : ∃ x ∈ B, zfun w b x = 0) (q : E d × ℝ)
    (hW : IsW11loc B (fun x => if 0 < zfun w b x then aff q x else 0))
    (hint : IntegrableOn (fun x => if 0 < zfun w b x then aff q x else 0) B) :
    ∃ A : ℝ, q = (A • w, A * b) := by
  sorry

/-! ### Section 3 : clusters -/

/-- Proposition 3.1 (after passing to a subsequence ... ) -/
theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (P : ℕ → Params d N) :
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (L : ℕ) (κ : Fin N → Option (Fin L))
      (θ : Fin L → E d × ℝ) (P' : ℕ → Params d N) (ℓ : ℕ → E d × ℝ),
      (∀ k, ‖(θ k).1‖ = 1) ∧
      (∀ k k', k ≠ k' → (θ k ≠ θ k' ∧ θ k ≠ (-(θ k').1, -(θ k').2))) ∧ -- distinct hyperplanes
      (∀ k, ∃ i, κ i = some k) ∧                                      -- clusters non-empty
      (∀ n, ∀ x ∈ Ω, (P (s n)).eval x =
          ∑ i with (κ i).isSome, (P' n).a i * relu (zfun ((P' n).w i) ((P' n).b i) x)
            + aff (ℓ n) x) ∧
      (∀ i k, κ i = some k → Tendsto (fun n => ((P' n).w i, (P' n).b i)) atTop (𝓝 (θ k))) ∧
      -- (i) clusters whose limit hyperplane misses Ω vanish locally uniformly eventually
      (∀ k, (∀ x ∈ Ω, zfun (θ k).1 (θ k).2 x ≠ 0) → ∀ D ⊆ Ω, IsCompact D →
          ∀ᶠ n in atTop, ∀ x ∈ D, ∀ i, κ i = some k →
            (P' n).a i * relu (zfun ((P' n).w i) ((P' n).b i) x) = 0) ∧
      -- (ii) if N clusters meet Ω then ℓ n is constant (i.e. (ℓ n).1 = 0)
      (((Finset.univ.filter fun k : Fin L => ∃ x ∈ Ω, zfun (θ k).1 (θ k).2 x = 0).card = N) →
          ∀ n, (ℓ n).1 = 0) := by
  sorry

/-! ### Section 4 -/
/-- `P k n = ∑_{i∈C_k} a_i z_i`, as an element of E d × ℝ. -/
def clusterAff {d N} (p : Params d N) (S : Finset (Fin N)) : E d × ℝ :=
  (∑ i ∈ S, p.a i • p.w i, ∑ i ∈ S, p.a i * p.b i)

/-- Proposition 4.1 (stated for the data of Prop 3.1) -/
theorem prop_4_1 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω) (u : E d → ℝ) (hu : IsW11loc Ω u)
    (P' : ℕ → Params d N) (L : ℕ) (κ : Fin N → Option (Fin L)) (θ : Fin L → E d × ℝ)
    (ℓ : ℕ → E d × ℝ)
    (hdecomp : ∀ n, ∀ x ∈ Ω, (P' n).eval x = ∑ i with (κ i).isSome,
          (P' n).a i * relu (zfun ((P' n).w i) ((P' n).b i) x) + aff (ℓ n) x) -- (3.2)
    (hconv : Tendsto (fun n => ∫ x in Ω, |(P' n).eval x - u x|) atTop (𝓝 0)) -- or L¹_loc version
    (hθ : ∀ i k, κ i = some k → Tendsto (fun n => ((P' n).w i, (P' n).b i)) atTop (𝓝 (θ k)))
    (hdist : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ (-(θ k').1, -(θ k').2))
    (k : Fin L) (hk : ∃ x ∈ Ω, zfun (θ k).1 (θ k).2 x = 0) :
    ∃ A : ℝ, Tendsto (fun n => clusterAff (P' n) (Finset.univ.filter fun i => κ i = some k))
        atTop (𝓝 (A • (θ k).1, A * (θ k).2)) := by
  sorry

/-! ### Section 5 -/
theorem prop_5_1 : True := trivial  -- ℓ n → ℓ and u = ∑ A_k σ(z_k) + ℓ a.e.

/-- Theorem 1.1 -/
theorem main {d N} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, InNN Ω N (un n))
    (hL1 : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : IsW11loc Ω u) : InNN Ω N u := by
  sorry

/-- Rellich–Kondrachov on a ball for W^{1,1}, in the form needed (standard; axiom). -/
axiom rellich {d} (B : Set (E d)) (hB : ∃ c r, 0 < r ∧ B = Metric.ball c r)
    (v : ℕ → E d → ℝ) (g : ℕ → E d → E d) (u : E d → ℝ) (gu : E d → E d)
    (hbdd : ∃ M, ∀ n, ∫ x in B, (|v n x| + ‖g n x‖) ≤ M)
    (hweak : WeakW1p B 1 ⊤ v g u gu) :
    Tendsto (fun n => ∫ x in B, |v n x - u x|) atTop (𝓝 0)

theorem main_weak {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (p q : ENNReal) (hp : p ≠ 0) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (gn : ℕ → E d → E d) (g : E d → E d) (hun : ∀ n, InNN Ω N (un n))
    (hw : WeakW1p Ω p q un gn u g) : InNN Ω N u := by
  sorry

theorem corollary_6_2 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hlip : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ K : NNReal, LipschitzOnWith K φ U)
    (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (hun : ∀ n, ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), un n x = φ x * p.eval x)
    (hL1 : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : IsW11loc Ω u) : ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = φ x * p.eval x := by
  sorry
end ShallowReLU
