import Mathlib
open MeasureTheory Set Metric Filter Topology
noncomputable section
open Classical
namespace ReluClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- Parameters of a shallow network (1.1), with |w_i| = 1. -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- N_N : functions a.e. on Ω equal to a network with ≤ N neurons. -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x}

/-! ### Affine functions, hyperplanes -/
abbrev Aff (d : ℕ) := E d × ℝ          -- (v,q) ↦ x ↦ ⟪v,x⟫ + q ; product topology = coefficientwise
def Aff.eval {d} (l : Aff d) (x : E d) : ℝ := inner ℝ l.1 x + l.2

/-- θ = (w,b), z_θ(x) = w·x + b -/
structure Theta (d : ℕ) where
  w : E d
  b : ℝ
  hw : ‖w‖ = 1
def Theta.z {d} (θ : Theta d) (x : E d) : ℝ := inner ℝ θ.w x + θ.b
def Theta.H {d} (θ : Theta d) : Set (E d) := {x | θ.z x = 0}
def Theta.neg {d} (θ : Theta d) : Theta d := ⟨-θ.w, -θ.b, by simpa using θ.hw⟩

lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := sorry                       -- (2.1)
lemma affine_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (l : Aff d) :
    ∃ (a : ℝ) (θ : Theta d) (c : ℝ), ∀ x ∈ Ω, l.eval x = a * relu (θ.z x) + c := sorry  -- (2.2)

/-! ### Weak derivatives / Sobolev spaces (not in Mathlib) -/
def IsTest {d} (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- g is a weak gradient of u on the open set Ω. -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  (LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
   ∀ φ, IsTest Ω φ → ∀ v : E d,
     ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x)

def InW1pLoc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g
def InW1p {d} (p : ENNReal) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

/-- weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω) via the embedding u ↦ (u,∇u) ∈ L^p×(L^p)^d
 and duality L^p* = L^q (q the Hölder conjugate). -/
def WeakConvW1p {d} (p : ENNReal) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (u₀ : E d → ℝ) (g₀ : E d → E d) : Prop :=
  ∀ q : ENNReal, p.HolderConjugate q → 
  (∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
     Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, u₀ x * h x))) ∧
  (∀ H : E d → E d, MemLp H q (volume.restrict Ω) →
     Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (H x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g₀ x) (H x))))

/-! ### Section 2 -/
lemma lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(l n).eval x - g x|) atTop (𝓝 0)) (hg : IntegrableOn g K) :
    ∃ l₀ : Aff d, Tendsto l atTop (𝓝 l₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = l₀.eval x := sorry

lemma lemma_2_2 {d} (B : Set (E d)) (hB : ∃ c r, B = ball c r) (θ : Theta d)
    (hH : (θ.H ∩ B).Nonempty) (q : Aff d)
    (hW : InW1p 1 B (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, q = (A • θ.w, A * θ.b) := sorry

/-! ### Section 3 : sorting neurons. -/
/-- data of the decomposition (3.2) for a fixed n, written for the subsequence. -/
structure Cluster (d N : ℕ) (Ω : Set (E d)) where
  L : ℕ
  hL : L ≤ N
  cls : Fin N → Option (Fin L)     -- none : neuron absorbed in ℓ_n ;  some k : i ∈ C_k
  θ : Fin L → Theta d              -- limit parameters θ^(k)
  -- hyperplanes pairwise different
  hdiff : ∀ k k', k ≠ k' → (θ k).H ≠ (θ k').H
  hne : ∀ k, ∃ i, cls i = some k

/-- Proposition 3.1 -/
theorem prop_3_1 {d N : ℕ} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (C : Cluster d N Ω)
      (θ' : ℕ → Fin N → Theta d) (a' : ℕ → Fin N → ℝ) (ℓ : ℕ → Aff d),
      -- the sign-changed parameters θ' reproduce the same function
      (∀ n, ∀ x ∈ Ω, (p (φ n)).eval x =
          ∑ i, (match C.cls i with | some _ => a' n i * relu ((θ' n i).z x) | none => 0)
          + (ℓ n).eval x) ∧
      (∀ i k, C.cls i = some k → Tendsto (fun n => (θ' n i).w) atTop (𝓝 (C.θ k).w) ∧ Tendsto (fun n => (θ' n i).b) atTop (𝓝 (C.θ k).b))
      ∧ (∀ k, (C.θ k).H ∩ Ω = ∅ →            -- (i)
          ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D,
            ∑ i, (match C.cls i with | some k' => if k' = k then a' n i * relu ((θ' n i).z x) else 0
                                     | none => 0) = 0)
      ∧ ((Finset.univ.filter fun k : Fin C.L => ((C.θ k).H ∩ Ω).Nonempty).card = N →   -- (ii)
          ∀ n, ∃ c, ∀ x, (ℓ n).eval x = c) := sorry

/-! ### Section 4 : Proposition 4.1 (cluster affine part P_{k,n} = Σ_{i∈C_k} a_i z_i) -/
-- stated inside the setting of prop_3_1; P k n : Aff d := (Σ a' n i • (θ' n i).w, Σ a' n i * (θ' n i).b)
theorem prop_4_1 : True := trivial   -- see plan: ∃ A, P k n → (A • w_k , A * b_k) , for k ∈ K

/-! ### Section 5 -/
theorem prop_5_1 : True := trivial   -- ℓ n → ℓ and u = Σ_{k∈K} A_k relu(z_k) + ℓ a.e.

/-- Theorem 1.1, first part. -/
theorem main_theorem {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NN d N Ω) (u₀ : E d → ℝ)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
       Tendsto (fun n => ∫ x in K, |u n x - u₀ x|) atTop (𝓝 0))
    (hW : InW1pLoc Ω u₀) : u₀ ∈ NN d N Ω := sorry

/-- standard result, not in Mathlib: Rellich–Kondrachov for W^{1,1}(ball). -/
axiom rellich_ball {d} (c : E d) (r : ℝ) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (u₀ g₀) :
    WeakConvW1p 1 (ball c r) u g u₀ g₀ →
    Tendsto (fun n => ∫ x in ball c r, |u n x - u₀ x|) atTop (𝓝 0)

/-- Theorem 1.1, second part. -/
theorem main_theorem_weak {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (p : ENNReal) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hu : ∀ n, u n ∈ NN d N Ω)
    (hg : ∀ n, HasWeakGrad Ω (u n) (g n)) (u₀ : E d → ℝ) (g₀ : E d → E d)
    (h₀ : InW1p p Ω u₀) (hweak : WeakConvW1p p Ω u g u₀ g₀) : u₀ ∈ NN d N Ω := sorry

/-! ### Section 6 -/
axiom weak_compact_W1p {d} (Ω : Set (E d)) (p : ENNReal) (hp : 1 < p) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
  (hb : ∃ C, ∀ n, ∫ x in Ω, ‖u n x‖ ^ p.toReal ≤ C) : True  -- placeholder: reflexivity / Banach–Alaoglu

axiom product_rule_weak {d} (Ω : Set (E d)) (φ : E d → ℝ) (hφ : LocallyLipschitzOn Ω φ) :
  ∀ u, InW1pLoc Ω u → InW1pLoc Ω (fun x => φ x * u x)

theorem cor_6_2 {d N : ℕ} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hl : LocallyLipschitzOn Ω φ)
    (u : ℕ → E d → ℝ) (hu : ∀ n, ∃ v ∈ NN d N Ω, ∀ x ∈ Ω, u n x = φ x * v x) (u₀ : E d → ℝ)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun n => ∫ x in K, |u n x - u₀ x|) atTop (𝓝 0))
    (hW : InW1pLoc Ω u₀) : ∃ v ∈ NN d N Ω, ∀ᵐ x ∂(volume.restrict Ω), u₀ x = φ x * v x := sorry

end ReluClosed
