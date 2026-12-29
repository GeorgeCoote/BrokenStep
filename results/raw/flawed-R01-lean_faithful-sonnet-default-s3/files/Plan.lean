import Mathlib
open MeasureTheory Set Filter Topology

namespace ReLUClosed
noncomputable section
open scoped Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Definitions -/
def relu (t : ℝ) : ℝ := max t 0

/-- θ = (w,b) ; z_θ(x) = w·x + b -/
def z (θ : E × ℝ) (x : E) : ℝ := inner ℝ θ.1 x + θ.2
def hyperplane (θ : E × ℝ) : Set E := {x | z θ x = 0}

/-- parameters of a width-N network (1.1) (the constraint ‖w i‖ = 1 is a hypothesis) -/
def netFun {N : ℕ} (a : Fin N → ℝ) (w : Fin N → E) (b : Fin N → ℝ) (c : ℝ) (x : E) : ℝ :=
  ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- 𝒩_N : functions a.e. on Ω equal to a network. -/
def NN (N : ℕ) (Ω : Set E) : Set (E → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (w : Fin N → E) (b : Fin N → ℝ) (c : ℝ),
      (∀ i, ‖w i‖ = 1) ∧ u =ᵐ[volume.restrict Ω] netFun a w b c}

/-- affine functions 𝒜 ≅ E* × ℝ (finite-dim, with product topology = coefficientwise) -/
abbrev Aff (d : ℕ) := (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ
def affEval (ℓ : Aff d) (x : E) : ℝ := ℓ.1 x + ℓ.2

/-- W^{1,1}_loc(Ω) (Mathlib has no Sobolev spaces): weak partial derivatives in L¹_loc. -/
def InW11loc (Ω : Set E) (u : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
  ∃ g : Fin d → E → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω volume) ∧
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x, g i x * φ x

/-- W^{1,1}(B) -/
def InW11 (B : Set E) (u : E → ℝ) : Prop :=
  IntegrableOn u B volume ∧
  ∃ g : Fin d → E → ℝ, (∀ i, IntegrableOn (g i) B volume) ∧
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∀ i, ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x, g i x * φ x

/-! ## Standard results admitted -/
/-- Rellich–Kondrachov on a ball for W^{1,1} (bounded ⇒ precompact in L¹). -/
axiom rellich_ball (B : Set E) (hB : ∃ x r, B = Metric.ball x r)
  (f : ℕ → E → ℝ) (g : ℕ → Fin d → E → ℝ)
  (hf : ∀ n, InW11 B (f n))   -- with weak gradients g n
  (hbdd : ∃ C, ∀ n, ∫ x in B, |f n x| + ∑ i, |g n i x| ≤ C) :
  ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ Integrable v (volume.restrict B) ∧
    Tendsto (fun n => ∫ x in B, |f (φ n) x - v x|) atTop (𝓝 0)

/-! ## Section 2 -/
/-- (2.1) -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- (2.2) -/
lemma affine_one_neuron (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (ℓ : Aff d) :
    ∃ (a : ℝ) (w : E) (b c : ℝ), ‖w‖ = 1 ∧ ∀ x ∈ Ω, affEval ℓ x = a * relu (inner ℝ w x + b) + c := sorry

/-- Lemma 2.1 -/
lemma lemma21 (K : Set E) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |affEval (ℓ n) x - g x|) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] affEval ℓ₀ := sorry

/-- Lemma 2.2 -/
lemma lemma22 (B : Set E) (x₀ : E) (r : ℝ) (hB : B = Metric.ball x₀ r)
    (θ : E × ℝ) (hθ : ‖θ.1‖ = 1) (hmeet : (hyperplane θ ∩ B).Nonempty) (q : Aff d)
    (hW : InW11 B (fun x => if 0 < z θ x then affEval q x else 0)) :
    ∃ A : ℝ, ∀ x, affEval q x = A * z θ x := sorry

/-! ## Section 3 -/
/-- Proposition 3.1.  `κ i = none` : neuron absorbed in ℓₙ; `κ i = some k` : i ∈ C_k.
  Parameters `w' b'` are the (possibly sign-flipped) parameters. -/
theorem prop31 (Ω : Set E) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (a : ℕ → Fin N → ℝ) (w : ℕ → Fin N → E) (b : ℕ → Fin N → ℝ) (c : ℕ → ℝ)
    (hw : ∀ n i, ‖w n i‖ = 1) :
    ∃ (φ : ℕ → ℕ) (L : ℕ) (hL : L ≤ N) (κ : Fin N → Option (Fin L))
      (θ : Fin L → E × ℝ) (w' : ℕ → Fin N → E) (b' : ℕ → Fin N → ℝ) (ℓ : ℕ → Aff d),
      StrictMono φ ∧ (∀ k, ∃ i, κ i = some k) ∧ (∀ k, ‖(θ k).1‖ = 1) ∧
      (∀ j k, j ≠ k → hyperplane (θ j) ≠ hyperplane (θ k)) ∧
      (∀ n, ∀ x ∈ Ω, netFun (a (φ n)) (w (φ n)) (b (φ n)) (c (φ n)) x =
          ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
              a (φ n) i * relu (z (w' n i, b' n i) x) + affEval (ℓ n) x) ∧
      (∀ i k, κ i = some k → Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k))) ∧
      -- (i)
      (∀ k, (hyperplane (θ k) ∩ Ω) = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a (φ n) i * relu (z (w' n i, b' n i) x) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k : Fin L => (hyperplane (θ k) ∩ Ω).Nonempty)).card = N →
          ∀ n, ∃ c, (ℓ n).1 = 0 ∧ (ℓ n).2 = c) := sorry

/-! ## Section 4 -/
/-- the affine function z_θ as an element of Aff -/
def zAff (θ : E × ℝ) : Aff d := (innerSL ℝ θ.1, θ.2)

/-- P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}  (4.1) -/
def P {N L : ℕ} (κ : Fin N → Option (Fin L)) (a : Fin N → ℝ) (w : Fin N → E) (b : Fin N → ℝ)
    (k : Fin L) : Aff d :=
  (∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i • innerSL ℝ (w i),
   ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a i * b i)

/-- The data produced by Prop 3.1 (bundled hypotheses for §4–5). -/
structure Setup (Ω : Set E) (N L : ℕ) (u : E → ℝ) where
  κ : Fin N → Option (Fin L)
  θ : Fin L → E × ℝ
  a : ℕ → Fin N → ℝ
  w : ℕ → Fin N → E
  b : ℕ → Fin N → ℝ
  ℓ : ℕ → Aff d
  un : ℕ → E → ℝ
  unit : ∀ k, ‖(θ k).1‖ = 1
  distinct : ∀ j k, j ≠ k → hyperplane (θ j) ≠ hyperplane (θ k)
  decomp : ∀ n, ∀ x ∈ Ω, un n x = ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k),
              a n i * relu (z (w n i, b n i) x) + affEval (ℓ n) x
  clusters : ∀ i k, κ i = some k → Tendsto (fun n => (w n i, b n i)) atTop (𝓝 (θ k))
  conv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)

/-- Proposition 4.1 -/
theorem prop41 {Ω : Set E} (hΩo : IsOpen Ω) {N L : ℕ} {u : E → ℝ} (hu : InW11loc Ω u)
    (S : Setup Ω N L u) (k : Fin L) (hk : (hyperplane (S.θ k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, Tendsto (fun n => P S.κ (S.a n) (S.w n) (S.b n) k) atTop (𝓝 (A • zAff (S.θ k))) := sorry

/-! ## Section 5 -/
/-- Proposition 5.1 -/
theorem prop51 {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) {N L : ℕ} {u : E → ℝ}
    (hu : InW11loc Ω u) (S : Setup Ω N L u)
    (A : Fin L → ℝ) (hA : ∀ k, (hyperplane (S.θ k) ∩ Ω).Nonempty →
        Tendsto (fun n => P S.κ (S.a n) (S.w n) (S.b n) k) atTop (𝓝 (A k • zAff (S.θ k))))
    (hvanish : ∀ k, hyperplane (S.θ k) ∩ Ω = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => S.κ i = some k), S.a n i * relu (z (S.w n i, S.b n i) x) = 0) :
    ∃ ℓ₀ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ₀) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ Finset.univ.filter (fun k => (hyperplane (S.θ k) ∩ Ω).Nonempty),
          A k * relu (z (S.θ k) x) + affEval ℓ₀ x := sorry

/-- (5.2): uniform convergence of the cluster function on compact D. -/
lemma cluster_uniform {Ω : Set E} {N L : ℕ} {u : E → ℝ} (S : Setup Ω N L u) (k : Fin L) (Ak : ℝ)
    (hP : Tendsto (fun n => P S.κ (S.a n) (S.w n) (S.b n) k) atTop (𝓝 (Ak • zAff (S.θ k))))
    (D : Set E) (hD : IsCompact D) :
    TendstoUniformlyOn (fun n x => ∑ i ∈ Finset.univ.filter (fun i => S.κ i = some k),
        S.a n i * relu (z (S.w n i, S.b n i) x)) (fun x => Ak * relu (z (S.θ k) x)) atTop D := sorry

/-- Theorem 1.1, first statement. -/
theorem main (Ω : Set E) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (un : ℕ → E → ℝ) (hun : ∀ n, un n ∈ NN N Ω) (u : E → ℝ)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : u ∈ NN N Ω := sorry

/-- Theorem 1.1, second statement (uses `rellich_ball`).  Weak convergence in W^{1,p}(Ω),
  expressed concretely: u_n ⇀ u in L^p and ∇u_n ⇀ ∇u in L^p (test against L^{p'} functions).
  For p = ∞ this is weak-* (test against L¹). -/
theorem main_weak (Ω : Set E) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (un : ℕ → E → ℝ) (hun : ∀ n, un n ∈ NN N Ω) (u : E → ℝ)
    (p : ENNReal) (hp : 1 ≤ p)
    (gun : ℕ → Fin d → E → ℝ) (gu : Fin d → E → ℝ)
    (hSob : ∀ n, InW11 Ω (un n)) -- plus gun n = weak gradient, memLp p, norms bounded
    (hweak : ∀ h : E → ℝ, ∀ q, ENNReal.HolderConjugate p q → MemLp h q (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x)) ∧
        ∀ i, Tendsto (fun n => ∫ x in Ω, gun n i x * h x) atTop (𝓝 (∫ x in Ω, gu i x * h x)))
    (hnorm : ∃ C, ∀ n, ∫ x in Ω, |un n x| + ∑ i, |gun n i x| ≤ C) :
    u ∈ NN N Ω := sorry

/-! ## Section 6 -/
/-- Corollary 6.2 -/
theorem cor62 (Ω : Set E) (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (φ : E → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hφl : LocallyLipschitzOn Ω φ)
    (un : ℕ → E → ℝ) (hun : ∀ n, ∃ v ∈ NN N Ω, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
    (u : E → ℝ)
    (hconv : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : ∃ v ∈ NN N Ω, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := sorry

/-- Product/quotient stability of W^{1,1}_loc under a locally Lipschitz positive φ (used in 6.2). -/
lemma InW11loc.div {Ω : Set E} {φ u : E → ℝ} (hφ : ∀ x ∈ Ω, 0 < φ x) (hφl : LocallyLipschitzOn Ω φ)
    (hu : InW11loc Ω u) : InW11loc Ω (fun x => u x / φ x) := sorry

/-- Remark 5.2 / sharpness: |x| ∈ N_2 but ∉ N_1 on (-1,1). -/
example : (fun x : EuclideanSpace ℝ (Fin 1) => |x 0|) ∈ NN 2 (Metric.ball 0 1) := sorry
example : (fun x : EuclideanSpace ℝ (Fin 1) => |x 0|) ∉ NN 1 (Metric.ball 0 1) := sorry

end
end ReLUClosed
