import Mathlib
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ShallowReLU
open Classical
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- parameters θ = (w,b) -/
abbrev Θ (d : ℕ) := E d × ℝ

/-! ## Definitions -/
noncomputable def relu (t : ℝ) : ℝ := max t 0
/-- z_θ(x) = w·x + b -/
noncomputable def z (θ : Θ d) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def hyp (θ : Θ d) : Set (E d) := {x | z θ x = 0}
/-- affine function x ↦ v·x + q, coded by the pair (v,q) ∈ A ≅ E d × ℝ -/
noncomputable def aff (ℓ : E d × ℝ) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- N_N, formula (1.1), evaluated pointwise on Ω -/
def NNexact (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Θ d) (c : ℝ), (∀ i, ‖(θ i).1‖ = 1) ∧
        ∀ x ∈ Ω, u x = ∑ i, a i * relu (z (θ i) x) + c}
/-- N_N as a subset of L¹_loc: agreement a.e. on Ω -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ v ∈ NNexact Ω N, u =ᵐ[volume.restrict Ω] v}

/-- weak gradient g of u on the open set Ω (test functions C_c^∞(Ω)) -/
def IsWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x
/-- W^{1,1}(Ω) -/
def IsW11 (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u Ω ∧ ∃ g : E d → E d, IntegrableOn g Ω ∧ IsWeakGrad Ω u g
/-- W^{1,1}_loc(Ω): u ∈ W^{1,1}(B) for all balls with closure in Ω -/
def IsW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∀ (c : E d) (r : ℝ), Metric.closedBall c r ⊆ Ω → IsW11 (Metric.ball c r) u
/-- W^{1,p}(Ω), 1 ≤ p ≤ ∞ -/
def IsW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧
  ∃ g : E d → E d, MemLp g p (volume.restrict Ω) ∧ IsWeakGrad Ω u g

/-- u_n → u in L¹_loc(Ω) -/
def TendstoL1loc (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- weak convergence in W^{1,p}(Ω), 1 ≤ p < ∞, by duality with L^q (Riesz: L^p* = L^q).
 Tests: (u_n,∇u_n) ⇀ (u,∇u) in L^p(Ω)^{d+1}. -/
def WeakW1p (Ω : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (v : E d → ℝ) (gv : E d → E d) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → 
  (∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, v x * h x))) ∧
  (∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (h x)) atTop (𝓝 (∫ x in Ω, inner ℝ (gv x) (h x))))
/-- weak-* convergence in W^{1,∞}: test against L¹ -/
def WeakStarW1inf (Ω : Set (E d)) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (v : E d → ℝ) (gv : E d → E d) : Prop :=
  (∀ h : E d → ℝ, Integrable h (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, v x * h x))) ∧
  (∀ h : E d → E d, Integrable h (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (h x)) atTop (𝓝 (∫ x in Ω, inner ℝ (gv x) (h x))))

/-! ## Standard results used as axioms (not in Mathlib) -/
/-- Rellich–Kondrachov on a ball for W^{1,1}, in the form: weak convergence of
 (u_n,∇u_n) in L¹(B)^{d+1} (⇒ boundedness) gives strong L¹(B) convergence. -/
axiom rellich_ball (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (v : E d → ℝ) (gv : E d → E d)
    (hu : ∀ n, IsW11 B (u n)) (hweak : WeakW1p B 1 u g v gv)
    (hgrad : ∀ n, IsWeakGrad B (u n) (g n)) :
    Tendsto (fun n => ∫⁻ x in B, ‖u n x - v x‖ₑ) atTop (𝓝 0)
/- Banach–Alaoglu / reflexivity (for Cor 6.1): bounded sequences in W^{1,p}, 1<p≤∞,
 have weakly (weak-*) convergent subsequences. -/
axiom W1p_seq_compact (Ω : Set (E d)) (hΩ : IsOpen Ω) (p : ℝ≥0∞) (hp : 1 < p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hb : ∃ C : ℝ, ∀ n, (∫ x in Ω, ‖u n x‖ ^ p.toReal + ‖g n x‖ ^ p.toReal) ≤ C) -- p<∞ case; ∞ case: sup norms
    (hgr : ∀ n, IsWeakGrad Ω (u n) (g n)) :
    ∃ (φ : ℕ → ℕ) (v : E d → ℝ) (gv : E d → E d), StrictMono φ ∧ IsWeakGrad Ω v gv ∧
      (p < ∞ → WeakW1p Ω p (u ∘ φ) (g ∘ φ) v gv) ∧ (p = ∞ → WeakStarW1inf Ω (u ∘ φ) (g ∘ φ) v gv)

/-! ## Section 2 -/
/-- (2.1) -/
lemma relu_flip (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [max_eq_left, max_eq_right, h]
/-- (2.2) -/
lemma affine_one_neuron (Ω : Set (E d)) (ρ : ℝ) (hρ : ∀ x ∈ Ω, ‖x‖ ≤ ρ) (ℓ : E d × ℝ)
    (hv : ℓ.1 ≠ 0) :
    ∃ θ : Θ d, ‖θ.1‖ = 1 ∧ ∃ a c : ℝ, ∀ x ∈ Ω, aff ℓ x = a * relu (z θ x) + c := by
  sorry
/-- two unit-vector hyperplanes coincide iff θ' = ±θ -/
lemma hyp_eq_iff (θ θ' : Θ d) (h : ‖θ.1‖ = 1) (h' : ‖θ'.1‖ = 1) :
    hyp θ = hyp θ' ↔ θ' = θ ∨ θ' = -θ := by sorry

lemma lemma_2_1 (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] aff ℓ₀ := by sorry

lemma lemma_2_2 (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (θ : Θ d)
    (hθ : ‖θ.1‖ = 1) (hH : (B ∩ hyp θ).Nonempty) (q : E d × ℝ)
    (hW : IsW11 B (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := by sorry

/-! ## Section 3 -/
/-- Data of a network sequence (3.1): u n x = ∑ a i n * relu (z (θ i n) x) + c n -/
structure NetSeq (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Θ d
  c : ℕ → ℝ
  unit : ∀ n i, ‖(θ n i).1‖ = 1
noncomputable def NetSeq.eval {N} (S : NetSeq d N) (n : ℕ) (x : E d) : ℝ :=
  ∑ i, S.a n i * relu (z (S.θ n i) x) + S.c n

/-- The output of Proposition 3.1 (subsequence φ is applied to S beforehand).
 `s i = ±1` records the sign changes θ_{i,n} ↦ -θ_{i,n}; `θ' n i = s i • θ n i`. -/
structure Clusters (Ω : Set (E d)) {N : ℕ} (S : NetSeq d N) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  ne : ∀ k, (C k).Nonempty
  disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θk : Fin L → Θ d
  θk_unit : ∀ k, ‖(θk k).1‖ = 1
  distinct : ∀ k k', k ≠ k' → hyp (θk k) ≠ hyp (θk k')
  s : Fin N → ℝ
  s_pm : ∀ i, s i = 1 ∨ s i = -1
  ℓ : ℕ → E d × ℝ
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, S.eval n x =
     ∑ k, ∑ i ∈ C k, S.a n i * relu (z (s i • S.θ n i) x) + aff (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => s i • S.θ n i) atTop (𝓝 (θk k))

/-- K = {k : H_{θ(k)} ∩ Ω ≠ ∅} -/
def Clusters.K {Ω : Set (E d)} {N} {S : NetSeq d N} (cl : Clusters Ω S) : Set (Fin cl.L) :=
  {k | (hyp (cl.θk k) ∩ Ω).Nonempty}

/-- Proposition 3.1 (existence, up to subsequence).  Assumes Ω open, connected, bounded. -/
theorem prop_3_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) {N : ℕ} (S : NetSeq d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ)
      (cl : Clusters Ω (⟨S.a ∘ φ, S.θ ∘ φ, S.c ∘ φ, fun n i => S.unit _ _⟩ : NetSeq d N)),
      -- (i)
      (∀ k, k ∉ cl.K → ∀ D ⊆ Ω, IsCompact D → ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ D,
          ∑ i ∈ cl.C k, S.a (φ n) i * relu (z (cl.s i • S.θ (φ n) i) x) = 0) ∧
      -- (ii)
      (cl.K.ncard = N → ∀ n, ∃ c, (cl.ℓ n).1 = 0 ∧ (cl.ℓ n).2 = c) := by sorry

/-! ## Section 4 -/
/-- P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} ∈ A  (pair (∑ a w, ∑ a b)) -/
noncomputable def Clusters.P {Ω : Set (E d)} {N} {S : NetSeq d N} (cl : Clusters Ω S)
    (k : Fin cl.L) (n : ℕ) : E d × ℝ :=
  ∑ i ∈ cl.C k, S.a n i • (cl.s i • S.θ n i)

theorem prop_4_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) {N : ℕ} (S : NetSeq d N)
    (cl : Clusters Ω S) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => S.eval n) u) (hu : IsW11loc Ω u)
    (hi : ∀ k ∉ cl.K, ∀ D ⊆ Ω, IsCompact D → ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ D,
          ∑ i ∈ cl.C k, S.a n i * relu (z (cl.s i • S.θ n i) x) = 0)
    (k : Fin cl.L) (hk : k ∈ cl.K) :
    ∃ A : ℝ, Tendsto (fun n => cl.P k n) atTop (𝓝 (A • cl.θk k)) := by sorry

/-! ## Section 5 -/
theorem prop_5_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) {N : ℕ} (S : NetSeq d N)
    (cl : Clusters Ω S) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => S.eval n) u) (hu : IsW11loc Ω u)
    (hi : ∀ k ∉ cl.K, ∀ D ⊆ Ω, IsCompact D → ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ D,
          ∑ i ∈ cl.C k, S.a n i * relu (z (cl.s i • S.θ n i) x) = 0)
    (hA : ∀ k ∈ cl.K, ∃ A : ℝ, Tendsto (fun n => cl.P k n) atTop (𝓝 (A • cl.θk k))) :
    ∃ (A : Fin cl.L → ℝ) (ℓ : E d × ℝ), Tendsto cl.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ (Finset.univ.filter (· ∈ cl.K)), A k * relu (z (cl.θk k) x) + aff ℓ x := by sorry

/-- Main theorem 1.1, first part -/
theorem main (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NNexact Ω N) (v : E d → ℝ)
    (hconv : TendstoL1loc Ω u v) (hv : IsW11loc Ω v) : v ∈ NN Ω N := by sorry

/-- Theorem 1.1, second part (p<∞ weak) -/
theorem main_weak (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p < ∞)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hu : ∀ n, u n ∈ NNexact Ω N)
    (hg : ∀ n, IsWeakGrad Ω (u n) (g n)) (v : E d → ℝ) (gv : E d → E d)
    (hv : IsW1p Ω p v) (hgv : IsWeakGrad Ω v gv)
    (hweak : WeakW1p Ω p u g v gv) : v ∈ NN Ω N := by sorry
/-- ... and weak-* for p = ∞ -/
theorem main_weakstar (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hu : ∀ n, u n ∈ NNexact Ω N)
    (hg : ∀ n, IsWeakGrad Ω (u n) (g n)) (v : E d → ℝ) (gv : E d → E d)
    (hv : IsW1p Ω ∞ v) (hgv : IsWeakGrad Ω v gv)
    (hweak : WeakStarW1inf Ω u g v gv) : v ∈ NN Ω N := by sorry

/-! ## Section 6 -/
theorem cor_6_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (p : ℝ≥0∞) (hp : 1 < p) (N : ℕ) (hN : 1 ≤ N)
    (Energy : (E d → ℝ) → EReal) -- defined on W^{1,p}; coercivity/lsc stated below
    (coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u, IsW1p Ω p u → Energy u ≤ M →
        ∃ g, IsWeakGrad Ω u g ∧ (∫ x in Ω, ‖u x‖ ^ p.toReal + ‖g x‖ ^ p.toReal) ≤ R) -- p<∞
    (lsc : ∀ (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) v gv, WeakW1p Ω p u g v gv →
        Energy v ≤ liminf (fun n => Energy (u n)) atTop) :
    ∃ u ∈ NN Ω N, ∀ w ∈ NN Ω N, Energy u ≤ Energy w := by sorry

theorem cor_6_2 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (N : ℕ) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hlip : LocallyLipschitzOn Ω φ) (u : ℕ → E d → ℝ)
    (hu : ∀ n, ∃ v ∈ NNexact Ω N, ∀ x ∈ Ω, u n x = φ x * v x) (w : E d → ℝ)
    (hconv : TendstoL1loc Ω u w) (hw : IsW11loc Ω w) :
    ∃ v ∈ NN Ω N, w =ᵐ[volume.restrict Ω] fun x => φ x * v x := by sorry

/-- Remark 5.2 -/
lemma abs_mem_N2 : (fun x : E 1 => |x 0|) ∈ NN (Metric.ball (0 : E 1) 1) 2 := by sorry
lemma abs_not_mem_N1 : (fun x : E 1 => |x 0|) ∉ NN (Metric.ball (0 : E 1) 1) 1 := by sorry
/-- Example 6.4: connectedness is needed -/
lemma example_6_4 : ∃ (Ω : Set (E 1)) (u : ℕ → E 1 → ℝ) (v : E 1 → ℝ),
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ (∀ n, u n ∈ NNexact Ω 2) ∧ TendstoL1loc Ω u v ∧
    IsW11loc Ω v ∧ ∀ M, v ∉ NN Ω M := by sorry
end ShallowReLU
