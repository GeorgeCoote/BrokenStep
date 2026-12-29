import Mathlib

open MeasureTheory Filter Topology Set
noncomputable section
open Classical
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Definitions -/

def relu (t : ℝ) : ℝ := max t 0

/-- hyperplane parameters θ = (w,b), z_θ(x) = w·x + b.  Here ‖w‖ = 1 is a separate predicate. -/
def IsParam {d} (θ : E d × ℝ) : Prop := ‖θ.1‖ = 1

def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2

def hyperplane {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- affine function v·x+q, with A ≅ E d × ℝ -/
def aff {d} (ℓ : E d × ℝ) (x : E d) : ℝ := z ℓ x     -- same formula, no norm condition

/-- the function (1.1) -/
def net {d N} (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ) (x : E d) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- u ∈ 𝒩_N (a.e. on Ω). -/
def IsNN {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → E d × ℝ) (c : ℝ), (∀ i, IsParam (θ i)) ∧
    u =ᵐ[volume.restrict Ω] net a θ c

/-- weak partial derivatives on an open set U: g i is the ∂_i-derivative of f -/
def HasWeakGrad {d} (U : Set (E d)) (f : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  LocallyIntegrableOn f U ∧ (∀ i, LocallyIntegrableOn (g i) U) ∧
  ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ i,
    ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x, g i x * φ x

/-- f ∈ W^{1,1}_loc(U) -/
def InW11loc {d} (U : Set (E d)) (f : E d → ℝ) : Prop := ∃ g, HasWeakGrad U f g

/-- f ∈ W^{1,1}(U) -/
def InW11 {d} (U : Set (E d)) (f : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad U f g ∧ IntegrableOn f U ∧ ∀ i, IntegrableOn (g i) U

/-- convergence in L¹_loc(Ω) -/
def L1locConv {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, ‖u n x - v x‖) atTop (𝓝 0)

/-- weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(U): tested against L^q, q the dual exponent -/
def WeakConvW1p {d} (U : Set (E d)) (p : ENNReal) (u : ℕ → E d → ℝ) (gu : ℕ → Fin d → E d → ℝ)
    (v : E d → ℝ) (gv : Fin d → E d → ℝ) : Prop :=
  ∃ q : ENNReal, q.HolderConjugate p ∧
   (∀ n, HasWeakGrad U (u n) (gu n) ∧ MemLp (u n) p (volume.restrict U) ∧
         ∀ i, MemLp (gu n i) p (volume.restrict U)) ∧
   HasWeakGrad U v gv ∧ MemLp v p (volume.restrict U) ∧ (∀ i, MemLp (gv i) p (volume.restrict U)) ∧
   ∀ h : E d → ℝ, MemLp h q (volume.restrict U) →
     Tendsto (fun n => ∫ x in U, u n x * h x) atTop (𝓝 (∫ x in U, v x * h x)) ∧
     ∀ i, Tendsto (fun n => ∫ x in U, gu n i x * h x) atTop (𝓝 (∫ x in U, gv i x * h x))

/-! ## Standard results from the literature, used as axioms -/

/-- Rellich–Kondrachov on a ball: weak convergence in W^{1,1}(B) ⇒ strong convergence in L¹(B). -/
axiom rellich_kondrachov {d} (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r)
    (u : ℕ → E d → ℝ) (gu) (v) (gv) (h : WeakConvW1p B 1 u gu v gv) :
    Tendsto (fun n => ∫ x in B, ‖u n x - v x‖) atTop (𝓝 0)

/-! ## Section 2 -/

/-- (2.1) -/
lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right] <;> linarith

lemma z_neg {d} (θ : E d × ℝ) (x : E d) : z (-θ) x = - z θ x := by
  simp [z]; ring

/-- (2.2): an affine function costs at most one neuron on bounded Ω -/
lemma affine_one_neuron {d} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (ℓ : E d × ℝ) (hℓ : ℓ.1 ≠ 0) :
    ∃ ρ : ℝ, ∀ x ∈ Ω, aff ℓ x = ‖ℓ.1‖ * relu (z (‖ℓ.1‖⁻¹ • ℓ.1, ρ) x) + (ℓ.2 - ‖ℓ.1‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖aff (ℓ n) x - g x‖) atTop (𝓝 0)) :
    ∃ ℓ₀ : E d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂(volume.restrict K), g x = aff ℓ₀ x := by
  sorry

/-- Lemma 2.2 -/
lemma half_space_W11 {d} (x₀ : E d) (r : ℝ) (θ : E d × ℝ) (hθ : IsParam θ)
    (hmeet : (hyperplane θ ∩ Metric.ball x₀ r).Nonempty) (q : E d × ℝ)
    (h : InW11 (Metric.ball x₀ r) (fun x => if 0 < z θ x then aff q x else 0)) :
    ∃ A : ℝ, q = A • θ := by
  sorry

/-! ## Section 3 -/

/-- Output of Proposition 3.1 (after passing to the subsequence φ and relabelling). -/
structure Sorted {d} (N : ℕ) (Ω : Set (E d)) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ)
    (c : ℕ → ℝ) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)            -- clusters
  C_ne : ∀ k, (C k).Nonempty
  C_disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θlim : Fin L → E d × ℝ                -- limiting parameters θ^{(k)}
  θlim_param : ∀ k, IsParam (θlim k)
  θlim_ne : ∀ k k', k ≠ k' → θlim k ≠ θlim k' ∧ θlim k ≠ -θlim k'   -- pairwise different hyperplanes
  θ' : ℕ → Fin N → E d × ℝ              -- θ with some signs flipped
  θ'_param : ∀ n i, IsParam (θ' n i)
  θ'_eq : ∀ n i, θ' n i = θ n i ∨ θ' n i = -θ n i
  ℓ : ℕ → E d × ℝ                       -- affine part
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (θlim k))
  decomp : ∀ n, ∀ x ∈ Ω,
    ∑ i, a n i * relu (z (θ n i) x) + c n =
      ∑ k, ∑ i ∈ C k, a n i * relu (z (θ' n i) x) + aff (ℓ n) x

/-- K = {k : H_{θ(k)} ∩ Ω ≠ ∅} -/
def Sorted.K {d N Ω a θ c} (S : @Sorted d N Ω a θ c) : Set (Fin S.L) :=
  {k | (hyperplane (S.θlim k) ∩ Ω).Nonempty}

/-- v_{k,n} -/
def Sorted.v {d N Ω a θ c} (S : @Sorted d N Ω a θ c) (k : Fin S.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, a n i * relu (z (S.θ' n i) x)

/-- Proposition 3.1 (existence, after a subsequence φ), with (i) and (ii) -/
theorem prop_3_1 {d N} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    (hconn : IsConnected Ω) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → E d × ℝ) (c : ℕ → ℝ)
    (hθ : ∀ n i, IsParam (θ n i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : Sorted N Ω (a ∘ φ) (θ ∘ φ) (c ∘ φ),
      (∀ k ∉ S.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧   -- (i)
      ((Finset.univ.filter (· ∈ S.K)).card = N → ∀ n, (S.ℓ n).1 = 0) := by                                  -- (ii)
  sorry

/-! ## Section 4 -/

/-- P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n}, as an element of A ≅ E d × ℝ (note z is linear in θ) -/
def Sorted.P {d N Ω a θ c} (S : @Sorted d N Ω a θ c) (k : Fin S.L) (n : ℕ) : E d × ℝ :=
  ∑ i ∈ S.C k, a n i • S.θ' n i

/-- Proposition 4.1 -/
theorem prop_4_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    {a θ c} (S : @Sorted d N Ω a θ c) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hun : L1locConv Ω (fun n x => ∑ i, a n i * relu (z (θ n i) x) + c n) u)
    (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.θlim k)) := by
  sorry

/-! ## Section 5 -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    {a θ c} (S : @Sorted d N Ω a θ c) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hun : L1locConv Ω (fun n x => ∑ i, a n i * relu (z (θ n i) x) + c n) u) :
    ∃ (A : Fin S.L → ℝ) (ℓ₀ : E d × ℝ), Tendsto S.ℓ atTop (𝓝 ℓ₀) ∧
      (∀ k ∈ S.K, Tendsto (fun n => S.P k n) atTop (𝓝 (A k • S.θlim k))) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ (Finset.univ.filter (· ∈ S.K)), A k * relu (z (S.θlim k) x) + aff ℓ₀ x := by
  sorry
  -- uses: uniform convergence (5.2) v_{k,n} → A_k σ(z_k) on compact D (state as a lemma, below)

lemma cluster_uniform {d N} {Ω : Set (E d)} {a θ c} (S : @Sorted d N Ω a θ c) (k : Fin S.L)
    (A : ℝ) (hP : Tendsto (fun n => S.P k n) atTop (𝓝 (A • S.θlim k)))
    (D : Set (E d)) (hD : Bornology.IsBounded D) :
    TendstoUniformlyOn (fun n x => S.v k n x) (fun x => A * relu (z (S.θlim k) x)) atTop D := by
  sorry

/-- Theorem 1.1, first statement -/
theorem main {d N : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    (hconn : IsConnected Ω) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hn : ∀ n, IsNN N Ω (u n)) (hconv : L1locConv Ω u v) (hv : InW11loc Ω v) :
    IsNN N Ω v := by
  sorry
  -- plan: extract parameters (a n, θ n, c n) from hn (choice); Prop 3.1 gives φ, S; subsequence
  -- of L1locConv (comp. with φ); Prop 5.1 gives (5.1); case |K| < N: absorb ℓ₀ via (2.2) or constant;
  -- |K| = N: (ℓ n).1=0 so ℓ₀.1 = 0 (limit in E d × ℝ); pad with a=0 neurons when |K|<N.

/-- weak W^{1,p}(Ω) (p<∞) / weak-* (p=∞) ⇒ weak W^{1,1}(B) for balls B with closure in Ω -/
lemma weakConv_restrict {d} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) {p : ENNReal} (hp : 1 ≤ p)
    {u gu v gv} (h : WeakConvW1p Ω p u gu v gv) (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r)
    (hBΩ : closure B ⊆ Ω) : WeakConvW1p B 1 u gu v gv := by
  sorry

/-- Theorem 1.1, second statement -/
theorem main_weak {d N : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    (hconn : IsConnected Ω) {p : ENNReal} (hp : 1 ≤ p) (u : ℕ → E d → ℝ) (gu v gv)
    (hn : ∀ n, IsNN N Ω (u n)) (hw : WeakConvW1p Ω p u gu v gv) : IsNN N Ω v := by
  sorry
  -- balls cover compacts ⇒ L1locConv via rellich_kondrachov + weakConv_restrict; then `main`.

/-! ## Section 6 -/

def sobNorm {d} (Ω : Set (E d)) (p : ENNReal) (u : E d → ℝ) (g : Fin d → E d → ℝ) : ENNReal :=
  eLpNorm u p (volume.restrict Ω) + ∑ i, eLpNorm (g i) p (volume.restrict Ω)

/-- Corollary 6.1 (E : W^{1,p} → (-∞,∞], encoded on functions with values in EReal, ≠ ⊥) -/
theorem cor_6_1 {d N : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    (hconn : IsConnected Ω) {p : ENNReal} (hp : 1 < p) (F : (E d → ℝ) → EReal) (hF : ∀ u, F u ≠ ⊥)
    (hcoer : ∀ M : ℝ, ∃ R : ENNReal, ∀ u g, HasWeakGrad Ω u g → MemLp u p (volume.restrict Ω) →
        (∀ i, MemLp (g i) p (volume.restrict Ω)) → F u ≤ M → sobNorm Ω p u g ≤ R)
    (hlsc : ∀ u gu v gv, WeakConvW1p Ω p u gu v gv → F v ≤ liminf (fun n => F (u n)) atTop)
    (hfin : ∃ u, IsNN N Ω u ∧ F u ≠ ⊤) :
    ∃ u, IsNN N Ω u ∧ ∀ w, IsNN N Ω w → F u ≤ F w := by
  sorry
  -- uses: networks ∈ W^{1,p}, Banach–Alaoglu / reflexivity of W^{1,p} (axiom, 1<p≤∞ weak(-*) seq. compactness)

/-- Corollary 6.2 -/
theorem cor_6_2 {d N : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    (hconn : IsConnected Ω) (φ : E d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x)
    (hφ : ∀ K ⊆ Ω, IsCompact K → ∃ L, LipschitzOnWith L φ K)
    (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hn : ∀ n, ∃ w, IsNN N Ω w ∧ u n =ᵐ[volume.restrict Ω] fun x => φ x * w x)
    (hconv : L1locConv Ω u v) (hv : InW11loc Ω v) :
    ∃ w, IsNN N Ω w ∧ v =ᵐ[volume.restrict Ω] fun x => φ x * w x := by
  sorry

/-- Example 6.3: W^{1,1}_loc hypothesis is needed (d = 1, Ω = (-1,1), N = 2) -/
example : ∃ (u : ℕ → E 1 → ℝ) (v : E 1 → ℝ),
    (∀ n, IsNN 2 (Metric.ball 0 1) (u n)) ∧ L1locConv (Metric.ball 0 1) u v ∧
    ¬ IsNN 2 (Metric.ball 0 1) v := by
  sorry   -- u n x = n σ(x+1/n) - n σ(x), v = 1_{x>0}

/-- Example 6.4: connectedness is needed (Ω = (-1,0) ∪ (0,1)) -/
example : ∃ (u : ℕ → E 1 → ℝ) (v : E 1 → ℝ),
    (∀ n, IsNN 2 {x : E 1 | x 0 ≠ 0 ∧ |x 0| < 1} (u n)) ∧
    L1locConv {x : E 1 | x 0 ≠ 0 ∧ |x 0| < 1} u v ∧ InW11loc {x : E 1 | x 0 ≠ 0 ∧ |x 0| < 1} v ∧
    ∀ M, ¬ IsNN M {x : E 1 | x 0 ≠ 0 ∧ |x 0| < 1} v := by
  sorry   -- u n x = (n+1) σ(x+1/n) - n σ(x)

end ShallowReLU
