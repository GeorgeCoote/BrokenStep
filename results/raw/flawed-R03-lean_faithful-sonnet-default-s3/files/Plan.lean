import Mathlib
open MeasureTheory Filter Topology Set ENNReal

noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU -/
def σ (t : ℝ) : ℝ := max t 0

/-! ### Sobolev notions (not in Mathlib) -/

/-- `g` is a weak gradient of `u` on the open set `s`. -/
def IsWeakGrad {d} (s : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ s →
    ∀ v : E d, ∫ x in s, u x * fderiv ℝ φ x v = - ∫ x in s, inner ℝ (g x) v * φ x

/-- `u ∈ W^{1,1}(s)`. -/
def MemW11 {d} (s : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u s ∧ ∃ g, IntegrableOn g s ∧ IsWeakGrad s u g

/-- `u ∈ W^{1,1}_loc(Ω)`: in `W^{1,1}` of every open set compactly contained in Ω. -/
def MemW11Loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∀ B : Set (E d), IsOpen B → IsCompact (closure B) → closure B ⊆ Ω → MemW11 B u

/-- `u ∈ L¹_loc` convergence. -/
def TendstoL1Loc {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫ x in K, ‖un n x - u x‖) atTop (𝓝 0)

/-- weak convergence in `W^{1,p}(Ω)`, `1 ≤ p < ∞`: `(u_n,∇u_n) ⇀ (u,∇u)` in `L^p × L^p`. -/
def WeakConvW1p {d} (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (gn : ℕ → E d → E d) (g : E d → E d)
    (fn : ℕ → Lp ℝ p (volume.restrict Ω)) (f : Lp ℝ p (volume.restrict Ω))
    (Gn : ℕ → Lp (E d) p (volume.restrict Ω)) (G : Lp (E d) p (volume.restrict Ω)),
    (∀ n, IsWeakGrad Ω (un n) (gn n)) ∧ IsWeakGrad Ω u g ∧
    (∀ n, fn n =ᵐ[volume.restrict Ω] un n) ∧ f =ᵐ[volume.restrict Ω] u ∧
    (∀ n, Gn n =ᵐ[volume.restrict Ω] gn n) ∧ G =ᵐ[volume.restrict Ω] g ∧
    Tendsto (fun n => (toWeakSpace ℝ (Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω)) (fn n, Gn n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict Ω) × Lp (E d) p (volume.restrict Ω)) (f, G)))

/-- weak-* convergence in `W^{1,∞}(Ω)`: tested against `L¹`. -/
def WeakStarConvW1infty {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (gn : ℕ → E d → E d) (g : E d → E d),
    (∀ n, IsWeakGrad Ω (un n) (gn n)) ∧ IsWeakGrad Ω u g ∧
    (∃ C, ∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖un n x‖ ≤ C ∧ ‖gn n x‖ ≤ C) ∧
    (∀ φ : E d → ℝ, Integrable φ (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, un n x * φ x) atTop (𝓝 (∫ x in Ω, u x * φ x))) ∧
    (∀ ψ : E d → E d, Integrable ψ (volume.restrict Ω) →
        Tendsto (fun n => ∫ x in Ω, inner ℝ (gn n x) (ψ x)) atTop (𝓝 (∫ x in Ω, inner ℝ (g x) (ψ x))))

/-! ### Networks -/

/-- Parameters of a one-hidden-layer network with `N` neurons. -/
structure Params (N d : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  unit : ∀ i, ‖w i‖ = 1

def Params.eval {N d} (P : Params N d) (x : E d) : ℝ :=
  ∑ i, P.a i * σ (inner ℝ (P.w i) x + P.b i) + P.c

/-- The set `𝒩_N` (as a set of a.e.-classes of functions on Ω). -/
def IsNN {d} (N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ P : Params N d, ∀ᵐ x ∂(volume.restrict Ω), u x = P.eval x

/-- hyperplane data `θ = (w,b)` -/
abbrev Theta (d : ℕ) := E d × ℝ
def z {d} (θ : Theta d) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def Hyp {d} (θ : Theta d) : Set (E d) := {x | z θ x = 0}

/-- Affine functions `x ↦ v·x + q`, coordinates `(v,q)`. -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d} (l : Aff d) (x : E d) : ℝ := inner ℝ l.1 x + l.2

variable {d : ℕ}

/-- (2.1) -/
lemma relu_neg (t : ℝ) : σ t = σ (-t) + t := by
  unfold σ; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2): an affine function on bounded `Ω` costs at most one neuron. -/
lemma affine_as_neuron (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (l : Aff d) (hl : l.1 ≠ 0) :
    ∃ (a : ℝ) (w : E d) (b c : ℝ), ‖w‖ = 1 ∧ ∀ x ∈ Ω, l.eval x = a * σ (inner ℝ w x + b) + c := by
  sorry

/-- Lemma 2.1 -/
lemma affine_L1_limit (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖(ℓ n).eval x - g x‖) atTop (𝓝 0)) :
    ∃ ℓ' : Aff d, Tendsto ℓ atTop (𝓝 ℓ') ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ'.eval x := by
  sorry

/-- Lemma 2.2 -/
lemma halfspace_W11 (θ : Theta d) (hθ : ‖θ.1‖ = 1) (B : Set (E d)) (c : E d) (r : ℝ)
    (hB : B = Metric.ball c r) (hmeet : (B ∩ Hyp θ).Nonempty) (q : Aff d)
    (hW : MemW11 B (fun x => if 0 < z θ x then q.eval x else 0)) :
    ∃ A : ℝ, ∀ x, q.eval x = A * z θ x := by
  sorry

/-! ### Section 3 -/

/-- Conclusion of Proposition 3.1 for a given sequence of parameters `P n`. -/
structure Clustering {N : ℕ} (Ω : Set (E d)) (P : ℕ → Params N d) (L : ℕ) where
  C : Fin L → Finset (Fin N)
  θ : Fin L → Theta d
  a' : ℕ → Fin N → ℝ            -- coefficients (unchanged by sign flips)
  w' : ℕ → Fin N → E d          -- parameters after sign changes
  b' : ℕ → Fin N → ℝ
  ℓ : ℕ → Aff d
  L_le : L ≤ N
  C_ne : ∀ k, (C k).Nonempty
  C_disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θ_unit : ∀ k, ‖(θ k).1‖ = 1
  H_ne : ∀ k k', k ≠ k' → θ k ≠ θ k' ∧ θ k ≠ (-(θ k').1, -(θ k').2)
  decomp : ∀ n, ∀ x ∈ Ω, (P n).eval x =
     ∑ k, ∑ i ∈ C k, a' n i * σ (inner ℝ (w' n i) x + b' n i) + (ℓ n).eval x
  conv_w : ∀ k, ∀ i ∈ C k, Tendsto (fun n => w' n i) atTop (𝓝 (θ k).1)
  conv_b : ∀ k, ∀ i ∈ C k, Tendsto (fun n => b' n i) atTop (𝓝 (θ k).2)
  unit' : ∀ n i, ‖w' n i‖ = 1
  neg_off : ∀ k, (Hyp (θ k) ∩ Ω = ∅) → ∀ x ∈ Ω, z (θ k) x < 0

/-- the set `K` of clusters whose limiting hyperplane meets `Ω` -/
def Clustering.K {N} {Ω : Set (E d)} {P : ℕ → Params N d} {L} (S : Clustering Ω P L) : Finset (Fin L) :=
  open Classical in Finset.univ.filter (fun k => (Hyp (S.θ k) ∩ Ω).Nonempty)

/-- `v_{k,n}` -/
def Clustering.v {N} {Ω : Set (E d)} {P : ℕ → Params N d} {L} (S : Clustering Ω P L)
    (k : Fin L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ S.C k, S.a' n i * σ (inner ℝ (S.w' n i) x + S.b' n i)

/-- `P_{k,n}` (4.1) -/
def Clustering.Pk {N} {Ω : Set (E d)} {P : ℕ → Params N d} {L} (S : Clustering Ω P L)
    (k : Fin L) (n : ℕ) : Aff d :=
  (∑ i ∈ S.C k, S.a' n i • S.w' n i, ∑ i ∈ S.C k, S.a' n i * S.b' n i)

/-- Proposition 3.1 -/
theorem sorting {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (P : ℕ → Params N d) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (L : ℕ) (S : Clustering Ω (P ∘ φ) L),
      (∀ k ∉ S.K, ∀ D : Set (E d), IsCompact D → D ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
      (S.K.card = N → ∀ n, (S.ℓ n).1 = 0) := by
  sorry

/-! ### Section 4 -/

/-- Proposition 4.1 -/
theorem cluster_affine {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (P : ℕ → Params N d) (u : E d → ℝ)
    (hu : MemW11Loc Ω u) (hconv : TendstoL1Loc Ω (fun n => (P n).eval) u)
    {L} (S : Clustering Ω P L) (k : Fin L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (S.Pk k) atTop (𝓝 (A • (S.θ k).1, A * (S.θ k).2)) := by
  sorry

/-! ### Section 5 -/

/-- Proposition 5.1 -/
theorem limit_decomposition {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (P : ℕ → Params N d) (u : E d → ℝ)
    (hu : MemW11Loc Ω u) (hconv : TendstoL1Loc Ω (fun n => (P n).eval) u)
    {L} (S : Clustering Ω P L) (A : Fin L → ℝ)
    (hA : ∀ k ∈ S.K, Tendsto (S.Pk k) atTop (𝓝 (A k • (S.θ k).1, A k * (S.θ k).2)))
    (hi : ∀ k ∉ S.K, ∀ D : Set (E d), IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) :
    ∃ ℓ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ S.K, A k * σ (z (S.θ k) x) + ℓ.eval x := by
  sorry
-- (5.2) is the key step: uniform convergence on compact D
lemma cluster_uniform {N : ℕ} (Ω : Set (E d)) (P : ℕ → Params N d) {L} (S : Clustering Ω P L)
    (k : Fin L) (hk : k ∈ S.K) (Ak : ℝ)
    (hA : Tendsto (S.Pk k) atTop (𝓝 (Ak • (S.θ k).1, Ak * (S.θ k).2)))
    (D : Set (E d)) (hD : IsCompact D) (hDΩ : D ⊆ Ω) (hΩ : IsOpen Ω) :
    TendstoUniformlyOn (fun n x => S.v k n x) (fun x => Ak * σ (z (S.θ k) x)) atTop D := by
  sorry

/-- Theorem 1.1, first statement -/
theorem main {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, IsNN N Ω (un n))
    (u : E d → ℝ) (hconv : TendstoL1Loc Ω un u) (hu : MemW11Loc Ω u) : IsNN N Ω u := by
  sorry

/-! ### Second statement: standard results as axioms -/

/-- Rellich–Kondrachov on a ball (for `W^{1,1}`), plus boundedness of weakly convergent sequences. -/
axiom rellich_ball (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (h : WeakConvW1p 1 B un u) : Tendsto (fun n => ∫ x in B, ‖un n x - u x‖) atTop (𝓝 0)

/-- restriction to a ball inside Ω: weak `W^{1,p}(Ω)` ⇒ weak `W^{1,1}(B)` (Hölder). -/
lemma weak_restrict (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (Ω B : Set (E d)) (hB : Bornology.IsBounded B) (hBΩ : B ⊆ Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : WeakConvW1p p Ω un u) : WeakConvW1p 1 B un u := by
  sorry
lemma weakstar_restrict (Ω B : Set (E d)) (hB : Bornology.IsBounded B) (hBΩ : B ⊆ Ω)
    (un : ℕ → E d → ℝ) (u : E d → ℝ) (h : WeakStarConvW1infty Ω un u) : WeakConvW1p 1 B un u := by
  sorry

/-- from convergence on balls to `L¹_loc` (cover compacts by finitely many balls) -/
lemma l1loc_of_balls (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ)
    (h : ∀ B : Set (E d), (∃ c r, B = Metric.ball c r) → closure B ⊆ Ω →
      Tendsto (fun n => ∫ x in B, ‖un n x - u x‖) atTop (𝓝 0)) : TendstoL1Loc Ω un u := by
  sorry

/-- `W^{1,p}(Ω) ⊂ W^{1,1}_loc(Ω)` -/
lemma memW11Loc_of_weak (Ω : Set (E d)) (hΩ : IsOpen Ω) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (un : ℕ → E d → ℝ)
    (u : E d → ℝ) (h : WeakConvW1p p Ω un u) : MemW11Loc Ω u := by
  sorry

/-- Theorem 1.1, second statement -/
theorem main_weak {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, IsNN N Ω (un n)) (u : E d → ℝ)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hpt : p ≠ ⊤) (h : WeakConvW1p p Ω un u) : IsNN N Ω u := by
  sorry

theorem main_weakstar {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω) (un : ℕ → E d → ℝ) (hun : ∀ n, IsNN N Ω (un n)) (u : E d → ℝ)
    (h : WeakStarConvW1infty Ω un u) : IsNN N Ω u := by
  sorry

end ShallowReLU
