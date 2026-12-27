import Mathlib
open MeasureTheory Set Filter Topology


open scoped Classical
noncomputable section
namespace ReluClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- Parameters of a width-`N` shallow network, normalised as in (1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  unit : ∀ i, ‖w i‖ = 1

def Params.eval {d N : ℕ} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- `NN d N Ω`: functions a.e. on `Ω` equal to a network with ≤ N neurons. -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ p : Params d N, u =ᵐ[volume.restrict Ω] p.eval}

/-! ### Weak derivatives / `W^{1,1}_loc` (not in Mathlib) -/

/-- test functions supported in the open set `Ω` -/
def IsTest {d : ℕ} (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `g` is the weak gradient of `u` on `Ω` (components along the standard basis). -/
def HasWeakGrad {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ, IsTest Ω φ → ∀ i : Fin d,
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = - ∫ x in Ω, g x i * φ x

def InW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad Ω u g

/-- weak derivative in a unit direction `w` only (used in Lemma 2.2) -/
def HasWeakDeriv {d : ℕ} (Ω : Set (E d)) (w : E d) (u g : E d → ℝ) : Prop :=
  IntegrableOn u Ω ∧ IntegrableOn g Ω ∧
  ∀ φ, IsTest Ω φ → ∫ x in Ω, u x * fderiv ℝ φ x w = - ∫ x in Ω, g x * φ x

/-! ### Affine functions -/

/-- `A ≃ E d × ℝ`, `(v,q) ↦ x ↦ ⟪v,x⟫ + q`; convergence "in A" = convergence in the product. -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d} (ℓ : Aff d) (x : E d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- hyperplane function `z_θ` -/
def z {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b

/-- (2.2) an affine function costs at most one neuron on bounded `Ω` -/
lemma affine_mem_NN {d : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (ℓ : Aff d) :
    ∀ N ≥ 1, ℓ.eval ∈ NN d N Ω := sorry

/-- (2.1) -/
lemma relu_neg (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- Lemma 2.1 -/
lemma affine_L1_limit {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0))
    (hg : IntegrableOn g K) :
    ∃ L : Aff d, Tendsto ℓ atTop (𝓝 L) ∧ g =ᵐ[volume.restrict K] L.eval := sorry

/-- Lemma 2.2 -/
lemma halfspace_W11 {d : ℕ} {w : E d} (hw : ‖w‖ = 1) {b : ℝ} (B : Set (E d)) (x₀ : E d) (r : ℝ)
    (hB : B = Metric.ball x₀ r) (hmeet : (B ∩ {x | z w b x = 0}).Nonempty)
    (q : Aff d) {g : E d → ℝ}
    (hq : HasWeakDeriv B w (fun x => if 0 < z w b x then q.eval x else 0) g) :
    ∃ A : ℝ, q = (A • w, A * b) := sorry   -- q = A • z_θ

/-! ### Section 3 : clusters -/

/-- Conclusion of Proposition 3.1 for a sequence of parameters `p n`. -/
structure Clustering {d N : ℕ} (Ω : Set (E d)) (p : ℕ → Params d N) (φ : ℕ → ℕ) where
  L : ℕ
  hL : L ≤ N
  cls : Fin N → Option (Fin L)             -- `none` : neuron absorbed into ℓₙ
  cls_surj : ∀ k, ∃ i, cls i = some k       -- C_k non-empty
  wθ : Fin L → E d
  bθ : Fin L → ℝ
  wθ_unit : ∀ k, ‖wθ k‖ = 1
  distinct : ∀ k k', k ≠ k' → ¬ ((wθ k = wθ k' ∧ bθ k = bθ k') ∨ (wθ k = -wθ k' ∧ bθ k = -bθ k'))
  -- sign-corrected parameters
  w' : ℕ → Fin N → E d
  b' : ℕ → Fin N → ℝ
  ℓ : ℕ → Aff d
  decomp : ∀ n, ∀ x ∈ Ω, (p (φ n)).eval x =
    ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
        (p (φ n)).a i * relu (inner ℝ (w' n i) x + b' n i) + (ℓ n).eval x
  conv_w : ∀ i k, cls i = some k → Tendsto (fun n => w' n i) atTop (𝓝 (wθ k))
  conv_b : ∀ i k, cls i = some k → Tendsto (fun n => b' n i) atTop (𝓝 (bθ k))
  -- if `H_k` misses `Ω`, then z_k < 0 on Ω
  neg_of_miss : ∀ k, (∀ x ∈ Ω, z (wθ k) (bθ k) x ≠ 0) → ∀ x ∈ Ω, z (wθ k) (bθ k) x < 0
  -- (ii) all N neurons have a limiting hyperplane meeting Ω ⇒ ℓ n constant
  const_of_full : (Finset.univ.filter (fun k => ∃ x ∈ Ω, z (wθ k) (bθ k) x = 0)).card = N →
      ∀ n, (ℓ n).1 = 0

/-- Proposition 3.1 (existence of the clustering after passing to a subsequence).
 Needs `Ω` connected and bounded. (i) is then a lemma derived from `neg_of_miss`. -/
theorem exists_clustering {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (p : ℕ → Params d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Clustering Ω p φ) := sorry

/-- Prop 3.1(i): clusters with `H_k ∩ Ω = ∅` vanish locally uniformly for large n -/
lemma cluster_vanish {d N : ℕ} {Ω : Set (E d)} {p : ℕ → Params d N} {φ : ℕ → ℕ}
    (C : Clustering Ω p φ) (k : Fin C.L) (hk : ∀ x ∈ Ω, C.wθ k ≠ 0 → z (C.wθ k) (C.bθ k) x ≠ 0)
    {D : Set (E d)} (hD : IsCompact D) (hDΩ : D ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ D, ∀ i, C.cls i = some k →
      (p (φ n)).a i * relu (inner ℝ (C.w' n i) x + C.b' n i) = 0 := sorry

/-! ### Section 4 -/

/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` as an affine function (4.1) -/
def Clustering.P {d N : ℕ} {Ω : Set (E d)} {p : ℕ → Params d N} {φ : ℕ → ℕ}
    (C : Clustering Ω p φ) (k : Fin C.L) (n : ℕ) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => C.cls i = some k),
    ((p (φ n)).a i • C.w' n i, (p (φ n)).a i * C.b' n i)

/-- Proposition 4.1 -/
theorem cluster_affine {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {p : ℕ → Params d N} {φ : ℕ → ℕ}
    (C : Clustering Ω p φ) {u : E d → ℝ} (hu : InW11loc Ω u)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
       Tendsto (fun n => ∫ x in K, |(p (φ n)).eval x - u x|) atTop (𝓝 0))
    (k : Fin C.L) (hk : ∃ x ∈ Ω, z (C.wθ k) (C.bθ k) x = 0) :
    ∃ A : ℝ, Tendsto (C.P k) atTop (𝓝 (A • C.wθ k, A * C.bθ k)) := sorry

/-! ### Section 5 -/

theorem sum_representation {d N : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) {p : ℕ → Params d N}
    {φ : ℕ → ℕ} (C : Clustering Ω p φ) {u : E d → ℝ} (hu : InW11loc Ω u)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
       Tendsto (fun n => ∫ x in K, |(p (φ n)).eval x - u x|) atTop (𝓝 0)) :
    ∃ (A : Fin C.L → ℝ) (ℓ : Aff d), Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ Finset.univ.filter (fun k => ∃ y ∈ Ω, z (C.wθ k) (C.bθ k) y = 0),
          A k * relu (z (C.wθ k) (C.bθ k) x) + ℓ.eval x := sorry

/-- Theorem 1.1, first statement -/
theorem closed_L1loc {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (p : ℕ → Params d N) {u : E d → ℝ}
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
       Tendsto (fun n => ∫ x in K, |(p n).eval x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : u ∈ NN d N Ω := sorry

/-! ### Second statement: axioms from the literature -/

/-- abstract weak convergence in `W^{1,p}(Ω)` (`p = ⊤` : weak-*); only the two axioms below are used. -/
axiom WeakConvW1p {d : ℕ} (p : ENNReal) (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop

/-- restriction to a subdomain and Hölder: weak `W^{1,p}(Ω)` ⇒ weak `W^{1,1}(B)` (B ⊆ Ω bounded) -/
axiom weakConv_restrict {d : ℕ} {p : ENNReal} (hp : 1  ≤ p) {Ω B : Set (E d)}
  (hB : Bornology.IsBounded B) (hBΩ : B ⊆ Ω) {u : ℕ → E d → ℝ} {v : E d → ℝ} :
  WeakConvW1p p Ω u v → WeakConvW1p 1 B u v

/-- Rellich–Kondrachov (compactness of `W^{1,1}(B) ↪ L^1(B)`, `B` a ball) -/
axiom rellich {d : ℕ} {B : Set (E d)} (hB : ∃ x r, B = Metric.ball x r) {u : ℕ → E d → ℝ} {v : E d → ℝ} :
  WeakConvW1p 1 B u v → Tendsto (fun n => ∫ x in B, |u n x - v x|) atTop (𝓝 0)

axiom weakConv_limit_mem {d : ℕ} {p : ENNReal} {Ω : Set (E d)} {u : ℕ → E d → ℝ} {v : E d → ℝ} :
  WeakConvW1p p Ω u v → InW11loc Ω v   -- limit lies in W^{1,p}(Ω) ⊂ W^{1,1}_loc

theorem closed_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {p : ENNReal} (hp : 1 ≤ p) (q : ℕ → Params d N) {u : E d → ℝ}
    (h : WeakConvW1p p Ω (fun n => (q n).eval) u) : u ∈ NN d N Ω := sorry

/-! ### Corollaries -/

theorem corollary_6_2 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφl : LocallyLipschitzOn Ω φ) (q : ℕ → Params d N) {u : E d → ℝ}
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
       Tendsto (fun n => ∫ x in K, |φ x * (q n).eval x - u x|) atTop (𝓝 0))
    (hu : InW11loc Ω u) : ∃ p : Params d N, u =ᵐ[volume.restrict Ω] fun x => φ x * p.eval x := sorry

end ReluClosed
