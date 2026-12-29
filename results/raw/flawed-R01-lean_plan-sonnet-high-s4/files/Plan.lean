import Mathlib
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace ShallowReLU

variable {d : ℕ}

/-- ℝ^d with its Euclidean structure (so that `‖w‖ = 1` and `⟪w,x⟫` make sense). -/
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-! ### Hyperplane parameters and affine functions -/

/-- θ = (w, b) with |w| = 1. -/
abbrev Θ (d : ℕ) := {θ : Ed d × ℝ // ‖θ.1‖ = 1}

instance : Neg (Θ d) := ⟨fun θ => ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩⟩

/-- Affine functions `x ↦ v·x + q`, identified with their coefficient pair; this carries the
topology "coefficientwise" of Lemma 2.1. -/
abbrev Aff (d : ℕ) := Ed d × ℝ

def Aff.eval (ℓ : Aff d) (x : Ed d) : ℝ := inner ℝ ℓ.1 x + ℓ.2

/-- z_θ(x) = w·x + b : it is `Aff.eval` of the coefficient pair. -/
def z (θ : Θ d) (x : Ed d) : ℝ := Aff.eval θ.1 x

/-- H_θ -/
def hyp (θ : Θ d) : Set (Ed d) := {x | z θ x = 0}

/-! ### Networks -/

structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Θ d
  c : ℝ

def NetParams.eval {N : ℕ} (p : NetParams d N) (x : Ed d) : ℝ :=
  ∑ i, p.a i * relu (z (p.θ i) x) + p.c

/-- The set `𝒩_N` of the paper (functions on `Ω`, represented by functions on `ℝ^d`;
equality is a.e. on `Ω`). -/
def NN (Ω : Set (Ed d)) (N : ℕ) : Set (Ed d → ℝ) :=
  {u | ∃ p : NetParams d N, u =ᵐ[volume.restrict Ω] p.eval}

/-! ### Weak derivatives (not in Mathlib for domains) -/

/-- `g` is the weak gradient of `u` on the open set `Ω`. -/
def HasWeakGrad (Ω : Set (Ed d)) (u : Ed d → ℝ) (g : Ed d → Ed d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : Ed d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : Ed d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, φ x * inner ℝ (g x) v

/-- `u ∈ W^{1,1}_loc(Ω)` -/
def W11loc (Ω : Set (Ed d)) (u : Ed d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `u ∈ W^{1,p}(Ω)`, together with its gradient `g`. -/
def IsW1p (Ω : Set (Ed d)) (p : ℝ≥0∞) (u : Ed d → ℝ) (g : Ed d → Ed d) : Prop :=
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (Ed d)) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (un n - u) 1 (volume.restrict K)) atTop (𝓝 0)

/-- Weak (p<∞) / weak-* (p=∞) convergence in `L^p(Ω)`: test against `L^q`, `q` conjugate
(for `p = ∞` this is `q = 1`, for `p = 1` it is `q = ∞`). -/
def WeakConvLp (Ω : Set (Ed d)) (p : ℝ≥0∞) (f : ℕ → Ed d → ℝ) (F : Ed d → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ ψ : Ed d → ℝ, MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, f n x * ψ x) atTop (𝓝 (∫ x in Ω, F x * ψ x))

/-- (weak / weak-*) convergence in `W^{1,p}(Ω)`. -/
def WeakConvW1p (Ω : Set (Ed d)) (p : ℝ≥0∞) (un : ℕ → Ed d → ℝ) (gn : ℕ → Ed d → Ed d)
    (u : Ed d → ℝ) (g : Ed d → Ed d) : Prop :=
  (∀ n, IsW1p Ω p (un n) (gn n)) ∧ IsW1p Ω p u g ∧ WeakConvLp Ω p un u ∧
  ∀ i : Fin d, WeakConvLp Ω p (fun n x => (gn n x) i) (fun x => g x i)

/-! ### Section 2 -/

/-- Lemma 2.1 -/
theorem lemma_2_1 {K : Set (Ed d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : Ed d → ℝ)
    (h : Tendsto (fun n => eLpNorm (fun x => (ℓ n).eval x - g x) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := by
  sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {B : Set (Ed d)} (hB : ∃ c r, B = Metric.ball c r) (θ : Θ d)
    (hHB : (hyp θ ∩ B).Nonempty) (q : Aff d)
    (hq : W11loc B (fun x => if 0 < z θ x then q.eval x else 0)) :
    ∃ A : ℝ, q = A • θ.1 := by
  sorry

/-! ### Section 3 : sorting the neurons -/

/-- The data produced by Proposition 3.1 (for the already extracted subsequence). -/
structure Decomp (Ω : Set (Ed d)) (N : ℕ) (un : ℕ → Ed d → ℝ) where
  a : Fin N → ℕ → ℝ
  θ : Fin N → ℕ → Θ d                 -- after the sign changes
  L : ℕ
  cl : Fin N → Option (Fin L)         -- `none` : neuron absorbed into `ℓ n`
  θlim : Fin L → Θ d
  ℓ : ℕ → Aff d
  cl_surj : ∀ k, ∃ i, cl i = some k
  distinct : ∀ k k', k ≠ k' → θlim k ≠ θlim k' ∧ θlim k ≠ -θlim k'
  tendsto_θ : ∀ i k, cl i = some k → Tendsto (θ i) atTop (𝓝 (θlim k))
  /-- `u_n = ∑_k v_{k,n} + ℓ_n` on `Ω` -/
  eq : ∀ n, ∀ x ∈ Ω, un n x =
    ∑ i with (cl i).isSome, a i n * relu (z (θ i n) x) + (ℓ n).eval x
  /-- normalisation `z_k < 0` on `Ω` when `H_k ∩ Ω = ∅` -/
  neg_of_disjoint : ∀ k, hyp (θlim k) ∩ Ω = ∅ → ∀ x ∈ Ω, z (θlim k) x < 0

namespace Decomp
variable {Ω : Set (Ed d)} {N : ℕ} {un : ℕ → Ed d → ℝ} (D : Decomp Ω N un)

open Classical in
/-- cluster `C_k` -/
noncomputable def C (k : Fin D.L) : Finset (Fin N) := Finset.univ.filter (fun i => D.cl i = some k)

/-- `v_{k,n}` -/
noncomputable def v (k : Fin D.L) (n : ℕ) (x : Ed d) : ℝ := ∑ i ∈ D.C k, D.a i n * relu (z (D.θ i n) x)

open Classical in
/-- `K = {k : H_k ∩ Ω ≠ ∅}` -/
noncomputable def K : Finset (Fin D.L) := Finset.univ.filter (fun k => (hyp (D.θlim k) ∩ Ω).Nonempty)

/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n}` as an element of `A` -/
noncomputable def P (k : Fin D.L) (n : ℕ) : Aff d := ∑ i ∈ D.C k, D.a i n • (D.θ i n).1

/-- Prop 3.1 (ii) -/
def FullImpliesConst : Prop := D.K.card = N → ∀ n, (D.ℓ n).1 = 0

end Decomp

/-- Proposition 3.1 -/
theorem prop_3_1 {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) (hc : IsPreconnected Ω)
    (N : ℕ) (P : ℕ → NetParams d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ D : Decomp Ω N (fun n => (P (φ n)).eval),
        (∀ n i, D.a i n = (P (φ n)).a i) ∧            -- coefficients are unchanged
        D.FullImpliesConst ∧ 
        (∀ k, k ∉ D.K → ∀ Dc ⊆ Ω, IsCompact Dc → ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0) := by
  sorry

/-! ### Section 4 -/

/-- Proposition 4.1 -/
theorem prop_4_1 {Ω : Set (Ed d)} (hΩ : IsOpen Ω) {N : ℕ} {un : ℕ → Ed d → ℝ} {u : Ed d → ℝ}
    (D : Decomp Ω N un) (hu : W11loc Ω u) (hconv : TendstoL1loc Ω un u) (k : Fin D.L)
    (hk : k ∈ D.K) :
    ∃ A : ℝ, Tendsto (fun n => D.P k n) atTop (𝓝 (A • (D.θlim k).1)) := by
  sorry

/-! ### Section 5 -/

/-- (5.2) -/
theorem eq_5_2 {Ω : Set (Ed d)} {N : ℕ} {un : ℕ → Ed d → ℝ} (D : Decomp Ω N un)
    (k : Fin D.L) (A : ℝ) (hA : Tendsto (fun n => D.P k n) atTop (𝓝 (A • (D.θlim k).1)))
    {Dc : Set (Ed d)} (hDc : Bornology.IsBounded Dc) :
    TendstoUniformlyOn (fun n x => D.v k n x) (fun x => A * relu (z (D.θlim k) x)) atTop Dc := by
  sorry

/-- Proposition 5.1 -/
theorem prop_5_1 {Ω : Set (Ed d)} (hΩ : IsOpen Ω) {N : ℕ} {un : ℕ → Ed d → ℝ} {u : Ed d → ℝ}
    (D : Decomp Ω N un) (hu : W11loc Ω u) (hconv : TendstoL1loc Ω un u) :
    ∃ (A : Fin D.L → ℝ) (ℓ : Aff d), Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ D.K, A k * relu (z (D.θlim k) x) + ℓ.eval x := by
  sorry

/-- Affine functions are networks with one neuron on bounded `Ω` (2.2). -/
theorem affine_mem_NN {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) (ℓ : Aff d) :
    ∃ p : NetParams d 1, ∀ x ∈ Ω, ℓ.eval x = p.eval x := by
  sorry

/-- Counting lemma: a finite sum of `m ≤ N` neurons plus a constant is in `NN N`. -/
theorem sum_mem_NN {Ω : Set (Ed d)} {N m : ℕ} (hm : m ≤ N) (a : Fin m → ℝ) (θ : Fin m → Θ d)
    (c : ℝ) : (fun x => ∑ i, a i * relu (z (θ i) x) + c) ∈ NN Ω N := by
  sorry

/-- **Theorem 1.1** (first statement) -/
theorem theorem_1_1 {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (N : ℕ) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (hun : ∀ n, un n ∈ NN Ω N) (hconv : TendstoL1loc Ω un u) (hu : W11loc Ω u) :
    u ∈ NN Ω N := by
  sorry

/-! ### Axioms (standard results not in Mathlib) -/

/-- Rellich–Kondrachov on a ball for `W^{1,1}`. -/
axiom rellich_ball (c : Ed d) (r : ℝ) (hr : 0 < r) (f : ℕ → Ed d → ℝ) (g : ℕ → Ed d → Ed d)
    (M : ℝ) (hf : ∀ n, IsW1p (Metric.ball c r) 1 (f n) (g n))
    (hM : ∀ n, (eLpNorm (f n) 1 (volume.restrict (Metric.ball c r)) +
      eLpNorm (g n) 1 (volume.restrict (Metric.ball c r))) ≤ ENNReal.ofReal M) :
    ∃ (φ : ℕ → ℕ) (v : Ed d → ℝ), StrictMono φ ∧
      Tendsto (fun n => eLpNorm (f (φ n) - v) 1 (volume.restrict (Metric.ball c r))) atTop (𝓝 0)

/-- Weakly convergent sequences are bounded (uniform boundedness). -/
axiom weakConv_bounded {Ω : Set (Ed d)} {p : ℝ≥0∞} {un gn u g}
    (h : WeakConvW1p Ω p un gn u g) :
    ∃ M : ℝ, ∀ n, eLpNorm (un n) p (volume.restrict Ω) + eLpNorm (gn n) p (volume.restrict Ω)
      ≤ ENNReal.ofReal M

/-- Sequential weak(-*) compactness of bounded sets in `L^p(Ω)`, `1 < p ≤ ∞`, `Ω` bounded
(reflexivity of `L^p` for `p<∞`, separability of `L^1` for `p=∞`).  -/
axiom lp_weak_seq_compact {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 < p)
    (f : ℕ → Ed d → ℝ) (M : ℝ) (hM : ∀ n, MemLp (f n) p (volume.restrict Ω) ∧
      eLpNorm (f n) p (volume.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (φ : ℕ → ℕ) (F : Ed d → ℝ), StrictMono φ ∧ MemLp F p (volume.restrict Ω) ∧
      WeakConvLp Ω p (fun n => f (φ n)) F

/-- Leibniz rule: `W^{1,1}_loc · (locally Lipschitz) ⊂ W^{1,1}_loc` (Rademacher + mollification). -/
axiom W11loc_mul_locLipschitz {Ω : Set (Ed d)} (hΩ : IsOpen Ω) {u ψ : Ed d → ℝ}
    (hu : W11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : W11loc Ω (fun x => u x * ψ x)

/-! ### Rest of Theorem 1.1 and Section 6 -/

/-- weak convergence in `W^{1,p}` (1 ≤ p ≤ ∞) implies `L¹_loc` convergence. -/
theorem weakConv_imp_L1loc {Ω : Set (Ed d)} (ho : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {un gn u g}
    (h : WeakConvW1p Ω p un gn u g) : TendstoL1loc Ω un u := by
  sorry

/-- **Theorem 1.1** (second statement) -/
theorem theorem_1_1' {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (N : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {un gn u g}
    (hun : ∀ n, un n ∈ NN Ω N) (h : WeakConvW1p Ω p un gn u g) : u ∈ NN Ω N := by
  sorry

/-- Corollary 6.1.  `E : W^{1,p} → (-∞, ∞]` is encoded as `E : (ℝ^d → ℝ) → EReal` with `E ≠ ⊥`;
only its values on Sobolev functions matter. -/
theorem corollary_6_1 {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (N : ℕ) {p : ℝ≥0∞} (hp : 1 < p)
    (E : (Ed d → ℝ) → EReal) (hbot : ∀ u, E u ≠ ⊥)
    (coercive : ∀ C : ℝ, ∃ M : ℝ, ∀ u g, IsW1p Ω p u g → E u ≤ C →
        eLpNorm u p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω) ≤ ENNReal.ofReal M)
    (lsc : ∀ un gn u g, WeakConvW1p Ω p un gn u g → E u ≤ liminf (fun n => E (un n)) atTop) :
    ∃ u ∈ NN Ω N, ∀ v ∈ NN Ω N, E u ≤ E v := by
  sorry

/-- Networks are Lipschitz, hence in `W^{1,p}` (used in Cor 6.1; needs a weak-gradient formula). -/
theorem NN_subset_W1p {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (N : ℕ)
    (p : ℝ≥0∞) {u} (hu : u ∈ NN Ω N) : ∃ g, IsW1p Ω p u g := by
  sorry

/-- `φ 𝒩_N` -/
def phiNN (Ω : Set (Ed d)) (φ : Ed d → ℝ) (N : ℕ) : Set (Ed d → ℝ) :=
  {u | ∃ v ∈ NN Ω N, u =ᵐ[volume.restrict Ω] fun x => φ x * v x}

/-- Corollary 6.2 -/
theorem corollary_6_2 {Ω : Set (Ed d)} (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (N : ℕ) (φ : Ed d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hl : LocallyLipschitzOn Ω φ) (un : ℕ → Ed d → ℝ) (u : Ed d → ℝ)
    (hun : ∀ n, un n ∈ phiNN Ω φ N) (hconv : TendstoL1loc Ω un u) (hu : W11loc Ω u) :
    u ∈ phiNN Ω φ N := by
  sorry

end ShallowReLU
end
