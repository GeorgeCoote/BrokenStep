/-
Blueprint for Theorem 1.1 of "Normal dilations of block diagonal operators modulo the
Hilbert–Schmidt class".  `sorry` marks work still to be done.  No axioms are declared.

Convention: the paper's ⟨u, ψ⟩ (linear in u) is Mathlib's ⟪ψ, u⟫_ℂ.
Indices j ≥ 1 in the paper are j : ℕ here (shifted by one in §6).
-/
import Mathlib

open scoped ENNReal InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace NormalDilation

/-! ## §0  Definitions missing from Mathlib -/

section Ideals
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Squared Hilbert–Schmidt norm, `∞` if not Hilbert–Schmidt. Basis free. -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- Trace norm, `∞` if not trace class. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

theorem hsNormSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsNormSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := sorry

theorem hsNormSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsNormSq (adjoint X) = hsNormSq X := sorry

/-- `‖X‖₂² = ‖Re X‖₂² + ‖Im X‖₂²` (lower bound of (1.4)). -/
theorem hsNormSq_re_add_im [CompleteSpace E] (X : E →L[ℂ] E) :
    hsNormSq ((2 : ℂ)⁻¹ • (X + adjoint X)) + hsNormSq ((2 * Complex.I)⁻¹ • (X - adjoint X))
      = hsNormSq X := sorry

/-- Parallelogram law (upper bound of (1.4)). -/
theorem hsNormSq_parallelogram (X Y : E →L[ℂ] F) :
    hsNormSq (X + Y) + hsNormSq (X - Y) = 2 * hsNormSq X + 2 * hsNormSq Y := sorry

/-- The only trace class criterion needed for `[S*, S]`. -/
theorem traceNorm_adjoint_comp_ne_top {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace E] [CompleteSpace G]
    (X : E →L[ℂ] G) (Y : F →L[ℂ] G) (hX : hsNormSq X ≠ ∞) (hY : hsNormSq Y ≠ ∞) :
    traceNorm (adjoint X ∘L Y) ≠ ∞ := sorry

/-- Nuclear representations bound the trace norm. -/
theorem traceNorm_le_of_hasSum_rankOne {ι : Type*} (X : E →L[ℂ] F) (a : ι → F) (b : ι → E)
    (h : ∀ u, HasSum (fun k => ⟪b k, u⟫_ℂ • a k) (X u)) :
    traceNorm X ≤ ∑' k, ‖a k‖ₑ * ‖b k‖ₑ := sorry

/-- Converse in finite dimensions (SVD, from the eigenbasis of `X* X`); used for block sums. -/
theorem exists_rankOne_traceNorm [FiniteDimensional ℂ E] (X : E →L[ℂ] F) :
    ∃ (n : ℕ) (a : Fin n → F) (b : Fin n → E), (∀ u, X u = ∑ k, ⟪b k, u⟫_ℂ • a k) ∧
      ∑ k, ‖a k‖ₑ * ‖b k‖ₑ ≤ traceNorm X := sorry

/-- Orthogonal domains: `∑ⱼ ‖X ιⱼ‖₂² ≤ ‖X‖₂²` (lower bound of (1.4)). -/
theorem tsum_hsNormSq_comp_le {ι : Type*} {G : ι → Type*} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, InnerProductSpace ℂ (G j)] (V : ∀ j, G j →ₗᵢ[ℂ] E)
    (hV : OrthogonalFamily ℂ G V) (X : E →L[ℂ] F) :
    ∑' j, hsNormSq (X ∘L (V j).toContinuousLinearMap) ≤ hsNormSq X := sorry

/-- Hilbert–Schmidt norm of a (rectangular) block diagonal operator, (3.3). -/
theorem hsNormSq_mapCLM {ι : Type*} {G K : ι → Type*} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, InnerProductSpace ℂ (G j)] [∀ j, NormedAddCommGroup (K j)]
    [∀ j, InnerProductSpace ℂ (K j)] (X : ∀ j, G j →L[ℂ] K j) {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ j, ‖X j‖ ≤ c) :
    hsNormSq (lp.mapCLM 2 X hc hX) = ∑' j, hsNormSq (X j) := sorry

end Ideals

/-! ### Frames and the frame error (1.2) -/

section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def IsParsevalFrame {ι : Type*} [Fintype ι] (ψ : ι → H) : Prop :=
  ∀ u : H, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

def frameCosts (A B : H →L[ℂ] H) : Set ℝ :=
  {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧ r = frameCost A B ψ x y}

/-- `d(A,B)`. Only meaningful when `H` is finite-dimensional. -/
def frameError (A B : H →L[ℂ] H) : ℝ := sInf (frameCosts A B)

theorem frameCosts_nonempty [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) :
    (frameCosts A B).Nonempty := sorry

theorem frameCosts_bddBelow (A B : H →L[ℂ] H) : BddBelow (frameCosts A B) := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, ψ, x, y, -, rfl⟩
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (c : ℝ) :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = c ^ 2 * frameError A B := sorry

/-- Labels may be taken in the numerical range bounds. **Not in the paper; needed to repair
(3.2)**, and also used in Step 1 of Proposition 5.1. -/
theorem exists_clipped_labels [CompleteSpace H] (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) :
    ∃ x' y' : Fin n → ℝ, (∀ ν, |x' ν| ≤ ‖A‖) ∧ (∀ ν, |y' ν| ≤ ‖B‖) ∧
      frameCost A B ψ x' y' ≤ frameCost A B ψ x y := sorry

end Frames

/-! ### The gap: the first inequality of (3.2) is false for arbitrary near-optimal frames -/

/-- A zero frame vector costs nothing, so its label is unconstrained. -/
theorem paper_3_2_false :
    ∃ (ψ : Fin 2 → ℂ) (x y : Fin 2 → ℝ), IsParsevalFrame ψ ∧
      frameCost (0 : ℂ →L[ℂ] ℂ) 0 ψ x y = 0 ∧
      ¬ ‖x‖ ≤ ‖(0 : ℂ →L[ℂ] ℂ)‖ + Real.sqrt (frameCost (0 : ℂ →L[ℂ] ℂ) 0 ψ x y) := by
  refine ⟨![1, 0], ![0, 7], 0, ?_, ?_, ?_⟩
  · intro u; simp [Fin.sum_univ_two, RCLike.inner_apply]
  · simp [frameCost, Fin.sum_univ_two]
  · have h0 : frameCost (0 : ℂ →L[ℂ] ℂ) 0 ![1, 0] ![0, 7] 0 = 0 := by
      simp [frameCost, Fin.sum_univ_two]
    rw [h0]; simp only [norm_zero, Real.sqrt_zero, add_zero, not_le]
    have := norm_le_pi_norm (![0, 7] : Fin 2 → ℝ) 1
    simp at this; linarith

/-! ## §2  Frame errors and intertwiners -/

section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The "special case" of Lemma 2.1(i), stated for any resolution `∑ Tₖ* Tₖ = 1`. -/
theorem frameError_le_of_resolution {κ : Type*} [Fintype κ]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (T : κ → H →L[ℂ] K) (hT : ∀ u, ∑ k, ‖T k u‖ ^ 2 = ‖u‖ ^ 2) (x y : κ → ℝ) :
    ENNReal.ofReal (frameError A B) ≤
      ∑ k, (hsNormSq (T k ∘L (A - (x k : ℂ) • 1)) + hsNormSq (T k ∘L (B - (y k : ℂ) • 1))) :=
  sorry

/-- Replaces the joint spectral measure: `Pₖ = φₖ(C + iD)`, with `φₖ²` a product of tent
functions on a δ-grid. -/
theorem exists_partition_of_unity (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (P k) ∧ Commute (P k) C ∧ Commute (P k) D) ∧
      (∑ k, P k * P k = 1) ∧
      (∀ u, ∑ k, ‖P k ((C - (x k : ℂ) • 1) u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ u, ∑ k, ‖P k ((D - (y k : ℂ) • 1) u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2) := sorry

/-- Lemma 2.1(i). -/
theorem frameError_le_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Lemma 2.1(ii). -/
theorem exists_intertwiner_of_frame (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    ∃ (J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (C D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      (∀ v ν, C v ν = x ν * v ν) ∧ (∀ v ν, D v ν = y ν * v ν) ∧
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
        hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y) := sorry

/-- Repaired (3.1)–(3.2): near-optimal data **with** `‖C‖ ≤ ‖A‖`, `‖D‖ ≤ ‖B‖`.
From `exists_clipped_labels` and `exists_intertwiner_of_frame`. -/
theorem exists_near_optimal_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (C D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      IsSelfAdjoint C ∧ IsSelfAdjoint D ∧ Commute C D ∧ ‖C‖ ≤ ‖A‖ ∧ ‖D‖ ≤ ‖B‖ ∧
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
        hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        ≤ ENNReal.ofReal (frameError A B + δ) := sorry

end Lemma21

/-! ## §3  Block diagonal operators -/

section Blocks
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

def blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ) (hT : ∀ j, ‖T j‖ ≤ C) : lp H 2 →L[ℂ] lp H 2 :=
  lp.mapCLM 2 T (K := max C 0) (le_max_right _ _) fun j => (hT j).trans (le_max_left _ _)

/-- `T ⊕ S` on the Hilbert direct sum. -/
def prodOp {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : G →L[ℂ] G) (S : K →L[ℂ] K) :
    WithLp 2 (G × K) →L[ℂ] WithLp 2 (G × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ G K).symm.toContinuousLinearMap ∘L
    T.prodMap S ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ G K).toContinuousLinearMap

/-- `[T*, T]`. -/
def selfComm {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : G →L[ℂ] G) : G →L[ℂ] G := adjoint T ∘L T - T ∘L adjoint T

/-- A choice of `K`, `S`, normal `M`, packaged so that it can be quantified over. -/
structure Dilation (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] where
  K : Type
  [normed : NormedAddCommGroup K]
  [inner : InnerProductSpace ℂ K]
  [complete : CompleteSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (G × K) →L[ℂ] WithLp 2 (G × K)
  normal : IsStarNormal M

attribute [instance] Dilation.normed Dilation.inner Dilation.complete

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- `‖T ⊕ S - M‖₂²` -/
def Dilation.err (T : G →L[ℂ] G) (X : Dilation G) : ℝ≥0∞ := hsNormSq (prodOp T X.S - X.M)

/-- `inf_{S,M} ‖T ⊕ S - M‖₂²` -/
def dilationError (T : G →L[ℂ] G) : ℝ≥0∞ := ⨅ X : Dilation G, X.err T

/-- The compression step of §3, (3.4) and "the additional properties", with no blocks. -/
theorem dilation_of_intertwiner (T : G →L[ℂ] G) {K₀ : Type} [NormedAddCommGroup K₀]
    [InnerProductSpace ℂ K₀] [CompleteSpace K₀] (J : G →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀)
    (hM : IsStarNormal M₀) :
    let F := M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T
    let F' := adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T
    ∃ X : Dilation G, X.err T ≤ hsNormSq F + hsNormSq F' ∧
      (hsNormSq F ≠ ∞ → hsNormSq F' ≠ ∞ → traceNorm (selfComm X.S) ≠ ∞) ∧
      (IsCompactOperator M₀ → IsCompactOperator X.S ∧ IsCompactOperator X.M) ∧
      (TopologicalSpace.SeparableSpace K₀ → TopologicalSpace.SeparableSpace X.K) := sorry

def blockOp (A B : ∀ j, H j →L[ℂ] H j) (j : ℕ) : H j →L[ℂ] H j := A j + Complex.I • B j

def totalError (A B : ∀ j, H j →L[ℂ] H j) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (frameError (A j) (B j))

theorem isCompactOperator_blockDiag_iff (T : ∀ j, H j →L[ℂ] H j) (C : ℝ) (hT : ∀ j, ‖T j‖ ≤ C) :
    IsCompactOperator (blockDiag T C hT) ↔
      Filter.Tendsto (fun j => ‖T j‖) Filter.atTop (nhds 0) := sorry

theorem traceNorm_selfComm_blockDiag_le (A B : ∀ j, H j →L[ℂ] H j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (C : ℝ) (hT : ∀ j, ‖blockOp A B j‖ ≤ C) :
    traceNorm (selfComm (blockDiag (blockOp A B) C hT)) ≤
      ∑' j, 2 * traceNorm (A j * B j - B j * A j) := sorry

variable (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
  (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ) (hT : ∀ j, ‖blockOp A B j‖ ≤ C)
include hA hB

/-- Theorem 1.1(a), lower bound. -/
theorem lower_bound (X : Dilation (lp H 2)) :
    totalError A B ≤ X.err (blockDiag (blockOp A B) C hT) := sorry

/-- Theorem 1.1(a), the construction of §3 (frames with clipped labels). -/
theorem upper_construction (hfin : totalError A B ≠ ∞) (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
    ∃ X : Dilation (lp H 2), TopologicalSpace.SeparableSpace X.K ∧
      X.err (blockDiag (blockOp A B) C hT) ≤ 2 * totalError A B + δ ∧
      traceNorm (selfComm X.S) ≠ ∞ ∧
      (IsCompactOperator (blockDiag (blockOp A B) C hT) →
        IsCompactOperator X.S ∧ IsCompactOperator X.M) := sorry

/-- (1.4) -/
theorem theorem_1_1a :
    totalError A B ≤ dilationError (blockDiag (blockOp A B) C hT) ∧
    dilationError (blockDiag (blockOp A B) C hT) ≤ 2 * totalError A B := by
  refine ⟨le_iInf fun X => lower_bound A B hA hB C hT X, ?_⟩
  by_cases hfin : totalError A B = ∞
  · simp [hfin]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨X, -, hX, -⟩ := upper_construction A B hA hB C hT hfin ε (by simpa using hε.ne')
  exact (iInf_le _ X).trans hX

/-- "In particular ..., in that case S can be chosen almost normal, and compact if T is." -/
theorem theorem_1_1a_iff :
    ((∃ X : Dilation (lp H 2), X.err (blockDiag (blockOp A B) C hT) ≠ ∞) ↔ totalError A B ≠ ∞) ∧
    (totalError A B ≠ ∞ → ∃ X : Dilation (lp H 2),
      X.err (blockDiag (blockOp A B) C hT) ≠ ∞ ∧ traceNorm (selfComm X.S) ≠ ∞ ∧
      (IsCompactOperator (blockDiag (blockOp A B) C hT) →
        IsCompactOperator X.S ∧ IsCompactOperator X.M)) := by
  have key : totalError A B ≠ ∞ → ∃ X : Dilation (lp H 2),
      X.err (blockDiag (blockOp A B) C hT) ≠ ∞ ∧ traceNorm (selfComm X.S) ≠ ∞ ∧
      (IsCompactOperator (blockDiag (blockOp A B) C hT) →
        IsCompactOperator X.S ∧ IsCompactOperator X.M) := fun hfin => by
    obtain ⟨X, -, h1, h2, h3⟩ := upper_construction A B hA hB C hT hfin 1 one_ne_zero
    refine ⟨X, ne_top_of_le_ne_top ?_ h1, h2, h3⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hfin, by norm_num⟩
  refine ⟨⟨fun ⟨X, hX⟩ => ?_, fun h => ?_⟩, key⟩
  · exact ne_top_of_le_ne_top hX (lower_bound A B hA hB C hT X)
  · obtain ⟨X, hX, -⟩ := key h; exact ⟨X, hX⟩

end Blocks

/-! ## §4  Signed shifts on the torus,  L = 8m -/

section Torus
variable (m : ℕ) [NeZero m]

abbrev Torus := ZMod (8 * m) × ZMod (8 * m)
abbrev HT := EuclideanSpace ℂ (Torus m)

/-- the sign `s(p,q)` -/
def sgn (z : Torus m) : ℂ := if z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 4 * m then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def shiftU : HT m →L[ℂ] HT m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun z => sgn m (z.1 - 1, z.2) * u (z.1 - 1, z.2)
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun c u => by ext; simp [mul_left_comm] }

/-- `V e_{p,q} = e_{p,q+1}` -/
def shiftV : HT m →L[ℂ] HT m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun z => u (z.1, z.2 - 1)
      map_add' := fun u v => by ext; simp
      map_smul' := fun c u => by ext; simp }

def opA : HT m →L[ℂ] HT m := (2 : ℂ)⁻¹ • (shiftU m + adjoint (shiftU m))
def opB : HT m →L[ℂ] HT m := (2 : ℂ)⁻¹ • (shiftV m + adjoint (shiftV m))

theorem shiftU_mem_unitary : shiftU m ∈ unitary (HT m →L[ℂ] HT m) := sorry
theorem shiftV_mem_unitary : shiftV m ∈ unitary (HT m →L[ℂ] HT m) := sorry
theorem opA_selfAdjoint : IsSelfAdjoint (opA m) := sorry
theorem opB_selfAdjoint : IsSelfAdjoint (opB m) := sorry
theorem norm_opA_le : ‖opA m‖ ≤ 1 := sorry
theorem norm_opB_le : ‖opB m‖ ≤ 1 := sorry

/-- Lemma 4.1 -/
theorem hsNormSq_comm_UV : hsNormSq (shiftU m * shiftV m - shiftV m * shiftU m) = 8 := sorry
theorem traceNorm_comm_AB : traceNorm (opA m * opB m - opB m * opA m) ≤ 4 := sorry

/-- Vertices of the loop `γ_r` in cyclic order, side length `n = 2r+1`. -/
def loopVertex (r : ℕ) (k : ZMod (4 * (2 * r + 1))) : Torus m :=
  let n : ℤ := 2 * r + 1
  let t : ℤ := k.val
  let p : ℤ × ℤ :=
    if t < n then (-r + t, -r)
    else if t < 2 * n then (r + 1, -r + (t - n))
    else if t < 3 * n then (r + 1 - (t - 2 * n), r + 1)
    else (-r, r + 1 - (t - 3 * n))
  (p.1, p.2)

theorem loopVertex_injective :
    Function.Injective fun a : Σ r : Fin m, ZMod (4 * (2 * (r : ℕ) + 1)) =>
      loopVertex m a.1 a.2 := sorry

/-- Phase `θ` of the edge from vertex `k-1` to vertex `k`. -/
def phase (ζ η : ℂ) (a b : Torus m) : ℂ :=
  if b = (a.1 + 1, a.2) then conj ζ * sgn m a
  else if a = (b.1 + 1, b.2) then ζ * sgn m b
  else if b = (a.1, a.2 + 1) then conj η
  else η

/-- The holonomy of each loop is `-1`. -/
theorem prod_phase_loop (r : ℕ) (hr : r < m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∏ k, phase m ζ η (loopVertex m r (k - 1)) (loopVertex m r k) = -1 := sorry

/-- Twisted Poincaré inequality on a cycle; the heart of Lemma 4.2, independent of the torus. -/
theorem cycle_poincare (ℓ : ℕ) [NeZero ℓ] (θ v : ZMod ℓ → ℂ) (hθ : ∀ k, ‖θ k‖ = 1)
    (hprod : ∏ k, θ k = -1) :
    4 / (ℓ : ℝ) ^ 2 * ∑ k, ‖v k‖ ^ 2 ≤ ∑ k, ‖v k - θ k * v (k - 1)‖ ^ 2 := sorry

/-- Diagonal of `W_L` (4.2). -/
def weight (z : Torus m) : ℝ :=
  ∑ r ∈ Finset.range m,
    if ∃ k, loopVertex m r k = z then 4 / ((4 * (2 * r + 1) : ℕ) : ℝ) ^ 2 else 0

def opW : HT m →L[ℂ] HT m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun z => (weight m z : ℂ) * u z
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun c u => by ext; simp [mul_left_comm] }

/-- (4.3) -/
theorem log_le_sum_weight : (1 / 2) * Real.log (2 * m + 1) ≤ ∑ z, weight m z := sorry

/-- Lemma 4.2 -/
theorem weight_le_shift_defect (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HT m) :
    ∑ z, weight m z * ‖u z‖ ^ 2 ≤
      ‖shiftU m u - ζ • u‖ ^ 2 + ‖shiftV m u - η • u‖ ^ 2 := sorry

end Torus

/-! ## §5  Logarithmic growth -/

/-- A concrete choice of the paper's `f`. -/
def bump (z : ℂ) : ℂ := (Real.smoothTransition (z.im - 1 / 2) : ℂ)

def bumpCoeff (k : ℤ) : ℂ := AddCircle.fourierCoeff (T := 1) (fun t => bump (AddCircle.fourier 1 t)) k

theorem summable_mul_bumpCoeff : Summable fun k : ℤ => |(k : ℝ)| * ‖bumpCoeff k‖ := sorry

/-- `N_f` -/
def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖bumpCoeff k‖

/-- `g₀ = ∫ |f|²` -/
def g0 : ℝ := ∫ t : AddCircle (1 : ℝ), ‖bump (AddCircle.fourier 1 t)‖ ^ 2 ∂AddCircle.haarAddCircle

theorem g0_pos : 0 < g0 := sorry

section Step
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Step 1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError (A B Y : H →L[ℂ] H)
    (hY : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := sorry

/-- Step 2 -/
theorem hsNormSq_comm_bump (X R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsNormSq (X * cfc bump R - cfc bump R * X) ≤
      ENNReal.ofReal (Nf ^ 2) * hsNormSq (X * R - R * X) := sorry

/-- Step 1: scalar inequality transported by the functional calculus. -/
theorem norm_sub_cfc_bump_le (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζim : 0 ≤ ζ.im) (v : H) :
    ‖U (cfc bump U v) - ζ • cfc bump U v‖ ≤
      4 * ‖(2 : ℂ)⁻¹ • (U + adjoint U) v - (ζ.re : ℂ) • v‖ := sorry

end Step

variable (m : ℕ) [NeZero m]

def opF : HT m →L[ℂ] HT m := cfc bump (shiftU m) * cfc bump (shiftV m)
def opK1 : HT m →L[ℂ] HT m := opA m * cfc bump (shiftV m) - cfc bump (shiftV m) * opA m
def opK2 : HT m →L[ℂ] HT m :=
  (shiftV m * cfc bump (shiftU m) - cfc bump (shiftU m) * shiftV m) * cfc bump (shiftV m)

/-- (5.2) -/
def testY : HT m →L[ℂ] HT m :=
  (32 : ℂ)⁻¹ • (adjoint (opF m) * opW m * opF m) - adjoint (opK1 m) * opK1 m
    - (16 : ℂ)⁻¹ • (adjoint (opK2 m) * opK2 m)

theorem testY_le (u : HT m) (x y : ℝ) :
    (⟪u, testY m u⟫_ℂ).re ≤
      ‖opA m u - (x : ℂ) • u‖ ^ 2 + ‖opB m u - (y : ℂ) • u‖ ^ 2 := sorry

/-- Step 3 -/
theorem diag_lower_bound : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ z : Torus m,
    g0 ^ 2 / 4 ≤ ‖adjoint (opF m) (EuclideanSpace.single z 1)‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (opA m) (opB m) := sorry

/-! ## §6  The compact example (assembled from the statements above) -/

def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)
def size (j : ℕ) : ℕ := 2 ^ 8 ^ (j + 1)
instance (j : ℕ) : NeZero (size j) := ⟨pow_ne_zero _ two_ne_zero⟩

abbrev HEx (j : ℕ) := HT (size j)
def exA (j : ℕ) : HEx j →L[ℂ] HEx j := (lam j : ℂ) • opA (size j)
def exB (j : ℕ) : HEx j →L[ℂ] HEx j := (lam j : ℂ) • opB (size j)

theorem exA_sa (j : ℕ) : IsSelfAdjoint (exA j) := by
  have : IsSelfAdjoint (lam j : ℂ) := Complex.conj_ofReal _
  exact this.smul (opA_selfAdjoint _)
theorem exB_sa (j : ℕ) : IsSelfAdjoint (exB j) := by
  have : IsSelfAdjoint (lam j : ℂ) := Complex.conj_ofReal _
  exact this.smul (opB_selfAdjoint _)

theorem norm_ex_le (j : ℕ) : ‖blockOp exA exB j‖ ≤ 2 * lam j := by
  have hl : ‖(lam j : ℂ)‖ = lam j := by
    rw [Complex.norm_real, Real.norm_of_nonneg]; unfold lam; positivity
  have h0 : 0 ≤ lam j := by unfold lam; positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, exA, exB, norm_smul, norm_smul, hl, two_mul]
  gcongr
  · exact mul_le_of_le_one_right h0 (norm_opA_le _)
  · exact mul_le_of_le_one_right h0 (norm_opB_le _)

theorem norm_ex_le_one (j : ℕ) : ‖blockOp exA exB j‖ ≤ 1 := by
  refine (norm_ex_le j).trans ?_
  have : lam j ≤ 1 / 2 := by
    unfold lam
    exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero j)
  linarith

def exT : lp HEx 2 →L[ℂ] lp HEx 2 := blockDiag (blockOp exA exB) 1 norm_ex_le_one

theorem exT_compact : IsCompactOperator exT := by
  refine (isCompactOperator_blockDiag_iff _ _ _).2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) norm_ex_le ?_
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
  simpa [lam, Function.comp_def] using h.const_mul 2

theorem exT_almostNormal : traceNorm (selfComm exT) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_
    (traceNorm_selfComm_blockDiag_le exA exB exA_sa exB_sa 1 norm_ex_le_one)
  have hb : ∀ j, 2 * traceNorm (exA j * exB j - exB j * exA j) ≤ 8 * (4⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    have hs : exA j * exB j - exB j * exA j = ((lam j : ℂ) ^ 2) •
        (opA (size j) * opB (size j) - opB (size j) * opA (size j)) := by
      simp only [exA, exB, smul_mul_smul_comm, smul_sub, sq]
    have htn : ∀ (c : ℂ) (X : HEx j →L[ℂ] HEx j), traceNorm (c • X) = ‖c‖ₑ * traceNorm X := by
      intro c X
      simp only [traceNorm, ENNReal.mul_iSup, _root_.smul_apply, inner_smul_right,
        eNorm_mul, Finset.mul_sum]
    have hl : ‖(lam j : ℂ) ^ 2‖ₑ ≤ (4⁻¹ : ℝ≥0∞) ^ j := by
      have : ‖(lam j : ℂ)‖ₑ = (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
        have h2 : ‖(lam j : ℂ)‖ = (1 / 2) ^ (j + 1) := by simp [lam]
        rw [← ofReal_norm, h2, ENNReal.ofReal_pow (by norm_num),
          one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [eNorm_pow, this, ← pow_mul, mul_comm, pow_mul]
      have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 = 4⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
      rw [h4]
      exact pow_le_pow_of_le_one (by simp) (by simp) j.le_succ
    rw [hs, htn]
    calc 2 * (‖(lam j : ℂ) ^ 2‖ₑ *
            traceNorm (opA (size j) * opB (size j) - opB (size j) * opA (size j)))
        ≤ 2 * ((4⁻¹ : ℝ≥0∞) ^ j * 4) := by gcongr; exact traceNorm_comm_AB _
      _ = 8 * (4⁻¹ : ℝ≥0∞) ^ j := by ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 ?_)
  exact (tsub_pos_of_lt (by norm_num)).ne'

theorem exT_totalError : totalError exA exB = ∞ := by
  obtain ⟨c, hc, C₀, h⟩ := prop_5_1
  by_contra hne
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 h0 1 one_pos
  have hbig : Filter.Tendsto (fun j : ℕ => c * Real.log 2 * 2 ^ (j + 1)) Filter.atTop
      Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos hc (Real.log_pos one_lt_two))
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨j, hj, hjN⟩ := ((hbig.eventually_gt_atTop (1 + |C₀|)).and
    (Filter.eventually_ge_atTop N)).exists
  have hd : 1 < frameError (exA j) (exB j) := by
    rw [exA, exB, frameError_smul]
    have hlog : (8:ℝ) ^ (j + 1) * Real.log 2 ≤ Real.log (8 * (size j : ℝ)) := by
      have : (size j : ℝ) = 2 ^ 8 ^ (j + 1) := by simp [size]
      rw [this, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
    have hl2 : lam j ^ 2 = (1/4) ^ (j + 1) := by
      rw [lam, ← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : (1/4 : ℝ) ^ (j+1) * 8 ^ (j+1) = 2 ^ (j+1) := by rw [← mul_pow]; norm_num
    have h4 : (1/4 : ℝ) ^ (j+1) * C₀ ≤ |C₀| := by
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans ?_
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    calc (1:ℝ) < c * Real.log 2 * 2 ^ (j + 1) - |C₀| := by linarith
      _ ≤ (1/4) ^ (j+1) * (c * ((8:ℝ) ^ (j + 1) * Real.log 2) - C₀) := by
          have : (1/4 : ℝ) ^ (j+1) * (c * ((8:ℝ) ^ (j + 1) * Real.log 2) - C₀)
              = c * Real.log 2 * 2 ^ (j+1) - (1/4) ^ (j+1) * C₀ := by rw [← h8]; ring
          rw [this]; linarith
      _ ≤ lam j ^ 2 * frameError (opA (size j)) (opB (size j)) := by
          rw [hl2]; gcongr
          exact le_trans (by gcongr) (h (size j))
  have := hN j hjN
  rw [ENNReal.ofReal_le_one] at this
  linarith

/-- Theorem 1.1(b) -/
theorem theorem_1_1b :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (T : G →L[ℂ] G), IsCompactOperator T ∧ traceNorm (selfComm T) ≠ ∞ ∧
        ∀ X : Dilation G, X.err T = ∞ := by
  refine ⟨lp HEx 2, inferInstance, inferInstance, inferInstance, exT, exT_compact,
    exT_almostNormal, fun X => top_unique ?_⟩
  rw [← exT_totalError]
  exact lower_bound exA exB exA_sa exB_sa 1 norm_ex_le_one X

end NormalDilation

#print axioms NormalDilation.paper_3_2_false
#print axioms NormalDilation.theorem_1_1a
#print axioms NormalDilation.theorem_1_1b
