/-
  Formalisation skeleton for Theorem 1.1 of
  "Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class".

  Every `sorry` is a proof obligation listed in PLAN.md.  No `axiom` is declared.
  Convention: Mathlib's `⟪x, y⟫_ℂ` is conjugate-linear in `x`, so the paper's ⟨u, ψ⟩ is `⟪ψ, u⟫_ℂ`.
-/
import Mathlib

open scoped ENNReal InnerProductSpace ComplexConjugate
open ContinuousLinearMap Complex Filter Topology

noncomputable section

namespace NormalDilation

/-! ## §0  Operator ideals (not in Mathlib): basis-free definitions with values in `ℝ≥0∞` -/

section Ideals
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `‖X‖₂²`; equal to `⊤` iff `X` is not Hilbert–Schmidt. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- `‖X‖₁`; equal to `⊤` iff `X` is not trace class. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := by sorry

theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (adjoint X) = hsSq X := by sorry

theorem hsSq_comp_le (Y : F →L[ℂ] G) (X : E →L[ℂ] F) : hsSq (Y ∘L X) ≤ ‖Y‖ₑ ^ 2 * hsSq X := by
  sorry

theorem hsSq_comp_le' [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (Y : F →L[ℂ] G) (X : E →L[ℂ] F) : hsSq (Y ∘L X) ≤ hsSq Y * ‖X‖ₑ ^ 2 := by sorry

/-- Parallelogram law. -/
theorem hsSq_add_add_hsSq_sub (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := by sorry

/-- Orthogonal domains: the Hilbert–Schmidt mass on the pieces is at most the total. -/
theorem tsum_hsSq_comp_le {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] (J : ∀ i, H i →ₗᵢ[ℂ] E)
    (hJ : OrthogonalFamily ℂ H J) (X : E →L[ℂ] F) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X := by sorry

theorem traceNorm_adjoint_comp_le [CompleteSpace F] [CompleteSpace G]
    (Y : G →L[ℂ] F) (X : E →L[ℂ] F) :
    traceNorm (adjoint Y ∘L X) ^ 2 ≤ hsSq X * hsSq Y := by sorry

theorem traceNorm_add_le (X Y : E →L[ℂ] F) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  sorry

end Ideals

section Ops
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def comm (X Y : H →L[ℂ] H) : H →L[ℂ] H := X * Y - Y * X
def reOp (T : H →L[ℂ] H) : H →L[ℂ] H := (2 : ℂ)⁻¹ • (T + adjoint T)
def imOp (T : H →L[ℂ] H) : H →L[ℂ] H := (2 * I)⁻¹ • (T - adjoint T)
def selfComm (T : H →L[ℂ] H) : H →L[ℂ] H := adjoint T * T - T * adjoint T
def IsAlmostNormal (T : H →L[ℂ] H) : Prop := traceNorm (selfComm T) ≠ ⊤

theorem hsSq_re_add_im (X : H →L[ℂ] H) : hsSq (reOp X) + hsSq (imOp X) = hsSq X := by sorry

/-- `T ⊕ S` on the Hilbert direct sum. -/
def opSum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm : H × K →L[ℂ] WithLp 2 (H × K)) ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K : WithLp 2 (H × K) →L[ℂ] H × K)

end Ops

/-! ## The objects quantified over in Theorem 1.1 -/

universe u v

/-- A choice of `K`, `S` bounded on `K`, and a bounded normal `M` on `H ⊕ K`. -/
structure Extension (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  K : Type v
  [normed : NormedAddCommGroup K]
  [inner : InnerProductSpace ℂ K]
  [complete : CompleteSpace K]
  [separable : TopologicalSpace.SeparableSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Extension.normed Extension.inner Extension.complete Extension.separable

section Defect
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `‖T ⊕ S − M‖₂²`. -/
def Extension.error (X : Extension.{u, v} H) (T : H →L[ℂ] H) : ℝ≥0∞ := hsSq (opSum T X.S - X.M)

/-- `inf_{S,M} ‖T ⊕ S − M‖₂²`. -/
def dilationDefect (T : H →L[ℂ] H) : ℝ≥0∞ := ⨅ X : Extension.{u, v} H, X.error T

end Defect

/-! ## The frame error (1.2) -/

section Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def IsParseval {n : ℕ} (ψ : Fin n → E) : Prop := ∀ u : E, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost (A B : E →L[ℂ] E) {n : ℕ} (ψ : Fin n → E) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- `d(A,B)`. -/
def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → E) (_ : IsParseval ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ENNReal.ofReal (frameCost A B ψ x y)

theorem frameError_ne_top [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) : frameError A B ≠ ⊤ := by
  sorry

/-- (1.3). Finite dimension is needed: for `r = 0` and `d = ⊤` it would fail. -/
theorem frameError_smul [FiniteDimensional ℂ E] (r : ℝ) (A B : E →L[ℂ] E) :
    frameError ((r : ℂ) • A) ((r : ℂ) • B) = ENNReal.ofReal (r ^ 2) * frameError A B := by sorry

end Frame

/-! ## §2  Frame errors and intertwiners (Lemma 2.1) -/

section Lemma21
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `u ↦ (⟨u, ψ_ν⟩)_ν`. -/
def analysis {n : ℕ} (ψ : Fin n → E) : E →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℂ).symm : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
    ContinuousLinearMap.pi (fun ν => innerSL ℂ (ψ ν))

def diagOp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal x)

theorem norm_analysis {n : ℕ} {ψ : Fin n → E} (h : IsParseval ψ) (u : E) :
    ‖analysis ψ u‖ = ‖u‖ := by sorry

/-- Lemma 2.1(ii). -/
theorem lemma_2_1_ii {n : ℕ} {ψ : Fin n → E} (h : IsParseval ψ) (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (x y : Fin n → ℝ) :
    hsSq (diagOp (fun ν => (x ν : ℂ)) ∘L analysis ψ - analysis ψ ∘L A) +
      hsSq (diagOp (fun ν => (y ν : ℂ)) ∘L analysis ψ - analysis ψ ∘L B) =
    ENNReal.ofReal (frameCost A B ψ x y) := by sorry

/-- Replaces the joint spectral measure of the paper: a finite "square partition of unity". -/
theorem exists_sq_partition (s : Set ℂ) (hs : IsCompact s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (φ : Fin n → C(ℂ, ℝ)) (z : Fin n → ℂ),
      (∀ w ∈ s, ∑ k, φ k w ^ 2 = 1) ∧ ∀ k, ∀ w ∈ s, φ k w ≠ 0 → ‖w - z k‖ ≤ δ := by sorry

/-- Lemma 2.1(i). -/
theorem lemma_2_1_i (J : E →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    frameError A B ≤ hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by sorry

/-- Near-optimal frames may be chosen with labels bounded by the norms (display (3.2)). -/
theorem exists_frame_clipped (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParseval ψ ∧
      (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) ∧
      ENNReal.ofReal (frameCost A B ψ x y) ≤ frameError A B + ε := by sorry

end Lemma21

/-! ## §3  Block diagonal operators and Theorem 1.1(a) -/

/-- The abstract heart of the upper bound and of the "additional properties". -/
theorem compression
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K₀ : Type v} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [TopologicalSpace.SeparableSpace K₀]
    (J : H →ₗᵢ[ℂ] K₀) (T : H →L[ℂ] H) (M₀ : K₀ →L[ℂ] K₀) (hM : IsStarNormal M₀) :
    let a := hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
    let b := hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T)
    ∃ X : Extension.{u, v} H, X.error T ≤ a + b ∧
      (a + b ≠ ⊤ → IsAlmostNormal X.S) ∧
      (IsCompactOperator M₀ → IsCompactOperator X.S ∧ IsCompactOperator X.M) := by sorry

def UniformlyBounded {E F : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℂ (F j)] (X : ∀ j, E j →L[ℂ] F j) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖X j‖ ≤ C

section BlockDiag
variable {E F : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]

open Classical in
/-- `⊕_j X_j` (junk value `0` if the family is unbounded). -/
def blockDiag (X : ∀ j, E j →L[ℂ] F j) : lp E 2 →L[ℂ] lp F 2 :=
  if h : UniformlyBounded X then lp.mapCLM 2 X h.choose_spec.1 h.choose_spec.2 else 0

/-- Isometric inclusion of the `j`-th block into `(⊕ E_j) ⊕ K`. -/
def blockIncl (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (j : ℕ) :
    E j →ₗᵢ[ℂ] WithLp 2 (lp E 2 × K) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (lp E 2 × K)).symm.toLinearMap ∘ₗ
    LinearMap.inl ℂ (lp E 2) K ∘ₗ (lp.singleContinuousLinearMap ℂ E 2 j).toLinearMap
  norm_map' := by sorry

theorem orthogonal_blockIncl (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    OrthogonalFamily ℂ E (blockIncl (E := E) K) := by sorry

theorem isCompactOperator_blockDiag [∀ j, FiniteDimensional ℂ (E j)] (X : ∀ j, E j →L[ℂ] E j)
    (h : Tendsto (fun j => ‖X j‖) atTop (𝓝 0)) : IsCompactOperator (blockDiag X) := by sorry

theorem traceNorm_blockDiag_le (X : ∀ j, E j →L[ℂ] F j) (h : UniformlyBounded X) :
    traceNorm (blockDiag X) ≤ ∑' j, traceNorm (X j) := by sorry

theorem selfComm_blockDiag [∀ j, CompleteSpace (E j)] (X : ∀ j, E j →L[ℂ] E j)
    (h : UniformlyBounded X) : selfComm (blockDiag X) = blockDiag (fun j => selfComm (X j)) := by
  sorry

end BlockDiag

section PartA
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, FiniteDimensional ℂ (E j)] [∀ j, CompleteSpace (E j)]

instance : TopologicalSpace.SeparableSpace (lp E 2) := by sorry

/-- `T = ⊕ (A_j + i B_j)`. -/
def blockOp (A B : ∀ j, E j →L[ℂ] E j) : lp E 2 →L[ℂ] lp E 2 :=
  blockDiag (fun j => A j + I • B j)

/-- The real and imaginary parts of `T ⊕ S` restrict to `A_j`, `B_j` on block `j`. -/
theorem reOp_imOp_opSum_blockIncl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hT : UniformlyBounded fun j => A j + I • B j)
    (S : K →L[ℂ] K) (j : ℕ) :
    reOp (opSum (blockOp A B) S) ∘L (blockIncl K j).toContinuousLinearMap
        = (blockIncl K j).toContinuousLinearMap ∘L A j ∧
    imOp (opSum (blockOp A B) S) ∘L (blockIncl K j).toContinuousLinearMap
        = (blockIncl K j).toContinuousLinearMap ∘L B j := by sorry

theorem isSelfAdjoint_reOp_imOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsStarNormal M) :
    IsSelfAdjoint (reOp M) ∧ IsSelfAdjoint (imOp M) ∧ Commute (reOp M) (imOp M) ∧
      M = reOp M + I • imOp M := by sorry

theorem reOp_imOp_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X Y : H →L[ℂ] H) :
    reOp (X - Y) = reOp X - reOp Y ∧ imOp (X - Y) = imOp X - imOp Y := by sorry

/-- Lower bound in (1.4), for `K` in any universe. -/
theorem lower_bound (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hT : UniformlyBounded fun j => A j + I • B j)
    (X : Extension.{0, v} (lp E 2)) :
    ∑' j, frameError (A j) (B j) ≤ X.error (blockOp A B) := by
  set Err := opSum (blockOp A B) X.S - X.M with hErr
  obtain ⟨hC, hD, hCD, -⟩ := isSelfAdjoint_reOp_imOp X.M X.normal
  have key : ∀ j, frameError (A j) (B j) ≤
      hsSq (reOp Err ∘L (blockIncl X.K j).toContinuousLinearMap) +
      hsSq (imOp Err ∘L (blockIncl X.K j).toContinuousLinearMap) := by
    intro j
    obtain ⟨h1, h2⟩ := reOp_imOp_opSum_blockIncl A B hA hB hT X.S j
    refine (lemma_2_1_i (blockIncl X.K j) _ _ hC hD hCD _ _ (hA j) (hB j)).trans_eq ?_
    have neg : ∀ Y : E j →L[ℂ] WithLp 2 (lp E 2 × X.K), hsSq (-Y) = hsSq Y := fun Y => by simp [hsSq]
    have swap : ∀ Y Z : E j →L[ℂ] WithLp 2 (lp E 2 × X.K), hsSq (Y - Z) = hsSq (Z - Y) :=
      fun Y Z => by rw [← neg, neg_sub]
    obtain ⟨s1, s2⟩ := reOp_imOp_sub (opSum (blockOp A B) X.S) X.M
    rw [hErr, s1, s2, sub_comp, sub_comp, h1, h2]
    exact congrArg₂ (· + ·) (swap _ _) (swap _ _)
  calc ∑' j, frameError (A j) (B j)
      ≤ ∑' j, (hsSq (reOp Err ∘L (blockIncl X.K j).toContinuousLinearMap) +
          hsSq (imOp Err ∘L (blockIncl X.K j).toContinuousLinearMap)) := _root_.tsum_le_tsum key
    _ ≤ hsSq (reOp Err) + hsSq (imOp Err) := by
        rw [_root_.tsum_add]
        exact add_le_add (tsum_hsSq_comp_le _ (orthogonal_blockIncl _) _)
          (tsum_hsSq_comp_le _ (orthogonal_blockIncl _) _)
    _ = X.error (blockOp A B) := hsSq_re_add_im _

/-- Direct sum of the analysis maps of clipped near-optimal frames ((3.1)–(3.3)). -/
theorem exists_block_intertwiner (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hT : UniformlyBounded fun j => A j + I • B j)
    (hfin : ∑' j, frameError (A j) (B j) ≠ ⊤) (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
    ∃ (n : ℕ → ℕ) (J : lp E 2 →ₗᵢ[ℂ] lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2)
      (M₀ : lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2 →L[ℂ]
              lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2), IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L blockOp A B) +
        hsSq (adjoint M₀ ∘L J.toContinuousLinearMap -
                J.toContinuousLinearMap ∘L adjoint (blockOp A B))
        ≤ 2 * ∑' j, frameError (A j) (B j) + δ ∧
      (IsCompactOperator (blockOp A B) → IsCompactOperator M₀) := by sorry

/-- Upper bound in (1.4) together with all the additional properties, simultaneously. -/
theorem exists_extension (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hT : UniformlyBounded fun j => A j + I • B j)
    (hfin : ∑' j, frameError (A j) (B j) ≠ ⊤) (δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤) :
    ∃ X : Extension.{0, 0} (lp E 2),
      X.error (blockOp A B) ≤ 2 * ∑' j, frameError (A j) (B j) + δ ∧
      IsAlmostNormal X.S ∧
      (IsCompactOperator (blockOp A B) → IsCompactOperator X.S ∧ IsCompactOperator X.M) := by
  obtain ⟨n, J, M₀, hM, hle, hcpt⟩ := exists_block_intertwiner A B hA hB hT hfin δ hδ
  obtain ⟨X, h1, h2, h3⟩ := compression J (blockOp A B) M₀ hM
  refine ⟨X, h1.trans hle, h2 ?_, fun hc => h3 (hcpt hc)⟩
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hfin, hδ'⟩) hle

/-- **Theorem 1.1(a)**, inequality (1.4). -/
theorem theorem_1_1a (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hT : UniformlyBounded fun j => A j + I • B j) :
    ∑' j, frameError (A j) (B j) ≤ dilationDefect.{0, 0} (blockOp A B) ∧
    dilationDefect.{0, 0} (blockOp A B) ≤ 2 * ∑' j, frameError (A j) (B j) := by
  refine ⟨le_iInf fun X => lower_bound A B hA hB hT X, ?_⟩
  by_cases hfin : ∑' j, frameError (A j) (B j) = ⊤
  · simp [hfin, ENNReal.mul_top]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨X, hX, -⟩ := exists_extension A B hA hB hT hfin δ
    (by exact_mod_cast hδ.ne') ENNReal.coe_ne_top
  exact (iInf_le _ X).trans hX

/-- **Theorem 1.1(a)**, the summability criterion. -/
theorem theorem_1_1a_iff (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hT : UniformlyBounded fun j => A j + I • B j) :
    (∃ X : Extension.{0, 0} (lp E 2), X.error (blockOp A B) ≠ ⊤) ↔
      ∑' j, frameError (A j) (B j) ≠ ⊤ := by
  constructor
  · rintro ⟨X, hX⟩
    exact ne_top_of_le_ne_top hX (lower_bound A B hA hB hT X)
  · intro hfin
    obtain ⟨X, hX, -⟩ := exists_extension A B hA hB hT hfin 1 one_ne_zero ENNReal.one_ne_top
    exact ⟨X, ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hfin, ENNReal.one_ne_top⟩) hX⟩

end PartA

/-! ## §4  Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Vtx := ZMod L × ZMod L
abbrev TorusSpace := EuclideanSpace ℂ (Vtx L)

/-- `s(p,q)` -/
def sgn (p q : ZMod L) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- Weighted permutation operator `(W u)(a) = w(a) · u(σ a)`. -/
def weightedPerm (w : Vtx L → ℂ) (σ : Vtx L → Vtx L) : TorusSpace L →L[ℂ] TorusSpace L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun a => w a * u (σ a))
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun c u => by ext; simp [mul_left_comm] }

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def Uop : TorusSpace L →L[ℂ] TorusSpace L :=
  weightedPerm L (fun a => sgn L (a.1 - 1) a.2) (fun a => (a.1 - 1, a.2))
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vop : TorusSpace L →L[ℂ] TorusSpace L :=
  weightedPerm L (fun _ => 1) (fun a => (a.1, a.2 - 1))

def AL : TorusSpace L →L[ℂ] TorusSpace L := reOp (Uop L)
def BL : TorusSpace L →L[ℂ] TorusSpace L := reOp (Vop L)

theorem Uop_mem_unitary : Uop L ∈ unitary (TorusSpace L →L[ℂ] TorusSpace L) := by sorry
theorem Vop_mem_unitary : Vop L ∈ unitary (TorusSpace L →L[ℂ] TorusSpace L) := by sorry

def Uu : unitary (TorusSpace L →L[ℂ] TorusSpace L) := ⟨Uop L, Uop_mem_unitary L⟩
def Vu : unitary (TorusSpace L →L[ℂ] TorusSpace L) := ⟨Vop L, Vop_mem_unitary L⟩

end Torus

/-- Lemma 4.1, first part. -/
theorem lemma_4_1_hs (m : ℕ) [NeZero m] : hsSq (comm (Uop (8 * m)) (Vop (8 * m))) = 8 := by sorry

/-- Lemma 4.1, second part. -/
theorem lemma_4_1_trace (m : ℕ) [NeZero m] :
    traceNorm (comm (AL (8 * m)) (BL (8 * m))) ≤ 4 := by sorry

theorem hsSq_comm_AL_V (m : ℕ) [NeZero m] :
    hsSq (comm (AL (8 * m)) (Vop (8 * m))) ≤ 8 := by sorry

/-- The combinatorial core of Lemma 4.2: a cycle with holonomy `-1` has a spectral gap. -/
theorem cycle_poincare (n : ℕ) [NeZero n] (θ v : ZMod n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) :
    4 * ∑ i, ‖v i‖ ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2 := by sorry

/-- `k`-th vertex (`0 ≤ k < 4(2r+1)`) of the boundary of `[-r, r+1]²`, counterclockwise. -/
def loopVertex (L r k : ℕ) : Vtx L :=
  let n : ℤ := 2 * r + 1
  let i : ℤ := (k : ℤ) % n
  let p : ℤ × ℤ :=
    if (k : ℤ) < n then (-r + i, -r)
    else if (k : ℤ) < 2 * n then (r + 1, -r + i)
    else if (k : ℤ) < 3 * n then (r + 1 - i, r + 1)
    else (-r, r + 1 - i)
  (p.1, p.2)

def loopSet (L r : ℕ) : Finset (Vtx L) := (Finset.range (4 * (2 * r + 1))).image (loopVertex L r)

theorem card_loopSet (m r : ℕ) [NeZero m] (hr : r < m) :
    (loopSet (8 * m) r).card = 4 * (2 * r + 1) := by sorry

theorem disjoint_loopSet (m r r' : ℕ) [NeZero m] (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loopSet (8 * m) r) (loopSet (8 * m) r') := by sorry

/-- The diagonal of `W_L = ∑_r 4 ℓ_r⁻² P_r`. -/
def loopWeight (m : ℕ) (a : Vtx (8 * m)) : ℝ :=
  ∑ r ∈ Finset.range m, if a ∈ loopSet (8 * m) r then 4 / (4 * (2 * r + 1) : ℝ) ^ 2 else 0

def WL (m : ℕ) [NeZero m] : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  weightedPerm (8 * m) (fun a => (loopWeight m a : ℂ)) id

/-- (4.3) -/
theorem sum_loopWeight_ge (m : ℕ) [NeZero m] :
    Real.log (2 * m + 1) / 2 ≤ ∑ a, loopWeight m a := by sorry

/-- Lemma 4.2. -/
theorem lemma_4_2 (m : ℕ) [NeZero m] (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : TorusSpace (8 * m)) :
    (⟪u, WL m u⟫_ℂ).re ≤ ‖Uop (8 * m) u - ζ • u‖ ^ 2 + ‖Vop (8 * m) u - η • u‖ ^ 2 := by sorry

/-! ## §5  Logarithmic growth (Proposition 5.1) -/

/-- Step 1, first half: a test operator bounds `d` from below. -/
theorem trace_le_frameError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E)
    (hY : ∀ (u : E) (x y : ℝ),
      (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B := by sorry

/-- The cut-off `f`. It is `C³` on the circle, which is all the proof needs
    (the paper takes `C^∞`). It vanishes unless `Im z > 1/2`. -/
def cutoff (z : ℂ) : ℂ := (((max (z.im - 1 / 2) 0) ^ 4 : ℝ) : ℂ)

/-- Fourier coefficients of a function restricted to the unit circle. -/
def fcoeff (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeff (fun t : AddCircle (1 : ℝ) => g (AddCircle.toCircle t)) k

def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖fcoeff cutoff k‖
def g₀ : ℝ := (fcoeff (fun z => cutoff z ^ 2) 0).re

theorem summable_fcoeff_cutoff : Summable (fun k : ℤ => |(k : ℝ)| * ‖fcoeff cutoff k‖) := by sorry
theorem summable_fcoeff_cutoff_sq :
    Summable (fun k : ℤ => ‖fcoeff (fun z => cutoff z ^ 2) k‖) := by sorry
theorem g₀_pos : 0 < g₀ := by sorry

section CFC
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasSum_cfc_unitary (g : ℂ → ℂ) (hg : Continuous g) (hs : Summable (fcoeff g))
    (R : unitary (H →L[ℂ] H)) :
    HasSum (fun k : ℤ => fcoeff g k • ((R ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
      (cfc g (R : H →L[ℂ] H)) := by sorry

theorem norm_cfc_cutoff_le (R : unitary (H →L[ℂ] H)) : ‖cfc cutoff (R : H →L[ℂ] H)‖ ≤ 1 := by
  sorry

/-- `‖(R − ζ) f(R) v‖ ≤ 4 ‖(Re R − x) v‖`, where `ζ = x + i √(1 − x²)`. -/
theorem cutoff_resolvent_bound (R : unitary (H →L[ℂ] H)) (x : ℝ) (hx : |x| ≤ 1) (v : H) :
    let ζ : ℂ := x + Real.sqrt (1 - x ^ 2) * I
    ‖(R : H →L[ℂ] H) (cfc cutoff (R : H →L[ℂ] H) v) - ζ • cfc cutoff (R : H →L[ℂ] H) v‖
      ≤ 4 * ‖reOp (R : H →L[ℂ] H) v - (x : ℂ) • v‖ := by sorry

/-- Step 2. -/
theorem hsSq_comm_cfc_cutoff_le (X : H →L[ℂ] H) (R : unitary (H →L[ℂ] H)) :
    hsSq (comm X (cfc cutoff (R : H →L[ℂ] H)))
      ≤ ENNReal.ofReal (Nf ^ 2) * hsSq (comm X (R : H →L[ℂ] H)) := by sorry

end CFC

section TestOp
variable (m : ℕ) [NeZero m]

def fU : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) := cfc cutoff (Uop (8 * m))
def fV : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) := cfc cutoff (Vop (8 * m))
def Fop := fU m * fV m
def K1 := comm (AL (8 * m)) (fV m)
def K2 := comm (Vop (8 * m)) (fU m) * fV m

/-- (5.2) -/
def testOp : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  (32 : ℂ)⁻¹ • (adjoint (Fop m) * WL m * Fop m)
    - adjoint (K1 m) * K1 m - (16 : ℂ)⁻¹ • (adjoint (K2 m) * K2 m)

/-- Step 1, second half: (5.1) holds for `testOp`. -/
theorem testOp_le (u : TorusSpace (8 * m)) (x y : ℝ) :
    (⟪u, testOp m u⟫_ℂ).re ≤
      ‖AL (8 * m) u - (x : ℂ) • u‖ ^ 2 + ‖BL (8 * m) u - (y : ℂ) • u‖ ^ 2 := by sorry

end TestOp

/-- Step 2 applied to `K1`, `K2`. -/
theorem hsSq_K_le (m : ℕ) [NeZero m] :
    hsSq (K1 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) ∧ hsSq (K2 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := by
  sorry

/-- Step 3: the diagonal of `F F*` is bounded below for large `L`. -/
theorem diag_lower_bound : ∃ M₀ : ℕ, ∀ (m : ℕ) [NeZero m], M₀ ≤ m → ∀ a : Vtx (8 * m),
    g₀ ^ 2 / 4 ≤ ‖adjoint (Fop m) (EuclideanSpace.single a 1)‖ ^ 2 := by sorry

/-- Steps 2 and 3 combined. -/
theorem trace_testOp_ge : ∃ M₀ : ℕ, ∀ (m : ℕ) [NeZero m], M₀ ≤ m →
    g₀ ^ 2 / 256 * Real.log (2 * m) - 17 / 2 * Nf ^ 2
      ≤ (LinearMap.trace ℂ _ (testOp m).toLinearMap).re := by sorry

/-- Proposition 5.1. -/
theorem proposition_5_1 : ∃ c C₀ : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    ENNReal.ofReal (c * Real.log (8 * m) - C₀) ≤ frameError (AL (8 * m)) (BL (8 * m)) := by sorry

/-! ## §6  The compact counterexample: Theorem 1.1(b) -/

/-- `m_j`, so that `L_j = 8 m_j = 8 · 2^(8^(j+1))` (here `j` starts at 0). -/
def mj (j : ℕ) : ℕ := 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (mj j) := ⟨pow_ne_zero _ two_ne_zero⟩

def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

abbrev Block (j : ℕ) := TorusSpace (8 * mj j)

def Aex (j : ℕ) : Block j →L[ℂ] Block j := (lam j : ℂ) • AL (8 * mj j)
def Bex (j : ℕ) : Block j →L[ℂ] Block j := (lam j : ℂ) • BL (8 * mj j)

def Tex : lp Block 2 →L[ℂ] lp Block 2 := blockOp Aex Bex

theorem isSelfAdjoint_Aex_Bex (j : ℕ) : IsSelfAdjoint (Aex j) ∧ IsSelfAdjoint (Bex j) := by sorry

theorem norm_block_ex_le (j : ℕ) : ‖Aex j + I • Bex j‖ ≤ 2 * lam j := by sorry

theorem tendsto_lam : Tendsto (fun j => 2 * lam j) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [lam] using ((tendsto_add_atTop_iff_nat 1).2 h).const_mul 2

theorem uniformlyBounded_ex : UniformlyBounded (fun j => Aex j + I • Bex j) := by
  refine ⟨2, by norm_num, fun j => (norm_block_ex_le j).trans ?_⟩
  have : lam j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem isCompactOperator_Tex : IsCompactOperator Tex :=
  isCompactOperator_blockDiag _ <|
    squeeze_zero (fun _ => norm_nonneg _) norm_block_ex_le tendsto_lam

/-- (1.1) -/
theorem selfComm_add_I_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    selfComm (A + I • B) = (2 * I) • comm A B := by sorry

/-- Trace class self-commutator: `‖[T*,T]‖₁ ≤ 8 ∑ λ_j²`, via (1.1), Lemma 4.1. -/
theorem isAlmostNormal_Tex : IsAlmostNormal Tex := by sorry

theorem tsum_frameError_ex : ∑' j, frameError (Aex j) (Bex j) = ⊤ := by
  obtain ⟨c, C₀, hc, h⟩ := proposition_5_1
  -- each term is eventually at least 1
  have hlow : ∀ j, ENNReal.ofReal (c * (2 ^ (j + 1) * Real.log 2) - |C₀|)
      ≤ frameError (Aex j) (Bex j) := by
    intro j
    rw [Aex, Bex, frameError_smul]
    refine le_trans ?_ (mul_le_mul_right (h (mj j)) _)
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hlog : (8 : ℝ) ^ (j + 1) * Real.log 2 ≤ Real.log (8 * (mj j : ℝ)) := by
      have : ((8 : ℝ) ^ (j + 1)) * Real.log 2 = Real.log (mj j : ℝ) := by
        simp [mj, Real.log_pow]
      rw [this]
      have hpos : (0 : ℝ) < mj j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact Real.log_le_log hpos (by linarith)
    have hl : lam j ^ 2 * 8 ^ (j + 1) = 2 ^ (j + 1) := by
      rw [lam, ← pow_mul, mul_comm (j + 1), pow_mul, ← mul_pow]; norm_num
    have hl1 : lam j ^ 2 ≤ 1 := pow_le_one₀ (by unfold lam; positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    have h1 : c * (2 ^ (j + 1) * Real.log 2) ≤ lam j ^ 2 * (c * Real.log (8 * (mj j : ℝ))) := by
      rw [← hl]
      have := mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le (sq_nonneg (lam j)))
      nlinarith [this]
    have h2 : lam j ^ 2 * C₀ ≤ |C₀| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hl1)
    nlinarith [h1, h2]
  have htend : Tendsto (fun j : ℕ => c * (2 ^ (j + 1) * Real.log 2) - |C₀|) atTop atTop := by
    have h2 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (j + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    exact tendsto_atTop_add_const_right _ _
      ((h2.atTop_mul_const (Real.log_pos one_lt_two)).const_mul_atTop hc)
  by_contra hne
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have e1 : ∀ᶠ j in atTop, frameError (Aex j) (Bex j) < 1 := h0.eventually_lt_const zero_lt_one
  have e2 : ∀ᶠ j in atTop, (1 : ℝ) ≤ c * (2 ^ (j + 1) * Real.log 2) - |C₀| :=
    htend.eventually_ge_atTop 1
  obtain ⟨j, hj1, hj2⟩ := (e1.and e2).exists
  exact absurd ((ENNReal.one_le_ofReal.2 hj2).trans (hlow j)) (not_le.2 hj1)

/-- **Theorem 1.1(b)**. -/
theorem theorem_1_1b :
    ∃ T : lp Block 2 →L[ℂ] lp Block 2, IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ X : Extension.{0, v} (lp Block 2), X.error T = ⊤ := by
  refine ⟨Tex, isCompactOperator_Tex, isAlmostNormal_Tex, fun X => top_le_iff.1 ?_⟩
  rw [← tsum_frameError_ex]
  exact lower_bound Aex Bex (fun j => (isSelfAdjoint_Aex_Bex j).1)
    (fun j => (isSelfAdjoint_Aex_Bex j).2) uniformlyBounded_ex X

end NormalDilation
