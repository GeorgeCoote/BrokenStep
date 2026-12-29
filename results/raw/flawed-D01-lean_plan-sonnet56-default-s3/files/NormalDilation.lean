import Mathlib

/-!
# Normal dilations of block diagonal operators modulo Hilbert–Schmidt

Blueprint for Theorem 1.1.  `sorry` marks work still to be done.  There are no `axiom`s.

Convention: Mathlib's `⟪x, y⟫` is conjugate linear in `x`, so the paper's `⟨u, ψ⟩` is `⟪ψ, u⟫`.
-/

open scoped ENNReal InnerProductSpace ComplexConjugate Topology
open ContinuousLinearMap (adjoint)
open Filter TopologicalSpace Complex

noncomputable section

namespace NormalDilation

/-! ## 0. Hilbert–Schmidt and trace norms (not in Mathlib) -/

section Schatten

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `‖X‖₂²`, equal to `∞` if `X` is not Hilbert–Schmidt.  A supremum over finite orthonormal
families, so that no basis has to be chosen. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → E) (_ : Orthonormal ℂ v), ∑ i, ‖X (v i)‖ₑ ^ 2

/-- The trace norm `‖X‖₁`, equal to `∞` if `X` is not trace class. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → E) (w : Fin n → F) (_ : Orthonormal ℂ v) (_ : Orthonormal ℂ w),
    ∑ i, ‖⟪w i, X (v i)⟫_ℂ‖ₑ

/-- `[T*, T] = T*T - TT*`. -/
def selfComm [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E :=
  adjoint T ∘L T - T ∘L adjoint T

def AlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop :=
  traceNorm (selfComm T) ≠ ⊤

theorem hsSq_eq_tsum [CompleteSpace E] {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := by sorry

theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (adjoint X) = hsSq X := by sorry

theorem hsSq_comp_left (Y : F →L[ℂ] G) (X : E →L[ℂ] F) :
    hsSq (Y ∘L X) ≤ ‖Y‖ₑ ^ 2 * hsSq X := by sorry

theorem hsSq_comp_right [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsSq (X ∘L Y) ≤ ‖Y‖ₑ ^ 2 * hsSq X := by sorry

theorem hsSq_parallelogram [CompleteSpace E] (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := by sorry

/-- `‖E‖₂² = ‖Re E‖₂² + ‖Im E‖₂²`. -/
theorem hsSq_add_I_smul [CompleteSpace E] (X Y : E →L[ℂ] E)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    hsSq (X + I • Y) = hsSq X + hsSq Y := by sorry

theorem traceNorm_sub_le (X Y : E →L[ℂ] F) :
    traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by sorry

theorem traceNorm_sq_comp_le [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    traceNorm (X ∘L Y) ^ 2 ≤ hsSq X * hsSq Y := by sorry

/-- Nuclear bound.  This is the only tool needed to estimate the commutators of the example. -/
theorem traceNorm_le_of_hasSum {ι : Type*} (X : E →L[ℂ] F) (a : ι → F) (b : ι → E)
    (h : ∀ v, HasSum (fun k => ⟪b k, v⟫_ℂ • a k) (X v)) :
    traceNorm X ≤ ∑' k, ‖a k‖ₑ * ‖b k‖ₑ := by sorry

/-- Faithfulness check: the supremum definition is `Tr |X|`, written `‖ |X|^{1/2} ‖₂²`. -/
theorem traceNorm_eq_hsSq_sqrt_abs [CompleteSpace E] (X : E →L[ℂ] E) :
    traceNorm X = hsSq (CFC.sqrt (CFC.abs X)) := by sorry

end Schatten

/-! ## 1. Frame errors (Section 2 of the paper) -/

section Frames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def IsParseval {N : ℕ} (ψ : Fin N → E) : Prop :=
  ∀ u : E, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost (A B : E →L[ℂ] E) {N : ℕ} (ψ : Fin N → E) (x y : Fin N → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- The frame error `𝔡(A,B)`, equation (1.2). -/
def frameError (A B : E →L[ℂ] E) : ℝ :=
  sInf {c | ∃ (N : ℕ) (ψ : Fin N → E) (x y : Fin N → ℝ), IsParseval ψ ∧ frameCost A B ψ x y = c}

theorem frameError_nonneg (A B : E →L[ℂ] E) : 0 ≤ frameError A B := by
  apply Real.sInf_nonneg
  rintro c ⟨N, ψ, x, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- (1.3) -/
theorem frameError_smul (A B : E →L[ℂ] E) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := by sorry

/-- **Repair of (3.2).**  Near-optimal frames can be taken with labels bounded by the operator
norms.  (Clamp each label to `[-‖A‖, ‖A‖]`; this does not increase `‖(A - x)ψ‖`.) -/
theorem exists_frame_bounded_labels [FiniteDimensional ℂ E] (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (ψ : Fin N → E) (x y : Fin N → ℝ), IsParseval ψ ∧
      frameCost A B ψ x y ≤ frameError A B + ε ∧ (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) := by
  sorry

/-- Why the repair is needed: appending the vector `0` with an arbitrary label `R` keeps a
Parseval frame and its cost, so the frame error does not control the labels. -/
theorem padded_frame (A B : E →L[ℂ] E) {N : ℕ} (ψ : Fin N → E) (x y : Fin N → ℝ) (R : ℝ)
    (h : IsParseval ψ) :
    IsParseval (Fin.snoc ψ 0 : Fin (N + 1) → E) ∧
      frameCost A B (Fin.snoc ψ 0 : Fin (N + 1) → E) (Fin.snoc x R) (Fin.snoc y 0)
        = frameCost A B ψ x y := by
  constructor
  · intro u
    simp [Fin.sum_univ_castSucc, h u]
  · simp [frameCost, Fin.sum_univ_castSucc]

/-- The map `J u = (⟪ψ_ν, u⟫)_ν` of Lemma 2.1(ii). -/
def analysis [FiniteDimensional ℂ E] {N : ℕ} (ψ : Fin N → E) :
    E →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun ν => (innerSL ℂ (ψ ν)).toLinearMap)

theorem norm_analysis [FiniteDimensional ℂ E] {N : ℕ} {ψ : Fin N → E} (h : IsParseval ψ)
    (u : E) : ‖analysis ψ u‖ = ‖u‖ := by sorry

/-- Diagonal operator on `ℂ^n`. -/
def diagOp {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d)

/-- Lemma 2.1(ii). -/
theorem lemma_2_1_ii [FiniteDimensional ℂ E] (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {N : ℕ} (ψ : Fin N → E) (x y : Fin N → ℝ) :
    hsSq (diagOp (fun ν => (x ν : ℂ)) ∘L analysis ψ - analysis ψ ∘L A)
      + hsSq (diagOp (fun ν => (y ν : ℂ)) ∘L analysis ψ - analysis ψ ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := by sorry

/-! ### Lemma 2.1(i) without the joint spectral measure

The paper uses the joint spectral measure of `(C, D)`, which Mathlib lacks.  We replace the
spectral projections by `φ_k(M)`, `M = C + iD`, where `φ_k` are continuous and `∑ φ_k² = 1`. -/

/-- A square partition of unity with small supports. -/
theorem exists_sq_partition (s : Set ℂ) (hs : IsCompact s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (z : Fin n → ℂ) (φ : Fin n → ℂ → ℝ), (∀ k, Continuous (φ k)) ∧
      (∀ w ∈ s, ∑ k, φ k w ^ 2 = 1) ∧ (∀ k w, φ k w ≠ 0 → ‖w - z k‖ ≤ δ) := by sorry

/-- Lemma 2.1(i). -/
theorem lemma_2_1_i [FiniteDimensional ℂ E] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by sorry

end Frames

/-! ### Sanity test of the definition of `frameError` (Example 6.1) -/

theorem example_6_1 :
    frameError (E := EuclideanSpace ℂ (Fin 2))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0])
      (Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := by sorry

/-! ## 2. Direct sums and block diagonal operators -/

section DirectSum

universe u v

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `T ⊕ S` on the Hilbert space direct sum `H ⊕ K`. -/
def oplus (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  e.symm.toContinuousLinearMap ∘L (T.prodMap S) ∘L e.toContinuousLinearMap

/-- The abstract form of (3.4).  `J` intertwines `T` with `M₀` up to Hilbert–Schmidt errors; we
obtain `S` (compression of `M₀` to `(range J)ᗮ`) and `M` (`M₀` moved to `H ⊕ (range J)ᗮ`). -/
theorem compression [CompleteSpace H] [CompleteSpace K] [SeparableSpace K]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (M₀ : K →L[ℂ] K) (hM₀ : IsStarNormal M₀) :
    ∃ (K' : Type v) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K')
      (_ : CompleteSpace K') (_ : SeparableSpace K')
      (S : K' →L[ℂ] K') (M : WithLp 2 (H × K') →L[ℂ] WithLp 2 (H × K')), IsStarNormal M ∧
      hsSq (oplus T S - M) ≤
          hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
          + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap
                    - J.toContinuousLinearMap ∘L adjoint T) ∧
      (hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) ≠ ⊤ →
        hsSq (adjoint M₀ ∘L J.toContinuousLinearMap
                - J.toContinuousLinearMap ∘L adjoint T) ≠ ⊤ →
        AlmostNormal S) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) := by sorry

end DirectSum

section Blocks

variable {α : Type*} {E F : α → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]

def UniformlyBounded (X : ∀ j, E j →L[ℂ] F j) : Prop := ∃ C : ℝ, ∀ j, ‖X j‖ ≤ C

/-- `⊕_j X_j : ℓ²(E) → ℓ²(F)`. -/
def blockOp (X : ∀ j, E j →L[ℂ] F j) (h : UniformlyBounded X) : lp E 2 →L[ℂ] lp F 2 :=
  lp.mapCLM 2 X (K := max h.choose 0) (le_max_right _ _)
    fun j => (h.choose_spec j).trans (le_max_left _ _)

theorem isCompactOperator_blockOp [∀ j, FiniteDimensional ℂ (E j)]
    (X : ∀ j, E j →L[ℂ] E j) (h : UniformlyBounded X)
    (h0 : Tendsto (fun j => ‖X j‖) cofinite (𝓝 0)) : IsCompactOperator (blockOp X h) := by sorry

theorem norm_tendsto_of_isCompactOperator_blockOp [∀ j, FiniteDimensional ℂ (E j)]
    (X : ∀ j, E j →L[ℂ] E j) (h : UniformlyBounded X) (hc : IsCompactOperator (blockOp X h)) :
    Tendsto (fun j => ‖X j‖) cofinite (𝓝 0) := by sorry

/-- Block sums of the squared HS norms over mutually orthogonal domains. -/
theorem tsum_hsSq_single_le [DecidableEq α] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (X : lp E 2 →L[ℂ] G) :
    ∑' j, hsSq (X ∘L lp.singleContinuousLinearMap ℂ E 2 j) ≤ hsSq X := by sorry

/-- Used for (3.3): the squared HS norm of a block operator is the sum over the blocks. -/
theorem hsSq_blockOp [∀ j, CompleteSpace (E j)] (X : ∀ j, E j →L[ℂ] F j)
    (h : UniformlyBounded X) : hsSq (blockOp X h) = ∑' j, hsSq (X j) := by sorry

theorem adjoint_blockOp [∀ j, CompleteSpace (E j)] [∀ j, CompleteSpace (F j)]
    (X : ∀ j, E j →L[ℂ] F j) (h : UniformlyBounded X)
    (h' : UniformlyBounded fun j => adjoint (X j)) :
    adjoint (blockOp X h) = blockOp (fun j => adjoint (X j)) h' := by sorry

end Blocks

/-! ## 3. The data of Theorem 1.1(a) and its proof -/

/-- Self-adjoint `A_j, B_j` on `ℂ^{κ j}` with `T = ⊕ (A_j + i B_j)` bounded.  Every finite
dimensional Hilbert space is some `ℂ^κ`, and `κ j` may be empty. -/
structure BlockData where
  κ : ℕ → Type
  [fin : ∀ j, Fintype (κ j)]
  [dec : ∀ j, DecidableEq (κ j)]
  A : ∀ j, EuclideanSpace ℂ (κ j) →L[ℂ] EuclideanSpace ℂ (κ j)
  B : ∀ j, EuclideanSpace ℂ (κ j) →L[ℂ] EuclideanSpace ℂ (κ j)
  selfAdjoint_A : ∀ j, IsSelfAdjoint (A j)
  selfAdjoint_B : ∀ j, IsSelfAdjoint (B j)
  bounded : UniformlyBounded fun j => A j + I • B j

attribute [instance] BlockData.fin BlockData.dec

namespace BlockData

variable (D : BlockData)

abbrev Space : Type := lp (fun j => EuclideanSpace ℂ (D.κ j)) 2

def T : D.Space →L[ℂ] D.Space := blockOp (fun j => D.A j + I • D.B j) D.bounded

/-- `∑_j 𝔡(A_j, B_j) ∈ [0, ∞]`. -/
def total : ℝ≥0∞ := ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j))

end BlockData

instance (D : BlockData) : SeparableSpace D.Space := by sorry

/-- The lower bound in (1.4), for arbitrary (even non-separable) `K` and arbitrary `S`. -/
theorem lower_bound (D : BlockData) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : K →L[ℂ] K)
    (M : WithLp 2 (D.Space × K) →L[ℂ] WithLp 2 (D.Space × K)) (hM : IsStarNormal M) :
    D.total ≤ hsSq (oplus D.T S - M) := by sorry

/-- The diagonal model: `J = ⊕ J_j` and `M₀ = ⊕ (C_j + i D_j)` with (3.3). -/
theorem exists_intertwiner (D : BlockData) (h : D.total ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (_ : SeparableSpace K₀)
      (J : D.Space →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀), IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L D.T)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap
                  - J.toContinuousLinearMap ∘L adjoint D.T) ≤ 2 * D.total + ε ∧
      (IsCompactOperator D.T → IsCompactOperator M₀) := by sorry

/-- The upper bound in (1.4), with the additional properties of `S` and `M`. -/
theorem upper_bound (D : BlockData) (h : D.total ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (D.Space × K) →L[ℂ] WithLp 2 (D.Space × K)),
      IsStarNormal M ∧ hsSq (oplus D.T S - M) ≤ 2 * D.total + ε ∧ AlmostNormal S ∧
      (IsCompactOperator D.T → IsCompactOperator S ∧ IsCompactOperator M) := by
  obtain ⟨ε', hε0, hε1, hεε⟩ : ∃ ε' : ℝ≥0∞, ε' ≠ 0 ∧ ε' ≤ 1 ∧ ε' ≤ ε :=
    ⟨min ε 1, by simp [hε], min_le_right _ _, min_le_left _ _⟩
  obtain ⟨K₀, _, _, _, _, J, M₀, hM₀, hle, hcpt⟩ := exists_intertwiner D h hε0
  obtain ⟨K, i1, i2, i3, i4, S, M, hM, hest, han, hc⟩ := compression D.T J M₀ hM₀
  have hfin : 2 * D.total + ε' ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h, ne_top_of_le_ne_top (by simp) hε1⟩
  have hsum := ne_top_of_le_ne_top hfin hle
  have key : AlmostNormal S := han (ENNReal.add_ne_top.1 hsum).1 (ENNReal.add_ne_top.1 hsum).2
  exact ⟨K, i1, i2, i3, i4, S, M, hM, (hest.trans hle).trans (by gcongr), key, fun hT => hc (hcpt hT)⟩

/-- `inf_{K,S,M} ‖T ⊕ S - M‖₂²`, over separable `K`, bounded `S`, bounded normal `M`. -/
def dilationCost (D : BlockData) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : SeparableSpace K) (S : K →L[ℂ] K)
    (M : WithLp 2 (D.Space × K) →L[ℂ] WithLp 2 (D.Space × K)) (_ : IsStarNormal M),
    hsSq (oplus D.T S - M)

/-- **Theorem 1.1(a)**, the two inequalities (1.4). -/
theorem theorem_1_1a (D : BlockData) :
    D.total ≤ dilationCost D ∧ dilationCost D ≤ 2 * D.total := by
  constructor
  · simp only [dilationCost, le_iInf_iff]
    intro K _ _ _ _ S M hM
    exact lower_bound D S M hM
  · rcases eq_or_ne D.total ⊤ with h | h
    · simp [h]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨K, i1, i2, i3, i4, S, M, hM, hle, -, -⟩ :=
        upper_bound D h (ε := (ε : ℝ≥0∞)) (by simpa using hε.ne')
      exact iInf_le_of_le K <| iInf_le_of_le i1 <| iInf_le_of_le i2 <| iInf_le_of_le i3 <|
        iInf_le_of_le i4 <| iInf_le_of_le S <| iInf_le_of_le M <| iInf_le_of_le hM hle

/-- **Theorem 1.1(a)**, the "in particular" and "in that case" statements. -/
theorem theorem_1_1a_iff (D : BlockData) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (D.Space × K) →L[ℂ] WithLp 2 (D.Space × K)),
      IsStarNormal M ∧ hsSq (oplus D.T S - M) ≠ ⊤) ↔ D.total ≠ ⊤ := by
  constructor
  · rintro ⟨K, _, _, _, _, S, M, hM, hfin⟩
    exact ne_top_of_le_ne_top hfin (lower_bound D S M hM)
  · intro h
    obtain ⟨K, i1, i2, i3, i4, S, M, hM, hle, -, -⟩ := upper_bound D h one_ne_zero
    refine ⟨K, i1, i2, i3, i4, S, M, hM, ne_top_of_le_ne_top ?_ hle⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h, ENNReal.one_ne_top⟩

/-! ## 4. Signed shifts on the torus -/

section Torus

variable (m : ℕ) [NeZero m]

abbrev Torus : Type := ZMod (8 * m) × ZMod (8 * m)
abbrev HL : Type := EuclideanSpace ℂ (Torus m)

/-- `e_{p,q}` -/
abbrev e (a : Torus m) : HL m := EuclideanSpace.single a 1

/-- `u ↦ (a ↦ w a * u (σ a))` -/
def wshift {n : Type*} [Fintype n] (σ : n → n) (w : n → ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun a => w a * u (σ a)
      map_add' := fun u v => by ext a; simp [mul_add]
      map_smul' := fun c u => by ext a; simp [mul_left_comm] }

def sgn (a : Torus m) : ℂ := if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ 4 * m then -1 else 1

def U : HL m →L[ℂ] HL m := wshift (fun a => a - (1, 0)) (fun a => sgn m (a - (1, 0)))
def V : HL m →L[ℂ] HL m := wshift (fun a => a - (0, 1)) (fun _ => 1)

def reOp (X : HL m →L[ℂ] HL m) : HL m →L[ℂ] HL m := (2 : ℂ)⁻¹ • (X + adjoint X)

def AL : HL m →L[ℂ] HL m := reOp m (U m)
def BL : HL m →L[ℂ] HL m := reOp m (V m)

theorem U_apply_e (a : Torus m) : U m (e m a) = sgn m a • e m (a + (1, 0)) := by sorry
theorem V_apply_e (a : Torus m) : V m (e m a) = e m (a + (0, 1)) := by sorry
theorem U_unitary : U m ∈ unitary (HL m →L[ℂ] HL m) := by sorry
theorem V_unitary : V m ∈ unitary (HL m →L[ℂ] HL m) := by sorry
theorem selfAdjoint_AL : IsSelfAdjoint (AL m) := by sorry
theorem selfAdjoint_BL : IsSelfAdjoint (BL m) := by sorry
theorem norm_AL_le : ‖AL m‖ ≤ 1 := by sorry
theorem norm_BL_le : ‖BL m‖ ≤ 1 := by sorry

/-- Lemma 4.1, first part. -/
theorem lemma_4_1_hs : hsSq (U m ∘L V m - V m ∘L U m) = 8 := by sorry

/-- What the example really uses: an explicit nuclear decomposition of `[A_L, B_L]`, built from
`[U,V] e_{0,0} = -2 e_{1,1}` and `[U,V] e_{0,L/2} = 2 e_{1,L/2+1}`. -/
theorem commutator_decomposition : ∃ a b : Fin 8 → HL m,
    (∀ v, (AL m ∘L BL m - BL m ∘L AL m) v = ∑ k, ⟪b k, v⟫_ℂ • a k) ∧
    ∑ k, ‖a k‖ * ‖b k‖ ≤ 4 := by sorry

/-- Lemma 4.1, second part. -/
theorem lemma_4_1_trace : traceNorm (AL m ∘L BL m - BL m ∘L AL m) ≤ 4 := by sorry

/-! ### The loops `γ_r` -/

/-- Length of `γ_r`. -/
abbrev len (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- Vertex `i` of the boundary of `[-r, r+1]²`, counterclockwise from `(-r,-r)`. -/
def vert (r : ℕ) (i : ZMod (len r)) : Torus m :=
  let n : ℤ := 2 * r + 1
  let k : ℤ := i.val
  let p : ℤ × ℤ :=
    if k < n then (-r + k, -r)
    else if k < 2 * n then (r + 1, -r + (k - n))
    else if k < 3 * n then (r + 1 - (k - 2 * n), r + 1)
    else (-r, r + 1 - (k - 3 * n))
  (p.1, p.2)

/-- Injectivity within a loop and disjointness of different loops. -/
theorem vert_injective :
    Function.Injective fun x : Σ r : Fin m, ZMod (len r) => vert m x.1 x.2 := by sorry

/-- Phase `θ` of the directed edge `a → b` between neighbours. -/
def phase (ζ η : ℂ) (a b : Torus m) : ℂ :=
  if b = a + (1, 0) then conj ζ * sgn m a
  else if a = b + (1, 0) then conj (conj ζ * sgn m b)
  else if b = a + (0, 1) then conj η
  else η

/-- The loop encircles exactly one of the two ends of the string of signs. -/
theorem holonomy (r : Fin m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∏ i : ZMod (len r), phase m ζ η (vert m r i) (vert m r (i + 1)) = -1 := by sorry

/-- The spectral gap of a cycle with holonomy `-1` (the `R^ℓ = -I` argument). -/
theorem cycle_gap (ℓ : ℕ) [NeZero ℓ] (θ v : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) :
    4 * ∑ i, ‖v i‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 * ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2 := by sorry

/-- The edges of the loops are distinct edges of the torus, so their energies add up to at most
the energy (4.4) of the whole torus. -/
theorem sum_loop_energy_le (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    ∑ r : Fin m, ∑ i : ZMod (len r),
        ‖u (vert m r (i + 1)) - phase m ζ η (vert m r i) (vert m r (i + 1)) * u (vert m r i)‖ ^ 2
      ≤ ‖U m u - ζ • u‖ ^ 2 + ‖V m u - η • u‖ ^ 2 := by sorry

/-- The weight of `W_L`, (4.2). -/
def weight (a : Torus m) : ℝ :=
  ∑ r : Fin m, if ∃ i, vert m r i = a then 4 / (len r : ℝ) ^ 2 else 0

def WL : HL m →L[ℂ] HL m := diagOp fun a => (weight m a : ℂ)

/-- (4.3) -/
theorem sum_weight_ge : Real.log (2 * m) / 2 ≤ ∑ a, weight m a := by sorry

/-- Lemma 4.2. -/
theorem lemma_4_2 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (⟪u, WL m u⟫_ℂ).re ≤ ‖U m u - ζ • u‖ ^ 2 + ‖V m u - η • u‖ ^ 2 := by sorry

end Torus

/-! ## 5. Logarithmic growth of the frame error -/

/-- Step 1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E)
    (h : ∀ (u : E) (x y : ℝ),
      (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B := by sorry

/-- An explicit smooth `f`: values in `[0,1]`, zero for `Im z ≤ 1/2`. -/
def f (z : ℂ) : ℝ := Real.smoothTransition (2 * z.im - 1)

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Fourier coefficient on the unit circle. -/
def coeff (h : ℂ → ℝ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeff (T := 2 * Real.pi) (fun θ => (h (AddCircle.toCircle θ) : ℂ)) k

/-- `N_f` is finite. -/
theorem summable_mul_coeff_f : Summable fun k : ℤ => |(k : ℝ)| * ‖coeff f k‖ := by sorry

def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖coeff f k‖

theorem summable_coeff_f_sq : Summable fun k : ℤ => ‖coeff (fun z => f z ^ 2) k‖ := by sorry

/-- `g₀ = (f²)^(0)`. -/
def g₀ : ℝ := (coeff (fun z => f z ^ 2) 0).re

theorem g₀_pos : 0 < g₀ := by sorry

/-- The scalar inequality `|(z - ζ) f z| ≤ 4 |Re z - x|`. -/
theorem scalar_bound (z ζ : ℂ) (hz : ‖z‖ = 1) (hζ : ‖ζ‖ = 1) (hζi : 0 ≤ ζ.im) :
    ‖(z - ζ) * f z‖ ≤ 4 * |z.re - ζ.re| := by sorry

section Test

variable (m : ℕ) [NeZero m]

/-- `f(R)` for a normal operator `R`, by the continuous functional calculus. -/
def fOp (R : HL m →L[ℂ] HL m) : HL m →L[ℂ] HL m := cfc (fun z => (f z : ℂ)) R

theorem spectral_bound (R : HL m →L[ℂ] HL m) (hR : R ∈ unitary (HL m →L[ℂ] HL m))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζi : 0 ≤ ζ.im) (v : HL m) :
    ‖R (fOp m R v) - ζ • fOp m R v‖ ≤ 4 * ‖reOp m R v - (ζ.re : ℂ) • v‖ := by sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂`. -/
theorem commutator_bound (X R : HL m →L[ℂ] HL m) (hR : R ∈ unitary (HL m →L[ℂ] HL m)) :
    hsSq (X ∘L fOp m R - fOp m R ∘L X) ≤ ENNReal.ofReal (Nf ^ 2) * hsSq (X ∘L R - R ∘L X) := by
  sorry

def Fop : HL m →L[ℂ] HL m := fOp m (U m) ∘L fOp m (V m)
def K₁ : HL m →L[ℂ] HL m := AL m ∘L fOp m (V m) - fOp m (V m) ∘L AL m
def K₂ : HL m →L[ℂ] HL m := (V m ∘L fOp m (U m) - fOp m (U m) ∘L V m) ∘L fOp m (V m)

/-- (5.2) -/
def YL : HL m →L[ℂ] HL m :=
  (32 : ℂ)⁻¹ • (adjoint (Fop m) ∘L WL m ∘L Fop m) - adjoint (K₁ m) ∘L K₁ m
    - (16 : ℂ)⁻¹ • (adjoint (K₂ m) ∘L K₂ m)

/-- (5.1) -/
theorem YL_admissible (u : HL m) (x y : ℝ) :
    (⟪u, YL m u⟫_ℂ).re ≤ ‖AL m u - (x : ℂ) • u‖ ^ 2 + ‖BL m u - (y : ℂ) • u‖ ^ 2 := by sorry

theorem hsSq_K₁ : hsSq (K₁ m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := by sorry
theorem hsSq_K₂ : hsSq (K₂ m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := by sorry

end Test

/-- Step 3: the diagonal of `F F*`.  `M` depends only on `f`. -/
theorem diag_FFstar_ge : ∃ M : ℕ, ∀ (m : ℕ) [NeZero m], M ≤ m → ∀ a : Torus m,
    g₀ ^ 2 / 4 ≤ ‖adjoint (Fop m) (e m a)‖ ^ 2 := by sorry

theorem trace_YL_ge : ∃ M : ℕ, ∀ (m : ℕ) [NeZero m], M ≤ m →
    g₀ ^ 2 / 256 * Real.log (2 * m) - 17 / 2 * Nf ^ 2
      ≤ (LinearMap.trace ℂ (HL m) (YL m).toLinearMap).re := by sorry

/-- **Proposition 5.1**, with `L = 8m`. -/
theorem prop_5_1 : ∃ c C₀ : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (AL m) (BL m) := by sorry

/-! ## 6. The compact example -/

/-- `λ_j`, indexed from `j = 0`. -/
def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

/-- `m_j = L_j / 8` -/
def msize (j : ℕ) : ℕ := 2 ^ 8 ^ (j + 1)

instance (j : ℕ) : NeZero (msize j) := ⟨by unfold msize; positivity⟩

def example_ : BlockData where
  κ j := Torus (msize j)
  A j := (lam j : ℂ) • AL (msize j)
  B j := (lam j : ℂ) • BL (msize j)
  selfAdjoint_A j := by sorry
  selfAdjoint_B j := by sorry
  bounded := by sorry

theorem example_compact : IsCompactOperator example_.T := by sorry

theorem example_almostNormal : AlmostNormal example_.T := by sorry

theorem example_total : example_.total = ⊤ := by sorry

universe v in
/-- **Theorem 1.1(b)**. -/
theorem theorem_1_1b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (T : H →L[ℂ] H),
      IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)), IsStarNormal M →
        hsSq (oplus T S - M) = ⊤ := by
  refine ⟨example_.Space, inferInstance, inferInstance, inferInstance, inferInstance,
    example_.T, example_compact, example_almostNormal, ?_⟩
  intro K _ _ _ S M hM
  have := lower_bound example_ S M hM
  rw [example_total] at this
  exact top_le_iff.1 this

end NormalDilation

#print axioms NormalDilation.theorem_1_1a
#print axioms NormalDilation.theorem_1_1a_iff
#print axioms NormalDilation.theorem_1_1b
