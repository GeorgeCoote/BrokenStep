/-
Skeleton of a formalisation of Theorem 1.1 of
"Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class".

No `axiom` is declared. Every `sorry` is a proof obligation.
Sections are the proposed modules; see PLAN.md.

Convention: the paper's inner product is linear in the first variable, Mathlib's in the
second.  The paper's ⟨u, v⟩ is `⟪v, u⟫_ℂ` here.
-/
import Mathlib

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open ContinuousLinearMap Complex Filter Topology

noncomputable section

namespace NormalDilation

/-! ## M1. Hilbert–Schmidt and trace norms (standard; not in Mathlib) -/

section Ideals

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A finite Bessel family with bound 1.  Orthonormal families and Parseval frames are Bessel,
and so is the compression of a Bessel family to a subspace. -/
def IsBessel {ι : Type*} [Fintype ι] (e : ι → E) : Prop :=
  ∀ u : E, ∑ i, ‖⟪e i, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2

/-- `‖X‖₂²`, with value `∞` off the Hilbert–Schmidt class. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : IsBessel e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- `‖X‖₁`, with value `∞` off the trace class. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : IsBessel e) (_ : IsBessel f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

/-- `XY − YX`. -/
def comm (X Y : E →L[ℂ] E) : E →L[ℂ] E := X ∘L Y - Y ∘L X

/-- `[T*, T]`. -/
def selfComm [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E := comm (adjoint T) T

def reOp [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E := (2 : ℂ)⁻¹ • (T + adjoint T)

def imOp [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E := (2 * I)⁻¹ • (T - adjoint T)

/-! Faithfulness checks: the definitions above are the textbook ones. -/

theorem hsSq_eq_tsum [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := by sorry

theorem traceNorm_eq_tsum_abs [CompleteSpace E] {ι : Type*}
    (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] E) :
    traceNorm X = ∑' i, ENNReal.ofReal (⟪b i, CFC.abs X (b i)⟫_ℂ).re := by sorry

/-! Facts used later. -/

theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (adjoint X) = hsSq X := by sorry

theorem hsSq_comp_left_le (Y : F →L[ℂ] G) (X : E →L[ℂ] F) :
    hsSq (Y ∘L X) ≤ ‖Y‖ₑ ^ 2 * hsSq X := by sorry

theorem hsSq_comp_right_le [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (Y : F →L[ℂ] G) (X : E →L[ℂ] F) :
    hsSq (Y ∘L X) ≤ ‖X‖ₑ ^ 2 * hsSq Y := by sorry

/-- `‖X + iY‖₂² + ‖X − iY‖₂² = 2‖X‖₂² + 2‖Y‖₂²`. -/
theorem hsSq_parallelogram (X Y : E →L[ℂ] F) :
    hsSq (X + I • Y) + hsSq (X - I • Y) = 2 * hsSq X + 2 * hsSq Y := by sorry

/-- Product of two Hilbert–Schmidt operators is trace class. -/
theorem traceNorm_adjoint_comp_le [CompleteSpace E] [CompleteSpace F] (Y Z : E →L[ℂ] F) :
    traceNorm (adjoint Y ∘L Z) ^ 2 ≤ hsSq Y * hsSq Z := by sorry

theorem traceNorm_add_le (X Y : E →L[ℂ] F) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by sorry

end Ideals

/-! ## M2. Frame errors (paper §1, Lemma 2.1) -/

section Frames

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def IsParsevalFrame {ι : Type*} [Fintype ι] (ψ : ι → H) : Prop :=
  ∀ u : H, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost {ι : Type*} [Fintype ι] (A B : H →L[ℂ] H) (ψ : ι → H) (x y : ι → ℝ) : ℝ :=
  ∑ i, (‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2 + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)

/-- The frame error `𝔡(A, B)`, equation (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → H) (_ : IsParsevalFrame ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ENNReal.ofReal (frameCost A B ψ x y)

theorem frameError_le {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParsevalFrame ψ)
    (x y : Fin n → ℝ) : frameError A B ≤ ENNReal.ofReal (frameCost A B ψ x y) :=
  iInf_le_of_le n <| iInf_le_of_le ψ <| iInf_le_of_le hψ <| iInf_le_of_le x <| iInf_le _ y

/-- Guards against `frameError = ∞` for lack of frames. -/
theorem frameError_ne_top [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) :
    frameError A B ≠ ⊤ := by sorry

/-- Equation (1.3). -/
theorem frameError_smul (c : ℝ) (A B : H →L[ℂ] H) [FiniteDimensional ℂ H] :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = ENNReal.ofReal (c ^ 2) * frameError A B := by sorry

/-- Near-optimal frames with labels clamped to `[-‖A‖, ‖A‖]`, `[-‖B‖, ‖B‖]`; (3.1), (3.2). -/
theorem exists_clamped_frame [FiniteDimensional ℂ H] (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
      (∀ i, |x i| ≤ ‖A‖) ∧ (∀ i, |y i| ≤ ‖B‖) ∧
      ENNReal.ofReal (frameCost A B ψ x y) ≤ frameError A B + ε := by sorry

/-! ### Lemma 2.1(ii) -/

/-- `u ↦ (⟨u, ψ_ν⟩)_ν`. -/
def analysisOp {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => innerSL ℂ (ψ i))

def diagOp {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℂ) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d)

theorem analysisOp_isometry {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (u : H) :
    ‖analysisOp ψ u‖ = ‖u‖ := by sorry

theorem lemma_2_1_ii [FiniteDimensional ℂ H] {n : ℕ} (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    hsSq (diagOp (fun i => (x i : ℂ)) ∘L analysisOp ψ - analysisOp ψ ∘L A)
      + hsSq (diagOp (fun i => (y i : ℂ)) ∘L analysisOp ψ - analysisOp ψ ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := by sorry

/-! ### Lemma 2.1(i)

The paper uses the joint spectral measure, which Mathlib lacks.  We replace the spectral
projections `E(Q_k)` by a continuous partition of unity `E_k = h_k(C + iD)`, and the vectors
`J* v_{k,l}` by `√(J* E_k J) e_l`. -/

/-- A finite positive resolution of the identity on `H` gives a Parseval frame. -/
theorem frame_of_positive_resolution [FiniteDimensional ℂ H] [CompleteSpace H]
    {κ : Type*} [Fintype κ] (P : κ → H →L[ℂ] H) (hP : ∀ k, (P k).IsPositive)
    (hsum : ∑ k, P k = 1) {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ H) :
    IsParsevalFrame (fun p : κ × Fin d => CFC.sqrt (P p.1) (e p.2)) := by sorry

/-- A fine continuous partition of unity in the functional calculus of a normal operator. -/
theorem exists_fine_resolution [CompleteSpace K] (M : K →L[ℂ] K) [IsStarNormal M]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (E : Fin N → K →L[ℂ] K) (z : Fin N → ℂ),
      (∀ k, (E k).IsPositive) ∧ (∑ k, E k = 1) ∧ (∀ k, Commute (E k) M) ∧
      (∀ u : K, ∑ k, ‖CFC.sqrt (E k) (M u - z k • u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ u : K, ∑ k, ‖CFC.sqrt (E k) (adjoint M u - conj (z k) • u)‖ ^ 2
          ≤ δ ^ 2 * ‖u‖ ^ 2) := by sorry

theorem lemma_2_1_i [FiniteDimensional ℂ H] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    frameError A B ≤ hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by sorry

end Frames

/-! ## M3. Block diagonal operators (standard; not in Mathlib) -/

section Block

variable {ι : Type*} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

/-- `⊕ Xᵢ`, for a uniformly bounded family. -/
def blockDiag (X : ∀ i, E i →L[ℂ] F i) (hX : ∃ C, ∀ i, ‖X i‖ ≤ C) : lp E 2 →L[ℂ] lp F 2 :=
  have mem : ∀ u : lp E 2, Memℓp (fun i => X i (u i)) 2 := fun u => by
    obtain ⟨C, hC⟩ := hX
    refine memℓp_gen' (C := (max C 0) ^ (2 : ℝ) * ‖u‖ ^ (2 : ℝ)) fun s => ?_
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    calc ∑ i ∈ s, ‖X i (u i)‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑ i ∈ s, (max C 0) ^ (2 : ℝ) * ‖u i‖ ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [ENNReal.toReal_ofNat, ← Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _)
            ((X i).le_of_opNorm_le ((hC i).trans (le_max_left _ _)) _) (by norm_num)
      _ = (max C 0) ^ (2 : ℝ) * ∑ i ∈ s, ‖u i‖ ^ (2 : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (max C 0) ^ (2 : ℝ) * ‖u‖ ^ (2 : ℝ) := by
          gcongr
          simpa using lp.sum_rpow_le_norm_rpow h2 u s
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun i => X i (u i), mem u⟩
      map_add' := fun u v => by ext i; exact map_add (X i) (u i) (v i)
      map_smul' := fun c u => by ext i; exact map_smul (X i) c (u i) }
    (max hX.choose 0) fun u => by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine lp.norm_le_of_forall_sum_le h2 (by positivity) fun s => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ENNReal.toReal_ofNat]
      rw [Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
      calc ∑ i ∈ s, ‖X i (u i)‖ ^ (2 : ℝ)
          ≤ ∑ i ∈ s, (max hX.choose 0) ^ (2 : ℝ) * ‖u i‖ ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
            exact Real.rpow_le_rpow (norm_nonneg _)
              ((X i).le_of_opNorm_le ((hX.choose_spec i).trans (le_max_left _ _)) _) (by norm_num)
        _ = (max hX.choose 0) ^ (2 : ℝ) * ∑ i ∈ s, ‖u i‖ ^ (2 : ℝ) := by rw [Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            simpa using lp.sum_rpow_le_norm_rpow h2 u s

@[simp] theorem blockDiag_apply (X : ∀ i, E i →L[ℂ] F i) (hX : ∃ C, ∀ i, ‖X i‖ ≤ C)
    (u : lp E 2) (i : ι) : blockDiag X hX u i = X i (u i) := rfl

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]

theorem hsSq_blockDiag (X : ∀ i, E i →L[ℂ] F i) (hX) :
    hsSq (blockDiag X hX) = ∑' i, hsSq (X i) := by sorry

theorem traceNorm_blockDiag_le (X : ∀ i, E i →L[ℂ] F i) (hX) :
    traceNorm (blockDiag X hX) ≤ ∑' i, traceNorm (X i) := by sorry

theorem isCompactOperator_blockDiag [∀ i, FiniteDimensional ℂ (E i)]
    (X : ∀ i, E i →L[ℂ] F i) (hX) :
    IsCompactOperator (blockDiag X hX) ↔ Tendsto (fun i => ‖X i‖) cofinite (𝓝 0) := by sorry

theorem selfComm_blockDiag (X : ∀ i, E i →L[ℂ] E i) (hX) (h' : ∃ C, ∀ i, ‖selfComm (X i)‖ ≤ C) :
    selfComm (blockDiag X hX) = blockDiag (fun i => selfComm (X i)) h' := by sorry

/-- Restrictions to the blocks: used for `∑ⱼ ‖X Jⱼ‖₂² ≤ ‖X‖₂²` in the lower bound. -/
theorem tsum_hsSq_comp_single [DecidableEq ι] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (X : lp E 2 →L[ℂ] G) :
    ∑' i, hsSq (X ∘L lp.singleContinuousLinearMap ℂ E 2 i) = hsSq X := by sorry

end Block

/-! ## M4. Dilations and Theorem 1.1(a) (paper §3) -/

section Dilations

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `T ⊕ S` on the Hilbert sum `H ⊕ K`. -/
def opSum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

end Dilations

/-- A choice of `K`, `S` and normal `M` as in Theorem 1.1. -/
structure Dilation (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  K : Type
  [instNormed : NormedAddCommGroup K]
  [instInner : InnerProductSpace ℂ K]
  [instComplete : CompleteSpace K]
  [instSeparable : TopologicalSpace.SeparableSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Dilation.instNormed Dilation.instInner Dilation.instComplete
  Dilation.instSeparable

/-- `‖T ⊕ S − M‖₂²`. -/
def Dilation.defect {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (d : Dilation H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  hsSq (opSum T d.S - d.M)

/-- The abstract form of (3.4) and of "the additional properties".  `K` is `(range J)ᗮ`,
`S` is the compression of `M₀` to it, and `M` is `M₀` transported to `H ⊕ K`. -/
theorem compression_dilation
    {H K₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [TopologicalSpace.SeparableSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) [IsStarNormal M₀] :
    let F := M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T
    let G := adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T
    ∃ d : Dilation H,
      d.defect T ≤ hsSq F + hsSq G ∧
      (hsSq F ≠ ⊤ → hsSq G ≠ ⊤ → traceNorm (selfComm d.S) ≠ ⊤) ∧
      (IsCompactOperator M₀ → IsCompactOperator d.S ∧ IsCompactOperator d.M) := by sorry

section PartA

variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, FiniteDimensional ℂ (E j)] [∀ j, CompleteSpace (E j)]
  (A B : ∀ j, E j →L[ℂ] E j)

/-- The lower bound; `K` is arbitrary. -/
theorem lower_bound (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : ∃ C, ∀ j, ‖A j + I • B j‖ ≤ C)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)) [IsStarNormal M] :
    ∑' j, frameError (A j) (B j)
      ≤ hsSq (opSum (blockDiag (fun j => A j + I • B j) hT) S - M) := by sorry

/-- The model `K₀ = ⊕ ℂ^{n_j}`, `M₀ = ⊕ diag(x + iy)`, `J = ⊕ J_j`; (3.1)–(3.3). -/
theorem exists_normal_model (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : ∃ C, ∀ j, ‖A j + I • B j‖ ≤ C) (hΔ : ∑' j, frameError (A j) (B j) ≠ ⊤)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    let T := blockDiag (fun j => A j + I • B j) hT
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (_ : TopologicalSpace.SeparableSpace K₀)
      (J : lp E 2 →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀), IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T)
        ≤ 2 * ∑' j, frameError (A j) (B j) + δ ∧
      (IsCompactOperator T → IsCompactOperator M₀) := by sorry

/-- **Theorem 1.1(a)**. -/
theorem theorem_1_1_a (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : ∃ C, ∀ j, ‖A j + I • B j‖ ≤ C) :
    let T := blockDiag (fun j => A j + I • B j) hT
    let Δ := ∑' j, frameError (A j) (B j)
    Δ ≤ (⨅ d : Dilation (lp E 2), d.defect T) ∧
    (⨅ d : Dilation (lp E 2), d.defect T) ≤ 2 * Δ ∧
    ((∃ d : Dilation (lp E 2), d.defect T ≠ ⊤) ↔ Δ ≠ ⊤) ∧
    (Δ ≠ ⊤ → ∃ d : Dilation (lp E 2), d.defect T ≠ ⊤ ∧ traceNorm (selfComm d.S) ≠ ⊤ ∧
      (IsCompactOperator T → IsCompactOperator d.S ∧ IsCompactOperator d.M)) := by
  intro T Δ
  have low : ∀ d : Dilation (lp E 2), Δ ≤ d.defect T := fun d =>
    haveI := d.normal
    lower_bound A B hA hB hT d.S d.M
  have up : Δ ≠ ⊤ → ∀ δ : ℝ≥0∞, δ ≠ 0 → δ ≠ ⊤ →
      ∃ d : Dilation (lp E 2), d.defect T ≤ 2 * Δ + δ ∧ d.defect T ≠ ⊤ ∧
        traceNorm (selfComm d.S) ≠ ⊤ ∧
        (IsCompactOperator T → IsCompactOperator d.S ∧ IsCompactOperator d.M) := by
    intro hΔ δ hδ hδ'
    obtain ⟨K₀, _, _, _, _, J, M₀, hM, hle, hc⟩ := exists_normal_model A B hA hB hT hΔ hδ
    have hfin : 2 * Δ + δ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hΔ, hδ'⟩
    have hsum := ne_top_of_le_ne_top hfin hle
    obtain ⟨d, h1, h2, h3⟩ := compression_dilation T J M₀
    exact ⟨d, h1.trans hle, ne_top_of_le_ne_top hsum h1,
      h2 (ENNReal.add_ne_top.1 hsum).1 (ENNReal.add_ne_top.1 hsum).2, fun h => h3 (hc h)⟩
  refine ⟨le_iInf low, ?_, ⟨?_, ?_⟩, ?_⟩
  · by_cases hΔ : Δ = ⊤
    · simp [hΔ]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨d, hd, -⟩ := up hΔ ε (by exact_mod_cast hε.ne') ENNReal.coe_ne_top
    exact iInf_le_of_le d hd
  · rintro ⟨d, hd⟩
    exact ne_top_of_le_ne_top hd (low d)
  · intro hΔ
    obtain ⟨d, -, hd, -⟩ := up hΔ 1 one_ne_zero ENNReal.one_ne_top
    exact ⟨d, hd⟩
  · intro hΔ
    obtain ⟨d, -, h⟩ := up hΔ 1 one_ne_zero ENNReal.one_ne_top
    exact ⟨d, h⟩

end PartA

/-! ## M5. Signed shifts on the torus (paper §4) -/

section Torus

variable (m : ℕ) [NeZero m]

/-- `(ℤ/Lℤ)²` with `L = 8m`. -/
abbrev Torus := ZMod (8 * m) × ZMod (8 * m)

abbrev HT := EuclideanSpace ℂ (Torus m)

def sgn (v : Torus m) : ℂ := if v.1 = 0 ∧ 1 ≤ v.2.val ∧ v.2.val ≤ 4 * m then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def shiftU : HT m →L[ℂ] HT m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun v => sgn m (v.1 - 1, v.2) * u (v.1 - 1, v.2)
      map_add' := fun u w => by ext v; simp [mul_add]
      map_smul' := fun c u => by ext v; simp [mul_left_comm] }

/-- `V e_{p,q} = e_{p,q+1}`. -/
def shiftV : HT m →L[ℂ] HT m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun v => u (v.1, v.2 - 1)
      map_add' := fun u w => by ext v; simp
      map_smul' := fun c u => by ext v; simp }

def opA : HT m →L[ℂ] HT m := reOp (shiftU m)
def opB : HT m →L[ℂ] HT m := reOp (shiftV m)

theorem shiftU_single (v : Torus m) :
    shiftU m (EuclideanSpace.single v 1)
      = sgn m v • EuclideanSpace.single (v.1 + 1, v.2) 1 := by sorry

theorem shiftV_single (v : Torus m) :
    shiftV m (EuclideanSpace.single v 1) = EuclideanSpace.single (v.1, v.2 + 1) 1 := by sorry

theorem shiftU_unitary : shiftU m ∈ unitary (HT m →L[ℂ] HT m) := by sorry
theorem shiftV_unitary : shiftV m ∈ unitary (HT m →L[ℂ] HT m) := by sorry

theorem lemma_4_1_hs : hsSq (comm (shiftU m) (shiftV m)) = 8 := by sorry

theorem lemma_4_1_trace : traceNorm (comm (opA m) (opB m)) ≤ 4 := by sorry

/-! ### The loops `γ_r` -/

/-- Vertex `i` of the boundary of `[-r, r+1]²`, anticlockwise from `(-r, -r)`. -/
def loopZ (r i : ℕ) : ℤ × ℤ :=
  let n : ℤ := 2 * r + 1
  if (i : ℤ) < n then (-r + i, -r)
  else if (i : ℤ) < 2 * n then (r + 1, -r + (i - n))
  else if (i : ℤ) < 3 * n then (r + 1 - (i - 2 * n), r + 1)
  else (-r, r + 1 - (i - 3 * n))

abbrev loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

def loop (r : ℕ) (i : ZMod (loopLen r)) : Torus m :=
  ((loopZ r i.val).1, (loopZ r i.val).2)

theorem loop_injective {r : ℕ} (hr : r < m) : Function.Injective (loop m r) := by sorry

theorem loop_disjoint {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r')
    (i : ZMod (loopLen r)) (j : ZMod (loopLen r')) : loop m r i ≠ loop m r' j := by sorry

/-- The paper's "sum over the edges of γ_r": phases `θ`, with holonomy `-1`, such that each
term is one of the terms of (4.4), each term of (4.4) being used by at most one `i`. -/
theorem loop_phases {r : ℕ} (hr : r < m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ θ : ZMod (loopLen r) → ℂ, (∀ i, ‖θ i‖ = 1) ∧ ∏ i, θ i = -1 ∧
      ∃ edge : ZMod (loopLen r) → Torus m × Bool, Function.Injective edge ∧
        (∀ i, (edge i).1 = loop m r i ∨ (edge i).1 = loop m r (i + 1)) ∧
        ∀ (u : HT m) (i), ‖u (loop m r (i + 1)) - θ i * u (loop m r i)‖ =
          if (edge i).2 then
            ‖u ((edge i).1.1 + 1, (edge i).1.2) - conj ζ * sgn m (edge i).1 * u (edge i).1‖
          else ‖u ((edge i).1.1, (edge i).1.2 + 1) - conj η * u (edge i).1‖ := by sorry

/-- The spectral gap of a cycle with holonomy `-1`. -/
theorem frustrated_cycle {l : ℕ} [NeZero l] (θ v : ZMod l → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) :
    4 / (l : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2 := by sorry

/-- The diagonal of `W_L`, equation (4.2). -/
def weight (v : Torus m) : ℝ :=
  ∑ r ∈ Finset.range m,
    if v ∈ Finset.univ.image (loop m r) then 4 / (loopLen r : ℝ) ^ 2 else 0

def opW : HT m →L[ℂ] HT m := diagOp fun v => (weight m v : ℂ)

/-- (4.3): `Tr W_L ≥ ½ log (L/4)`. -/
theorem trace_weight : Real.log (2 * m) / 2 ≤ ∑ v, weight m v := by sorry

theorem lemma_4_2 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HT m) :
    ∑ v, weight m v * ‖u v‖ ^ 2 ≤ ‖shiftU m u - ζ • u‖ ^ 2 + ‖shiftV m u - η • u‖ ^ 2 := by
  sorry

end Torus

/-! ## M6. Logarithmic growth (paper §5) -/

/-- A concrete choice of `f ∈ C^∞(𝕋)`: smooth, `0 ≤ f ≤ 1`, `f z = 0` unless `im z > 1/2`. -/
def f (z : ℂ) : ℝ := expNegInvGlue (z.im - 1 / 2)

/-- `θ ↦ f(e^{2πiθ})` and `|f|²` on the circle. -/
def fT (t : UnitAddCircle) : ℂ := (f (AddCircle.toCircle t) : ℂ)
def gT (t : UnitAddCircle) : ℂ := fT t ^ 2

/-- `N_f = ∑ |k| |c_k|`. -/
def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖AddCircle.fourierCoeff fT k‖

def g0 : ℝ := (AddCircle.fourierCoeff gT 0).re

theorem summable_fourier_fT : Summable fun k : ℤ => |(k : ℝ)| * ‖AddCircle.fourierCoeff fT k‖ := by sorry
theorem summable_fourier_gT : Summable fun k : ℤ => |(k : ℝ)| * ‖AddCircle.fourierCoeff gT k‖ := by sorry
theorem g0_pos : 0 < g0 := by sorry

theorem scalar_bound (z : ℂ) (hz : ‖z‖ = 1) (x : ℝ) (hx : |x| ≤ 1) :
    ‖(z - (x + Real.sqrt (1 - x ^ 2) * I)) * f z‖ ≤ 4 * |z.re - x| := by sorry

/-- `[X, f(R)]`, for unitary `R`. -/
theorem hsSq_comm_cfc_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsSq (comm X (cfc (fun z : ℂ => (f z : ℂ)) R))
      ≤ ENNReal.ofReal (Nf ^ 2) * hsSq (comm X R) := by sorry

/-- Step 1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H)
    (hY : ∀ (u : H) (x y : ℝ),
      (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := by sorry

section Test

variable (m : ℕ) [NeZero m]

def fU : HT m →L[ℂ] HT m := cfc (fun z : ℂ => (f z : ℂ)) (shiftU m)
def fV : HT m →L[ℂ] HT m := cfc (fun z : ℂ => (f z : ℂ)) (shiftV m)
def opF : HT m →L[ℂ] HT m := fU m ∘L fV m
def opK1 : HT m →L[ℂ] HT m := comm (opA m) (fV m)
def opK2 : HT m →L[ℂ] HT m := comm (shiftV m) (fU m) ∘L fV m

/-- (5.2). -/
def testOp : HT m →L[ℂ] HT m :=
  (1 / 32 : ℂ) • (adjoint (opF m) ∘L opW m ∘L opF m)
    - adjoint (opK1 m) ∘L opK1 m - (1 / 16 : ℂ) • (adjoint (opK2 m) ∘L opK2 m)

/-- (5.1) for `Y_L`. -/
theorem testOp_le (u : HT m) (x y : ℝ) :
    (⟪u, testOp m u⟫_ℂ).re
      ≤ ‖opA m u - (x : ℂ) • u‖ ^ 2 + ‖opB m u - (y : ℂ) • u‖ ^ 2 := by sorry

/-- Step 2. -/
theorem hsSq_K_le : hsSq (opK1 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) ∧
    hsSq (opK2 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := by sorry

end Test

/-- Step 3: `diag(F F*) ≥ g₀²/4` for large `L`. -/
theorem diag_FFstar_ge : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ v : Torus m,
    g0 ^ 2 / 4 ≤ ‖adjoint (opF m) (EuclideanSpace.single v 1)‖ ^ 2 := by sorry

theorem trace_testOp_ge : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    g0 ^ 2 / 256 * Real.log (2 * m) - 17 / 2 * Nf ^ 2
      ≤ (LinearMap.trace ℂ (HT m) (testOp m).toLinearMap).re := by sorry

/-- **Proposition 5.1**. -/
theorem prop_5_1 : ∃ c C₀ : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    ENNReal.ofReal (c * Real.log (8 * m) - C₀) ≤ frameError (opA m) (opB m) := by sorry

/-! ## M7. The compact example (paper §6).  Index `j : ℕ` is the paper's `j + 1`. -/

section Example

def mj (j : ℕ) : ℕ := 2 ^ 8 ^ (j + 1)

instance (j : ℕ) : NeZero (mj j) := ⟨pow_ne_zero _ two_ne_zero⟩

def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

abbrev Hex := lp (fun j => HT (mj j)) 2

def Aex (j : ℕ) : HT (mj j) →L[ℂ] HT (mj j) := (lam j : ℂ) • opA (mj j)
def Bex (j : ℕ) : HT (mj j) →L[ℂ] HT (mj j) := (lam j : ℂ) • opB (mj j)

theorem Aex_selfAdjoint (j : ℕ) : IsSelfAdjoint (Aex j) := by sorry
theorem Bex_selfAdjoint (j : ℕ) : IsSelfAdjoint (Bex j) := by sorry

theorem block_norm_le (j : ℕ) : ‖Aex j + I • Bex j‖ ≤ 2 * lam j := by sorry

theorem Tex_bounded : ∃ C, ∀ j, ‖Aex j + I • Bex j‖ ≤ C :=
  ⟨2, fun j => (block_norm_le j).trans <| by
    have : lam j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith⟩

def Tex : Hex →L[ℂ] Hex := blockDiag (fun j => Aex j + I • Bex j) Tex_bounded

instance : TopologicalSpace.SeparableSpace Hex := by sorry

theorem Tex_compact : IsCompactOperator Tex := by sorry

theorem Tex_almostNormal : traceNorm (selfComm Tex) ≠ ⊤ := by sorry

theorem frameErrors_not_summable : ∑' j, frameError (Aex j) (Bex j) = ⊤ := by sorry

/-- **Theorem 1.1(b)**, for the explicit operator; `K` is arbitrary. -/
theorem Tex_no_dilation {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : K →L[ℂ] K)
    (M : WithLp 2 (Hex × K) →L[ℂ] WithLp 2 (Hex × K)) [IsStarNormal M] :
    hsSq (opSum Tex S - M) = ⊤ :=
  top_le_iff.1 <| frameErrors_not_summable ▸
    lower_bound Aex Bex Aex_selfAdjoint Bex_selfAdjoint Tex_bounded S M

/-- **Theorem 1.1(b)**, as stated. -/
theorem theorem_1_1_b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H),
      IsCompactOperator T ∧ traceNorm (selfComm T) ≠ ⊤ ∧ ∀ d : Dilation H, d.defect T = ⊤ :=
  ⟨Hex, inferInstance, inferInstance, inferInstance, inferInstance, Tex, Tex_compact,
    Tex_almostNormal, fun d => haveI := d.normal; Tex_no_dilation d.S d.M⟩

end Example

end NormalDilation
