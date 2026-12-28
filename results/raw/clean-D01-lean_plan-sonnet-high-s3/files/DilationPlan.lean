import Mathlib

/-!
# Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class
Lean 4 / Mathlib formalisation plan for Theorem 1.1.   (all `sorry`s are planned proofs)
-/

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open Complex

set_option linter.unusedSectionVars false

noncomputable section
namespace Dilation

/-! ## §0  Hilbert–Schmidt and trace class (not in Mathlib) -/
section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `‖X‖₂²`, valued in `[0,∞]`: sup over finite orthonormal families of `∑ ‖X x‖²`. -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (_ : Orthonormal ℂ u), ∑ i, (‖X (u i)‖₊ : ℝ≥0∞) ^ 2

def hsNorm (X : E →L[ℂ] F) : ℝ≥0∞ := hsNormSq X ^ (1 / 2 : ℝ)
def IsHS (X : E →L[ℂ] F) : Prop := hsNormSq X < ∞

/-- Trace norm via duality: `‖X‖₁ = sup ∑ |⟪vᵢ, X uᵢ⟫|` over finite orthonormal families. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, (‖⟪v i, X (u i)⟫_ℂ‖₊ : ℝ≥0∞)

def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞

/-- `[T*, T]` -/
def selfComm (T : E →L[ℂ] E) : E →L[ℂ] E := star T * T - T * star T

/-- real and imaginary parts `(X + X*)/2`, `(X − X*)/(2i)` -/
def reOp (X : E →L[ℂ] E) : E →L[ℂ] E := (1 / 2 : ℂ) • (X + star X)
def imOp (X : E →L[ℂ] E) : E →L[ℂ] E := (1 / (2 * I) : ℂ) • (X - star X)

/-- (basis-independence) `‖X‖₂² = ∑ ‖X bᵢ‖²` for every Hilbert basis -/
theorem hsNormSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsNormSq X = ∑' i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry
theorem hsNormSq_adjoint (X : E →L[ℂ] F) : hsNormSq (ContinuousLinearMap.adjoint X) = hsNormSq X := sorry
theorem hsNormSq_comp_left_le (X : F →L[ℂ] F) (Y : E →L[ℂ] F) :
    hsNormSq (X ∘L Y) ≤ (‖X‖₊ : ℝ≥0∞) ^ 2 * hsNormSq Y := sorry
theorem hsNormSq_comp_right_le (X : E →L[ℂ] F) (Y : E →L[ℂ] E) :
    hsNormSq (X ∘L Y) ≤ hsNormSq X * (‖Y‖₊ : ℝ≥0∞) ^ 2 := sorry
/-- Minkowski -/
theorem hsNorm_add_le (X Y : E →L[ℂ] F) : hsNorm (X + Y) ≤ hsNorm X + hsNorm Y := sorry
/-- parallelogram law, in the direction we need -/
theorem hsNormSq_parallelogram (X Y : E →L[ℂ] F) :
    hsNormSq (X + Y) + hsNormSq (X - Y) ≤ 2 * hsNormSq X + 2 * hsNormSq Y := sorry
theorem hsNormSq_reOp_add_imOp_le (X : E →L[ℂ] E) :
    hsNormSq (reOp X) + hsNormSq (imOp X) ≤ hsNormSq X := sorry
/-- ranges of `X ∘ Vⱼ` orthogonal pieces:  `∑ⱼ ‖X Vⱼ‖₂² ≤ ‖X‖₂²` -/
theorem tsum_hsNormSq_comp_le {ι : Type*} {G : ι → Type*} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, InnerProductSpace ℂ (G j)] (V : ∀ j, G j →ₗᵢ[ℂ] E)
    (hV : OrthogonalFamily ℂ G V) (X : E →L[ℂ] F) :
    ∑' j, hsNormSq (X ∘L (V j).toContinuousLinearMap) ≤ hsNormSq X := sorry
/-- orthogonal splitting along a closed subspace -/
theorem hsNormSq_eq_add_orthogonal (W : Submodule ℂ E) [W.HasOrthogonalProjection] (X : E →L[ℂ] F) :
    hsNormSq X = hsNormSq (X ∘L W.subtypeL) + hsNormSq (X ∘L Wᗮ.subtypeL) := sorry
/-- finite-dimensional case: Frobenius norm -/
theorem hsNormSq_eq_sum_of_finite {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsNormSq X = ∑ i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry
/-- `‖XY‖₁ ≤ ‖X‖₂ ‖Y‖₂`  (Cauchy–Schwarz) -/
theorem traceNorm_comp_le (X : F →L[ℂ] F) (Y : E →L[ℂ] F) :
    traceNorm (X ∘L Y) ≤ hsNorm (ContinuousLinearMap.adjoint X) * hsNorm Y := sorry
theorem traceNorm_add_le (X Y : E →L[ℂ] F) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := sorry
theorem traceNorm_unitary_conj_le (X U W : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E))
    (hW : W ∈ unitary (E →L[ℂ] E)) : traceNorm (U * X * W) ≤ traceNorm X := sorry
theorem traceNorm_rankOne_le (x : F) (y : E) :
    traceNorm ((InnerProductSpace.rankOne ℂ x y : E →L[ℂ] F)) ≤ ‖x‖₊ * ‖y‖₊ := sorry
/-- an absolutely summable series of operators with strong convergence is trace class -/
theorem traceNorm_tsum_le {ι : Type*} (X : ι → E →L[ℂ] E) (Y : E →L[ℂ] E)
    (h : ∀ u v, HasSum (fun i => ⟪v, X i u⟫_ℂ) ⟪v, Y u⟫_ℂ) :
    traceNorm Y ≤ ∑' i, traceNorm (X i) := sorry
end Schatten

/-! ## §0'  Direct sums of operators -/
section DirectSums
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `T ⊕ S` on `H ⊕ K` (Hilbert sum `WithLp 2 (H × K)`). -/
def dsum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

lemma star_dsum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : star (dsum T S) = dsum (star T) (star S) := sorry
lemma dsum_inl (T : H →L[ℂ] H) (S : K →L[ℂ] K) (u : H) :
    dsum T S (WithLp.toLp 2 (u, 0)) = WithLp.toLp 2 (T u, 0) := sorry

/-- the set of values `‖T ⊕ S − M‖₂²` in (1.4) -/
def dilationCosts (T : H →L[ℂ] H) : Set ℝ≥0∞ :=
  {r | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧ r = hsNormSq (dsum T S - M)}
def dilationInf (T : H →L[ℂ] H) : ℝ≥0∞ := sInf (dilationCosts T)
end DirectSums

section BlockDiag
variable {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, CompleteSpace (H j)]

lemma memℓp_blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ≥0) (hC : ∀ j, ‖T j‖ ≤ C) (x : lp H 2) :
    Memℓp (fun j => T j (x j)) 2 := by
  have hx : Memℓp (fun j => x j) 2 := x.2
  rw [memℓp_gen_iff (by norm_num)] at hx ⊢
  simp only [ENNReal.toReal_ofNat] at hx ⊢
  have h0 : (0:ℝ) ≤ C := C.2
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hx.mul_left ((C:ℝ) ^ 2))
  calc ‖T j (x j)‖ ^ (2:ℝ) ≤ (C * ‖x j‖) ^ (2:ℝ) := by
        gcongr
        exact (T j).le_opNorm _ |>.trans (by gcongr; exact hC j)
    _ = C ^ 2 * ‖x j‖ ^ (2:ℝ) := by rw [Real.mul_rpow h0 (norm_nonneg _)]; norm_num

/-- the bounded block diagonal operator `⊕ⱼ Tⱼ` on `⨁ℓ² Hⱼ` -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ≥0) (hC : ∀ j, ‖T j‖ ≤ C) : lp H 2 →L[ℂ] lp H 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun j => T j (x j), memℓp_blockDiag T C hC x⟩
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
    C (fun x => by sorry)

lemma blockDiag_apply (T : ∀ j, H j →L[ℂ] H j) (C : ℝ≥0) (hC : ∀ j, ‖T j‖ ≤ C) (x : lp H 2) (j : ι) :
    blockDiag T C hC x j = T j (x j) := rfl

/-- inclusion of the `j`-th block -/
def blockInc (j : ι) : H j →ₗᵢ[ℂ] lp H 2 := sorry   -- `lp.single 2 j`, isometric by `lp.norm_single`
lemma blockInc_orthogonal : OrthogonalFamily ℂ H (blockInc (H := H)) := sorry -- `lp.inner_single_left`
lemma blockDiag_blockInc (T : ∀ j, H j →L[ℂ] H j) (C : ℝ≥0) (hC : ∀ j, ‖T j‖ ≤ C) (j : ι) :
    blockDiag T C hC ∘L (blockInc j).toContinuousLinearMap
      = (blockInc j).toContinuousLinearMap ∘L T j := sorry
lemma adjoint_blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ≥0) (hC : ∀ j, ‖T j‖ ≤ C) :
    star (blockDiag T C hC)
      = blockDiag (fun j => star (T j)) C (fun j => by simpa using hC j) := sorry
/-- block diagonal with norms → 0 is compact (limit of finite-rank truncations) -/
lemma isCompactOperator_blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ≥0) (hC : ∀ j, ‖T j‖ ≤ C)
    [∀ j, FiniteDimensional ℂ (H j)] (h : Filter.Tendsto (fun j => ‖T j‖) Filter.cofinite (nhds 0)) :
    IsCompactOperator (blockDiag T C hC) := sorry
/-- `[T*,T] = ⊕ [Tⱼ*,Tⱼ]` and its trace norm is at most the sum of block trace norms -/
lemma traceNorm_selfComm_blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ≥0) (hC : ∀ j, ‖T j‖ ≤ C) :
    traceNorm (selfComm (blockDiag T C hC)) ≤ ∑' j, traceNorm (selfComm (T j)) := sorry
end BlockDiag

/-! ## §1  Frame error -/
section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- finite Parseval frame -/
structure ParsevalFrame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  n : ℕ
  ψ : Fin n → H
  parseval : ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- `∑ν ‖(A − xν)ψν‖² + ‖(B − yν)ψν‖²` -/
def frameCost (A B : H →L[ℂ] H) (F : ParsevalFrame H) (x y : Fin F.n → ℝ) : ℝ :=
  ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (F.ψ ν)‖ ^ 2
      + ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (F.ψ ν)‖ ^ 2)

/-- the frame error `d(A,B)` of (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  ⨅ (F : ParsevalFrame H) (x : Fin F.n → ℝ) (y : Fin F.n → ℝ), frameCost A B F x y

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
/-- (1.3) -/
lemma frameError_smul (A B : H →L[ℂ] H) (c : ℝ) :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = c ^ 2 * frameError A B := sorry
lemma frameError_le_frameCost (A B : H →L[ℂ] H) (F : ParsevalFrame H) (x y) :
    frameError A B ≤ frameCost A B F x y := sorry

/-- analysis operator `J u = (⟪u, ψν⟫)ν` -/
def frameAnalysis (F : ParsevalFrame H) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin F.n) := sorry
/-- `diag(xν)` on `ℂⁿ` -/
def diagCLM {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))

/-- **Lemma 2.1 (ii)** -/
theorem frameCost_eq_hsNormSq (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (F : ParsevalFrame H) (x y : Fin F.n → ℝ) :
    ENNReal.ofReal (frameCost A B F x y) =
      hsNormSq (diagCLM x ∘L (frameAnalysis F).toContinuousLinearMap
                  - (frameAnalysis F).toContinuousLinearMap ∘L A)
      + hsNormSq (diagCLM y ∘L (frameAnalysis F).toContinuousLinearMap
                  - (frameAnalysis F).toContinuousLinearMap ∘L B) := sorry

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Finite POVM version (the special case in the proof of Lemma 2.1 (i)): if `∑ Eₖ² = 1`
then `d(A,B) ≤ ∑ₖ ‖Eₖ J (xₖ − A)‖₂² + ‖Eₖ J (yₖ − B)‖₂²`. Frame: `(Eₖ J)* v_{k,l}`
for an orthonormal basis `v_{k,l}` of `range (Eₖ J)`. -/
theorem frameError_le_povm (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) {m : ℕ} (E : Fin m → K →L[ℂ] K) (hE : ∀ k, IsSelfAdjoint (E k))
    (hE1 : ∑ k, E k * E k = 1) (x y : Fin m → ℝ) :
    ENNReal.ofReal (frameError A B) ≤
      ∑ k, (hsNormSq (E k ∘L J.toContinuousLinearMap ∘L ((x k : ℂ) • 1 - A))
          + hsNormSq (E k ∘L J.toContinuousLinearMap ∘L ((y k : ℂ) • 1 - B))) := sorry

/-- partition of unity by squares of continuous functions, subordinate to `δ`-balls -/
theorem exists_sq_partition (S : Set ℂ) (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (z : Fin m → ℂ) (χ : Fin m → ℂ → ℝ), (∀ k, Continuous (χ k)) ∧
      (∀ w ∈ S, ∑ k, χ k w ^ 2 = 1) ∧ ∀ k w, χ k w ≠ 0 → ‖w - z k‖ ≤ δ := sorry

/-- **Lemma 2.1 (i)**.  (Deviation from the paper: instead of the joint spectral measure we use a
continuous partition of unity and `cfc`; `Eₖ = χₖ(M)`, `‖(M − zₖ) Eₖ‖ ≤ δ`.) -/
theorem frameError_le_hsNormSq_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (J : H →ₗᵢ[ℂ] K) (M : K →L[ℂ] K) [IsStarNormal M] :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (reOp M ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsNormSq (imOp M ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry
end Frames

/-! ## §3  Part (a) -/
section PartA

/-- Lower bound, for an arbitrary ambient Hilbert space `E ⊇ ⨁ Hⱼ` (any universe). -/
theorem lower_bound {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : ∀ j, H j →ₗᵢ[ℂ] E) (hV : OrthogonalFamily ℂ H V)
    (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (X : E →L[ℂ] E)
    (hX : ∀ j, X ∘L (V j).toContinuousLinearMap
        = (V j).toContinuousLinearMap ∘L (A j + I • B j))
    (hX' : ∀ j, star X ∘L (V j).toContinuousLinearMap
        = (V j).toContinuousLinearMap ∘L star (A j + I • B j))
    (M : E →L[ℂ] E) [IsStarNormal M] :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsNormSq (X - M) := sorry

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]

/-- Cut-down of a normal dilation: `K = (range J)ᗮ`, `S = Q M₀|_K`, `M = W* M₀ W`,
`W (u,v) = J u + v`. Produces (3.4) and the additional properties. -/
theorem exists_dilation_of_intertwiner (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀)
    [IsStarNormal M₀] :
    ∃ (S : (LinearMap.range J.toLinearMap)ᗮ →L[ℂ] (LinearMap.range J.toLinearMap)ᗮ)
      (M : WithLp 2 (H × (LinearMap.range J.toLinearMap)ᗮ) →L[ℂ]
           WithLp 2 (H × (LinearMap.range J.toLinearMap)ᗮ)),
      IsStarNormal M ∧
      hsNormSq (dsum T S - M) ≤
        hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsNormSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      (IsHS (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) →
       IsHS (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) →
       IsTraceClass (selfComm S)) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) := sorry
end

section
variable {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, FiniteDimensional ℂ (H j)]

/-- Clamp labels: (3.2). -/
theorem exists_frame_labels_clamped {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (F : ParsevalFrame H) (x y : Fin F.n → ℝ) :
    ∃ x' y' : Fin F.n → ℝ, (∀ ν, |x' ν| ≤ ‖A‖) ∧ (∀ ν, |y' ν| ≤ ‖B‖) ∧
      frameCost A B F x' y' ≤ frameCost A B F x y := sorry

/-- Upper bound, first half: a normal `M₀` and an isometry `J` with small defects.
Here `T = ⊕ (Aⱼ + i Bⱼ)`. -/
theorem exists_normal_intertwiner (A B : ∀ j, H j →L[ℂ] H j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (C : ℝ≥0) (hC : ∀ j, ‖A j + I • B j‖ ≤ C)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (J : lp H 2 →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀), IsStarNormal M₀ ∧
      (let T := blockDiag (fun j => A j + I • B j) C hC
       hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsNormSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T)
        ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + 2 * ENNReal.ofReal δ) ∧
      (IsCompactOperator (blockDiag (fun j => A j + I • B j) C hC) → IsCompactOperator M₀) := sorry

/-- **Theorem 1.1 (a)** -/
theorem theorem_1_1_a (A B : ∀ j, H j →L[ℂ] H j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (C : ℝ≥0) (hC : ∀ j, ‖A j + I • B j‖ ≤ C) :
    let T := blockDiag (fun j => A j + I • B j) C hC
    (∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationInf T ∧
     dilationInf T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j))) ∧
    -- if the sum is finite, `S` can be taken almost normal (compact if `T` is)
    (∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞ →
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
        IsStarNormal M ∧ IsHS (dsum T S - M) ∧ IsTraceClass (selfComm S) ∧
        (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M)) := sorry
end
end PartA

/-! ## §4  Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]

abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- sign `s(p,q) = −1` iff `p = 0`, `1 ≤ q ≤ L/2` -/
def sgn (p q : ZMod L) : ℝ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, `V e_{p,q} = e_{p,q+1}` -/
def Umat : Matrix (Tor L) (Tor L) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn L b.1 b.2 : ℂ) else 0
def Vmat : Matrix (Tor L) (Tor L) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0
def Uop : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Umat L)
def Vop : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Vmat L)
def AL : HL L →L[ℂ] HL L := reOp (Uop L)
def BL : HL L →L[ℂ] HL L := reOp (Vop L)

lemma Uop_unitary : Uop L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma Vop_unitary : Vop L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
lemma BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry

/-- **Lemma 4.1** (`L = 8m`) -/
theorem hsNormSq_comm_UV (hL : 8 ∣ L) : hsNormSq (Uop L * Vop L - Vop L * Uop L) = 8 := sorry
theorem traceNorm_comm_AB (hL : 8 ∣ L) : traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- vertices of `γ_r`: boundary of `[−r, r+1]²`, as a finset of `ℤ × ℤ` -/
def loopZ (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r:ℤ)) (r + 1) ×ˢ Finset.Icc (-(r:ℤ)) (r + 1)).filter
    fun a => a.1 = -(r:ℤ) ∨ a.1 = r + 1 ∨ a.2 = -(r:ℤ) ∨ a.2 = r + 1
/-- `γ_r` in the torus -/
def loop (r : ℕ) : Finset (Tor L) := (loopZ r).image fun a => ((a.1 : ZMod L), (a.2 : ZMod L))
/-- cyclic parametrisation, `ℓ_r = 4(2r+1)` -/
def loopPath (r : ℕ) (i : ℕ) : ℤ × ℤ :=
  let n : ℕ := 2 * r + 1          -- side length
  let a : ℤ := -(r : ℤ)
  let b : ℤ := r + 1
  let k := i % (4 * n)
  if k < n then (a + k, a)                       -- bottom side, going right
  else if k < 2 * n then (b, a + (k - n : ℕ))    -- right side, going up
  else if k < 3 * n then (b - (k - 2 * n : ℕ), b) -- top side, going left
  else (a, b - (k - 3 * n : ℕ))                  -- left side, going down

/-- phase of the step `a → b` between adjacent vertices (proof of Lemma 4.2):
right step `ζ̄ s(a)`, up step `η̄`, and inverse phases for the reversed edges -/
def stepPhase (ζ η : ℂ) (a b : Tor L) : ℂ :=
  if b = (a.1 + 1, a.2) then conj ζ * sgn L a.1 a.2
  else if a = (b.1 + 1, b.2) then (conj ζ * sgn L b.1 b.2)⁻¹
  else if b = (a.1, a.2 + 1) then conj η
  else if a = (b.1, b.2 + 1) then (conj η)⁻¹
  else 1
/-- `γ_r` as a map from `ℤ/ℓ_r` -/
def loopMap (r : ℕ) (i : ZMod (4 * (2 * r + 1))) : Tor L :=
  (((loopPath r i.val).1 : ZMod L), ((loopPath r i.val).2 : ZMod L))

lemma card_loopZ (r : ℕ) : (loopZ r).card = 4 * (2 * r + 1) := sorry
lemma loop_disjoint (m : ℕ) (hL : L = 8 * m) {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop L r) (loop L r') := sorry
lemma card_loop (m : ℕ) (hL : L = 8 * m) {r : ℕ} (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := sorry

/-- the weight `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` (diagonal) -/
def wt (m : ℕ) (x : Tor L) : ℝ :=
  ∑ r ∈ Finset.range m, if x ∈ loop L r then 4 / (4 * (2 * (r:ℝ) + 1)) ^ 2 else 0
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Matrix.diagonal fun x => (wt L m x : ℂ))
lemma wt_nonneg (m : ℕ) (x : Tor L) : 0 ≤ wt L m x := sorry
/-- (4.3) -/
lemma trace_WL (m : ℕ) (hL : L = 8 * m) : ∑ x, wt L m x = ∑ r ∈ Finset.range m, 1 / (2 * (r:ℝ) + 1) := sorry
lemma trace_WL_ge (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) : (1 / 2) * Real.log (L / 4) ≤ ∑ x, wt L m x := sorry

/-- the cyclic inequality: if `∏ θᵢ = −1` then `‖(I−R)v‖ ≥ (2/ℓ)‖v‖` -/
lemma cycle_ineq (ℓ : ℕ) [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1) (hprod : ∏ i, θ i = -1)
    (v : ZMod ℓ → ℂ) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v i - θ i * v (i - 1)‖ ^ 2 := sorry
/-- the holonomy of the loop `γ_r` is `−1` (sign edge occurs exactly once) -/
lemma loop_holonomy (m : ℕ) (hL : L = 8 * m) {r : ℕ} (hr : r < m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1)
    (hη : ‖η‖ = 1) :
    ∏ i : ZMod (4 * (2 * r + 1)), stepPhase L ζ η (loopMap L r (i - 1)) (loopMap L r i) = -1 := sorry
/-- the loop is a closed path of adjacent vertices, injective, with image `loop L r` -/
lemma loopMap_injective (m : ℕ) (hL : L = 8 * m) {r : ℕ} (hr : r < m) :
    Function.Injective (loopMap L r) := sorry
lemma range_loopMap (m : ℕ) (hL : L = 8 * m) {r : ℕ} (hr : r < m) :
    Set.range (loopMap L r) = ↑(loop L r) := sorry

/-- **Lemma 4.2** -/
theorem loop_lower_bound (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (⟪u, WL L m u⟫_ℂ).re ≤ ‖(Uop L - ζ • 1) u‖ ^ 2 + ‖(Vop L - η • 1) u‖ ^ 2 := sorry

/-! ## §5  Logarithmic growth of the frame error -/

/-- Smooth bump `f` on the circle (as a function on `ℂ`), with absolutely convergent Fourier series
and `∑|k||cₖ| < ∞`; also `g = f²` has `g₀ > 0` and `∑|gₖ| < ∞`.  Existence: take
`f z = φ(Im z)` and use Fourier decay for smooth functions (integration by parts twice +
Parseval/Cauchy–Schwarz). Could be axiomatised if needed. -/
structure Bump where
  f : ℂ → ℝ
  cont : Continuous f
  nonneg : ∀ z, 0 ≤ f z
  le_one : ∀ z, f z ≤ 1
  supp : ∀ z, f z ≠ 0 → 1 / 2 ≤ z.im
  ne_zero : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0
  c : ℤ → ℂ
  hasSum_f : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)
  summable_kc : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖
  gc : ℤ → ℂ
  hasSum_g : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => gc k * z ^ k) (f z ^ 2)
  summable_g : Summable fun k : ℤ => ‖gc k‖
  g0_pos : 0 < (gc 0).re ∧ (gc 0).im = 0
theorem exists_bump : Nonempty Bump := sorry

variable (b : Bump)
/-- `f(U)` by the continuous functional calculus -/
def fOp (R : HL L →L[ℂ] HL L) : HL L →L[ℂ] HL L := cfc (fun z : ℂ => (b.f z : ℂ)) R

/-- Step 1: a test operator `Y` with (5.1) gives `d ≥ Tr Y` -/
theorem frameError_ge_trace (Y : HL L →L[ℂ] HL L)
    (hY : ∀ (u : HL L) (x y : ℝ),
      (⟪u, Y u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ (HL L) Y.toLinearMap).re ≤ frameError (AL L) (BL L) := sorry

def FF : HL L →L[ℂ] HL L := fOp L b (Uop L) * fOp L b (Vop L)
def K1 : HL L →L[ℂ] HL L := AL L * fOp L b (Vop L) - fOp L b (Vop L) * AL L
def K2 : HL L →L[ℂ] HL L := (Vop L * fOp L b (Uop L) - fOp L b (Uop L) * Vop L) * fOp L b (Vop L)
/-- (5.2) -/
def YL (m : ℕ) : HL L →L[ℂ] HL L :=
  (1 / 32 : ℂ) • (star (FF L b) * WL L m * FF L b) - star (K1 L b) * K1 L b
    - (1 / 16 : ℂ) • (star (K2 L b) * K2 L b)

/-- Step 1: `YL` satisfies (5.1) -/
theorem YL_spec (m : ℕ) (hL : L = 8 * m) (u : HL L) (x y : ℝ) :
    (⟪u, YL L b m u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2 := sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂` for unitary `R`, `N_f = ∑ |k||cₖ|` -/
theorem hsNorm_comm_fOp_le (X R : HL L →L[ℂ] HL L) (hR : R ∈ unitary _) :
    hsNorm (X * fOp L b R - fOp L b R * X) ≤ ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖b.c k‖) * hsNorm (X * R - R * X) := sorry
theorem hsNormSq_K1_K2_le (hL : 8 ∣ L) :
    hsNormSq (K1 L b) ≤ 8 * ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖b.c k‖) ^ 2 ∧
    hsNormSq (K2 L b) ≤ 8 * ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖b.c k‖) ^ 2 := sorry

/-- Step 3: `U^L e_{p,q} = σ_q e_{p,q}`, hence the diagonal of `g(U)` is within `τ_L` of `g₀` -/
theorem diag_gU (x : Tor L) :
    ‖⟪EuclideanSpace.single x (1 : ℂ), cfc (fun z : ℂ => ((b.f z ^ 2 : ℝ) : ℂ)) (Uop L)
        (EuclideanSpace.single x (1 : ℂ))⟫_ℂ - b.gc 0‖
      ≤ ∑' k : {k : ℤ // L ≤ |k|}, ‖b.gc k‖ := sorry
theorem diag_FFstar_ge : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ [NeZero L] (x : Tor L),
    (b.gc 0).re ^ 2 / 4 ≤ ‖(star (FF L b)) (EuclideanSpace.single x (1 : ℂ))‖ ^ 2 := sorry

/-- **Proposition 5.1** -/
theorem frameError_ge_log :
    ∃ c : ℝ, 0 < c ∧ ∃ C₀ : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
      c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
end Torus

/-! ## §6  The compact example -/
section PartB

def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- the blocks `λⱼ (A_{Lⱼ} + i B_{Lⱼ})` -/
def blk (j : ℕ) : HL (Lseq j) →L[ℂ] HL (Lseq j) :=
  (lam j : ℂ) • (AL (Lseq j) + I • BL (Lseq j))
lemma norm_blk_le (j : ℕ) : ‖blk j‖ ≤ 2 * lam j := sorry
lemma norm_blk_le_one (j : ℕ) : ‖blk j‖ ≤ 1 := sorry

def Tex : lp (fun j => HL (Lseq j)) 2 →L[ℂ] lp (fun j => HL (Lseq j)) 2 :=
  blockDiag blk 1 norm_blk_le_one

lemma Tex_compact : IsCompactOperator Tex := sorry
/-- by (1.1) and Lemma 4.1: `‖[T*,T]‖₁ ≤ 8 ∑ 4⁻ʲ` -/
lemma Tex_almostNormal : IsTraceClass (selfComm Tex) := sorry
lemma frameError_blk_unbounded :
    ¬ Summable (fun j => frameError (lam j • AL (Lseq j)) (lam j • BL (Lseq j))) := sorry  -- via (1.3), 5.1

/-- **Theorem 1.1 (b)** (universe-polymorphic in `K`). -/
theorem theorem_1_1_b : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (T : H →L[ℂ] H),
    IsCompactOperator T ∧ IsTraceClass (selfComm T) ∧
    ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry
end PartB
end Dilation
