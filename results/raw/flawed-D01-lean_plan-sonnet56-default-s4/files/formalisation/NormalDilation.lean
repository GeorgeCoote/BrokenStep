/-
  Skeleton of a formalisation of Theorem 1.1 of
  "Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class".

  Conventions
  * Mathlib's inner product is linear in the SECOND variable: paper ⟨u, ψ⟩ = ⟪ψ, u⟫_ℂ.
  * Block indices start at 0 here (the paper starts at 1).
  * `sorry` marks a proof still to be written.  No `axiom` is declared.
-/
import Mathlib

noncomputable section

open scoped InnerProductSpace ENNReal ComplexStarModule
open ContinuousLinearMap Filter TopologicalSpace

namespace NormalDilation

/-! ## 0. Definitions -/

section Defs

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def IsParsevalFrame {ι : Type*} [Fintype ι] (ψ : ι → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost {ι : Type*} [Fintype ι] (A B : H →L[ℂ] H) (ψ : ι → H) (x y : ι → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

def frameCosts (A B : H →L[ℂ] H) : Set ℝ :=
  {c | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧ frameCost A B ψ x y = c}

/-- `d(A,B)` of (1.2).  Meaningful only for finite-dimensional `H` (else `sInf ∅ = 0`). -/
def frameError (A B : H →L[ℂ] H) : ℝ := sInf (frameCosts A B)

/-- Squared Hilbert–Schmidt norm, `∞` outside `S₂`.  Basis-free. -/
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- Trace norm, `∞` outside `S₁`.  Basis-free. -/
def traceNorm (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

def selfComm [CompleteSpace H] (T : H →L[ℂ] H) : H →L[ℂ] H := star T * T - T * star T

def IsAlmostNormal [CompleteSpace H] (T : H →L[ℂ] H) : Prop := traceNorm (selfComm T) < ⊤

/-- `T ⊕ S` on the Hilbert space direct sum. -/
def opSum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  (e.symm : H × K →L[ℂ] WithLp 2 (H × K)) ∘L (T.prodMap S) ∘L (e : WithLp 2 (H × K) →L[ℂ] H × K)

/-- A choice of `K`, `S` and a bounded normal `M` on `H ⊕ K`. -/
structure Dilation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  K : Type
  [ng : NormedAddCommGroup K]
  [ip : InnerProductSpace ℂ K]
  [cs : CompleteSpace K]
  [sep : SeparableSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Dilation.ng Dilation.ip Dilation.cs Dilation.sep

/-- `‖T ⊕ S - M‖₂²` -/
def Dilation.cost [CompleteSpace H] (D : Dilation H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  hsSq (opSum T D.S - D.M)

end Defs

/-! ### Block diagonal operators on `lp E 2` -/

section Blocks

variable {ι : Type*} {E G : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]

lemma blockMap_bound (F : ∀ i, E i →L[ℂ] G i) (C : ℝ) (hF : ∀ i, ‖F i‖ ≤ C)
    (f : lp E 2) (s : Finset ι) :
    ∑ i ∈ s, ‖F i (f i)‖ ^ (2 : ℝ≥0∞).toReal ≤ (max C 0 * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  calc ∑ i ∈ s, ‖F i (f i)‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ s, (max C 0) ^ (2 : ℝ≥0∞).toReal * ‖f i‖ ^ (2 : ℝ≥0∞).toReal := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          ((F i).le_of_opNorm_le ((hF i).trans (le_max_left _ _)) _) h2.le
    _ = (max C 0) ^ (2 : ℝ≥0∞).toReal * ∑ i ∈ s, ‖f i‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [Finset.mul_sum]
    _ ≤ (max C 0) ^ (2 : ℝ≥0∞).toReal * ‖f‖ ^ (2 : ℝ≥0∞).toReal :=
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow h2 f s)
          (Real.rpow_nonneg (le_max_right _ _) _)
    _ = _ := (Real.mul_rpow (le_max_right _ _) (norm_nonneg _)).symm

/-- `⊕ F i`, for a uniformly bounded family. -/
def blockMap (F : ∀ i, E i →L[ℂ] G i) (C : ℝ) (hF : ∀ i, ‖F i‖ ≤ C) :
    lp E 2 →L[ℂ] lp G 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => F i (f i), memℓp_gen' (blockMap_bound F C hF f)⟩
      map_add' := fun f g => by
        ext i; exact (congrArg (F i) (rfl : (f + g) i = f i + g i)).trans (map_add _ _ _)
      map_smul' := fun c f => by
        ext i; exact (congrArg (F i) (rfl : (c • f) i = c • f i)).trans (map_smul _ _ _) }
    (max C 0)
    (fun f => lp.norm_le_of_forall_sum_le (by norm_num)
      (mul_nonneg (le_max_right _ _) (norm_nonneg _)) (blockMap_bound F C hF f))

end Blocks

/-! ## 1. Standard facts missing from Mathlib (prove, or temporarily assume) -/

section Standard

variable {H K G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] K) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := sorry

theorem hsSq_adjoint (X : H →L[ℂ] K) : hsSq (adjoint X) = hsSq X := sorry

theorem hsSq_comp_le (Y : K →L[ℂ] G) (X : H →L[ℂ] K) :
    hsSq (Y ∘L X) ≤ ‖Y‖ₑ ^ 2 * hsSq X := sorry

theorem hsSq_parallelogram (X Y : H →L[ℂ] K) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * (hsSq X + hsSq Y) := sorry

theorem traceNorm_adjoint_comp_le (X Y : H →L[ℂ] K) (hX : hsSq X < ⊤) (hY : hsSq Y < ⊤) :
    traceNorm (adjoint X ∘L Y) < ⊤ := sorry

theorem traceNorm_add_le (X Y : H →L[ℂ] K) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := sorry

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, FiniteDimensional ℂ (E i)] [∀ i, CompleteSpace (E i)]

theorem isCompactOperator_blockMap (F : ∀ i, E i →L[ℂ] E i) (C : ℝ) (hF : ∀ i, ‖F i‖ ≤ C) :
    IsCompactOperator (blockMap F C hF) ↔ Tendsto (fun i => ‖F i‖) atTop (nhds 0) := sorry

theorem traceNorm_selfComm_blockMap_le (F : ∀ i, E i →L[ℂ] E i) (C : ℝ) (hF : ∀ i, ‖F i‖ ≤ C) :
    traceNorm (selfComm (blockMap F C hF)) ≤ ∑' i, traceNorm (selfComm (F i)) := sorry

end Standard

/-! ## 2. Frame errors and intertwiners (paper §2) -/

section FrameError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma frameCost_nonneg {ι : Type*} [Fintype ι] (A B : H →L[ℂ] H) (ψ : ι → H) (x y : ι → ℝ) :
    0 ≤ frameCost A B ψ x y :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := by
  refine Real.sInf_nonneg fun c hc => ?_
  obtain ⟨n, ψ, x, y, -, rfl⟩ := hc
  exact frameCost_nonneg ..

lemma frameCosts_nonempty [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) :
    (frameCosts A B).Nonempty :=
  ⟨_, _, stdOrthonormalBasis ℂ H, 0, 0,
    fun u => (stdOrthonormalBasis ℂ H).sum_sq_norm_inner_right u, rfl⟩

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := sorry

/-- Moving a label into `[-‖A‖, ‖A‖]` does not increase the error.  REPAIRS (3.2). -/
lemma clamp_label [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : ℝ) (u : H) :
    ‖A u - ((max (-‖A‖) (min x ‖A‖) : ℝ) : ℂ) • u‖ ≤ ‖A u - (x : ℂ) • u‖ := by
  have expand : ∀ t : ℝ, ‖A u - (t : ℂ) • u‖ ^ 2
      = ‖A u‖ ^ 2 - 2 * t * (⟪A u, u⟫_ℂ).re + t ^ 2 * ‖u‖ ^ 2 := by
    intro t
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    simp
    ring
  have hr : |(⟪A u, u⟫_ℂ).re| ≤ ‖A‖ * ‖u‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg _)
  obtain ⟨h1, h2⟩ := abs_le.mp hr
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [expand, expand]
  have ha : 0 ≤ ‖A‖ := norm_nonneg _
  have hu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  rcases le_total x ‖A‖ with hx | hx
  · rcases le_total (-‖A‖) x with hx' | hx'
    · rw [min_eq_left hx, max_eq_right hx']
    · rw [min_eq_left hx, max_eq_left hx']
      nlinarith [mul_nonneg (sub_nonneg.2 hx')
        (show 0 ≤ (‖A‖ - x) * ‖u‖ ^ 2 + 2 * (⟪A u, u⟫_ℂ).re by
          nlinarith [mul_le_mul_of_nonneg_right (show 2 * ‖A‖ ≤ ‖A‖ - x by linarith) hu])]
  · rw [min_eq_right hx, max_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hx)
      (show 0 ≤ (x + ‖A‖) * ‖u‖ ^ 2 - 2 * (⟪A u, u⟫_ℂ).re by
        nlinarith [mul_le_mul_of_nonneg_right (show 2 * ‖A‖ ≤ x + ‖A‖ by linarith) hu])]

/-- `diag(x)` on `ℂⁿ`. -/
def diagOp {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))

/-- The paper's (3.2) claims `‖C‖ ≤ ‖J A‖ + ‖C J - J A‖₂`.  This is FALSE for a general
frame: a zero frame vector may carry any label.  Here `A = 0`, `J u = (u, 0)`, `C = diag(0,1)`. -/
theorem eq_3_2_is_false :
    ∃ (J : EuclideanSpace ℂ (Fin 1) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) (x : Fin 2 → ℝ),
      diagOp x ∘L J.toContinuousLinearMap = 0 ∧ diagOp x ≠ 0 := by
  let L : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun u => WithLp.toLp 2 ![u 0, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }
  have hL : ∀ u, ‖L u‖ = ‖u‖ := fun u => by
    simp [L, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine ⟨⟨L, hL⟩, ![0, 1], ?_, ?_⟩
  · ext u i
    fin_cases i <;> simp [L, diagOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      (T (EuclideanSpace.single 1 1)).ofLp 1) h
    simp [diagOp] at this

/-- Lemma 2.1(ii), repaired: the labels are bounded by the operator norms. -/
theorem exists_isometry_of_frame [FiniteDimensional ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (x y : Fin n → ℝ),
      (∀ i, |x i| ≤ ‖A‖) ∧ (∀ i, |y i| ≤ ‖B‖) ∧
      hsSq (diagOp x ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsSq (diagOp y ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        ≤ ENNReal.ofReal (frameError A B + δ) := sorry

/-- Lemma 2.1(i). -/
theorem frameError_le_of_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B)
      ≤ hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

end FrameError

/-! ## 3. Theorem 1.1(a) (paper §3) -/

section PartA

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, FiniteDimensional ℂ (E j)] [∀ j, CompleteSpace (E j)]
variable (A B : ∀ j, E j →L[ℂ] E j) (C : ℝ) (hC : ∀ j, ‖A j + Complex.I • B j‖ ≤ C)

/-- `T = ⊕ (A_j + i B_j)` -/
abbrev blockT : lp E 2 →L[ℂ] lp E 2 := blockMap (fun j => A j + Complex.I • B j) C hC

variable (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
include hA hB

/-- The lower bound in (1.4); no separability needed. -/
theorem tsum_frameError_le_hsSq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
    (hM : IsStarNormal M) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (opSum (blockT A B C hC) S - M) := sorry

/-- First half of the upper bound: the block-wise construction of `M₀` on `⊕ ℂ^{n_j}`. -/
theorem exists_block_intertwiner (hd : Summable fun j => frameError (A j) (B j))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (_ : SeparableSpace K₀) (J : lp E 2 →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀),
      IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L blockT A B C hC)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap
            - J.toContinuousLinearMap ∘L adjoint (blockT A B C hC))
        ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ ∧
      (IsCompactOperator (blockT A B C hC) → IsCompactOperator M₀) := sorry

omit hA hB in
/-- Second half: compression of `M₀` to `(J H)ᗮ`.  Independent of the block structure. -/
theorem dilation_of_intertwiner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K₀ : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] [SeparableSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀)
    (hfin : hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap
            - J.toContinuousLinearMap ∘L adjoint T) < ⊤) :
    ∃ D : Dilation H,
      D.cost T ≤ hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T) ∧
      IsAlmostNormal D.S ∧
      (IsCompactOperator M₀ → IsCompactOperator D.S ∧ IsCompactOperator D.M) := sorry

/-! ### Assembly (complete proofs from the statements above) -/

theorem exists_dilation_of_summable (hd : Summable fun j => frameError (A j) (B j))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : Dilation (lp E 2),
      D.cost (blockT A B C hC)
        ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ ∧
      IsAlmostNormal D.S ∧
      (IsCompactOperator (blockT A B C hC) → IsCompactOperator D.S ∧ IsCompactOperator D.M) := by
  obtain ⟨K₀, _, _, _, _, J, M₀, hM₀, hle, hcpt⟩ :=
    exists_block_intertwiner A B C hC hA hB hd δ hδ
  have hfin : 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => frameError_nonneg _ _) hd]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  obtain ⟨D, h1, h2, h3⟩ :=
    dilation_of_intertwiner (blockT A B C hC) J M₀ hM₀ (hle.trans_lt hfin)
  exact ⟨D, h1.trans hle, h2, fun h => h3 (hcpt h)⟩

/-- Theorem 1.1(a), inequality (1.4). -/
theorem theorem_1_1a_bounds :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j))
        ≤ (⨅ D : Dilation (lp E 2), D.cost (blockT A B C hC)) ∧
    (⨅ D : Dilation (lp E 2), D.cost (blockT A B C hC))
        ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := by
  refine ⟨le_iInf fun D => tsum_frameError_le_hsSq A B C hC hA hB D.S D.M D.normal, ?_⟩
  by_cases htop : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) = ⊤
  · rw [htop, ENNReal.mul_top two_ne_zero]; exact le_top
  have hd : Summable fun j => frameError (A j) (B j) :=
    (ENNReal.summable_toReal htop).congr fun j => ENNReal.toReal_ofReal (frameError_nonneg _ _)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨D, h, -⟩ := exists_dilation_of_summable A B C hC hA hB hd δ (by exact_mod_cast hδ)
  exact (iInf_le _ D).trans (by simpa using h)

/-- Theorem 1.1(a), "in particular". -/
theorem theorem_1_1a_iff :
    (∃ D : Dilation (lp E 2), D.cost (blockT A B C hC) < ⊤)
      ↔ Summable fun j => frameError (A j) (B j) := by
  constructor
  · rintro ⟨D, hD⟩
    have htop := ((tsum_frameError_le_hsSq A B C hC hA hB D.S D.M D.normal).trans_lt hD).ne
    exact (ENNReal.summable_toReal htop).congr
      fun j => ENNReal.toReal_ofReal (frameError_nonneg _ _)
  · intro hd
    obtain ⟨D, h, -⟩ := exists_dilation_of_summable A B C hC hA hB hd 1 one_pos
    refine ⟨D, h.trans_lt ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => frameError_nonneg _ _) hd]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- Theorem 1.1(a), additional properties. -/
theorem theorem_1_1a_extra (hd : Summable fun j => frameError (A j) (B j)) :
    ∃ D : Dilation (lp E 2), D.cost (blockT A B C hC) < ⊤ ∧ IsAlmostNormal D.S ∧
      (IsCompactOperator (blockT A B C hC) → IsCompactOperator D.S ∧ IsCompactOperator D.M) := by
  obtain ⟨D, h, h'⟩ := exists_dilation_of_summable A B C hC hA hB hd 1 one_pos
  refine ⟨D, h.trans_lt ?_, h'⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => frameError_nonneg _ _) hd]
  exact ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

end PartA

/-! ## 4. Signed shifts on the torus (paper §4) -/

section Torus

variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev TorusSpace := EuclideanSpace ℂ (Torus L)

/-- `s(p,q)` -/
def sgn (p q : ZMod L) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def U : TorusSpace L →L[ℂ] TorusSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Torus L => if a = (b.1 + 1, b.2) then sgn L b.1 b.2 else 0)

/-- `V e_{p,q} = e_{p,q+1}` -/
def V : TorusSpace L →L[ℂ] TorusSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Torus L => if a = (b.1, b.2 + 1) then 1 else 0)

def AL : TorusSpace L →L[ℂ] TorusSpace L := (ℜ (U L) : TorusSpace L →L[ℂ] TorusSpace L)
def BL : TorusSpace L →L[ℂ] TorusSpace L := (ℜ (V L) : TorusSpace L →L[ℂ] TorusSpace L)

theorem U_single (p q : ZMod L) :
    U L (EuclideanSpace.single (p, q) 1) = sgn L p q • EuclideanSpace.single (p + 1, q) 1 := sorry
theorem V_single (p q : ZMod L) :
    V L (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry
theorem U_unitary : U L ∈ unitary (TorusSpace L →L[ℂ] TorusSpace L) := sorry
theorem V_unitary : V L ∈ unitary (TorusSpace L →L[ℂ] TorusSpace L) := sorry

/-- Lemma 4.1 (the paper has `L = 8m`). -/
theorem hsSq_comm_UV (h : 8 ∣ L) : hsSq (U L * V L - V L * U L) = 8 := sorry
theorem traceNorm_comm_AB (h : 8 ∣ L) : traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

end Torus

/-- The cyclic Poincaré inequality with holonomy `-1`: the core of Lemma 4.2. -/
theorem cyclic_poincare {ℓ : ℕ} [NeZero ℓ] (v θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hol : ∏ i, θ i = -1) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2 := sorry

/-- Number of edges of `γ_r`. -/
abbrev loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

instance (r : ℕ) : NeZero (loopLen r) := ⟨by unfold loopLen; omega⟩

/-- `γ_r`: the boundary of `[-r, r+1]²`, counterclockwise from `(-r,-r)`. -/
def loop (L r : ℕ) (k : ZMod (loopLen r)) : Torus L :=
  let n : ℤ := 2 * r + 1
  let t : ℤ := k.val
  let c : ℤ × ℤ :=
    if t < n then (-r + t, -r)
    else if t < 2 * n then (r + 1, -r + (t - n))
    else if t < 3 * n then (r + 1 - (t - 2 * n), r + 1)
    else (-r, r + 1 - (t - 3 * n))
  ((c.1 : ZMod L), (c.2 : ZMod L))

/-- The diagonal of `W_L`, `L = 8m`. -/
def weight (m : ℕ) [NeZero m] (a : Torus (8 * m)) : ℝ :=
  ∑ r ∈ Finset.range m,
    if a ∈ Set.range (loop (8 * m) r) then 4 / (loopLen r : ℝ) ^ 2 else 0

def WL (m : ℕ) [NeZero m] : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun a => (weight m a : ℂ))

theorem loop_injective (m r : ℕ) [NeZero m] (hr : r < m) :
    Function.Injective (loop (8 * m) r) := sorry

theorem loop_disjoint (m r r' : ℕ) [NeZero m] (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (Set.range (loop (8 * m) r)) (Set.range (loop (8 * m) r')) := sorry

/-- (4.3) -/
theorem sum_weight_ge (m : ℕ) [NeZero m] : Real.log (2 * m) / 2 ≤ ∑ a, weight m a := sorry

/-- Lemma 4.2 -/
theorem weight_le (m : ℕ) [NeZero m] (ζ η : Circle) (u : TorusSpace (8 * m)) :
    ∑ a, weight m a * ‖u a‖ ^ 2
      ≤ ‖U (8 * m) u - (ζ : ℂ) • u‖ ^ 2 + ‖V (8 * m) u - (η : ℂ) • u‖ ^ 2 := sorry

/-! ## 5. Logarithmic growth of the frame error (paper §5) -/

/-- A concrete smooth cutoff: on the circle `z = e^{iθ}` it is `smoothTransition (2 sin θ - 1)`,
so it lies in `[0,1]`, vanishes when `Im z ≤ 1/2`, and equals `1` at `i`. -/
def cutoff (z : ℂ) : ℝ := Real.smoothTransition (2 * z.im - 1)

def cutoffC : C(UnitAddCircle, ℂ) where
  toFun t := cutoff (AddCircle.toCircle t : ℂ)
  continuous_toFun := by
    have h : Continuous fun z : ℂ => cutoff z :=
      Real.smoothTransition.continuous.comp ((continuous_const.mul Complex.continuous_im).sub
        continuous_const)
    exact Complex.continuous_ofReal.comp
      (h.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle))

/-- `N_f = Σ |k| |c_k|` -/
def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖AddCircle.fourierCoeff cutoffC k‖

theorem summable_Nf : Summable fun k : ℤ => |(k : ℝ)| * ‖AddCircle.fourierCoeff cutoffC k‖ := sorry

section FunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- `f(R)` -/
def fOp (R : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun z : ℂ => (cutoff z : ℂ)) R

/-- Fourier expansion of `h(R)` for unitary `R`. -/
theorem hasSum_cfc_unitary (R : unitary (H →L[ℂ] H)) (h : ℂ → ℂ) (hc : Continuous h)
    (g : C(UnitAddCircle, ℂ)) (hg : ∀ t, g t = h (AddCircle.toCircle t : ℂ))
    (hs : Summable (AddCircle.fourierCoeff g)) :
    HasSum (fun k : ℤ => AddCircle.fourierCoeff g k • ((R ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
      (cfc h (R : H →L[ℂ] H)) := sorry

/-- `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂` -/
theorem hsSq_comm_fOp_le (R X : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsSq (X * fOp R - fOp R * X) ≤ ENNReal.ofReal (Nf ^ 2) * hsSq (X * R - R * X) := sorry

/-- The spectral estimate `‖(R-ζ) f(R) v‖ ≤ 4 ‖(Re R - x) v‖`. -/
theorem norm_sub_fOp_le (R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) (x : ℝ) (ζ : Circle)
    (hx : (ζ : ℂ).re = x) (hζ : 0 ≤ (ζ : ℂ).im) (v : H) :
    ‖R (fOp R v) - (ζ : ℂ) • fOp R v‖
      ≤ 4 * ‖(ℜ R : H →L[ℂ] H) v - (x : ℂ) • v‖ := sorry

/-- Step 1 of Proposition 5.1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError (A B Y : H →L[ℂ] H)
    (hY : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re
      ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := sorry

end FunctionalCalculus

section TestOperator

variable (m : ℕ) [NeZero m]

def Fop : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) := fOp (U (8 * m)) * fOp (V (8 * m))
def K₁ : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  AL (8 * m) * fOp (V (8 * m)) - fOp (V (8 * m)) * AL (8 * m)
def K₂ : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  (V (8 * m) * fOp (U (8 * m)) - fOp (U (8 * m)) * V (8 * m)) * fOp (V (8 * m))

/-- (5.2) -/
def YL : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  (1 / 32 : ℂ) • (star (Fop m) * WL m * Fop m) - star (K₁ m) * K₁ m
    - (1 / 16 : ℂ) • (star (K₂ m) * K₂ m)

/-- (5.1) for `YL` -/
theorem YL_le (u : TorusSpace (8 * m)) (x y : ℝ) :
    (⟪u, YL m u⟫_ℂ).re
      ≤ ‖AL (8 * m) u - (x : ℂ) • u‖ ^ 2 + ‖BL (8 * m) u - (y : ℂ) • u‖ ^ 2 := sorry

end TestOperator

/-- Steps 2 and 3. -/
theorem trace_YL_ge : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀
      ≤ (LinearMap.trace ℂ _ (YL m : TorusSpace (8 * m) →ₗ[ℂ] TorusSpace (8 * m))).re := sorry

/-- Proposition 5.1 (assembled). -/
theorem proposition_5_1 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (AL (8 * m)) (BL (8 * m)) := by
  obtain ⟨c, hc, C₀, h⟩ := trace_YL_ge
  exact ⟨c, hc, C₀, fun m _ => (h m).trans (trace_le_frameError _ _ _ (YL_le m))⟩

/-! ## 6. Theorem 1.1(b) (paper §6) -/

def mj (j : ℕ) : ℕ := 2 ^ 8 ^ (j + 1)
instance (j : ℕ) : NeZero (mj j) := ⟨by unfold mj; positivity⟩
def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

abbrev Ej (j : ℕ) := TorusSpace (8 * mj j)
def Aj (j : ℕ) : Ej j →L[ℂ] Ej j := (lam j : ℂ) • AL (8 * mj j)
def Bj (j : ℕ) : Ej j →L[ℂ] Ej j := (lam j : ℂ) • BL (8 * mj j)

theorem Aj_selfAdjoint (j : ℕ) : IsSelfAdjoint (Aj j) :=
  IsSelfAdjoint.smul (Complex.conj_ofReal _) (ℜ (U (8 * mj j))).2
theorem Bj_selfAdjoint (j : ℕ) : IsSelfAdjoint (Bj j) :=
  IsSelfAdjoint.smul (Complex.conj_ofReal _) (ℜ (V (8 * mj j))).2

theorem norm_Tj_le (j : ℕ) : ‖Aj j + Complex.I • Bj j‖ ≤ 2 * lam j := sorry

theorem lam_le_one (j : ℕ) : lam j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem norm_Tj_le_two (j : ℕ) : ‖Aj j + Complex.I • Bj j‖ ≤ 2 :=
  (norm_Tj_le j).trans (by linarith [lam_le_one j])

/-- The counterexample operator. -/
def Tex : lp Ej 2 →L[ℂ] lp Ej 2 := blockT Aj Bj 2 norm_Tj_le_two

theorem Tex_compact : IsCompactOperator Tex := by
  refine (isCompactOperator_blockMap (E := Ej) (fun j => Aj j + Complex.I • Bj j) 2
    norm_Tj_le_two).2 (squeeze_zero (fun _ => norm_nonneg _) norm_Tj_le ?_)
  have : Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa [lam] using this.const_mul 2

/-- `Σ λ_j² ‖[A,B]‖₁` is summable (uses (1.1) and Lemma 4.1). -/
theorem tsum_traceNorm_selfComm_lt_top :
    ∑' j, traceNorm (selfComm (Aj j + Complex.I • Bj j)) < ⊤ := sorry

theorem Tex_almostNormal : IsAlmostNormal Tex :=
  (traceNorm_selfComm_blockMap_le (E := Ej) (fun j => Aj j + Complex.I • Bj j) 2
    norm_Tj_le_two).trans_lt tsum_traceNorm_selfComm_lt_top

theorem not_summable_frameError : ¬ Summable fun j => frameError (Aj j) (Bj j) := by
  intro hs
  obtain ⟨c, hc, C₀, h⟩ := proposition_5_1
  have key : ∀ j : ℕ, c * Real.log 2 * 2 ^ (j + 1) - |C₀| ≤ frameError (Aj j) (Bj j) := by
    intro j
    have hlam : lam j ^ 2 = (1 / 4) ^ (j + 1) := by
      rw [lam, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hlog : (8 : ℝ) ^ (j + 1) * Real.log 2 ≤ Real.log (8 * (mj j : ℝ)) := by
      have : Real.log (mj j : ℝ) = (8 : ℝ) ^ (j + 1) * Real.log 2 := by
        simp [mj, Real.log_pow]
      rw [← this]
      have hpos : (0 : ℝ) < mj j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact Real.log_le_log hpos (by linarith)
    have h84 : ((1 : ℝ) / 4) ^ (j + 1) * 8 ^ (j + 1) = 2 ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    have h41 : ((1 : ℝ) / 4) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h40 : (0 : ℝ) ≤ (1 / 4) ^ (j + 1) := by positivity
    rw [Aj, Bj, frameError_smul, hlam]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (mj j)) h40)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hc.le) h40
    have h2 : (1 / 4) ^ (j + 1) * C₀ ≤ |C₀| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h40).trans
        (mul_le_of_le_one_left (abs_nonneg _) h41)
    have h3 : (1 / 4) ^ (j + 1) * (c * ((8 : ℝ) ^ (j + 1) * Real.log 2))
        = c * Real.log 2 * 2 ^ (j + 1) := by
      rw [← h84]; ring
    rw [mul_sub]; linarith
  have htop : Tendsto (fun j : ℕ => c * Real.log 2 * 2 ^ (j + 1) - |C₀|) atTop atTop := by
    have h2 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (j + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-|C₀|)
      (h2.const_mul_atTop (mul_pos hc (Real.log_pos one_lt_two)))
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono key htop) 0 hs.tendsto_atTop_zero

/-- Theorem 1.1(b). -/
theorem theorem_1_1b :
    IsCompactOperator Tex ∧ IsAlmostNormal Tex ∧
    ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Ej 2 × K) →L[ℂ] WithLp 2 (lp Ej 2 × K)),
      IsStarNormal M → hsSq (opSum Tex S - M) = ⊤ := by
  refine ⟨Tex_compact, Tex_almostNormal, fun K _ _ _ S M hM => ?_⟩
  refine top_le_iff.1 (le_trans (top_le_iff.2 ?_)
    (tsum_frameError_le_hsSq Aj Bj 2 norm_Tj_le_two Aj_selfAdjoint Bj_selfAdjoint S M hM))
  by_contra htop
  exact not_summable_frameError <|
    (ENNReal.summable_toReal htop).congr fun j => ENNReal.toReal_ofReal (frameError_nonneg _ _)

/-! ## 7. Optional: Example 6.1 (not needed for Theorem 1.1) -/

theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0])
      (Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := sorry

end NormalDilation
