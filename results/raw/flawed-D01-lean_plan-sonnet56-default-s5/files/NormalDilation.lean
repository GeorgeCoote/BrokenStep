/-
Skeleton for a formalisation of Theorem 1.1 of
"Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class".

`sorry` marks a proof obligation. No `axiom` is declared.
Mathlib's inner product is linear in the SECOND variable: the paper's ⟨u, v⟩ is `⟪v, u⟫_ℂ`.
-/
import Mathlib

open scoped InnerProductSpace ENNReal NNReal lp ComplexOrder
open Filter Topology

noncomputable section

namespace NormalDilation

/-! ## §0  Hilbert–Schmidt and trace norms (not in Mathlib) -/

section Ideals

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `‖X‖₂²`, equal to `∞` iff `X` is not Hilbert–Schmidt. -/
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- `‖X‖₁`, equal to `∞` iff `X` is not trace class. -/
def traceNorm (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

def selfComm (T : H →L[ℂ] H) : H →L[ℂ] H := star T * T - T * star T

def IsAlmostNormal (T : H →L[ℂ] H) : Prop := traceNorm (selfComm T) ≠ ⊤

theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] K) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := sorry

theorem hsSq_adjoint (X : H →L[ℂ] K) : hsSq (ContinuousLinearMap.adjoint X) = hsSq X := sorry

theorem hsSq_comp_le_left {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (Y : K →L[ℂ] G) (X : H →L[ℂ] K) :
    hsSq (Y ∘L X) ≤ ‖Y‖ₑ ^ 2 * hsSq X := sorry

theorem hsSq_comp_le_right {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (X : H →L[ℂ] K) (Y : G →L[ℂ] H) :
    hsSq (X ∘L Y) ≤ hsSq X * ‖Y‖ₑ ^ 2 := sorry

theorem hsSq_parallelogram (F G : H →L[ℂ] K) :
    hsSq (F + G) + hsSq (F - G) = 2 * hsSq F + 2 * hsSq G := sorry

theorem traceNorm_sub_le (X Y : H →L[ℂ] H) :
    traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := sorry

theorem traceNorm_comp_adjoint_le (X : H →L[ℂ] K) :
    traceNorm (X ∘L ContinuousLinearMap.adjoint X) ≤ hsSq X := sorry

end Ideals

/-! ## §1–2  Frames and the frame error -/

section Frames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def IsParsevalFrame {n : ℕ} (ψ : Fin n → E) : Prop :=
  ∀ u : E, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The sum in (1.2). -/
def frameCost (A B : E →L[ℂ] E) {n : ℕ} (ψ : Fin n → E) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2 + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)

def frameCosts (A B : E →L[ℂ] E) : Set ℝ :=
  {r | ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧ r = frameCost A B ψ x y}

/-- The frame error `𝔡(A, B)`. -/
def frameError (A B : E →L[ℂ] E) : ℝ := sInf (frameCosts A B)

/- `sInf ∅ = 0` in `ℝ`, so this lemma is needed before `frameError` means anything. -/
theorem frameCosts_nonempty [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) :
    (frameCosts A B).Nonempty := by
  refine ⟨_, _, stdOrthonormalBasis ℂ E, fun _ => 0, fun _ => 0, fun u => ?_, rfl⟩
  exact (stdOrthonormalBasis ℂ E).sum_sq_norm_inner_right u

theorem frameCosts_bddBelow (A B : E →L[ℂ] E) : BddBelow (frameCosts A B) := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, ψ, x, y, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => by positivity

theorem frameError_nonneg (A B : E →L[ℂ] E) : 0 ≤ frameError A B := by
  apply Real.sInf_nonneg
  rintro r ⟨n, ψ, x, y, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => by positivity

theorem frameError_le {A B : E →L[ℂ] E} {n : ℕ} {ψ : Fin n → E} {x y : Fin n → ℝ}
    (hψ : IsParsevalFrame ψ) : frameError A B ≤ frameCost A B ψ x y :=
  csInf_le (frameCosts_bddBelow A B) ⟨n, ψ, x, y, hψ, rfl⟩

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ E] (c : ℝ) (A B : E →L[ℂ] E) :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = c ^ 2 * frameError A B := sorry

theorem IsParsevalFrame.sum_inner_eq_trace [FiniteDimensional ℂ E] {n : ℕ} {ψ : Fin n → E}
    (hψ : IsParsevalFrame ψ) (X : E →L[ℂ] E) :
    ∑ i, ⟪ψ i, X (ψ i)⟫_ℂ = LinearMap.trace ℂ E X.toLinearMap := sorry

/-! ### The repair of (3.2): labels may be truncated to `[-‖A‖, ‖A‖]`

The paper asserts `‖C_j‖ ≤ ‖A_j‖ + ε_j^{1/2}` for the labels of an arbitrary near-optimal frame.
That is false (`paper_3_2_fails` below); truncating the labels gives `‖C_j‖ ≤ ‖A_j‖`. -/

def truncate (a x : ℝ) : ℝ := max (-a) (min a x)

theorem abs_truncate_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |truncate a x| ≤ a := by
  unfold truncate
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem sq_norm_sub_smul (A : E →L[ℂ] E) (u : E) (x : ℝ) :
    ‖A u - (x : ℂ) • u‖ ^ 2 = ‖A u‖ ^ 2 - 2 * x * (⟪A u, u⟫_ℂ).re + x ^ 2 * ‖u‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  ring

theorem norm_sub_truncate_le (A : E →L[ℂ] E) (u : E) (x : ℝ) :
    ‖A u - (truncate ‖A‖ x : ℂ) • u‖ ≤ ‖A u - (x : ℂ) • u‖ := by
  have ha : 0 ≤ ‖A‖ := norm_nonneg A
  have key : |(⟪A u, u⟫_ℂ).re| ≤ ‖A‖ * ‖u‖ ^ 2 := by
    calc |(⟪A u, u⟫_ℂ).re| ≤ ‖⟪A u, u⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖A u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖u‖) * ‖u‖ := by gcongr; exact A.le_opNorm u
      _ = ‖A‖ * ‖u‖ ^ 2 := by ring
  rw [abs_le] at key
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_norm_sub_smul, sq_norm_sub_smul]
  unfold truncate
  rcases le_total x ‖A‖ with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-‖A‖) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h2)
        (show 0 ≤ (‖A‖ - x) * ‖u‖ ^ 2 + 2 * (⟪A u, u⟫_ℂ).re by
          nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg ‖u‖), key.1])]
  · rw [min_eq_left h1, max_eq_right (by linarith : -‖A‖ ≤ ‖A‖)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1)
      (show 0 ≤ (x + ‖A‖) * ‖u‖ ^ 2 - 2 * (⟪A u, u⟫_ℂ).re by
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg ‖u‖), key.2])]

/-- Near-optimal frames can be chosen with bounded labels. This replaces (3.2). -/
theorem exists_frame_bounded_labels [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
      (∀ i, |x i| ≤ ‖A‖) ∧ (∀ i, |y i| ≤ ‖B‖) ∧ frameCost A B ψ x y ≤ frameError A B + ε := by
  obtain ⟨r, ⟨n, ψ, x, y, hψ, rfl⟩, hr⟩ :=
    Real.lt_sInf_add_pos (frameCosts_nonempty A B) hε
  refine ⟨n, ψ, fun i => truncate ‖A‖ (x i), fun i => truncate ‖B‖ (y i), hψ,
    fun i => abs_truncate_le (norm_nonneg _) _, fun i => abs_truncate_le (norm_nonneg _) _, ?_⟩
  refine le_trans ?_ hr.le
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_truncate_le A _ _) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_truncate_le B _ _) 2

/-- Counterexample to the step (3.2): for `A = B = 0` on `ℂ`, a frame of cost `≤ ε`
can carry an arbitrarily large label. -/
theorem paper_3_2_fails (ε R : ℝ) (hε : 0 < ε) :
    ∃ (ψ : Fin 2 → ℂ) (x y : Fin 2 → ℝ), IsParsevalFrame ψ ∧
      frameCost (0 : ℂ →L[ℂ] ℂ) 0 ψ x y ≤ ε ∧ ∃ i, R < |x i| := by
  set s := Real.sqrt ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hε
  set t := s / (s + |R| + 1) with ht
  have hden : 0 < s + |R| + 1 := by positivity
  have ht0 : 0 < t := div_pos hs0 hden
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]; linarith [abs_nonneg R]
  have hc : 0 ≤ 1 - t ^ 2 := by nlinarith
  refine ⟨![(Real.sqrt (1 - t ^ 2) : ℂ), (t : ℂ)], ![0, s / t], ![0, 0], ?_, ?_, 1, ?_⟩
  · intro u
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt hc]
    ring
  · have : (s / t) ^ 2 * t ^ 2 = ε := by
      rw [← mul_pow, div_mul_cancel₀ _ ht0.ne', hs, Real.sq_sqrt hε.le]
    simp [frameCost, Fin.sum_univ_two, mul_pow]
    exact this.le
  · have h : s / t = s + |R| + 1 := by
      rw [ht]; field_simp
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h, abs_of_pos hden]
    linarith [le_abs_self R]

/-! ### Lemma 2.1 -/

/-- `diag(x_ν)` on `ℂⁿ`. -/
def diagOp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))

/-- `J u = (⟨u, ψ_ν⟩)_ν`. -/
def analysisOp [FiniteDimensional ℂ E] {n : ℕ} (ψ : Fin n → E) :
    E →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => (innerSL ℂ (ψ i)).toLinearMap)

/-- Lemma 2.1(ii). -/
theorem lemma_2_1_ii [FiniteDimensional ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {n : ℕ} {ψ : Fin n → E}
    (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    Isometry (analysisOp ψ) ∧
      hsSq (diagOp x ∘L analysisOp ψ - analysisOp ψ ∘L A) +
        hsSq (diagOp y ∘L analysisOp ψ - analysisOp ψ ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y) := sorry

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- First half of Lemma 2.1(i): a finite "resolution of the identity" `Σ V_k* V_k = 1`
produces a Parseval frame. (Take `ψ_{k,l} = V_k* w_{k,l}`, `w_{k,·}` an ONB of `range V_k`.) -/
theorem exists_frame_of_resolution [FiniteDimensional ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {n : ℕ} (V : Fin n → E →L[ℂ] K)
    (hV : ∀ u, ∑ k, ‖V k u‖ ^ 2 = ‖u‖ ^ 2) (x y : Fin n → ℝ) :
    ∃ (m : ℕ) (ψ : Fin m → E) (x' y' : Fin m → ℝ), IsParsevalFrame ψ ∧
      ENNReal.ofReal (frameCost A B ψ x' y') =
        ∑ k, (hsSq (V k ∘L (A - (x k : ℂ) • 1)) + hsSq (V k ∘L (B - (y k : ℂ) • 1))) := sorry

/-- Second half: quantise the commuting pair with a continuous partition of unity `h_k` on
`spectrum ℂ (C + iD)` and set `V_k = √h_k(C + iD) ∘ J`. This replaces the joint spectral
measure used in the paper, which Mathlib does not have. -/
theorem exists_resolution_of_commuting [FiniteDimensional ℂ E] (A B : E →L[ℂ] E)
    (J : E →ₗᵢ[ℂ] K) {C D : K →L[ℂ] K} (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (V : Fin n → E →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ u, ∑ k, ‖V k u‖ ^ 2 = ‖u‖ ^ 2) ∧
      ∑ k, (hsSq (V k ∘L (A - (x k : ℂ) • 1)) + hsSq (V k ∘L (B - (y k : ℂ) • 1)))
        ≤ ((hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
              hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)) ^ (1 / 2 : ℝ)
            + ENNReal.ofReal δ * (2 * Module.finrank ℂ E : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 := sorry

/-- Lemma 2.1(i). -/
theorem lemma_2_1_i [FiniteDimensional ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (J : E →ₗᵢ[ℂ] K) {C D : K →L[ℂ] K}
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
        hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

end Frames

/-! ## §3  Direct sums and Theorem 1.1(a) -/

section DirectSums

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `T ⊕ S` on the Hilbert space sum `H ⊕ K`. -/
def dsum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

variable [CompleteSpace H]

/-- A choice of `(K, S, M)` for `T`, with `K` separable. -/
structure Dilation (T : H →L[ℂ] H) where
  K : Type
  [normed : NormedAddCommGroup K]
  [inner : InnerProductSpace ℂ K]
  [complete : CompleteSpace K]
  [separable : TopologicalSpace.SeparableSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Dilation.normed Dilation.inner Dilation.complete Dilation.separable

/-- `‖T ⊕ S - M‖₂²`. -/
def Dilation.defect {T : H →L[ℂ] H} (d : Dilation T) : ℝ≥0∞ :=
  hsSq (dsum T d.S - d.M)

end DirectSums

section BlockDiagonal

variable {E F : ℕ → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]

/-- `⊕_j T_j : ℓ²(E) → ℓ²(F)` for a uniformly bounded family. -/
def blockDiag (T : ∀ j, E j →L[ℂ] F j) (hT : BddAbove (Set.range fun j => ‖T j‖)) :
    lp E 2 →L[ℂ] lp F 2 :=
  lp.mapCLM 2 T (K := ⨆ j, ‖T j‖) (Real.iSup_nonneg fun _ => norm_nonneg _) (le_ciSup hT)

variable [∀ j, FiniteDimensional ℂ (E j)] [∀ j, CompleteSpace (E j)]

/-- Squared Hilbert–Schmidt norms add over blocks. -/
theorem hsSq_blockDiag {G : ℕ → Type*} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, InnerProductSpace ℂ (G j)] [∀ j, CompleteSpace (G j)]
    (T : ∀ j, E j →L[ℂ] G j) (hT : BddAbove (Set.range fun j => ‖T j‖)) :
    hsSq (blockDiag T hT) = ∑' j, hsSq (T j) := sorry

theorem separableSpace_lp : TopologicalSpace.SeparableSpace (lp E 2) := sorry

theorem isCompactOperator_blockDiag (T : ∀ j, E j →L[ℂ] E j)
    (hT : BddAbove (Set.range fun j => ‖T j‖)) (h0 : Tendsto (fun j => ‖T j‖) atTop (𝓝 0)) :
    IsCompactOperator (blockDiag T hT) := sorry

/-- Converse direction, used for the clause "if `T` is compact" in (a). -/
theorem tendsto_norm_of_isCompactOperator_blockDiag (T : ∀ j, E j →L[ℂ] E j)
    (hT : BddAbove (Set.range fun j => ‖T j‖)) (hc : IsCompactOperator (blockDiag T hT)) :
    Tendsto (fun j => ‖T j‖) atTop (𝓝 0) := sorry

theorem traceNorm_selfComm_blockDiag_le (T : ∀ j, E j →L[ℂ] E j)
    (hT : BddAbove (Set.range fun j => ‖T j‖)) :
    traceNorm (selfComm (blockDiag T hT)) ≤ ∑' j, traceNorm (selfComm (T j)) := sorry

end BlockDiagonal

/-! ### Theorem 1.1(a)

Blocks are `ℂ^(ι j)`; this loses no generality (choose orthonormal bases). -/

section PartA

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)]
  (A B : ∀ j, EuclideanSpace ℂ (ι j) →L[ℂ] EuclideanSpace ℂ (ι j))
  (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
  (hT : BddAbove (Set.range fun j => ‖A j + Complex.I • B j‖))

theorem norm_le_norm_add_I_smul {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {X Y : G →L[ℂ] G} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ‖X‖ ≤ ‖X + Complex.I • Y‖ ∧ ‖Y‖ ≤ ‖X + Complex.I • Y‖ := sorry

/-- `T = ⊕ (A_j + i B_j)`. -/
abbrev blockOp : lp (fun j => EuclideanSpace ℂ (ι j)) 2 →L[ℂ]
    lp (fun j => EuclideanSpace ℂ (ι j)) 2 :=
  blockDiag (fun j => A j + Complex.I • B j) hT

/-- `Σ_j 𝔡(A_j, B_j) ∈ [0, ∞]`. -/
def totalError : ℝ≥0∞ := ∑' j, ENNReal.ofReal (frameError (A j) (B j))

include hA hB in
/-- Lower bound in (1.4); holds for every `K`, separable or not. -/
theorem lower_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K)
    (M : WithLp 2 (lp (fun j => EuclideanSpace ℂ (ι j)) 2 × K) →L[ℂ]
      WithLp 2 (lp (fun j => EuclideanSpace ℂ (ι j)) 2 × K))
    (hM : IsStarNormal M) :
    totalError A B ≤ hsSq (dsum (blockOp A B hT) S - M) := sorry

include hA hB in
/-- The construction of §3, before `S` and `M` are cut out of `M₀`: an isometry `J` into
a second block space and a bounded normal block diagonal `M₀`. -/
theorem exists_intertwiner (hΔ : totalError A B ≠ ⊤) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (N : ℕ → ℕ)
      (J : ∀ j, EuclideanSpace ℂ (ι j) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N j)))
      (C D : ∀ j, Fin (N j) → ℝ),
      (∀ j i, |C j i| ≤ ‖A j‖) ∧ (∀ j i, |D j i| ≤ ‖B j‖) ∧
      (∑' j, (hsSq (diagOp (C j) ∘L (J j).toContinuousLinearMap
                  - (J j).toContinuousLinearMap ∘L A j)
            + hsSq (diagOp (D j) ∘L (J j).toContinuousLinearMap
                  - (J j).toContinuousLinearMap ∘L B j))) ≤ totalError A B + δ := sorry

/-- Block matrix step (3.4) together with "the additional properties".
`J` is the isometry `⊕ J_j`, `M₀` is normal, `S = Q M₀|_K`, `K = range (1 - J J*)`. -/
theorem compression_dilation {H K₀ : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [TopologicalSpace.SeparableSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀) :
    ∃ d : Dilation T,
      d.defect ≤ hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
          + hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      (hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) ≠ ⊤ →
        hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ≠ ⊤ →
        IsAlmostNormal d.S) ∧
      (IsCompactOperator M₀ → IsCompactOperator d.S ∧ IsCompactOperator d.M) := sorry

include hA hB in
/-- Upper bound in (1.4), with the extra properties of `S` and `M`. -/
theorem upper_bound (hΔ : totalError A B ≠ ⊤) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ d : Dilation (blockOp A B hT),
      d.defect ≤ 2 * totalError A B + δ ∧ IsAlmostNormal d.S ∧
      (IsCompactOperator (blockOp A B hT) →
        IsCompactOperator d.S ∧ IsCompactOperator d.M) := sorry

include hA hB in
/-- **Theorem 1.1(a)**, inequality (1.4). -/
theorem theorem_1_1_a :
    totalError A B ≤ ⨅ d : Dilation (blockOp A B hT), d.defect ∧
    (⨅ d : Dilation (blockOp A B hT), d.defect) ≤ 2 * totalError A B := by
  refine ⟨le_iInf fun d => lower_bound A B hA hB hT d.S d.M d.normal, ?_⟩
  by_cases hΔ : totalError A B = ⊤
  · simp [hΔ, ENNReal.mul_top]
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    obtain ⟨d, hd, -⟩ := upper_bound A B hA hB hT hΔ δ hδ
    exact iInf_le_of_le d hd

include hA hB in
/-- **Theorem 1.1(a)**, the "in particular" clause. -/
theorem theorem_1_1_a_iff :
    (∃ d : Dilation (blockOp A B hT), d.defect ≠ ⊤) ↔ totalError A B ≠ ⊤ := by
  constructor
  · rintro ⟨d, hd⟩
    exact ne_top_of_le_ne_top hd (lower_bound A B hA hB hT d.S d.M d.normal)
  · intro hΔ
    obtain ⟨d, hd, -⟩ := upper_bound A B hA hB hT hΔ 1 one_pos
    refine ⟨d, ne_top_of_le_ne_top ?_ hd⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hΔ, ENNReal.coe_ne_top⟩

end PartA

/-! ## §4  Signed shifts on the torus -/

section Torus

abbrev Torus (L : ℕ) := ZMod L × ZMod L
abbrev TorusSpace (L : ℕ) := EuclideanSpace ℂ (Torus L)

def sgn (L : ℕ) (p q : ZMod L) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

variable (L : ℕ) [NeZero L]

/-- (4.1): `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def shiftU : TorusSpace L →L[ℂ] TorusSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Torus L => if a = (b.1 + 1, b.2) then sgn L b.1 b.2 else 0)

/-- (4.1): `V e_{p,q} = e_{p,q+1}`. -/
def shiftV : TorusSpace L →L[ℂ] TorusSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Torus L => if a = (b.1, b.2 + 1) then 1 else 0)

def AL : TorusSpace L →L[ℂ] TorusSpace L := (2⁻¹ : ℂ) • (shiftU L + star (shiftU L))
def BL : TorusSpace L →L[ℂ] TorusSpace L := (2⁻¹ : ℂ) • (shiftV L + star (shiftV L))

theorem shiftU_single (p q : ZMod L) :
    shiftU L (EuclideanSpace.single (p, q) 1) = sgn L p q • EuclideanSpace.single (p + 1, q) 1 :=
  sorry

theorem shiftV_single (p q : ZMod L) :
    shiftV L (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry

theorem shiftU_mem_unitary : shiftU L ∈ unitary (TorusSpace L →L[ℂ] TorusSpace L) := sorry
theorem shiftV_mem_unitary : shiftV L ∈ unitary (TorusSpace L →L[ℂ] TorusSpace L) := sorry

theorem isSelfAdjoint_AL : IsSelfAdjoint (AL L) := sorry
theorem isSelfAdjoint_BL : IsSelfAdjoint (BL L) := sorry
theorem norm_AL_le : ‖AL L‖ ≤ 1 := sorry
theorem norm_BL_le : ‖BL L‖ ≤ 1 := sorry

end Torus

section Lemma41

variable (m : ℕ) [NeZero m]

/-- Lemma 4.1, first part. -/
theorem lemma_4_1_hs :
    hsSq (shiftU (8 * m) * shiftV (8 * m) - shiftV (8 * m) * shiftU (8 * m)) = 8 := sorry

/-- Lemma 4.1, second part. -/
theorem lemma_4_1_trace :
    traceNorm (AL (8 * m) * BL (8 * m) - BL (8 * m) * AL (8 * m)) ≤ 4 := sorry

end Lemma41

/-! ### Lemma 4.2 -/

/-- The discrete Poincaré inequality on a cycle of length `ℓ` with holonomy `-1`. -/
theorem cycle_inequality (ℓ : ℕ) [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hol : ∏ i, θ i = -1) (v : ZMod ℓ → ℂ) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2 := sorry

/-- `ℓ_r = 4 (2r+1)`. -/
abbrev loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- The `i`-th vertex (`i < ℓ_r`) of the boundary of `[-r, r+1]²`, counterclockwise. -/
def loopVertex (r i : ℕ) : ℤ × ℤ :=
  let n := 2 * r + 1
  if i < n then (-r + i, -r)
  else if i < 2 * n then (r + 1, -r + (i - n : ℕ))
  else if i < 3 * n then (r + 1 - (i - 2 * n : ℕ), r + 1)
  else (-r, r + 1 - (i - 3 * n : ℕ))

def loopPoint (L r i : ℕ) : Torus L := ((loopVertex r i).1, (loopVertex r i).2)

/-- The loops `γ_r`, `r < m`, are simple and pairwise vertex-disjoint on the torus. -/
theorem loopPoint_injective (m : ℕ) [NeZero m] :
    Function.Injective fun s : Σ r : Fin m, Fin (loopLen r) => loopPoint (8 * m) s.1 s.2 := sorry

/-- The phase `θ` carried by the step `a → b` between neighbouring vertices. -/
def phase (L : ℕ) (ζ η : ℂ) (a b : Torus L) : ℂ :=
  if b = (a.1 + 1, a.2) then star ζ * sgn L a.1 a.2
  else if a = (b.1 + 1, b.2) then (star ζ * sgn L b.1 b.2)⁻¹
  else if b = (a.1, a.2 + 1) then star η
  else (star η)⁻¹

theorem loop_holonomy (m : ℕ) [NeZero m] (r : Fin m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∏ i ∈ Finset.range (loopLen r),
      phase (8 * m) ζ η (loopPoint (8 * m) r i) (loopPoint (8 * m) r ((i + 1) % loopLen r))
      = -1 := sorry

/-- Diagonal entries of `W_L`, (4.2). -/
def weight (m : ℕ) (a : Torus (8 * m)) : ℝ :=
  ∑ r : Fin m, if ∃ i < loopLen r, loopPoint (8 * m) r i = a then 4 / (loopLen r : ℝ) ^ 2 else 0

def WL (m : ℕ) [NeZero m] : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) := diagOp (weight m)

/-- (4.3) -/
theorem trace_weight_ge (m : ℕ) [NeZero m] :
    Real.log (2 * m) / 2 ≤ ∑ a, weight m a := sorry

theorem lemma_4_2 (m : ℕ) [NeZero m] (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : TorusSpace (8 * m)) :
    ∑ a, weight m a * ‖u a‖ ^ 2 ≤
      ‖shiftU (8 * m) u - ζ • u‖ ^ 2 + ‖shiftV (8 * m) u - η • u‖ ^ 2 := sorry

/-! ## §5  Logarithmic growth -/

/-- Step 1: the dual (lower) bound for the frame error. -/
theorem trace_le_frameError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E)
    (h : ∀ (u : E) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
      ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B := sorry

/-- An explicit choice of the paper's `f`: smooth, `0 ≤ f ≤ 1`, `f z = 0` if `z.im ≤ 1/2`. -/
def bump (z : ℂ) : ℝ := Real.smoothTransition (4 * z.im - 2)

/-- The point of the upper half circle with real part `x`. -/
def upper (x : ℝ) : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩

theorem bump_scalar_bound (z : ℂ) (hz : ‖z‖ = 1) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(z - upper x) * (bump z : ℂ)‖ ≤ 4 * |z.re - x| := sorry

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `f(R)` by the continuous functional calculus. -/
def fop (R : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun z => (bump z : ℂ)) R

theorem fop_bound (R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) (x : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (v : H) :
    ‖R (fop R v) - upper x • fop R v‖ ≤
      4 * ‖(2⁻¹ : ℂ) • (R v + star R v) - (x : ℂ) • v‖ := sorry

end

/-- Fourier coefficients of `θ ↦ φ(e^{iθ})`. -/
def circleCoeff (φ : ℂ → ℝ) (k : ℤ) : ℂ :=
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  AddCircle.fourierCoeff (T := 2 * Real.pi) (fun θ => (φ (AddCircle.toCircle θ) : ℂ)) k

theorem summable_mul_circleCoeff_bump :
    Summable fun k : ℤ => |(k : ℝ)| * ‖circleCoeff bump k‖ := sorry

theorem summable_circleCoeff_bump_sq :
    Summable fun k : ℤ => ‖circleCoeff (fun z => bump z ^ 2) k‖ := sorry

/-- `N_f`. -/
def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖circleCoeff bump k‖

/-- `g₀`, the mean of `f²`. -/
def g0 : ℝ := (circleCoeff (fun z => bump z ^ 2) 0).re

theorem g0_pos : 0 < g0 := sorry

/-- Step 2, general commutator estimate. -/
theorem hsSq_commutator_fop_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsSq (X * fop R - fop R * X) ≤ ENNReal.ofReal (Nf ^ 2) * hsSq (X * R - R * X) := sorry

section Prop51

variable (m : ℕ) [NeZero m]

def Fop : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  fop (shiftU (8 * m)) * fop (shiftV (8 * m))
def K1 : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  AL (8 * m) * fop (shiftV (8 * m)) - fop (shiftV (8 * m)) * AL (8 * m)
def K2 : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  (shiftV (8 * m) * fop (shiftU (8 * m)) - fop (shiftU (8 * m)) * shiftV (8 * m))
    * fop (shiftV (8 * m))

/-- (5.2) -/
def testOp : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  (32⁻¹ : ℂ) • (star (Fop m) * WL m * Fop m) - star (K1 m) * K1 m
    - (16⁻¹ : ℂ) • (star (K2 m) * K2 m)

/-- (5.1) for `Y_L`. -/
theorem testOp_le (u : TorusSpace (8 * m)) (x y : ℝ) :
    (⟪u, testOp m u⟫_ℂ).re ≤
      ‖AL (8 * m) u - (x : ℂ) • u‖ ^ 2 + ‖BL (8 * m) u - (y : ℂ) • u‖ ^ 2 := sorry

theorem hsSq_K1_le : hsSq (K1 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := sorry
theorem hsSq_K2_le : hsSq (K2 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := sorry

end Prop51

/-- Step 3: the diagonal of `F F*` is bounded below for large `L`. -/
theorem diag_lower_bound :
    ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ a : Torus (8 * m),
      g0 ^ 2 / 4 ≤ ‖star (Fop m) (EuclideanSpace.single a 1)‖ ^ 2 := sorry

theorem trace_testOp_ge :
    ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
      g0 ^ 2 / 256 * Real.log (2 * m) - 17 / 2 * Nf ^ 2 ≤
        (LinearMap.trace ℂ _ (testOp m).toLinearMap).re := sorry

theorem proposition_5_1 :
    ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
      c * Real.log (8 * m) - C₀ ≤ frameError (AL (8 * m)) (BL (8 * m)) := sorry

/-! ## §6  The compact example

Lean's `j : ℕ` is the paper's `j - 1`. Never let `decide`/`norm_num`/`whnf` evaluate `mm j`. -/

def mm (j : ℕ) : ℕ := 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (mm j) := ⟨pow_ne_zero _ two_ne_zero⟩
def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

abbrev Aex (j : ℕ) := (lam j : ℂ) • AL (8 * mm j)
abbrev Bex (j : ℕ) := (lam j : ℂ) • BL (8 * mm j)

theorem isSelfAdjoint_Aex (j : ℕ) : IsSelfAdjoint (Aex j) := sorry
theorem isSelfAdjoint_Bex (j : ℕ) : IsSelfAdjoint (Bex j) := sorry
theorem norm_block_ex_le (j : ℕ) : ‖Aex j + Complex.I • Bex j‖ ≤ 2 * lam j := sorry

theorem traceNorm_selfComm_block_ex_le (j : ℕ) :
    traceNorm (selfComm (Aex j + Complex.I • Bex j)) ≤ ENNReal.ofReal (8 * lam j ^ 2) := sorry

theorem totalError_ex : totalError Aex Bex = ⊤ := sorry

theorem tendsto_lam : Tendsto (fun j => 2 * lam j) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa [lam] using h.const_mul 2

theorem bdd_ex : BddAbove (Set.range fun j => ‖Aex j + Complex.I • Bex j‖) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine (norm_block_ex_le j).trans ?_
  have : lam j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem tsum_ex_ne_top : (∑' j, ENNReal.ofReal (8 * lam j ^ 2)) ≠ ⊤ := by
  apply Summable.tsum_ofReal_ne_top
  have h : Summable fun j : ℕ => (1 / 4 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h.mul_left 2).congr fun j => ?_
  unfold lam
  rw [← pow_mul, mul_comm (j + 1), pow_mul, pow_succ]
  norm_num
  ring

/-- **Theorem 1.1(b)**. -/
theorem theorem_1_1_b.{u} :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → hsSq (dsum T S - M) = ⊤ := by
  refine ⟨_, inferInstance, inferInstance, inferInstance, blockOp Aex Bex bdd_ex, ?_, ?_, ?_⟩
  · refine isCompactOperator_blockDiag _ _ ?_
    exact squeeze_zero (fun _ => norm_nonneg _) norm_block_ex_le tendsto_lam
  · refine ne_top_of_le_ne_top tsum_ex_ne_top ((traceNorm_selfComm_blockDiag_le _ _).trans ?_)
    exact tsum_le_tsum traceNorm_selfComm_block_ex_le
  · intro K _ _ _ S M hM
    have := lower_bound Aex Bex isSelfAdjoint_Aex isSelfAdjoint_Bex bdd_ex S M hM
    rw [totalError_ex] at this
    exact top_le_iff.1 this

end NormalDilation
