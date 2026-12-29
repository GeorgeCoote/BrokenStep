import Mathlib

/-! Blueprint for Theorem 1.1 of "Normal dilations of block diagonal operators
modulo the Hilbert–Schmidt class".  `sorry` = still to be proved.
`axiom` = standard literature result absent from Mathlib (there are two, both in §0).

Convention: the paper's `⟨u, v⟩` (linear in the first slot) is Mathlib's `⟪v, u⟫_ℂ`. -/

open scoped ENNReal NNReal InnerProductSpace ComplexOrder Topology
open Complex Filter

noncomputable section

namespace NormalDilation

/-! ## §0  Schatten quantities -/

section Schatten

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (E) in
/-- Index set of an arbitrarily chosen Hilbert basis. -/
def basisIdx : Set E := (exists_hilbertBasis ℂ E).choose

variable (E) in
def stdBasis : HilbertBasis (basisIdx E) ℂ E := (exists_hilbertBasis ℂ E).choose_spec.choose

/-- `‖X‖₂²`, equal to `∞` outside the Hilbert–Schmidt class. -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ := ∑' i, ‖X (stdBasis E i)‖ₑ ^ 2

/-- `‖X‖₁ = Tr |X|`. -/
def traceNorm (X : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (⟪stdBasis E i, CFC.abs X (stdBasis E i)⟫_ℂ).re

def selfComm (X : E →L[ℂ] E) : E →L[ℂ] E := star X * X - X * star X

def AlmostNormal (X : E →L[ℂ] E) : Prop := traceNorm (selfComm X) ≠ ∞

/-- Basis independence. -/
theorem hsNormSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsNormSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := by sorry

theorem hsNormSq_adjoint (X : E →L[ℂ] F) :
    hsNormSq (ContinuousLinearMap.adjoint X) = hsNormSq X := by sorry

theorem traceNorm_mul_adjoint (Y : F →L[ℂ] E) :
    traceNorm (Y ∘L ContinuousLinearMap.adjoint Y) = hsNormSq Y := by sorry

/-- Literature: triangle inequality for the trace norm (Reed–Simon I, Thm. VI.19 ff.). -/
axiom traceNorm_add_le (X Y : E →L[ℂ] E) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y

/-- Literature: `‖X*‖₁ = ‖X‖₁` (Reed–Simon I, Thm. VI.19 ff.). -/
axiom traceNorm_adjoint (X : E →L[ℂ] E) : traceNorm (star X) = traceNorm X

end Schatten

/-! ## §1  Frame error -/

section Frames

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite Parseval frame together with its labels. -/
structure LFrame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  n : ℕ
  ψ : Fin n → H
  parseval : ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2
  x : Fin n → ℝ
  y : Fin n → ℝ

def LFrame.cost (Φ : LFrame H) (A B : H →L[ℂ] H) : ℝ :=
  ∑ ν, (‖A (Φ.ψ ν) - (Φ.x ν : ℂ) • Φ.ψ ν‖ ^ 2 + ‖B (Φ.ψ ν) - (Φ.y ν : ℂ) • Φ.ψ ν‖ ^ 2)

/-- The paper's `𝔡(A,B)`.  Meaningful for `H` finite-dimensional (otherwise no frame exists). -/
def frameError (A B : H →L[ℂ] H) : ℝ := ⨅ Φ : LFrame H, Φ.cost A B

instance [FiniteDimensional ℂ H] : Nonempty (LFrame H) :=
  ⟨⟨_, stdOrthonormalBasis ℂ H, fun u => (stdOrthonormalBasis ℂ H).sum_sq_norm_inner_right u,
    0, 0⟩⟩

theorem cost_nonneg (Φ : LFrame H) (A B : H →L[ℂ] H) : 0 ≤ Φ.cost A B :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B :=
  Real.iInf_nonneg fun Φ => cost_nonneg Φ A B

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := by sorry

/-- **Gap in the paper, (3.2).**  A frame can have zero cost and arbitrarily large labels, so
`‖C_j‖ ≤ ‖J_j A_j‖ + ‖C_j J_j - J_j A_j‖` is false for the diagonal `C_j` of Lemma 2.1(ii). -/
theorem labels_unbounded (R : ℝ) :
    ∃ Φ : LFrame ℂ, Φ.cost 0 0 = 0 ∧ ∃ ν, R < |Φ.x ν| := by
  refine ⟨⟨2, ![1, 0], fun u => ?_, ![0, |R| + 1], 0⟩, ?_, 1, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [LFrame.cost, Fin.sum_univ_two]
  · have h : |(|R| + 1)| = |R| + 1 := abs_of_nonneg (by positivity)
    simpa [h] using lt_of_le_of_lt (le_abs_self R) (lt_add_one _)

/-- **Repair.**  Near-optimal frames may be chosen with labels bounded by the operator norms
(clamp each label to `[-‖A‖, ‖A‖]`, resp. `[-‖B‖, ‖B‖]`; this does not increase the cost). -/
theorem exists_frame_bounded_labels [FiniteDimensional ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : LFrame H, Φ.cost A B ≤ frameError A B + ε ∧
      (∀ ν, |Φ.x ν| ≤ ‖A‖) ∧ (∀ ν, |Φ.y ν| ≤ ‖B‖) := by sorry

end Frames

/-! ## §2  Frame errors and intertwiners -/

section Intertwiners

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1(ii): the analysis operator of a frame. -/
def LFrame.analysis (Φ : LFrame H) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin Φ.n) where
  toFun u := WithLp.toLp 2 fun ν => ⟪Φ.ψ ν, u⟫_ℂ
  map_add' u v := by ext; simp [inner_add_right]
  map_smul' c u := by ext; simp [inner_smul_right]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    exact Φ.parseval u

def diagOp {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d)

/-- Lemma 2.1(ii): the identity. -/
theorem hsNormSq_analysis (Φ : LFrame H) (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    hsNormSq (diagOp (fun ν => (Φ.x ν : ℂ)) ∘L Φ.analysis.toContinuousLinearMap
        - Φ.analysis.toContinuousLinearMap ∘L A)
      + hsNormSq (diagOp (fun ν => (Φ.y ν : ℂ)) ∘L Φ.analysis.toContinuousLinearMap
        - Φ.analysis.toContinuousLinearMap ∘L B)
      = ENNReal.ofReal (Φ.cost A B) := by sorry

/-- Square partition of unity with small supports.  Replaces the spectral measure. -/
theorem exists_sq_partition (s : Set ℂ) (hs : IsCompact s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (g : Fin n → ℂ → ℝ) (z : Fin n → ℂ), (∀ k, Continuous (g k)) ∧
      (∀ w ∈ s, ∑ k, g k w ^ 2 = 1) ∧ (∀ k, ∀ w ∈ s, g k w ≠ 0 → ‖w - z k‖ ≤ δ) := by sorry

/-- Lemma 2.1(i) at resolution `δ`.  Frame: `J† g_k(M) v_{kl}`, `(v_{kl})_l` an orthonormal basis
of `range (g_k(M) J)`; labels `re z_k`, `im z_k`, where `M = C + iD`. -/
theorem exists_frame_of_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : LFrame H, Φ.cost A B ≤
      ∑ i, ((‖(C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
                (stdOrthonormalBasis ℂ H i)‖ + δ) ^ 2
          + (‖(D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
                (stdOrthonormalBasis ℂ H i)‖ + δ) ^ 2) := by sorry

/-- Lemma 2.1(i). -/
theorem frameError_le (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by sorry

end Intertwiners

/-! ## §3  Direct sums and dilations -/

section DirectSum

variable {ι : Type*} {E F : ι → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)] [∀ j, CompleteSpace (F j)]

/-- `⊕ⱼ Tⱼ` for a uniformly bounded family. -/
def dsum (T : ∀ j, E j →L[ℂ] F j) (h : ∃ c, ∀ j, ‖T j‖ ≤ c) : lp E 2 →L[ℂ] lp F 2 :=
  lp.mapCLM 2 T (K := max h.choose 0) (le_max_right _ _)
    fun j => (h.choose_spec j).trans (le_max_left _ _)

theorem hsNormSq_eq_tsum_blocks {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [DecidableEq ι] (X : lp E 2 →L[ℂ] G) :
    hsNormSq X = ∑' j, hsNormSq (X ∘L lp.singleContinuousLinearMap ℂ E 2 j) := by sorry

theorem traceNorm_dsum (X : ∀ j, E j →L[ℂ] E j) (h : ∃ c, ∀ j, ‖X j‖ ≤ c) :
    traceNorm (dsum X h) = ∑' j, traceNorm (X j) := by sorry

theorem isCompactOperator_dsum_iff [∀ j, FiniteDimensional ℂ (E j)]
    (X : ∀ j, E j →L[ℂ] E j) (h : ∃ c, ∀ j, ‖X j‖ ≤ c) :
    IsCompactOperator (dsum X h) ↔ Tendsto (fun j => ‖X j‖) cofinite (𝓝 0) := by sorry

end DirectSum

section Dilation

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `T ⊕ S` on the Hilbert sum `H ⊕ K`. -/
def opSum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  e.symm.toContinuousLinearMap ∘L (T.prodMap S) ∘L e.toContinuousLinearMap

/-- A choice of `K`, `S` and normal `M`.  `K` is separable, as in the paper. -/
structure Ext (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  K : Type
  [ng : NormedAddCommGroup K]
  [ip : InnerProductSpace ℂ K]
  [cs : CompleteSpace K]
  [sep : TopologicalSpace.SeparableSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Ext.ng Ext.ip Ext.cs Ext.sep

variable {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

/-- `‖T ⊕ S - M‖₂²`. -/
def Ext.err (X : Ext H₀) (T : H₀ →L[ℂ] H₀) : ℝ≥0∞ := hsNormSq (opSum T X.S - X.M)

/-- The infimum in (1.4). -/
def defect (T : H₀ →L[ℂ] H₀) : ℝ≥0∞ := ⨅ X : Ext H₀, X.err T

/-- The compression construction (3.4) and "additional properties", isolated from the blocks. -/
theorem exists_ext_of_intertwiner {K₀ : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] [TopologicalSpace.SeparableSpace K₀]
    (T : H₀ →L[ℂ] H₀) (J : H₀ →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM : IsStarNormal M₀) :
    ∃ X : Ext H₀,
      X.err T ≤ hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
          + hsNormSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      (hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) ≠ ∞ →
        hsNormSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ≠ ∞ →
        AlmostNormal X.S) ∧
      (IsCompactOperator M₀ → IsCompactOperator X.S ∧ IsCompactOperator X.M) := by sorry

end Dilation

/-! ### Theorem 1.1(a) -/

section PartA

variable (E : ℕ → Type) [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, FiniteDimensional ℂ (E j)] [∀ j, CompleteSpace (E j)]
  (A B : ∀ j, E j →L[ℂ] E j)

/-- `∑ⱼ 𝔡(Aⱼ,Bⱼ) ∈ [0,∞]`. -/
def totalError : ℝ≥0∞ := ∑' j, ENNReal.ofReal (frameError (A j) (B j))

variable (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
  (hbd : ∃ c, ∀ j, ‖A j + I • B j‖ ≤ c)

local notation "𝐓" => dsum (fun j => A j + I • B j) hbd

include hA hB in
/-- Lower bound.  Valid for any `K`, separable or not. -/
theorem lower_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
    (hM : IsStarNormal M) :
    totalError E A B ≤ hsNormSq (opSum 𝐓 S - M) := by sorry

instance : TopologicalSpace.SeparableSpace (lp E 2) := by sorry

include hA hB in
/-- The block intertwiner of §3, with bounded labels (repairing (3.2)). -/
theorem exists_block_intertwiner (hfin : totalError E A B ≠ ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (n : ℕ → ℕ) (J : lp E 2 →ₗᵢ[ℂ] lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2)
      (M₀ : lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2 →L[ℂ]
            lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2),
      IsStarNormal M₀ ∧
      hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L 𝐓)
        + hsNormSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star 𝐓)
        ≤ 2 * totalError E A B + δ ∧
      (IsCompactOperator 𝐓 → IsCompactOperator M₀) := by sorry

instance (n : ℕ → ℕ) :
    TopologicalSpace.SeparableSpace (lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2) := by sorry

include hA hB in
/-- (1.4) -/
theorem theorem_1_1a_bounds :
    totalError E A B ≤ defect 𝐓 ∧ defect 𝐓 ≤ 2 * totalError E A B := by
  refine ⟨le_iInf fun X => lower_bound E A B hA hB hbd X.S X.M X.normal, ?_⟩
  by_cases hfin : totalError E A B = ∞
  · simp [hfin]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, J, M₀, hM, hle, -⟩ :=
    exists_block_intertwiner E A B hA hB hbd hfin (δ := (ε : ℝ≥0∞)) (by simpa using hε.ne')
  obtain ⟨X, hX, -⟩ := exists_ext_of_intertwiner 𝐓 J M₀ hM
  exact (iInf_le _ X).trans (hX.trans hle)

include hA hB in
/-- "In that case `S` can be chosen almost normal, and compact `S, M` if `T` is compact." -/
theorem theorem_1_1a_extra (hfin : totalError E A B ≠ ∞) :
    ∃ X : Ext (lp E 2), X.err 𝐓 ≠ ∞ ∧ AlmostNormal X.S ∧
      (IsCompactOperator 𝐓 → IsCompactOperator X.S ∧ IsCompactOperator X.M) := by
  obtain ⟨n, J, M₀, hM, hle, hcpt⟩ :=
    exists_block_intertwiner E A B hA hB hbd hfin (δ := 1) one_ne_zero
  obtain ⟨X, hX, han, hXc⟩ := exists_ext_of_intertwiner 𝐓 J M₀ hM
  have htop : 2 * totalError E A B + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hfin, by simp⟩
  have herr : X.err 𝐓 ≠ ∞ := ne_top_of_le_ne_top htop (hX.trans hle)
  have hstar := ne_top_of_le_ne_top htop (le_add_self.trans hle)
  have h1 := ne_top_of_le_ne_top htop (le_self_add.trans hle)
  exact ⟨X, herr, han h1 hstar, fun hT => hXc (hcpt hT)⟩

include hA hB in
theorem theorem_1_1a_iff :
    (∃ X : Ext (lp E 2), X.err 𝐓 ≠ ∞) ↔ totalError E A B ≠ ∞ := by
  constructor
  · rintro ⟨X, hX⟩
    exact ne_top_of_le_ne_top hX (lower_bound E A B hA hB hbd X.S X.M X.normal)
  · intro h
    obtain ⟨X, hX, -⟩ := theorem_1_1a_extra E A B hA hB hbd h
    exact ⟨X, hX⟩

end PartA

/-! ## §4  Signed shifts on the torus `(ℤ/8m)²` -/

/-- `Re R` -/
def rePart {A : Type*} [AddCommMonoid A] [Star A] [SMul ℂ A] (R : A) : A := (2⁻¹ : ℂ) • (R + star R)

theorem isSelfAdjoint_rePart {A : Type*} [AddCommGroup A] [StarAddMonoid A] [Module ℂ A]
    [StarModule ℂ A] (R : A) : IsSelfAdjoint (rePart R) :=
  IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) (IsSelfAdjoint.add_star_self R)

section Torus

variable (m : ℕ) [NeZero m]

abbrev Torus := ZMod (8 * m) × ZMod (8 * m)
abbrev HT := EuclideanSpace ℂ (Torus m)

/-- `e_a ↦ c a • e_{σ a}`. -/
def wshift (σ : Torus m ≃ Torus m) (c : Torus m → ℂ) : HT m →L[ℂ] HT m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun a => c (σ.symm a) * u (σ.symm a)
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun t u => by ext; simp [mul_left_comm] }

def sgn (a : Torus m) : ℂ := if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ 4 * m then -1 else 1

def U : HT m →L[ℂ] HT m := wshift m (Equiv.addRight (1, 0)) (sgn m)
def V : HT m →L[ℂ] HT m := wshift m (Equiv.addRight (0, 1)) 1
def AL : HT m →L[ℂ] HT m := rePart (U m)
def BL : HT m →L[ℂ] HT m := rePart (V m)

theorem U_mem_unitary : U m ∈ unitary (HT m →L[ℂ] HT m) := by sorry
theorem V_mem_unitary : V m ∈ unitary (HT m →L[ℂ] HT m) := by sorry
theorem AL_selfAdjoint : IsSelfAdjoint (AL m) := isSelfAdjoint_rePart (U m)
theorem BL_selfAdjoint : IsSelfAdjoint (BL m) := isSelfAdjoint_rePart (V m)
theorem norm_AL_le : ‖AL m‖ ≤ 1 := by sorry
theorem norm_BL_le : ‖BL m‖ ≤ 1 := by sorry

/-- Lemma 4.1 -/
theorem hsNormSq_comm_UV : hsNormSq (U m * V m - V m * U m) = 8 := by sorry
theorem traceNorm_comm_UV : traceNorm (U m * V m - V m * U m) = 4 := by sorry
theorem traceNorm_comm_AB : traceNorm (AL m * BL m - BL m * AL m) ≤ 4 := by sorry

/-! ### Loops -/

def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

instance (r : ℕ) : NeZero (loopLen r) := ⟨by unfold loopLen; omega⟩

/-- `k`-th vertex of the boundary of `[-r, r+1]²`, anticlockwise from `(-r,-r)`. -/
def loopPt (r k : ℕ) : ℤ × ℤ :=
  if k < 2 * r + 1 then (-r + k, -r)
  else if k < 2 * (2 * r + 1) then (r + 1, -r + (k - (2 * r + 1)))
  else if k < 3 * (2 * r + 1) then (r + 1 - (k - 2 * (2 * r + 1)), r + 1)
  else (-r, r + 1 - (k - 3 * (2 * r + 1)))

def loop (r : ℕ) (k : ZMod (loopLen r)) : Torus m := ((loopPt r k.val).1, (loopPt r k.val).2)

theorem loop_injective {r : ℕ} (hr : r < m) : Function.Injective (loop m r) := by sorry

theorem loop_disjoint {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (Set.range (loop m r)) (Set.range (loop m r')) := by sorry

/-- Phase attached to the oriented edge `a → b`. -/
def edgePhase (ζ η : ℂ) (a b : Torus m) : ℂ :=
  if b = a + (1, 0) then (starRingEnd ℂ) ζ * sgn m a
  else if a = b + (1, 0) then ((starRingEnd ℂ) ζ * sgn m b)⁻¹
  else if b = a + (0, 1) then (starRingEnd ℂ) η
  else ((starRingEnd ℂ) η)⁻¹

theorem loop_step {r : ℕ} (hr : r < m) (k : ZMod (loopLen r)) :
    let a := loop m r k
    let b := loop m r (k + 1)
    b = a + (1, 0) ∨ a = b + (1, 0) ∨ b = a + (0, 1) ∨ a = b + (0, 1) := by sorry

/-- The holonomy around each loop is `-1`. -/
theorem prod_edgePhase {r : ℕ} (hr : r < m) {ζ η : ℂ} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∏ k : ZMod (loopLen r), edgePhase m ζ η (loop m r k) (loop m r (k + 1)) = -1 := by sorry

/-- Abstract Poincaré inequality on a cycle with holonomy `-1`. -/
theorem cycle_inequality (ℓ : ℕ) [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ k, ‖θ k‖ = 1)
    (hprod : ∏ k, θ k = -1) (v : ZMod ℓ → ℂ) :
    4 / (ℓ : ℝ) ^ 2 * ∑ k, ‖v k‖ ^ 2 ≤ ∑ k, ‖v (k + 1) - θ k * v k‖ ^ 2 := by sorry

open Classical in
def weight (a : Torus m) : ℝ :=
  ∑ r ∈ Finset.range m, if a ∈ Set.range (loop m r) then 4 / (loopLen r : ℝ) ^ 2 else 0

/-- `W_L` -/
def WL : HT m →L[ℂ] HT m := wshift m (Equiv.refl _) fun a => (weight m a : ℂ)

/-- Lemma 4.2 -/
theorem weight_le {ζ η : ℂ} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HT m) :
    ∑ a, weight m a * ‖u a‖ ^ 2 ≤ ‖U m u - ζ • u‖ ^ 2 + ‖V m u - η • u‖ ^ 2 := by sorry

/-- (4.3) -/
theorem sum_weight_ge : Real.log (2 * m + 1) / 2 ≤ ∑ a, weight m a := by sorry

end Torus

/-! ## §5  Logarithmic growth -/

/-- Step 1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H)
    (h : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := by sorry

/-- A concrete choice of the paper's `f`. -/
def cutoff (z : ℂ) : ℂ := (Real.smoothTransition (z.im - 1 / 2) : ℂ)

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def cutoffCircle (t : AddCircle (2 * Real.pi)) : ℂ := cutoff (AddCircle.toCircle t)

/-- `N_f` -/
def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖AddCircle.fourierCoeff cutoffCircle k‖

theorem summable_Nf :
    Summable fun k : ℤ => |(k : ℝ)| * ‖AddCircle.fourierCoeff cutoffCircle k‖ := by sorry

/-- `g₀`, the mean of `|f|²`. -/
def g0 : ℝ := (AddCircle.fourierCoeff (fun t => (‖cutoffCircle t‖ ^ 2 : ℂ)) 0).re

theorem g0_pos : 0 < g0 := by sorry

theorem summable_g :
    Summable (AddCircle.fourierCoeff (T := 2 * Real.pi) fun t => (‖cutoffCircle t‖ ^ 2 : ℂ)) := by sorry

theorem cutoff_scalar_bound {z : ℂ} (hz : ‖z‖ = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(z - (x + Real.sqrt (1 - x ^ 2) * I)) * cutoff z‖ ≤ 4 * |z.re - x| := by sorry

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

theorem norm_cutoff_bound (R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (v : H) :
    ‖R (cfc cutoff R v) - (x + Real.sqrt (1 - x ^ 2) * I : ℂ) • cfc cutoff R v‖
      ≤ 4 * ‖rePart R v - (x : ℂ) • v‖ := by sorry

/-- Step 2. -/
theorem hsNormSq_comm_cutoff_le (R X : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsNormSq (X * cfc cutoff R - cfc cutoff R * X)
      ≤ ENNReal.ofReal (Nf ^ 2) * hsNormSq (X * R - R * X) := by sorry

end

section

variable (m : ℕ) [NeZero m]

def FL : HT m →L[ℂ] HT m := cfc cutoff (U m) * cfc cutoff (V m)
def K1 : HT m →L[ℂ] HT m := AL m * cfc cutoff (V m) - cfc cutoff (V m) * AL m
def K2 : HT m →L[ℂ] HT m :=
  (V m * cfc cutoff (U m) - cfc cutoff (U m) * V m) * cfc cutoff (V m)

/-- (5.2) -/
def YL : HT m →L[ℂ] HT m :=
  (1 / 32 : ℂ) • (star (FL m) * WL m * FL m) - star (K1 m) * K1 m
    - (1 / 16 : ℂ) • (star (K2 m) * K2 m)

/-- (5.1) -/
theorem YL_le (u : HT m) (x y : ℝ) :
    (⟪u, YL m u⟫_ℂ).re ≤ ‖AL m u - (x : ℂ) • u‖ ^ 2 + ‖BL m u - (y : ℂ) • u‖ ^ 2 := by sorry

theorem hsNormSq_K1_le : hsNormSq (K1 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := by sorry
theorem hsNormSq_K2_le : hsNormSq (K2 m) ≤ ENNReal.ofReal (8 * Nf ^ 2) := by sorry

end

/-- Step 3: the diagonal of `F F*`. -/
theorem diag_FL_ge : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ a : Torus m,
    g0 ^ 2 / 4 ≤ ‖star (FL m) (EuclideanSpace.single a 1)‖ ^ 2 := by sorry

/-- Proposition 5.1, explicit form. -/
theorem frameError_torus_explicit : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    g0 ^ 2 / 256 * Real.log (2 * m) - 17 / 2 * Nf ^ 2 ≤ frameError (AL m) (BL m) := by sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (AL m) (BL m) := by sorry

/-! ## §6  The compact example -/

def mj (j : ℕ) : ℕ := 2 ^ 8 ^ (j + 1)
instance (j : ℕ) : NeZero (mj j) := ⟨pow_ne_zero _ two_ne_zero⟩
def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

abbrev Hb (j : ℕ) := HT (mj j)
def Ab (j : ℕ) : Hb j →L[ℂ] Hb j := (lam j : ℂ) • AL (mj j)
def Bb (j : ℕ) : Hb j →L[ℂ] Hb j := (lam j : ℂ) • BL (mj j)

theorem Ab_selfAdjoint (j : ℕ) : IsSelfAdjoint (Ab j) :=
  IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) (AL_selfAdjoint _)
theorem Bb_selfAdjoint (j : ℕ) : IsSelfAdjoint (Bb j) :=
  IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) (BL_selfAdjoint _)

theorem tendsto_block_norm : Tendsto (fun j => ‖Ab j + I • Bb j‖) cofinite (𝓝 0) := by sorry

theorem block_bounded : ∃ c, ∀ j, ‖Ab j + I • Bb j‖ ≤ c := by sorry

def Tex : lp Hb 2 →L[ℂ] lp Hb 2 := dsum (fun j => Ab j + I • Bb j) block_bounded

theorem Tex_compact : IsCompactOperator Tex :=
  (isCompactOperator_dsum_iff _ _).2 tendsto_block_norm

theorem Tex_almostNormal : AlmostNormal Tex := by sorry

theorem totalError_Tex : totalError Hb Ab Bb = ∞ := by sorry

/-- Theorem 1.1(b), with the explicit witness. -/
theorem Tex_no_dilation {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : K →L[ℂ] K)
    (M : WithLp 2 (lp Hb 2 × K) →L[ℂ] WithLp 2 (lp Hb 2 × K)) (hM : IsStarNormal M) :
    hsNormSq (opSum Tex S - M) = ∞ := by
  have h := lower_bound Hb Ab Bb Ab_selfAdjoint Bb_selfAdjoint block_bounded S M hM
  rw [totalError_Tex] at h
  exact top_le_iff.1 h

/-- Theorem 1.1(b). -/
theorem theorem_1_1b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H),
      IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → hsNormSq (opSum T S - M) = ∞ :=
  ⟨lp Hb 2, inferInstance, inferInstance, inferInstance, inferInstance, Tex, Tex_compact,
    Tex_almostNormal, fun _ _ _ _ S M hM => Tex_no_dilation S M hM⟩

end NormalDilation

#print axioms NormalDilation.labels_unbounded
#print axioms NormalDilation.theorem_1_1a_bounds
#print axioms NormalDilation.theorem_1_1a_iff
#print axioms NormalDilation.theorem_1_1b
