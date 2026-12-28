/-
Skeleton for Theorem 1.1 of "Normal dilations of block diagonal operators modulo
the Hilbert–Schmidt class".  No `axiom` declarations: every gap is a `sorry`.

Convention: the paper's ⟨u, v⟩ is linear in `u`; Mathlib's `⟪u, v⟫_ℂ` is linear in `v`.
So the paper's ⟨u, ψ⟩ is `⟪ψ, u⟫_ℂ`.
-/
import Mathlib

open scoped InnerProductSpace ENNReal NNReal
open ContinuousLinearMap Filter Topology

noncomputable section
namespace NormalDilation

/-! ## §0. Key definitions -/

section Defs
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²`, with value `∞` outside `S₂`.  A sup over finite orthonormal families, so no
basis has to be chosen. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- `‖X‖₁ = Tr |X| = ‖ |X|^{1/2} ‖₂²`. -/
def trNorm [CompleteSpace E] (X : E →L[ℂ] E) : ℝ≥0∞ :=
  hsSq (CFC.sqrt (CFC.abs X))

def selfComm [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E :=
  adjoint T * T - T * adjoint T

def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop := trNorm (selfComm T) ≠ ∞

def IsParsevalFrame {ι : Type*} [Fintype ι] (ψ : ι → E) : Prop :=
  ∀ u : E, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The sum in (1.2). -/
def frameCost (A B : E →L[ℂ] E) {ι : Type*} [Fintype ι] (ψ : ι → E) (x y : ι → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

def frameCosts (A B : E →L[ℂ] E) : Set ℝ :=
  {c | ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧ c = frameCost A B ψ x y}

/-- The frame error `𝔡(A,B)`.  Only meaningful when `E` is finite-dimensional
(otherwise `frameCosts` is empty and `sInf` returns the junk value `0`). -/
def frameError (A B : E →L[ℂ] E) : ℝ := sInf (frameCosts A B)

/-- `T ⊕ S` on the Hilbert space direct sum. -/
def dsum (T : E →L[ℂ] E) (S : F →L[ℂ] F) : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

def reOp [CompleteSpace E] (X : E →L[ℂ] E) : E →L[ℂ] E := (2 : ℂ)⁻¹ • (X + adjoint X)
def imOp [CompleteSpace E] (X : E →L[ℂ] E) : E →L[ℂ] E := (2 * Complex.I)⁻¹ • (X - adjoint X)

end Defs

/-! ### Block diagonal operators -/

section Blocks
variable {H G : ℕ → Type*}
  [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, NormedAddCommGroup (G j)] [∀ j, InnerProductSpace ℂ (G j)]

def UnifBounded (T : ∀ j, H j →L[ℂ] G j) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖T j‖ ≤ C

/-- `⊕ⱼ Tⱼ` on the ℓ² direct sum. -/
def diagOp (T : ∀ j, H j →L[ℂ] G j) (h : UnifBounded T) : lp H 2 →L[ℂ] lp G 2 :=
  lp.mapCLM 2 T h.choose_spec.1 h.choose_spec.2

end Blocks

/-! ## §1. Toolkit missing from Mathlib (textbook facts, all to be proved) -/

section HS
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := by sorry

lemma hsSq_adjoint (X : E →L[ℂ] F) : hsSq (adjoint X) = hsSq X := by sorry

lemma hsSq_comp_left_le (A : F →L[ℂ] G) (X : E →L[ℂ] F) :
    hsSq (A ∘L X) ≤ ‖A‖ₑ ^ 2 * hsSq X := by sorry

lemma hsSq_comp_right_le (X : F →L[ℂ] G) (B : E →L[ℂ] F) :
    hsSq (X ∘L B) ≤ ‖B‖ₑ ^ 2 * hsSq X := by sorry

lemma hsSq_parallelogram (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := by sorry

lemma hsSq_smul (z : ℂ) (X : E →L[ℂ] F) : hsSq (z • X) = ‖z‖ₑ ^ 2 * hsSq X := by sorry

/-- Bessel for a family of isometries with mutually orthogonal ranges. -/
lemma tsum_hsSq_comp_le {H : ℕ → Type*} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)]
    (V : ∀ j, H j →ₗᵢ[ℂ] E) (hV : OrthogonalFamily ℂ H V) (X : E →L[ℂ] F) :
    ∑' j, hsSq (X ∘L (V j).toContinuousLinearMap) ≤ hsSq X := by sorry

/-- Duality: replaces polar decomposition.  Gives the triangle inequality. -/
lemma trNorm_le_iff (X : E →L[ℂ] E) (c : ℝ≥0∞) :
    trNorm X ≤ c ↔ ∀ (W : E →L[ℂ] E), ‖W‖ ≤ 1 → ∀ (n : ℕ) (e : Fin n → E),
      Orthonormal ℂ e → ‖∑ i, ⟪e i, W (X (e i))⟫_ℂ‖ₑ ≤ c := by sorry

lemma trNorm_add_le (X Y : E →L[ℂ] E) : trNorm (X + Y) ≤ trNorm X + trNorm Y := by sorry

lemma trNorm_smul (z : ℂ) (X : E →L[ℂ] E) : trNorm (z • X) = ‖z‖ₑ * trNorm X := by sorry

lemma trNorm_comp_adjoint (R : F →L[ℂ] E) : trNorm (R ∘L adjoint R) = hsSq R := by sorry

end HS

section BlockFacts
variable {H G : ℕ → Type*}
  [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)] [∀ j, CompleteSpace (H j)]
  [∀ j, NormedAddCommGroup (G j)] [∀ j, InnerProductSpace ℂ (G j)]
  [∀ j, FiniteDimensional ℂ (G j)] [∀ j, CompleteSpace (G j)]

lemma hsSq_diagOp (T : ∀ j, H j →L[ℂ] G j) (h : UnifBounded T) :
    hsSq (diagOp T h) = ∑' j, hsSq (T j) := by sorry

lemma trNorm_diagOp (T : ∀ j, H j →L[ℂ] H j) (h : UnifBounded T) :
    trNorm (diagOp T h) = ∑' j, trNorm (T j) := by sorry

lemma adjoint_diagOp (T : ∀ j, H j →L[ℂ] H j) (h : UnifBounded T)
    (h' : UnifBounded fun j => adjoint (T j)) :
    adjoint (diagOp T h) = diagOp (fun j => adjoint (T j)) h' := by sorry

lemma isCompactOperator_diagOp_iff (T : ∀ j, H j →L[ℂ] G j) (h : UnifBounded T) :
    IsCompactOperator (diagOp T h) ↔ Tendsto (fun j => ‖T j‖) atTop (𝓝 0) := by sorry

omit [∀ j, FiniteDimensional ℂ (H j)] [∀ j, FiniteDimensional ℂ (G j)] [∀ j, CompleteSpace (H j)]
  [∀ j, CompleteSpace (G j)] in
@[simp] lemma diagOp_apply (T : ∀ j, H j →L[ℂ] G j) (h : UnifBounded T) (u : lp H 2) (j : ℕ) :
    diagOp T h u j = T j (u j) := rfl

/-- `⊕ⱼ Jⱼ` for isometries `Jⱼ`. -/
def diagIsometry (J : ∀ j, H j →ₗᵢ[ℂ] G j) : lp H 2 →ₗᵢ[ℂ] lp G 2 :=
  let h : UnifBounded fun j => (J j).toContinuousLinearMap :=
    ⟨1, zero_le_one, fun j => (J j).norm_toContinuousLinearMap_le⟩
  { toLinearMap := (diagOp _ h).toLinearMap
    norm_map' := fun u => by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      change ‖diagOp _ h u‖ = ‖u‖
      simp [lp.norm_eq_tsum_rpow h2] }

instance separable_lp : TopologicalSpace.SeparableSpace (lp H 2) := by sorry

end BlockFacts

section
variable {H : ℕ → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)] [∀ j, CompleteSpace (H j)]

omit [∀ j, FiniteDimensional ℂ (H j)] in
lemma UnifBounded.adj {T : ∀ j, H j →L[ℂ] H j} (h : UnifBounded T) :
    UnifBounded fun j => adjoint (T j) := by
  obtain ⟨C, hC, hT⟩ := h
  exact ⟨C, hC, fun j => by rw [adjoint.norm_map]; exact hT j⟩

omit [∀ j, FiniteDimensional ℂ (H j)] in
lemma UnifBounded.selfComm {T : ∀ j, H j →L[ℂ] H j} (h : UnifBounded T) :
    UnifBounded fun j => selfComm (T j) := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨C * C + C * C, by positivity, fun j => ?_⟩
  have ha : ‖adjoint (T j)‖ ≤ C := by rw [adjoint.norm_map]; exact hT j
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul ha (hT j) (norm_nonneg _) hC)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hT j) ha (norm_nonneg _) hC)

lemma selfComm_diagOp (T : ∀ j, H j →L[ℂ] H j) (h : UnifBounded T) :
    selfComm (diagOp T h) = diagOp (fun j => selfComm (T j)) h.selfComm := by
  rw [selfComm, adjoint_diagOp T h h.adj]
  ext u j
  simp [selfComm, ContinuousLinearMap.mul_def]
end

/-! ## §2. Frame errors and intertwiners (Lemma 2.1) -/

section Frames
variable {E K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma frameCosts_nonempty (A B : E →L[ℂ] E) : (frameCosts A B).Nonempty := by sorry

lemma frameError_nonneg (A B : E →L[ℂ] E) : 0 ≤ frameError A B := by sorry

/-- (1.3) -/
lemma frameError_smul (r : ℝ) (A B : E →L[ℂ] E) :
    frameError ((r : ℂ) • A) ((r : ℂ) • B) = r ^ 2 * frameError A B := by sorry

/-- New intermediate (not in the paper): a finite positive operator-valued resolution of
the identity already bounds the frame error.  Diagonalise each `Gₖ`. -/
lemma frameError_le_of_povm (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ι : Type*} [Fintype ι] (P : ι → E →L[ℂ] E) (hP : ∀ k, (P k).IsPositive)
    (hsum : ∑ k, P k = 1) (x y : ι → ℝ) :
    ENNReal.ofReal (frameError A B) ≤
      ∑ k, (hsSq (CFC.sqrt (P k) ∘L (A - (x k : ℂ) • 1))
          + hsSq (CFC.sqrt (P k) ∘L (B - (y k : ℂ) • 1))) := by
  classical
  set N := Module.finrank ℂ E with hN
  have hsym : ∀ k, (P k : E →ₗ[ℂ] E).IsSymmetric := fun k => (hP k).isSymmetric
  set v := fun k => (hsym k).eigenvectorBasis hN.symm with hv
  set μ := fun k => (hsym k).eigenvalues hN.symm with hμ
  have hμ0 : ∀ k l, 0 ≤ μ k l := fun k l =>
    ((P k).isPositive_toLinearMap_iff.2 (hP k)).nonneg_eigenvalues hN.symm l
  have hPv : ∀ k l, P k (v k l) = (μ k l : ℂ) • v k l := fun k l =>
    (hsym k).apply_eigenvectorBasis hN.symm l
  set ψ : ι × Fin N → E := fun q => (Real.sqrt (μ q.1 q.2) : ℂ) • v q.1 q.2 with hψ
  have hsqrt : ∀ k l, CFC.sqrt (P k) (v k l) = (Real.sqrt (μ k l) : ℂ) • v k l := by
    intro k l
    have hP0 : 0 ≤ P k := nonneg_iff_isPositive.2 (hP k)
    set R := CFC.sqrt (P k) with hR
    have hR0 : R.IsPositive := nonneg_iff_isPositive.1 (CFC.sqrt_nonneg _)
    have hRR : ∀ w, R (R w) = P k w := fun w => by
      have := DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self (P k) hP0) w
      simpa [mul_def, ← hR] using this
    set r := Real.sqrt (μ k l) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrr : (r : ℂ) * r = μ k l := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 k l)]
    set w := R (v k l) - (r : ℂ) • v k l with hw
    have h1 : R w = -((r : ℂ) • w) := by
      simp only [hw, map_sub, map_smul, hRR, hPv, smul_sub, smul_smul, hrr]
      abel
    have h2 : 0 ≤ (⟪R w, w⟫_ℂ).re := hR0.re_inner_nonneg_left w
    rw [h1, inner_neg_left, inner_smul_left, Complex.conj_ofReal, Complex.neg_re,
      Complex.re_ofReal_mul] at h2
    have h3 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h3] at h2
    rcases hr0.eq_or_lt with h0 | hpos
    · have hμz : μ k l = 0 := by
        have : (μ k l : ℂ) = 0 := by rw [← hrr, ← h0]; simp
        exact_mod_cast this
      have : ‖R (v k l)‖ ^ 2 = 0 := by
        have e : ⟪R (v k l), R (v k l)⟫_ℂ = ⟪v k l, R (R (v k l))⟫_ℂ :=
          hR0.isSymmetric (v k l) (R (v k l))
        rw [hRR, hPv, hμz] at e
        simpa using e
      have : R (v k l) = 0 := by simpa using this
      rw [this, ← h0]; simp
    · have : ‖w‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have : w = 0 := by simpa using this
      exact sub_eq_zero.1 this
  have hframe : IsParsevalFrame ψ := by
    intro u
    have hk : ∀ k, ∑ l, ‖⟪ψ (k, l), u⟫_ℂ‖ ^ 2 = (⟪u, P k u⟫_ℂ).re := by
      intro k
      have hexp : P k u = ∑ l, (⟪v k l, u⟫_ℂ * (μ k l : ℂ)) • v k l := by
        conv_lhs => rw [← (v k).sum_repr' u]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, hPv, smul_smul]
      rw [hexp, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hz : ⟪v k l, u⟫_ℂ * (μ k l : ℂ) * ⟪u, v k l⟫_ℂ
          = ((μ k l * ‖⟪v k l, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm u, mul_right_comm, Complex.mul_conj']
        push_cast; ring
      rw [inner_smul_right, hz, Complex.ofReal_re]
      simp only [hψ, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hμ0 k l)]
    rw [Fintype.sum_prod_type]
    simp_rw [hk]
    rw [← Complex.re_sum, ← inner_sum]
    have : ∑ k, P k u = u := by
      have := DFunLike.congr_fun hsum u
      simpa using this
    rw [this, inner_self_eq_norm_sq_to_K]; norm_cast
  set X : ι × Fin N → ℝ := fun q => x q.1
  set Y : ι × Fin N → ℝ := fun q => y q.1
  have hmem : frameCost A B ψ X Y ∈ frameCosts A B := by
    let e := (Fintype.equivFin (ι × Fin N)).symm
    refine ⟨_, ψ ∘ e, X ∘ e, Y ∘ e, fun u => ?_, ?_⟩
    · exact (e.sum_comp fun q => ‖⟪ψ q, u⟫_ℂ‖ ^ 2).trans (hframe u)
    · exact (e.sum_comp fun q => ‖A (ψ q) - (X q : ℂ) • ψ q‖ ^ 2
        + ‖B (ψ q) - (Y q : ℂ) • ψ q‖ ^ 2).symm
  have hbdd : BddBelow (frameCosts A B) := by
    refine ⟨0, ?_⟩
    rintro c ⟨n, ψ', x', y', -, rfl⟩
    exact Finset.sum_nonneg fun _ _ => by positivity
  refine (ENNReal.ofReal_le_ofReal (csInf_le hbdd hmem)).trans (le_of_eq ?_)
  have hhs : ∀ (k : ι) (Z : E →L[ℂ] E), IsSelfAdjoint Z → ∀ r : ℝ,
      hsSq (CFC.sqrt (P k) ∘L (Z - (r : ℂ) • 1))
        = ∑ l, ENNReal.ofReal (‖Z (ψ (k, l)) - (r : ℂ) • ψ (k, l)‖ ^ 2) := by
    intro k Z hZ r
    have hR : adjoint (CFC.sqrt (P k)) = CFC.sqrt (P k) := by
      rw [← star_eq_adjoint]; exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
    have hZr : adjoint (Z - (r : ℂ) • 1) = Z - (r : ℂ) • 1 := by
      rw [← star_eq_adjoint, star_sub, star_smul, star_one, hZ.star_eq,
        Complex.star_def, Complex.conj_ofReal]
    rw [← hsSq_adjoint, adjoint_comp, hR, hZr, hsSq_eq_tsum (v k).toHilbertBasis,
      tsum_fintype]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 3
    simp only [OrthonormalBasis.coe_toHilbertBasis, comp_apply, hsqrt, map_smul, hψ, sub_apply,
      smul_apply, one_apply_eq_self]
    rw [smul_sub, smul_comm (r : ℂ)]
  simp_rw [fun k => hhs k A hA (x k), fun k => hhs k B hB (y k)]
  rw [frameCost, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

lemma hsSq_eq_sum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ENNReal.ofReal (∑ i, ‖X (e i)‖ ^ 2) := by
  rw [hsSq_eq_tsum e.toHilbertBasis, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      OrthonormalBasis.coe_toHilbertBasis]

/-- Tent functions: a finite continuous partition of unity on `[-R,R]` of mesh `δ`.
Replaces the Borel partition and spectral measure of the paper. -/
lemma exists_tent_partition (R δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (g : Fin n → ℝ → ℝ) (c : Fin n → ℝ),
      (∀ a, Continuous (g a)) ∧ (∀ a t, 0 ≤ g a t) ∧
      (∀ t, |t| ≤ R → ∑ a, g a t = 1) ∧
      (∀ t, |t| ≤ R → ∑ a, g a t * (t - c a) ^ 2 ≤ δ ^ 2) := by
  set M := ⌈R / δ⌉₊ + 1 with hM
  set c : Fin (2 * M + 1) → ℝ := fun a => ((a : ℕ) - (M : ℝ)) * δ with hc
  set g : Fin (2 * M + 1) → ℝ → ℝ := fun a t => max 0 (1 - |t - c a| / δ) with hg
  have key : ∀ t, |t| ≤ R → ∑ a, g a t = 1 ∧ ∑ a, g a t * (t - c a) ^ 2 ≤ δ ^ 2 := by
    intro t ht
    set k := ⌊t / δ⌋ with hk
    set θ := t / δ - k with hθ
    have hθ0 : 0 ≤ θ := by have := Int.floor_le (t / δ); rw [hθ, hk]; linarith
    have hθ1 : θ < 1 := by have := Int.lt_floor_add_one (t / δ); rw [hθ, hk]; linarith
    have hRM : R / δ ≤ (M : ℝ) - 1 := by
      rw [hM]; push_cast; have := Nat.le_ceil (R / δ); linarith
    have htδ : |t / δ| ≤ (M : ℝ) - 1 := by
      rw [abs_div, abs_of_pos hδ]
      exact (div_le_div_of_nonneg_right ht hδ.le).trans hRM
    obtain ⟨hlo, hhi⟩ := abs_le.1 htδ
    have hk1 : -(M : ℤ) ≤ k := by
      rw [hk, Int.le_floor]; push_cast; linarith
    have hk2 : k + 1 ≤ (M : ℤ) := by
      have : k ≤ (M : ℤ) - 1 := by
        have h1 : (k : ℝ) ≤ (M : ℝ) - 1 := (Int.floor_le _).trans hhi
        exact_mod_cast h1
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = k + M := ⟨(k + M).toNat, by omega⟩
    have hmR : (m : ℝ) = k + M := by exact_mod_cast hm
    set a₁ : Fin (2 * M + 1) := ⟨m, by omega⟩ with ha1
    set a₂ : Fin (2 * M + 1) := ⟨m + 1, by omega⟩ with ha2
    have hne : a₁ ≠ a₂ := by simp [ha1, ha2]
    have htc : ∀ a : Fin (2 * M + 1), t - c a = (θ + ((m : ℝ) - (a : ℕ))) * δ := by
      intro a
      simp only [hc, hθ, hmR]
      field_simp
      ring
    have hga : ∀ a, g a t = max 0 (1 - |θ + ((m : ℝ) - (a : ℕ))|) := by
      intro a
      simp only [hg, htc, abs_mul, abs_of_pos hδ]
      rw [mul_div_assoc, div_self hδ.ne', mul_one]
    have h1 : g a₁ t = 1 - θ := by
      rw [hga]; simp only [ha1, sub_self, add_zero]
      rw [abs_of_nonneg hθ0, max_eq_right (by linarith)]
    have h2 : g a₂ t = θ := by
      rw [hga]; simp only [ha2, Nat.cast_add, Nat.cast_one, sub_add_cancel_left]
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    have h0 : ∀ a, a ≠ a₁ ∧ a ≠ a₂ → g a t = 0 := by
      rintro a ⟨hn1, hn2⟩
      have e1 : (a : ℕ) ≠ m := fun h => hn1 (Fin.ext h)
      have e2 : (a : ℕ) ≠ m + 1 := fun h => hn2 (Fin.ext h)
      rw [hga, max_eq_left]
      have : (a : ℕ) + 1 ≤ m ∨ m + 2 ≤ (a : ℕ) := by omega
      rcases this with h | h
      · have : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h
        have := le_abs_self (θ + ((m : ℝ) - (a : ℕ)))
        linarith
      · have : (m : ℝ) + 2 ≤ (a : ℕ) := by exact_mod_cast h
        have := neg_le_abs (θ + ((m : ℝ) - (a : ℕ)))
        linarith
    constructor
    · rw [Fintype.sum_eq_add a₁ a₂ hne h0, h1, h2]; ring
    · rw [Fintype.sum_eq_add a₁ a₂ hne (fun a ha => by rw [h0 a ha, zero_mul]), h1, h2,
        htc a₁, htc a₂]
      have e1 : θ + ((m : ℝ) - (a₁ : ℕ)) = θ := by simp [ha1]
      have e2 : θ + ((m : ℝ) - (a₂ : ℕ)) = θ - 1 := by simp [ha2]; ring
      rw [e1, e2]
      have : (1 - θ) * (θ * δ) ^ 2 + θ * ((θ - 1) * δ) ^ 2 = (θ * (1 - θ)) * δ ^ 2 := by ring
      rw [this]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  refine ⟨_, g, c, fun a => ?_, fun a t => le_max_left _ _, fun t ht => (key t ht).1,
    fun t ht => (key t ht).2⟩
  simp only [hg]; fun_prop

theorem lemma_2_1_i (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by
  set J' := J.toContinuousLinearMap with hJ'
  set ZA := C ∘L J' - J' ∘L A with hZA
  set ZB := D ∘L J' - J' ∘L B with hZB
  set N := Module.finrank ℂ E with hN
  set e := stdOrthonormalBasis ℂ E with he
  rw [hsSq_eq_sum e ZA, hsSq_eq_sum e ZB, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set a := ∑ i, ‖ZA (e i)‖ ^ 2 with ha
  set b := ∑ i, ‖ZB (e i)‖ ^ 2 with hb
  -- it suffices to prove the bound with an error `→ 0`
  suffices H : ∀ δ : ℝ, 0 < δ → frameError A B ≤ (1 + δ) * (a + b) + (δ ^ 2 + δ) * (2 * N) by
    have ht : Tendsto (fun δ : ℝ => (1 + δ) * (a + b) + (δ ^ 2 + δ) * (2 * N))
        (𝓝[>] 0) (𝓝 (a + b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun δ : ℝ => (1 + δ) * (a + b) + (δ ^ 2 + δ) * (2 * N) := by fun_prop
      simpa using this.tendsto 0
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun δ hδ => H δ hδ)
  intro δ hδ
  set R := max (‖C‖ * ‖(1 : K →L[ℂ] K)‖) (‖D‖ * ‖(1 : K →L[ℂ] K)‖) with hR
  obtain ⟨n, g, c, hg, hg0, hg1, hg2⟩ := exists_tent_partition R δ hδ
  have hspec : ∀ X : K →L[ℂ] K, ‖X‖ * ‖(1 : K →L[ℂ] K)‖ ≤ R → ∀ t ∈ spectrum ℝ X, |t| ≤ R :=
    fun X hX t ht => (spectrum.norm_le_norm_mul_of_mem ht).trans hX
  have hsC := hspec C (le_max_left _ _)
  have hsD := hspec D (le_max_right _ _)
  -- square roots of `g_a(C)`, `g_b(D)`
  set sC := fun i => cfc (fun t => Real.sqrt (g i t)) C with hsCdef
  set sD := fun i => cfc (fun t => Real.sqrt (g i t)) D with hsDdef
  have hsq : ∀ (i : Fin n) (X : K →L[ℂ] K), IsSelfAdjoint X →
      cfc (fun t => Real.sqrt (g i t)) X * cfc (fun t => Real.sqrt (g i t)) X = cfc (g i) X := by
    intro i X hX
    have hcont : Continuous fun t => Real.sqrt (g i t) := (hg i).sqrt
    rw [← cfc_mul _ _ X hcont.continuousOn hcont.continuousOn]
    exact cfc_congr fun t _ => Real.mul_self_sqrt (hg0 i t)
  have hcomm : ∀ i k, Commute (sC i) (sD k) := fun i k =>
    ((hCD.cfc_real _).symm.cfc_real _).symm
  set s := fun q : Fin n × Fin n => sC q.1 * sD q.2 with hsdef
  -- `‖s_q w‖² = ⟨w, g(C) g(D) w⟩`
  have hnorm : ∀ q w, ‖s q w‖ ^ 2 = (⟪w, (cfc (g q.1) C * cfc (g q.2) D) w⟫_ℂ).re := by
    intro q w
    have hsa : adjoint (s q) * s q = cfc (g q.1) C * cfc (g q.2) D := by
      have h1 : adjoint (sC q.1) = sC q.1 := by
        rw [← star_eq_adjoint]; exact (IsSelfAdjoint.cfc (f := fun t => Real.sqrt (g q.1 t)) (a := C)).star_eq
      have h2 : adjoint (sD q.2) = sD q.2 := by
        rw [← star_eq_adjoint]; exact (IsSelfAdjoint.cfc (f := fun t => Real.sqrt (g q.2 t)) (a := D)).star_eq
      have h3 : adjoint (s q) = sD q.2 * sC q.1 := by
        rw [hsdef]; simp only [mul_def, adjoint_comp, h1, h2]
      rw [h3, ← hsq q.1 C hC, ← hsq q.2 D hD]
      simp only [hsdef, hsCdef, hsDdef]
      rw [← (hcomm q.1 q.2).eq]
      have := (hcomm q.1 q.2).eq
      simp only [hsCdef, hsDdef] at this
      simp only [mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, this, mul_assoc]
    rw [← hsa, mul_def, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hone : ∀ X : K →L[ℂ] K, IsSelfAdjoint X → (∀ t ∈ spectrum ℝ X, |t| ≤ R) →
      ∑ i, cfc (g i) X = 1 := by
    intro X hX hsX
    rw [← cfc_sum g X Finset.univ fun i _ => (hg i).continuousOn]
    rw [← cfc_const_one ℝ X]
    exact cfc_congr fun t ht => by simpa using hg1 t (hsX t ht)
  -- the positive operators on `E`
  set P := fun q => adjoint (s q ∘L J') ∘L (s q ∘L J') with hPdef
  have hPpos : ∀ q, (P q).IsPositive := fun q => isPositive_adjoint_comp_self _
  have hPin : ∀ q u, ⟪u, P q u⟫_ℂ = ⟪s q (J u), s q (J u)⟫_ℂ := by
    intro q u
    simp only [hPdef, comp_apply, adjoint_inner_right]
    rfl
  have hPsum : ∑ q, P q = 1 := by
    refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun w => ?_
    have h1 : ∀ q, ⟪w, P q u⟫_ℂ = ⟪J w, (cfc (g q.1) C * cfc (g q.2) D) (J u)⟫_ℂ := by
      intro q
      have hsa : adjoint (s q) ∘L s q = cfc (g q.1) C * cfc (g q.2) D := by
        refine ContinuousLinearMap.coe_injective ?_
        refine (ext_inner_map _ _).1 fun z => ?_
        have hc : Commute (cfc (g q.1) C) (cfc (g q.2) D) :=
          ((hCD.cfc_real _).symm.cfc_real _).symm
        have hself : IsSelfAdjoint (cfc (g q.1) C * cfc (g q.2) D) :=
          (IsSelfAdjoint.commute_iff (IsSelfAdjoint.cfc (f := g q.1) (a := C)) (IsSelfAdjoint.cfc (f := g q.2) (a := D))).1 hc
        have hsym := hself.isSymmetric
        have hre : ((⟪z, (cfc (g q.1) C * cfc (g q.2) D) z⟫_ℂ).re : ℂ)
            = ⟪z, (cfc (g q.1) C * cfc (g q.2) D) z⟫_ℂ := hsym.coe_re_inner_self_apply z
        change ⟪(adjoint (s q)) (s q z), z⟫_ℂ = ⟪(cfc (g q.1) C * cfc (g q.2) D) z, z⟫_ℂ
        rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        have e2 : ⟪(cfc (g q.1) C * cfc (g q.2) D) z, z⟫_ℂ
            = ⟪z, (cfc (g q.1) C * cfc (g q.2) D) z⟫_ℂ := hsym z z
        rw [e2, ← hre, ← hnorm]
        norm_cast
      have := DFunLike.congr_fun hsa (J u)
      rw [← this]
      simp only [hPdef, adjoint_comp, comp_apply, adjoint_inner_right]
      rfl
    rw [sum_apply, inner_sum]
    simp_rw [h1]
    rw [← inner_sum, ← sum_apply]
    have : ∑ q : Fin n × Fin n, cfc (g q.1) C * cfc (g q.2) D = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hone C hC hsC, hone D hD hsD, mul_one]
    rw [this]
    simp
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  refine (frameError_le_of_povm A B hA hB P hPpos hPsum (fun q => c q.1) (fun q => c q.2)).trans ?_
  -- rewrite `√P` through `s ∘ J`
  have hroot : ∀ q (Z : E →L[ℂ] E),
      hsSq (CFC.sqrt (P q) ∘L Z) = ENNReal.ofReal (∑ i, ‖s q (J (Z (e i)))‖ ^ 2) := by
    intro q Z
    rw [hsSq_eq_sum e]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hR0 : (CFC.sqrt (P q)).IsPositive := nonneg_iff_isPositive.1 (CFC.sqrt_nonneg _)
    have hRR : CFC.sqrt (P q) (CFC.sqrt (P q) (Z (e i))) = P q (Z (e i)) := by
      have := DFunLike.congr_fun
        (CFC.sqrt_mul_sqrt_self (P q) (nonneg_iff_isPositive.2 (hPpos q))) (Z (e i))
      simpa [mul_def] using this
    have h1 : ⟪CFC.sqrt (P q) (Z (e i)), CFC.sqrt (P q) (Z (e i))⟫_ℂ
        = ⟪s q (J (Z (e i))), s q (J (Z (e i)))⟫_ℂ := by
      rw [← hPin, ← hRR]
      exact hR0.isSymmetric _ _
    rw [comp_apply, norm_eq_sqrt_re_inner (𝕜 := ℂ), h1, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  -- the two-term estimate
  have two : ∀ (z w : K), ‖z + w‖ ^ 2 ≤ (1 + δ) * ‖z‖ ^ 2 + (1 + δ⁻¹) * ‖w‖ ^ 2 := by
    intro z w
    have h1 := norm_add_le z w
    have h2 : 2 * ‖z‖ * ‖w‖ ≤ δ * ‖z‖ ^ 2 + δ⁻¹ * ‖w‖ ^ 2 := by
      have h3 : 0 ≤ δ⁻¹ * (δ * ‖z‖ - ‖w‖) ^ 2 := by positivity
      have h4 : δ⁻¹ * (δ * ‖z‖ - ‖w‖) ^ 2
          = δ * ‖z‖ ^ 2 - 2 * ‖z‖ * ‖w‖ + δ⁻¹ * ‖w‖ ^ 2 := by
        field_simp
        ring
      linarith
    nlinarith [norm_nonneg (z + w)]
  have half : ∀ (X : K →L[ℂ] K) (Z : E →L[ℂ] E) (x : Fin n × Fin n → ℝ),
      (∀ u, ∑ q, ‖s q (X (J u) - (x q : ℂ) • J u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2) →
      ∑ q, ∑ i, ‖s q (J ((Z - (x q : ℂ) • 1) (e i)))‖ ^ 2
        ≤ (1 + δ) * (∑ i, ‖(X ∘L J' - J' ∘L Z) (e i)‖ ^ 2) + (δ ^ 2 + δ) * N := by
    intro X Z x hX
    rw [Finset.sum_comm]
    have hi : ∀ i, ∑ q, ‖s q (J ((Z - (x q : ℂ) • 1) (e i)))‖ ^ 2
        ≤ (1 + δ) * ‖(X ∘L J' - J' ∘L Z) (e i)‖ ^ 2 + (δ ^ 2 + δ) := by
      intro i
      set z := (X ∘L J' - J' ∘L Z) (e i) with hz
      have hdec : ∀ q, s q (J ((Z - (x q : ℂ) • 1) (e i)))
          = s q (-z) + s q (X (J (e i)) - (x q : ℂ) • J (e i)) := by
        intro q
        rw [← map_add]
        congr 1
        have : J ((Z - (x q : ℂ) • 1) (e i)) = J (Z (e i)) - (x q : ℂ) • J (e i) := by
          rw [sub_apply, smul_apply, one_apply_eq_self, J.map_sub, J.map_smul]
        rw [this, hz]
        change J (Z (e i)) - _ = -(X (J (e i)) - J (Z (e i))) + _
        abel
      have hparts : ∑ q, ‖s q (-z)‖ ^ 2 = ‖z‖ ^ 2 := by
        simp_rw [map_neg, norm_neg, hnorm]
        rw [← Complex.re_sum, ← inner_sum, ← sum_apply]
        have : ∑ q : Fin n × Fin n, cfc (g q.1) C * cfc (g q.2) D = 1 := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hone C hC hsC, hone D hD hsD, mul_one]
        rw [this, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
        norm_cast
      have h1 := hX (e i)
      rw [show ‖e i‖ = 1 from e.orthonormal.1 i, one_pow, mul_one] at h1
      calc ∑ q, ‖s q (J ((Z - (x q : ℂ) • 1) (e i)))‖ ^ 2
          ≤ ∑ q, ((1 + δ) * ‖s q (-z)‖ ^ 2
              + (1 + δ⁻¹) * ‖s q (X (J (e i)) - (x q : ℂ) • J (e i))‖ ^ 2) :=
            Finset.sum_le_sum fun q _ => by rw [hdec]; exact two _ _
        _ ≤ (1 + δ) * ‖z‖ ^ 2 + (1 + δ⁻¹) * δ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hparts]
            gcongr
        _ = (1 + δ) * ‖z‖ ^ 2 + (δ ^ 2 + δ) := by
            field_simp
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (N : ℝ)]
  -- spectral estimate: `∑ ‖s_q (X - x_q) v‖² ≤ δ² ‖v‖²`
  have spec : ∀ u, (∑ q : Fin n × Fin n, ‖s q (C (J u) - (c q.1 : ℂ) • J u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2)
      ∧ (∑ q : Fin n × Fin n, ‖s q (D (J u) - (c q.2 : ℂ) • J u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2) := by
    intro u
    have main : ∀ X : K →L[ℂ] K, IsSelfAdjoint X → (∀ t ∈ spectrum ℝ X, |t| ≤ R) →
        ∑ a, (⟪X (J u) - (c a : ℂ) • J u, cfc (g a) X (X (J u) - (c a : ℂ) • J u)⟫_ℂ).re
          ≤ δ ^ 2 * ‖u‖ ^ 2 := by
      intro X hX hsX
      set v := J u with hv
      set h := fun a t => g a t * (t - c a) ^ 2 with hh
      have hhc : ∀ a, Continuous (h a) := fun a => (hg a).mul (by fun_prop)
      have h1 : ∀ a, ⟪X v - (c a : ℂ) • v, cfc (g a) X (X v - (c a : ℂ) • v)⟫_ℂ
          = ⟪v, cfc (h a) X v⟫_ℂ := by
        intro a
        have hlin : cfc (fun t => t - c a) X = X - (c a : ℂ) • 1 := by
          rw [cfc_sub (fun t => t) (fun _ => c a) X, cfc_id' ℝ X, cfc_const (c a) X,
            Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
        have hZ : adjoint (X - (c a : ℂ) • 1) = X - (c a : ℂ) • 1 := by
          rw [← star_eq_adjoint, star_sub, star_smul, star_one, hX.star_eq,
            Complex.star_def, Complex.conj_ofReal]
        have hprod : cfc (h a) X = (X - (c a : ℂ) • 1) * cfc (g a) X * (X - (c a : ℂ) • 1) := by
          have hl : ContinuousOn (fun t => t - c a) (spectrum ℝ X) := by fun_prop
          rw [← hlin, ← cfc_mul _ _ X hl (hg a).continuousOn,
            ← cfc_mul _ _ X (show ContinuousOn (fun x => (x - c a) * g a x) (spectrum ℝ X) from
              hl.mul (hg a).continuousOn) hl]
          exact cfc_congr fun t _ => by simp only [hh]; ring
        have hv' : X v - (c a : ℂ) • v = (X - (c a : ℂ) • 1) v := by simp
        rw [hprod, hv']
        conv_rhs => rw [mul_def, mul_def, comp_apply, comp_apply, ← adjoint_inner_left, hZ]
      simp_rw [h1]
      rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← cfc_sum h X Finset.univ
        fun a _ => (hhc a).continuousOn]
      have hle : cfc (∑ a, h a) X ≤ algebraMap ℝ (K →L[ℂ] K) (δ ^ 2) :=
        cfc_le_algebraMap _ _ _ (fun t ht => by simpa [hh] using hg2 t (hsX t ht))
          (by
            have : Continuous (∑ a, h a) := by
              rw [show (∑ a, h a) = fun t => ∑ a, h a t from funext fun t => Finset.sum_apply _ _ _]
              exact continuous_finsetSum _ fun a _ => hhc a
            exact this.continuousOn)
      have := (ContinuousLinearMap.le_def.1 hle).re_inner_nonneg_right v
      rw [sub_apply, inner_sub_right, map_sub, Algebra.algebraMap_eq_smul_one, smul_apply,
        one_apply_eq_self, sub_nonneg] at this
      refine this.trans (le_of_eq ?_)
      rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hv, J.norm_map]
      change ((((δ ^ 2 : ℝ)) : ℂ) * ((‖u‖ : ℝ) : ℂ) ^ 2).re = δ ^ 2 * ‖u‖ ^ 2
      norm_cast
    constructor
    · refine le_trans (le_of_eq ?_) (main C hC hsC)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [hnorm]
      rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← Finset.mul_sum, hone D hD hsD, mul_one]
    · refine le_trans (le_of_eq ?_) (main D hD hsD)
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [hnorm]
      rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← Finset.sum_mul, hone C hC hsC, one_mul]
  have hfin : ∀ q : Fin n × Fin n,
      hsSq (CFC.sqrt (P q) ∘L (A - (c q.1 : ℂ) • 1))
        + hsSq (CFC.sqrt (P q) ∘L (B - (c q.2 : ℂ) • 1))
      = ENNReal.ofReal ((∑ i, ‖s q (J ((A - (c q.1 : ℂ) • 1) (e i)))‖ ^ 2)
          + ∑ i, ‖s q (J ((B - (c q.2 : ℂ) • 1) (e i)))‖ ^ 2) := by
    intro q
    rw [hroot, hroot, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp_rw [hfin]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_add_distrib]
  apply ENNReal.ofReal_le_ofReal
  have h1 := half C A (fun q => c q.1) fun u => (spec u).1
  have h2 := half D B (fun q => c q.2) fun u => (spec u).2
  rw [← hZA, ← ha] at h1
  rw [← hZB, ← hb] at h2
  linarith

/-- Lemma 2.1(ii), packaged with the data it produces. -/
theorem lemma_2_1_ii (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {n : ℕ} (ψ : Fin n → E) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    ∃ J : E →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      hsSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
              ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
              ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y) := by sorry

/-- (3.1)+(3.2): a near-optimal frame with labels clipped to `[-‖A‖,‖A‖]`, `[-‖B‖,‖B‖]`. -/
lemma exists_good_frame (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
      (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) ∧
      frameCost A B ψ x y ≤ frameError A B + ε := by sorry

end Frames

lemma adjoint_dsum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) :
    adjoint (dsum T S) = dsum (adjoint T) (adjoint S) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  simp [dsum, WithLp.prod_inner_apply, adjoint_inner_left]

section Cartesian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma isSelfAdjoint_reOp (X : E →L[ℂ] E) : IsSelfAdjoint (reOp X) := by
  have h2 : star ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by simp [star_ofNat]
  rw [isSelfAdjoint_iff, reOp, ← star_eq_adjoint, star_smul, h2, star_add, star_star, add_comm]

lemma isSelfAdjoint_imOp (X : E →L[ℂ] E) : IsSelfAdjoint (imOp X) := by
  have h2 : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
    simp [star_ofNat, mul_comm]
  rw [isSelfAdjoint_iff, imOp, ← star_eq_adjoint, star_smul, h2, star_sub, star_star,
    neg_smul, ← smul_neg, neg_sub]

lemma commute_reOp_imOp (M : E →L[ℂ] E) (h : IsStarNormal M) : Commute (reOp M) (imOp M) := by
  have hc : Commute (adjoint M) M := h.star_comm_self
  unfold reOp imOp
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  exact ((Commute.refl M).sub_right hc.symm).add_left (hc.sub_right (Commute.refl _))

lemma hsSq_reOp_add_imOp (X : E →L[ℂ] E) : hsSq (reOp X) + hsSq (imOp X) = hsSq X := by
  have h1 : ‖(2:ℂ)⁻¹‖ₑ = 2⁻¹ := by
    rw [eNorm_inv two_ne_zero, ← ofReal_norm]; simp
  have h2 : ‖(2 * Complex.I)⁻¹‖ₑ = 2⁻¹ := by
    rw [eNorm_inv (mul_ne_zero two_ne_zero Complex.I_ne_zero), ← ofReal_norm]; simp
  have h4 : ((2:ℝ≥0∞)⁻¹) ^ 2 * 4 = 1 := by
    rw [show (4:ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_pow]
  rw [reOp, imOp, hsSq_smul, hsSq_smul, h1, h2, ← mul_add, hsSq_parallelogram, hsSq_adjoint,
    ← add_mul, show (2:ℝ≥0∞) + 2 = 4 by norm_num, ← mul_assoc, h4, one_mul]

end Cartesian

section Diag
variable {n : ℕ}
/- finite diagonal operators `diag(x_ν)` -/
lemma isSelfAdjoint_diag (x : Fin n → ℝ) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))) := by
  have h : star (Matrix.diagonal fun ν => (x ν : ℂ)) = Matrix.diagonal fun ν => (x ν : ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp [Pi.star_def]
  rw [isSelfAdjoint_iff, ← map_star, h]

lemma commute_diag (x y : Fin n → ℝ) :
    Commute (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ)))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))) :=
  Commute.map (Matrix.commute_diagonal _ _) _

lemma norm_diag_le (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ ν, |x ν| ≤ c) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))‖ ≤ c := by sorry

lemma norm_le_of_cartesian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ‖A‖ ≤ ‖A + Complex.I • B‖ ∧ ‖B‖ ≤ ‖A + Complex.I • B‖ := by sorry
end Diag

/-! ## §3. The summability criterion (Theorem 1.1(a)) -/

section Compression
variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The operator-theoretic core of the upper bound: (3.4) and "additional properties".
Here `K = (range J)ᗮ` and `S` is the compression of `M₀` to `K`. -/
theorem compression_dilation (T : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] G) (M₀ : G →L[ℂ] G)
    (hM₀ : IsStarNormal M₀) :
    let K := (LinearMap.range J.toLinearMap)ᗮ
    let J' := J.toContinuousLinearMap
    ∃ (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)),
      IsStarNormal M ∧
      hsSq (dsum T S - M) ≤
        hsSq (M₀ ∘L J' - J' ∘L T) + hsSq (adjoint M₀ ∘L J' - J' ∘L adjoint T) ∧
      (hsSq (M₀ ∘L J' - J' ∘L T) ≠ ∞ → hsSq (adjoint M₀ ∘L J' - J' ∘L adjoint T) ≠ ∞ →
        IsAlmostNormal S) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) := by sorry

end Compression

section PartA
variable {H : ℕ → Type}
  [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)] [∀ j, CompleteSpace (H j)]
variable (A B : ∀ j, H j →L[ℂ] H j)

/-- `T = ⊕ⱼ (Aⱼ + i Bⱼ)`. -/
def blockT (h : UnifBounded fun j => A j + Complex.I • B j) : lp H 2 →L[ℂ] lp H 2 :=
  diagOp _ h

/-- `∑ⱼ 𝔡(Aⱼ,Bⱼ) ∈ [0,∞]`. -/
def totalError : ℝ≥0∞ := ∑' j, ENNReal.ofReal (frameError (A j) (B j))

/-- Inclusion of the `j`-th block into `(⊕ Hⱼ) ⊕ K`. -/
def incl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (j : ℕ) :
    H j →ₗᵢ[ℂ] WithLp 2 (lp H 2 × K) where
  toFun v := WithLp.toLp 2 (lp.single 2 j v, 0)
  map_add' v w := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
    congr 2; exact lp.single_add 2 j v w
  map_smul' c v := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
    congr 2; exact lp.single_smul 2 j c v
  norm_map' v := by
    change ‖WithLp.toLp 2 (lp.single 2 j v, (0:K))‖ = ‖v‖
    rw [WithLp.norm_toLp_fst, lp.norm_single (by norm_num)]

lemma orthogonal_incl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    OrthogonalFamily ℂ H (incl (H := H) (K := K)) := by
  intro i j hij v w
  simp [incl, WithLp.prod_inner_apply, lp.inner_single_left, lp.single_apply, hij]

lemma diagOp_single (T : ∀ j, H j →L[ℂ] H j) (h : UnifBounded T) (j : ℕ) (v : H j) :
    diagOp T h (lp.single 2 j v) = lp.single 2 j (T j v) := by
  ext i
  rw [diagOp_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [lp.single_apply, hij]

lemma dsum_incl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : ∀ j, H j →L[ℂ] H j) (h : UnifBounded T) (S : K →L[ℂ] K) (j : ℕ) :
    dsum (diagOp T h) S ∘L (incl (H := H) (K := K) j).toContinuousLinearMap
      = (incl (H := H) (K := K) j).toContinuousLinearMap ∘L T j := by
  ext1 v
  simp [dsum, incl, diagOp_single]

theorem theorem_1_1_a_lower
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (h : UnifBounded fun j => A j + Complex.I • B j)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K))
    (hM : IsStarNormal M) :
    totalError A B ≤ hsSq (dsum (blockT A B h) S - M) := by
  set Ed := dsum (blockT A B h) S - M with hEd
  set ι := incl (H := H) (K := K)
  have hblock : ∀ j, ENNReal.ofReal (frameError (A j) (B j)) ≤
      hsSq (reOp Ed ∘L (ι j).toContinuousLinearMap)
        + hsSq (imOp Ed ∘L (ι j).toContinuousLinearMap) := by
    intro j
    have hadj : UnifBounded fun j => adjoint (A j + Complex.I • B j) := h.adj
    have h1 := dsum_incl (H := H) _ h S j
    have h2 : adjoint (dsum (blockT A B h) S) ∘L (ι j).toContinuousLinearMap
        = (ι j).toContinuousLinearMap ∘L adjoint (A j + Complex.I • B j) := by
      rw [adjoint_dsum, blockT, adjoint_diagOp _ h hadj]
      exact dsum_incl (H := H) _ hadj (adjoint S) j
    have hadjT : adjoint (A j + Complex.I • B j) = A j - Complex.I • B j := by
      rw [← star_eq_adjoint, star_add, star_smul, (hA j).star_eq, (hB j).star_eq,
        Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    rw [hadjT] at h2
    change dsum (blockT A B h) S ∘L (ι j).toContinuousLinearMap = _ at h1
    have hre : reOp M ∘L (ι j).toContinuousLinearMap - (ι j).toContinuousLinearMap ∘L A j
        = -(reOp Ed ∘L (ι j).toContinuousLinearMap) := by
      ext1 v
      have e1 := DFunLike.congr_fun h1 v
      have e2 := DFunLike.congr_fun h2 v
      simp only [comp_apply, add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul]
        at e1 e2
      simp only [hEd, reOp, map_sub, comp_apply, sub_apply, neg_apply, smul_apply, add_apply,
        e1, e2]
      module
    have him : imOp M ∘L (ι j).toContinuousLinearMap - (ι j).toContinuousLinearMap ∘L B j
        = -(imOp Ed ∘L (ι j).toContinuousLinearMap) := by
      ext1 v
      have e1 := DFunLike.congr_fun h1 v
      have e2 := DFunLike.congr_fun h2 v
      simp only [comp_apply, add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul]
        at e1 e2
      simp only [hEd, imOp, map_sub, comp_apply, sub_apply, neg_apply, smul_apply, add_apply,
        e1, e2]
      match_scalars <;> field_simp <;> ring
    have := lemma_2_1_i (A j) (B j) (hA j) (hB j) (ι j) (reOp M) (imOp M)
      (isSelfAdjoint_reOp M) (isSelfAdjoint_imOp M) (commute_reOp_imOp M hM)
    rw [hre, him] at this
    have hneg : ∀ X : H j →L[ℂ] WithLp 2 (lp H 2 × K), hsSq (-X) = hsSq X := by
      intro X; rw [← neg_one_smul ℂ X, hsSq_smul]; simp
    rwa [hneg, hneg] at this
  refine (tsum_le_tsum hblock).trans ?_
  rw [tsum_add, ← hsSq_reOp_add_imOp Ed]
  exact add_le_add (tsum_hsSq_comp_le ι orthogonal_incl _)
    (tsum_hsSq_comp_le ι orthogonal_incl _)

set_option maxHeartbeats 1000000 in
-- large assembly proof; split into smaller lemmas when porting
/-- One construction giving the upper bound and all the additional properties. -/
theorem theorem_1_1_a_construction
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (h : UnifBounded fun j => A j + Complex.I • B j)
    (hfin : totalError A B ≠ ∞) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧
      hsSq (dsum (blockT A B h) S - M) ≤ 2 * totalError A B + δ ∧
      IsAlmostNormal S ∧
      (IsCompactOperator (blockT A B h) → IsCompactOperator S ∧ IsCompactOperator M) := by
  have hδ2 : ((δ : ℝ≥0∞) / 2) ≠ 0 := by simp [hδ.ne']
  obtain ⟨ε, hε0, hεsum⟩ := ENNReal.exists_pos_sum_of_countable hδ2 ℕ
  have hfr := fun j => exists_good_frame (A j) (B j) (hA j) (hB j)
    (ε := (ε j : ℝ)) (by exact_mod_cast hε0 j)
  choose n ψ x y hψ hx hy hcost using hfr
  have hJ := fun j => lemma_2_1_ii (A j) (B j) (hA j) (hB j) (ψ j) (hψ j) (x j) (y j)
  choose J _ hJcost using hJ
  set C := fun j => Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun ν => (x j ν : ℂ)) with hCdef
  set D := fun j => Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun ν => (y j ν : ℂ)) with hDdef
  have hCsa : ∀ j, IsSelfAdjoint (C j) := fun j => isSelfAdjoint_diag (x j)
  have hDsa : ∀ j, IsSelfAdjoint (D j) := fun j => isSelfAdjoint_diag (y j)
  have hCD : ∀ j, Commute (C j) (D j) := fun j => commute_diag (x j) (y j)
  -- (3.2): norm bounds on the blocks of `M₀`
  have hTj : ∀ j, ‖A j‖ ≤ ‖A j + Complex.I • B j‖ ∧ ‖B j‖ ≤ ‖A j + Complex.I • B j‖ :=
    fun j => norm_le_of_cartesian (A j) (B j) (hA j) (hB j)
  have hMj : ∀ j, ‖C j + Complex.I • D j‖ ≤ 2 * ‖A j + Complex.I • B j‖ := by
    intro j
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul, two_mul]
    exact add_le_add ((norm_diag_le (x j) (norm_nonneg _) (hx j)).trans (hTj j).1)
      ((norm_diag_le (y j) (norm_nonneg _) (hy j)).trans (hTj j).2)
  have hMb : UnifBounded fun j => C j + Complex.I • D j := by
    obtain ⟨c, hc, hb⟩ := h
    exact ⟨2 * c, by positivity, fun j => (hMj j).trans (by linarith [hb j])⟩
  set M₀ := diagOp (fun j => C j + Complex.I • D j) hMb with hM₀def
  set Jd := diagIsometry J with hJd
  have hadjM : ∀ j, adjoint (C j + Complex.I • D j) = C j - Complex.I • D j := by
    intro j
    rw [← star_eq_adjoint, star_add, star_smul, (hCsa j).star_eq, (hDsa j).star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hadjT : ∀ j, adjoint (A j + Complex.I • B j) = A j - Complex.I • B j := by
    intro j
    rw [← star_eq_adjoint, star_add, star_smul, (hA j).star_eq, (hB j).star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hM₀n : IsStarNormal M₀ := by
    refine ⟨?_⟩
    rw [star_eq_adjoint, hM₀def, adjoint_diagOp _ hMb hMb.adj]
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun j => ?_)
    have hc : Commute (adjoint (C j + Complex.I • D j)) (C j + Complex.I • D j) := by
      rw [hadjM]
      have h1 : Commute (C j) (C j + Complex.I • D j) :=
        (Commute.refl _).add_right ((hCD j).smul_right _)
      have h2 : Commute (D j) (C j + Complex.I • D j) :=
        (hCD j).symm.add_right ((Commute.refl _).smul_right _)
      exact h1.sub_left (h2.smul_left _)
    exact DFunLike.congr_fun hc.eq (u j)
  -- the two intertwining defects `F ± iG`
  set F := fun j => C j ∘L (J j).toContinuousLinearMap - (J j).toContinuousLinearMap ∘L A j
    with hF
  set G := fun j => D j ∘L (J j).toContinuousLinearMap - (J j).toContinuousLinearMap ∘L B j
    with hG
  have key : ∀ j, hsSq (F j + Complex.I • G j) + hsSq (F j - Complex.I • G j)
      ≤ 2 * ENNReal.ofReal (frameError (A j) (B j)) + 2 * (ε j : ℝ≥0∞) := by
    intro j
    have hI : hsSq (Complex.I • G j) = hsSq (G j) := by
      rw [hsSq_smul, ← ofReal_norm]; simp
    rw [hsSq_parallelogram, hI, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    rw [hF, hG, hJcost j]
    refine (ENNReal.ofReal_le_ofReal (hcost j)).trans ?_
    rw [ENNReal.ofReal_add (frameError_nonneg _ _) (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  have htot : (∑' j, hsSq (F j + Complex.I • G j)) + (∑' j, hsSq (F j - Complex.I • G j))
      ≤ 2 * totalError A B + δ := by
    rw [← tsum_add]
    refine (tsum_le_tsum key).trans ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, totalError]
    gcongr
    calc 2 * ∑' j, (ε j : ℝ≥0∞) ≤ 2 * ((δ:ℝ≥0∞) / 2) := mul_le_mul_right hεsum.le _
      _ = δ := ENNReal.mul_div_cancel two_ne_zero (by norm_num)
  have hJb : UnifBounded fun j => (J j).toContinuousLinearMap :=
    ⟨1, zero_le_one, fun j => (J j).norm_toContinuousLinearMap_le⟩
  have hFGb : ∀ z : ℂ, ‖z‖ = 1 → UnifBounded fun j => F j + z • G j := by
    intro z hz
    obtain ⟨c, hc, hb⟩ := h
    refine ⟨6 * c, by positivity, fun j => ?_⟩
    have hop : ∀ (X : EuclideanSpace ℂ (Fin (n j)) →L[ℂ] EuclideanSpace ℂ (Fin (n j)))
        (Y : H j →L[ℂ] H j), ‖X‖ ≤ c → ‖Y‖ ≤ c →
        ‖X ∘L (J j).toContinuousLinearMap - (J j).toContinuousLinearMap ∘L Y‖ ≤ 2 * c := by
      intro X Y hX hY
      have h1 := (J j).norm_toContinuousLinearMap_le
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      refine add_le_add ((opNorm_comp_le _ _).trans ?_) ((opNorm_comp_le _ _).trans ?_)
      · exact (mul_le_mul hX h1 (norm_nonneg _) hc).trans_eq (mul_one c)
      · exact (mul_le_mul h1 hY (norm_nonneg _) zero_le_one).trans_eq (one_mul c)
    have hFj := hop (C j) (A j) ((norm_diag_le (x j) (norm_nonneg _) (hx j)).trans
      ((hTj j).1.trans (hb j))) ((hTj j).1.trans (hb j))
    have hGj := hop (D j) (B j) ((norm_diag_le (y j) (norm_nonneg _) (hy j)).trans
      ((hTj j).2.trans (hb j))) ((hTj j).2.trans (hb j))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hz, one_mul]
    simp only [hF, hG]
    linarith
  have hplus : M₀ ∘L Jd.toContinuousLinearMap - Jd.toContinuousLinearMap ∘L blockT A B h
      = diagOp (fun j => F j + Complex.I • G j) (hFGb _ Complex.norm_I) := by
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun j => ?_)
    change (C j + Complex.I • D j) (J j (u j)) - J j ((A j + Complex.I • B j) (u j))
      = (F j + Complex.I • G j) (u j)
    simp only [hF, hG, add_apply, smul_apply, sub_apply, comp_apply, map_add, map_smul,
      LinearIsometry.coe_toContinuousLinearMap]
    module
  have hmb : UnifBounded fun j => F j - Complex.I • G j := by
    have e : (fun j => F j - Complex.I • G j) = fun j => F j + (-Complex.I) • G j := by
      funext j; module
    rw [e]; exact hFGb _ (by simp)
  have hminus : adjoint M₀ ∘L Jd.toContinuousLinearMap
        - Jd.toContinuousLinearMap ∘L adjoint (blockT A B h)
      = diagOp (fun j => F j - Complex.I • G j) hmb := by
    rw [hM₀def, adjoint_diagOp _ hMb hMb.adj, blockT, adjoint_diagOp _ h h.adj]
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun j => ?_)
    change (adjoint (C j + Complex.I • D j)) (J j (u j))
        - J j ((adjoint (A j + Complex.I • B j)) (u j)) = (F j - Complex.I • G j) (u j)
    rw [hadjM, hadjT]
    simp only [hF, hG, smul_apply, sub_apply, comp_apply, map_sub, map_smul,
      LinearIsometry.coe_toContinuousLinearMap]
    module
  obtain ⟨S, M, hMn, hle, han, hcpt⟩ := compression_dilation (blockT A B h) Jd M₀ hM₀n
  rw [hplus, hminus, hsSq_diagOp, hsSq_diagOp] at hle han
  have hne : 2 * totalError A B + δ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hfin, ENNReal.coe_ne_top⟩
  have hsub : TopologicalSpace.SeparableSpace (LinearMap.range Jd.toLinearMap)ᗮ := by
    have := UniformSpace.secondCountable_of_separable (lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2)
    infer_instance
  refine ⟨_, inferInstance, inferInstance, inferInstance, hsub, S, M, hMn, hle.trans htot,
    han (ne_top_of_le_ne_top hne (le_self_add.trans htot))
      (ne_top_of_le_ne_top hne (le_add_self.trans htot)), fun hT => hcpt ?_⟩
  have h0 : Tendsto (fun j => ‖A j + Complex.I • B j‖) atTop (𝓝 0) :=
    (isCompactOperator_diagOp_iff _ h).1 hT
  refine (isCompactOperator_diagOp_iff _ hMb).2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) hMj ?_
  simpa using h0.const_mul 2

/-- The "in particular" clause. -/
theorem theorem_1_1_a_iff
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (h : UnifBounded fun j => A j + Complex.I • B j) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ hsSq (dsum (blockT A B h) S - M) ≠ ∞)
    ↔ totalError A B ≠ ∞ := by
  constructor
  · rintro ⟨K, _, _, _, _, S, M, hM, hfin⟩
    exact ne_top_of_le_ne_top hfin (theorem_1_1_a_lower A B hA hB h S M hM)
  · intro hfin
    obtain ⟨K, i1, i2, i3, i4, S, M, hM, hle, -, -⟩ :=
      theorem_1_1_a_construction A B hA hB h hfin 1 one_pos
    exact ⟨K, i1, i2, i3, i4, S, M, hM,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (by simp) hfin, ENNReal.coe_ne_top⟩) hle⟩

end PartA

/-! ## §4. Signed shifts on a torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev TSpace := EuclideanSpace ℂ (ZMod L × ZMod L)

def sgn (a : ZMod L × ZMod L) : ℂ :=
  if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def Uop : TSpace L →L[ℂ] TSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b => if a = (b.1 + 1, b.2) then sgn L b else 0)

/-- `V e_{p,q} = e_{p,q+1}` -/
def Vop : TSpace L →L[ℂ] TSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0)

def AL : TSpace L →L[ℂ] TSpace L := reOp (Uop L)
def BL : TSpace L →L[ℂ] TSpace L := reOp (Vop L)

lemma Uop_mem_unitary : Uop L ∈ unitary (TSpace L →L[ℂ] TSpace L) := by sorry
lemma Vop_mem_unitary : Vop L ∈ unitary (TSpace L →L[ℂ] TSpace L) := by sorry

theorem lemma_4_1_hs (hL : 8 ∣ L) : hsSq (Uop L * Vop L - Vop L * Uop L) = 8 := by sorry

theorem lemma_4_1_tr (hL : 8 ∣ L) : trNorm (AL L * BL L - BL L * AL L) ≤ 4 := by sorry

/-- Number of edges `ℓ_r` of the loop `γ_r`. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- The `k`-th vertex of the boundary of `[-r, r+1]²`, counterclockwise from `(-r,-r)`. -/
def loopPt (r k : ℕ) : ℤ × ℤ :=
  let s : ℤ := 2 * r + 1
  let k : ℤ := k
  if k < s then (-r + k, -r)
  else if k < 2 * s then (r + 1, -r + (k - s))
  else if k < 3 * s then (r + 1 - (k - 2 * s), r + 1)
  else (-r, r + 1 - (k - 3 * s))

def loopVertex (r k : ℕ) : ZMod L × ZMod L := (((loopPt r k).1 : ZMod L), ((loopPt r k).2 : ZMod L))

def loopSet (r : ℕ) : Finset (ZMod L × ZMod L) :=
  (Finset.range (loopLen r)).image (loopVertex L r)

lemma loopVertex_injOn (hL : 8 ∣ L) {r : ℕ} (hr : r < L / 8) :
    Set.InjOn (loopVertex L r) (Set.Iio (loopLen r)) := by sorry

lemma loopSet_disjoint (hL : 8 ∣ L) {r r' : ℕ} (hr : r < L / 8) (hr' : r' < L / 8)
    (h : r ≠ r') : Disjoint (loopSet L r) (loopSet L r') := by sorry

/-- The diagonal entries of `W_L`, (4.2). -/
def wt (a : ZMod L × ZMod L) : ℝ :=
  ∑ r ∈ Finset.range (L / 8), if a ∈ loopSet L r then 4 / (loopLen r : ℝ) ^ 2 else 0

def WL : TSpace L →L[ℂ] TSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun a => (wt L a : ℂ))

/-- (4.3) -/
theorem trace_WL_ge (hL : 8 ∣ L) : (1 / 2) * Real.log (L / 4) ≤ ∑ a, wt L a := by sorry

/-- Abstract form of the holonomy argument in Lemma 4.2: a Poincaré inequality on a
cycle with total phase `-1`. -/
theorem cycle_poincare (n : ℕ) (v θ : ℕ → ℂ) (hθ : ∀ i < n, ‖θ i‖ = 1)
    (hprod : ∏ i ∈ Finset.range n, θ i = -1) (hv : v n = v 0) :
    4 / (n : ℝ) ^ 2 * ∑ i ∈ Finset.range n, ‖v i‖ ^ 2
      ≤ ∑ i ∈ Finset.range n, ‖v (i + 1) - θ i * v i‖ ^ 2 := by
  set E := ∑ i ∈ Finset.range n, ‖v (i + 1) - θ i * v i‖ ^ 2 with hE
  have hn : n ≠ 0 := by rintro rfl; norm_num at hprod
  -- on a path, `w` is the gauge-transformed function
  set P : ℕ → ℂ := fun k => ∏ i ∈ Finset.range k, θ i with hP
  have hPn : ∀ k ≤ n, ‖P k‖ = 1 := fun k hk => by
    rw [hP, norm_prod]
    exact Finset.prod_eq_one fun i hi => hθ i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)
  have hP0 : ∀ k ≤ n, P k ≠ 0 := fun k hk h => by simpa [h] using hPn k hk
  set w : ℕ → ℂ := fun k => v k / P k with hw
  have hstep : ∀ k < n, ‖w (k + 1) - w k‖ = ‖v (k + 1) - θ k * v k‖ := by
    intro k hk
    have hθ0 : θ k ≠ 0 := fun h => by simpa [h] using hθ k hk
    have e : w (k + 1) - w k = (v (k + 1) - θ k * v k) / P (k + 1) := by
      have hPs : P (k + 1) = P k * θ k := Finset.prod_range_succ _ _
      simp only [hw, hPs]
      field_simp [hP0 k hk.le]
    rw [e, norm_div, hPn (k + 1) hk, div_one]
  have hsum : ∑ k ∈ Finset.range n, ‖w (k + 1) - w k‖
      = ∑ k ∈ Finset.range n, ‖v (k + 1) - θ k * v k‖ :=
    Finset.sum_congr rfl fun k hk => hstep k (Finset.mem_range.1 hk)
  have hbound : ∀ j < n, 2 * ‖v j‖ ≤ ∑ k ∈ Finset.range n, ‖w (k + 1) - w k‖ := by
    intro j hj
    have hwn : w n = - w 0 := by
      have h1 : P n = -1 := hprod
      have h0 : P 0 = 1 := Finset.prod_range_zero _
      simp only [hw, h1, h0, hv, div_neg, div_one]
    have hwj : ‖w j‖ = ‖v j‖ := by
      simp only [hw, norm_div, hPn j hj.le, div_one]
    have h1 : ‖w j - w 0‖ ≤ ∑ k ∈ Finset.range j, ‖w (k + 1) - w k‖ := by
      rw [← Finset.sum_range_sub w j]; exact norm_sum_le _ _
    have h2 : ‖w n - w j‖ ≤ ∑ k ∈ Finset.Ico j n, ‖w (k + 1) - w k‖ := by
      rw [← Finset.sum_Ico_sub w hj.le]; exact norm_sum_le _ _
    rw [← Finset.sum_range_add_sum_Ico _ hj.le]
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← hwj, hwn]
    have : (2:ℝ) * ‖w j‖ = ‖(w j - w 0) - (- w 0 - w j)‖ := by
      rw [show (w j - w 0) - (- w 0 - w j) = 2 * w j by ring, norm_mul]; norm_num
    rw [this]; exact norm_sub_le _ _
  have hcs : (∑ k ∈ Finset.range n, ‖v (k + 1) - θ k * v k‖) ^ 2 ≤ n * E := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun k => ‖v (k + 1) - θ k * v k‖)
    simpa using this
  have hj : ∀ j ∈ Finset.range n, 4 * ‖v j‖ ^ 2 ≤ n * E := by
    intro j hj
    have h1 := hbound j (Finset.mem_range.1 hj)
    rw [hsum] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have htot := Finset.sum_le_sum hj
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem lemma_4_2 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : TSpace L) :
    ∑ a, wt L a * ‖u a‖ ^ 2 ≤ ‖Uop L u - ζ • u‖ ^ 2 + ‖Vop L u - η • u‖ ^ 2 := by sorry

end Torus

/-! ## §5. Logarithmic growth of the frame error -/

/-- The explicit cut-off: smooth, values in `[0,1]`, zero when `Im z ≤ 1/2`, one when
`Im z ≥ 3/4`.  (The paper takes any such `f`.) -/
def cutoff (z : ℂ) : ℂ := (Real.smoothTransition (4 * z.im - 2) : ℂ)

/-- Fourier coefficients of a function on the unit circle. -/
def coeff (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeff (T := (1 : ℝ)) (fun θ => g (AddCircle.toCircle θ)) k

def fourierWeight (g : ℂ → ℂ) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖coeff g k‖

lemma cutoff_summable : Summable fun k : ℤ => |(k : ℝ)| * ‖coeff cutoff k‖ := by sorry
lemma cutoff_sq_summable : Summable fun k : ℤ => ‖coeff (fun z => cutoff z ^ 2) k‖ := by sorry
/-- `g₀ > 0` -/
lemma cutoff_sq_mean_pos : 0 < (coeff (fun z => cutoff z ^ 2) 0).re := by sorry

section FourierCalc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma hasSum_cfc_unitary (u : unitary (E →L[ℂ] E)) (g : ℂ → ℂ)
    (hg : Continuous g) (hs : Summable fun k => ‖coeff g k‖) :
    HasSum (fun k : ℤ => coeff g k • ((u ^ k : unitary (E →L[ℂ] E)) : E →L[ℂ] E))
      (cfc g (u : E →L[ℂ] E)) := by sorry

/-- Step 2. -/
lemma hsSq_commutator_cfc_le (u : unitary (E →L[ℂ] E)) (X : E →L[ℂ] E) (g : ℂ → ℂ)
    (hg : Continuous g) (hs : Summable fun k : ℤ => |(k : ℝ)| * ‖coeff g k‖) :
    hsSq (X * cfc g (u : E →L[ℂ] E) - cfc g (u : E →L[ℂ] E) * X) ≤
      ENNReal.ofReal (fourierWeight g ^ 2) * hsSq (X * (u : E →L[ℂ] E) - (u : E →L[ℂ] E) * X) := by sorry

/-- The spectral-theorem estimate `‖(U-ζ) f(U) v‖ ≤ 4 ‖(Re U - x) v‖`. -/
lemma norm_sub_cfc_cutoff_le (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζim : 0 ≤ ζ.im) (v : E) :
    ‖U (cfc cutoff U v) - ζ • cfc cutoff U v‖ ≤ 4 * ‖reOp U v - (ζ.re : ℂ) • v‖ := by sorry

end FourierCalc

/-- Step 1. -/
lemma trace_le_frameError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E)
    (h : ∀ (u : E) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
      ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B := by
  refine le_csInf (frameCosts_nonempty A B) ?_
  rintro c ⟨n, ψ, x, y, hψ, rfl⟩
  set e := stdOrthonormalBasis ℂ E
  have htr : LinearMap.trace ℂ E Y.toLinearMap = ∑ ν, ⟪ψ ν, Y (ψ ν)⟫_ℂ := by
    -- a Parseval frame computes traces
    have hrec : ∀ u : E, ∑ ν, ⟪ψ ν, u⟫_ℂ • ψ ν = u := by
      set Φ : E →ₗ[ℂ] E := ∑ ν, ((innerSL ℂ (ψ ν)).toLinearMap).smulRight (ψ ν) with hΦ
      have hΦu : ∀ u, Φ u = ∑ ν, ⟪ψ ν, u⟫_ℂ • ψ ν := fun u => by simp [hΦ]
      have : Φ = LinearMap.id := by
        refine (ext_inner_map _ _).1 fun u => ?_
        rw [hΦu, LinearMap.id_apply, sum_inner, inner_self_eq_norm_sq_to_K]
        simp_rw [inner_smul_left, RCLike.conj_mul]
        exact_mod_cast hψ u
      intro u
      rw [← hΦu, this, LinearMap.id_apply]
    rw [LinearMap.trace_eq_sum_inner _ e]
    calc ∑ i, ⟪e i, Y (e i)⟫_ℂ = ∑ i, ∑ ν, ⟪ψ ν, Y (e i)⟫_ℂ * ⟪e i, ψ ν⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [← hrec (Y (e i))]
          rw [inner_sum]
          exact Finset.sum_congr rfl fun ν _ => by rw [inner_smul_right]
      _ = ∑ ν, ⟪ψ ν, Y (ψ ν)⟫_ℂ := by
          have : CompleteSpace E := FiniteDimensional.complete ℂ E
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [← adjoint_inner_left Y, ← e.sum_inner_mul_inner]
          exact Finset.sum_congr rfl fun i _ => by rw [adjoint_inner_left]
  rw [htr, Complex.re_sum]
  exact Finset.sum_le_sum fun ν _ => h (ψ ν) (x ν) (y ν)

section Test
variable (L : ℕ) [NeZero L]

def Fop : TSpace L →L[ℂ] TSpace L := cfc cutoff (Uop L) * cfc cutoff (Vop L)
def K1 : TSpace L →L[ℂ] TSpace L := AL L * cfc cutoff (Vop L) - cfc cutoff (Vop L) * AL L
def K2 : TSpace L →L[ℂ] TSpace L :=
  (Vop L * cfc cutoff (Uop L) - cfc cutoff (Uop L) * Vop L) * cfc cutoff (Vop L)

/-- (5.2) -/
def YL : TSpace L →L[ℂ] TSpace L :=
  (32 : ℂ)⁻¹ • (adjoint (Fop L) * WL L * Fop L) - adjoint (K1 L) * K1 L
    - (16 : ℂ)⁻¹ • (adjoint (K2 L) * K2 L)

/-- (5.1) for `Y_L`. -/
lemma YL_le (hL : 8 ∣ L) (u : TSpace L) (x y : ℝ) :
    (⟪u, YL L u⟫_ℂ).re ≤ ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2 := by sorry

end Test

/-- Step 3: the diagonal of `F F*` is bounded below, uniformly in large `L`. -/
lemma norm_adjoint_Fop_single_ge :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L → ∀ a : ZMod L × ZMod L,
      (coeff (fun z => cutoff z ^ 2) 0).re ^ 2 / 4
        ≤ ‖adjoint (Fop L) (EuclideanSpace.single a 1)‖ ^ 2 := by sorry

/-- The explicit inequality at the end of §5. -/
lemma frameError_torus_ge_of_large :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L →
      (coeff (fun z => cutoff z ^ 2) 0).re ^ 2 / 256 * Real.log (L / 4)
        - 17 / 2 * fourierWeight cutoff ^ 2 ≤ frameError (AL L) (BL L) := by sorry

theorem proposition_5_1 :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
      c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := by
  obtain ⟨L₀, h⟩ := frameError_torus_ge_of_large
  set c := (coeff (fun z => cutoff z ^ 2) 0).re ^ 2 / 256 with hc
  have hc0 : 0 < c := by have := cutoff_sq_mean_pos; positivity
  set M : ℝ := ((max L₀ 1 : ℕ) : ℝ) with hM
  have hM1 : (1:ℝ) ≤ M := by rw [hM]; exact_mod_cast le_max_right L₀ 1
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨c, c * Real.log M + c * Real.log 4 + 17 / 2 * fourierWeight cutoff ^ 2, hc0, ?_⟩
  intro L _ hL
  have hLpos : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  by_cases hle : L₀ ≤ L
  · have h1 := h L hL hle
    rw [Real.log_div hLpos.ne' (by norm_num)] at h1
    nlinarith [mul_nonneg hc0.le hlM]
  · have hLM : (L:ℝ) ≤ M := by
      rw [hM]; exact_mod_cast (le_of_lt (not_le.1 hle)).trans (le_max_left L₀ 1)
    have h1 : c * Real.log L ≤ c * Real.log M :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hLpos hLM) hc0.le
    have h2 := frameError_nonneg (AL L) (BL L)
    nlinarith [mul_nonneg hc0.le hl4, sq_nonneg (fourierWeight cutoff)]

/-! ## §6. The compact example (Theorem 1.1(b)) -/

def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

abbrev Hex := lp (fun j => TSpace (Lseq j)) 2
def Aex (j : ℕ) : TSpace (Lseq j) →L[ℂ] TSpace (Lseq j) := (lam j : ℂ) • AL (Lseq j)
def Bex (j : ℕ) : TSpace (Lseq j) →L[ℂ] TSpace (Lseq j) := (lam j : ℂ) • BL (Lseq j)

lemma AL_selfAdjoint (L : ℕ) [NeZero L] : IsSelfAdjoint (AL L) := isSelfAdjoint_reOp _
lemma BL_selfAdjoint (L : ℕ) [NeZero L] : IsSelfAdjoint (BL L) := isSelfAdjoint_reOp _

lemma norm_reOp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) : ‖reOp X‖ ≤ ‖X‖ := by
  rw [reOp, norm_smul]
  have := norm_add_le X (adjoint X)
  rw [adjoint.norm_map] at this
  norm_num; linarith

lemma norm_unitary_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : E →L[ℂ] E} (h : X ∈ unitary (E →L[ℂ] E)) : ‖X‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact (norm_map_of_mem_unitary h u).le

lemma norm_AL_le (L : ℕ) [NeZero L] : ‖AL L‖ ≤ 1 :=
  (norm_reOp_le _).trans (norm_unitary_le (Uop_mem_unitary L))
lemma norm_BL_le (L : ℕ) [NeZero L] : ‖BL L‖ ≤ 1 :=
  (norm_reOp_le _).trans (norm_unitary_le (Vop_mem_unitary L))

lemma lam_pos (j : ℕ) : 0 < lam j := by unfold lam; positivity

lemma norm_ex_le (j : ℕ) : ‖Aex j + Complex.I • Bex j‖ ≤ 2 * lam j := by
  refine (norm_add_le _ _).trans ?_
  rw [Aex, Bex, norm_smul, norm_smul, norm_smul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (lam_pos j).le]
  nlinarith [mul_le_mul_of_nonneg_left (norm_AL_le (Lseq j)) (lam_pos j).le,
    mul_le_mul_of_nonneg_left (norm_BL_le (Lseq j)) (lam_pos j).le]

lemma tendsto_lam : Tendsto lam atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

lemma ex_bounded : UnifBounded fun j => Aex j + Complex.I • Bex j := by
  refine ⟨2, by norm_num, fun j => (norm_ex_le j).trans ?_⟩
  have : lam j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

def Tex : Hex →L[ℂ] Hex := blockT Aex Bex ex_bounded

lemma Tex_compact : IsCompactOperator Tex := by
  refine (isCompactOperator_diagOp_iff _ ex_bounded).2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) norm_ex_le ?_
  simpa using tendsto_lam.const_mul 2

/-- (1.1) -/
lemma selfComm_add_I_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    selfComm (A + Complex.I • B) = (2 * Complex.I) • (A * B - B * A) := by
  rw [selfComm, ← star_eq_adjoint, star_add, star_smul, hA.star_eq, hB.star_eq,
    Complex.star_def, Complex.conj_I, two_mul, add_smul]
  simp only [neg_smul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module

lemma trNorm_selfComm_ex (j : ℕ) :
    trNorm (selfComm (Aex j + Complex.I • Bex j)) ≤ ENNReal.ofReal (8 * (1 / 4) ^ (j + 1)) := by
  have hsa : ∀ X : TSpace (Lseq j) →L[ℂ] TSpace (Lseq j), IsSelfAdjoint X →
      IsSelfAdjoint ((lam j : ℂ) • X) :=
    fun X hX => IsSelfAdjoint.smul (Complex.conj_ofReal _) hX
  have e : selfComm (Aex j + Complex.I • Bex j) = (2 * Complex.I * (lam j : ℂ) ^ 2) •
      (AL (Lseq j) * BL (Lseq j) - BL (Lseq j) * AL (Lseq j)) := by
    rw [selfComm_add_I_smul (Aex j) (Bex j) (hsa _ (AL_selfAdjoint _))
      (hsa _ (BL_selfAdjoint _))]
    simp only [Aex, Bex, smul_mul_smul_comm, ← smul_sub, smul_smul, sq]
  have h8 : 8 ∣ Lseq j := ⟨_, rfl⟩
  rw [e, trNorm_smul]
  refine (mul_le_mul_right (lemma_4_1_tr (Lseq j) h8) _).trans (le_of_eq ?_)
  have : ‖2 * Complex.I * (lam j : ℂ) ^ 2‖ₑ = ENNReal.ofReal (2 * lam j ^ 2) := by
    rw [← ofReal_norm]; congr 1; simp
  rw [this, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold lam
  rw [← pow_mul, mul_comm (j+1), pow_mul]; norm_num; ring

lemma Tex_almostNormal : IsAlmostNormal Tex := by
  rw [IsAlmostNormal, Tex, blockT, selfComm_diagOp, trNorm_diagOp]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum trNorm_selfComm_ex)
  refine Summable.tsum_ofReal_ne_top (Summable.mul_left 8 ?_)
  exact (summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))

lemma Tex_totalError : totalError Aex Bex = ∞ := by
  obtain ⟨c, C₀, hc, h⟩ := proposition_5_1
  have hlow : ∀ j, c * Real.log 2 * 2 ^ (j+1) - |C₀| ≤ frameError (Aex j) (Bex j) := by
    intro j
    have h8 : 8 ∣ Lseq j := ⟨_, rfl⟩
    rw [Aex, Bex, frameError_smul]
    have h1 := h (Lseq j) h8
    have h2 : (8:ℝ)^(j+1) * Real.log 2 ≤ Real.log (Lseq j) := by
      have e : ((Lseq j : ℕ) : ℝ) = 8 * 2 ^ (8 ^ (j+1)) := by simp [Lseq]
      rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      linarith
    have hl : lam j ^ 2 * 8 ^ (j+1) = 2 ^ (j+1) := by
      unfold lam
      rw [← pow_mul, mul_comm (j+1), pow_mul, ← mul_pow]; norm_num
    have hl1 : lam j ^ 2 ≤ 1 :=
      pow_le_one₀ (lam_pos j).le (pow_le_one₀ (by norm_num) (by norm_num))
    calc c * Real.log 2 * 2 ^ (j+1) - |C₀|
        = lam j ^ 2 * (c * (8 ^ (j+1) * Real.log 2)) - |C₀| := by rw [← hl]; ring
      _ ≤ lam j ^ 2 * (c * Real.log (Lseq j)) - lam j ^ 2 * |C₀| := by
          gcongr
          exact mul_le_of_le_one_left (abs_nonneg _) hl1
      _ = lam j ^ 2 * (c * Real.log (Lseq j) - |C₀|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₀]) (sq_nonneg _)
  have ht : Tendsto (fun j => frameError (Aex j) (Bex j)) atTop atTop := by
    refine tendsto_atTop_mono hlow (tendsto_atTop_add_const_right _ _ ?_)
    refine Tendsto.const_mul_atTop (mul_pos hc (Real.log_pos (by norm_num))) ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  by_contra hne
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have h1 : ∀ᶠ j in atTop, ENNReal.ofReal (frameError (Aex j) (Bex j)) < 1 :=
    h0.eventually_lt_const one_pos
  obtain ⟨j, hj1, hj2⟩ := (h1.and (ht.eventually_ge_atTop 1)).exists
  exact absurd hj1 (not_lt.2 (by simpa using ENNReal.ofReal_le_ofReal hj2))

theorem theorem_1_1_b :
    IsCompactOperator Tex ∧ IsAlmostNormal Tex ∧
    ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (Hex × K) →L[ℂ] WithLp 2 (Hex × K)),
      IsStarNormal M → hsSq (dsum Tex S - M) = ∞ := by
  refine ⟨Tex_compact, Tex_almostNormal, fun K _ _ _ S M hM => ?_⟩
  have hsa : ∀ (r : ℝ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (X : E →L[ℂ] E), IsSelfAdjoint X → IsSelfAdjoint ((r : ℂ) • X) :=
    fun r _ _ _ _ X hX => IsSelfAdjoint.smul (Complex.conj_ofReal r) hX
  have := theorem_1_1_a_lower Aex Bex (fun j => hsa _ _ (AL_selfAdjoint _))
    (fun j => hsa _ _ (BL_selfAdjoint _)) ex_bounded S M hM
  rw [Tex_totalError] at this
  exact top_le_iff.1 this

/-! ## Sanity checks on the definitions -/

/-- Executable check of the loop combinatorics for one torus size: injective vertices,
unit steps (closing up), disjoint loops, and an odd number of `-1` edges. -/
def checkLoops (L : ℕ) [NeZero L] : Bool :=
  (List.range (L / 8)).all fun r =>
    let n := loopLen r
    let v := fun k => loopVertex L r (k % n)
    let isE := fun a b : ZMod L × ZMod L => decide (b = (a.1 + 1, a.2))
    let isStep := fun a b : ZMod L × ZMod L =>
      isE a b || isE b a || decide (b = (a.1, a.2 + 1)) || decide (a = (b.1, b.2 + 1))
    let neg := fun a : ZMod L × ZMod L =>
      decide (a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L / 2)
    decide ((loopSet L r).card = n) &&
    (List.range n).all (fun k => isStep (v k) (v (k + 1))) &&
    ((List.range n).countP fun k =>
      (isE (v k) (v (k + 1)) && neg (v k)) || (isE (v (k + 1)) (v k) && neg (v (k + 1)))) % 2 == 1 &&
    (List.range (L / 8)).all (fun r' => r == r' || decide (Disjoint (loopSet L r) (loopSet L r')))

#guard checkLoops 8
#guard checkLoops 16
#guard checkLoops 40

/-- Example 6.1: not needed for Theorem 1.1, but a good test of `frameError`. -/
example : frameError
    (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0])
    (Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := by sorry

end NormalDilation
