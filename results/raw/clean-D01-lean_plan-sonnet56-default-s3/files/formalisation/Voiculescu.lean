import Mathlib

/-!
# Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class

Blueprint for Theorem 1.1. No axioms are declared; every `sorry` is a proof obligation.
The top-level theorems are assembled from the `sorry`d leaves. See `PLAN.md`.
Mathlib inner products are linear in the SECOND variable, so the paper's `⟨u, ψ⟩` is `⟪ψ, u⟫`.
-/

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology
open ContinuousLinearMap Filter

noncomputable section

namespace Voiculescu

/-! ## 1. Definitions -/

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A finite Parseval frame. -/
def IsParseval {ν : Type*} [Fintype ν] (ψ : ν → E) : Prop :=
  ∀ u : E, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The sum appearing in (1.2). -/
def frameCost (A B : E →L[ℂ] E) {ν : Type*} [Fintype ν] (ψ : ν → E) (x y : ν → ℝ) : ℝ :=
  ∑ i, (‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2 + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)

/-- The frame error `𝔡(A,B)`, (1.2). Valued in `ℝ≥0∞` so that no junk value can arise. -/
def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → E) (_ : IsParseval ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ENNReal.ofReal (frameCost A B ψ x y)

/-- `‖X‖₂²`, equal to `∞` outside `S₂`. Basis free. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- `‖X‖₁`, equal to `∞` outside `S₁`. -/
def trNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

/-- `[T*,T]`. -/
def selfComm [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E := star T * T - T * star T

def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop := trNorm (selfComm T) ≠ ⊤

def reP [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E := (2 : ℂ)⁻¹ • (T + star T)
def imP [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E := (2 * Complex.I)⁻¹ • (T - star T)

/-- `T ⊕ S` on the Hilbert space direct sum. -/
def dsum (T : E →L[ℂ] E) (S : F →L[ℂ] F) : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

end Defs

/-- A competitor `(K, S, M)` in the infimum of (1.4). -/
structure Dilation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  K : Type
  [instNorm : NormedAddCommGroup K]
  [instInner : InnerProductSpace ℂ K]
  [instComplete : CompleteSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Dilation.instNorm Dilation.instInner Dilation.instComplete

/-- `‖T ⊕ S - M‖₂²` for a competitor. -/
def Dilation.cost {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : Dilation H) (T : H →L[ℂ] H) : ℝ≥0∞ := hsSq (dsum T p.S - p.M)

section Block

variable {ι : Type*} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

/-- Uniform boundedness of a family of operators. -/
def UBdd (T : ∀ i, E i →L[ℂ] F i) : Prop := ∃ C : ℝ, ∀ i, ‖T i‖ ≤ C

open Classical in
/-- `⊕ᵢ Tᵢ`; junk value `0` if the family is unbounded. -/
def blockDiag (T : ∀ i, E i →L[ℂ] F i) : lp E 2 →L[ℂ] lp F 2 :=
  if h : UBdd T then
    lp.mapCLM 2 T (K := max h.choose 0) (le_max_right _ _)
      (fun i => (h.choose_spec i).trans (le_max_left _ _))
  else 0

end Block

/-! ## 2. Infrastructure on `S₂`, `S₁` and block operators (standard, not in Mathlib) -/

section Infra

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem enorm_sq_eq_ofReal {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem tsum_enorm_adjoint {ι κ : Type*} (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F)
    (X : E →L[ℂ] F) : ∑' j, ‖adjoint X (c j)‖ₑ ^ 2 = ∑' i, ‖X (b i)‖ₑ ^ 2 := by
  calc _ = ∑' j, ∑' i, ‖⟪b i, adjoint X (c j)⟫_ℂ‖ₑ ^ 2 := by simp_rw [b.tsum_eNorm_inner_sq]
    _ = ∑' i, ∑' j, ‖⟪c j, X (b i)⟫_ℂ‖ₑ ^ 2 := by
      rw [tsum_comm]
      refine tsum_congr fun i => tsum_congr fun j => ?_
      rw [adjoint_inner_right, ← inner_conj_symm, RCLike.eNorm_conj]
    _ = _ := by simp_rw [c.tsum_eNorm_inner_sq]

theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := by
  obtain ⟨w, c, -⟩ := exists_hilbertBasis ℂ F
  refine le_antisymm (iSup_le fun n => iSup_le fun e => iSup_le fun he => ?_) ?_
  · rw [← tsum_enorm_adjoint b c]
    calc ∑ i, ‖X (e i)‖ₑ ^ 2 = ∑ i, ∑' j, ‖⟪c j, X (e i)⟫_ℂ‖ₑ ^ 2 := by
          simp_rw [c.tsum_eNorm_inner_sq]
      _ = ∑' j, ∑ i, ‖⟪e i, adjoint X (c j)⟫_ℂ‖ₑ ^ 2 := by
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun j => ?_
        rw [adjoint_inner_right, ← inner_conj_symm, RCLike.eNorm_conj]
      _ ≤ _ := tsum_le_tsum fun j => by
        simp_rw [enorm_sq_eq_ofReal]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        exact ENNReal.ofReal_le_ofReal (he.sum_inner_products_le _)
  · refine CompleteLattice.summable.tsum_le_of_sum_le fun s => ?_
    refine le_iSup_of_le s.card (le_iSup_of_le (fun k => b (s.equivFin.symm k))
      (le_iSup_of_le (b.orthonormal.comp _
        (Subtype.val_injective.comp s.equivFin.symm.injective)) ?_))
    rw [← Finset.sum_coe_sort s]
    exact le_of_eq (Equiv.sum_comp s.equivFin.symm (fun i : s => ‖X (b i)‖ₑ ^ 2)).symm

theorem hsSq_adjoint (X : E →L[ℂ] F) : hsSq (adjoint X) = hsSq X := by
  obtain ⟨v, b, -⟩ := exists_hilbertBasis ℂ E
  obtain ⟨w, c, -⟩ := exists_hilbertBasis ℂ F
  rw [hsSq_eq_tsum b X, hsSq_eq_tsum c (adjoint X), tsum_enorm_adjoint b c]

theorem hsSq_comp_left_le (Y : F →L[ℂ] G) (X : E →L[ℂ] F) :
    hsSq (Y ∘L X) ≤ ‖Y‖ₑ ^ 2 * hsSq X := sorry

theorem hsSq_comp_right_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsSq (X ∘L Y) ≤ ‖Y‖ₑ ^ 2 * hsSq X := sorry

theorem trNorm_comp_adjoint_le (X Y : E →L[ℂ] F) :
    trNorm (X ∘L adjoint Y) ^ 2 ≤ hsSq X * hsSq Y := sorry

theorem trNorm_sub_le (X Y : E →L[ℂ] F) : trNorm (X - Y) ≤ trNorm X + trNorm Y := sorry

/-- `‖Re X‖₂² + ‖Im X‖₂² = ‖X‖₂²`. -/
theorem hsSq_reP_add_imP (X : E →L[ℂ] E) : hsSq (reP X) + hsSq (imP X) = hsSq X := sorry

theorem adjoint_dsum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) : adjoint (dsum T S) = dsum (adjoint T) (adjoint S) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  simp [dsum, WithLp.prod_inner_apply, adjoint_inner_left]

theorem hsSq_neg (X : E →L[ℂ] F) : hsSq (-X) = hsSq X := by
  simp [hsSq]

/-- Parallelogram law in `S₂`. -/
theorem hsSq_parallelogram (X Y : E →L[ℂ] F) :
    hsSq (X + Complex.I • Y) + hsSq (X - Complex.I • Y) = 2 * (hsSq X + hsSq Y) := sorry

theorem trNorm_smul (c : ℂ) (X : E →L[ℂ] F) : trNorm (c • X) = ‖c‖ₑ * trNorm X := sorry

theorem norm_le_norm_add_I_smul {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ‖A‖ ≤ ‖A + Complex.I • B‖ ∧ ‖B‖ ≤ ‖A + Complex.I • B‖ := sorry

/-- Mutually orthogonal blocks of the domain. -/
theorem tsum_hsSq_comp_le {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
    (J : ∀ i, V i →ₗᵢ[ℂ] E) (hJ : OrthogonalFamily ℂ V J) (X : E →L[ℂ] F) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X := sorry

end Infra

section BlockLemmas

variable {ι : Type*} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]

theorem UBdd.of_le {T : ∀ i, E i →L[ℂ] F i} (C : ℝ) (h : ∀ i, ‖T i‖ ≤ C) : UBdd T := ⟨C, h⟩

theorem blockDiag_apply {T : ∀ i, E i →L[ℂ] F i} (h : UBdd T) (u : lp E 2) (i : ι) :
    blockDiag T u i = T i (u i) := sorry

theorem adjoint_blockDiag {T : ∀ i, E i →L[ℂ] F i} (h : UBdd T) :
    adjoint (blockDiag T) = blockDiag (fun i => adjoint (T i)) := sorry

theorem hsSq_blockDiag {T : ∀ i, E i →L[ℂ] F i} (h : UBdd T) :
    hsSq (blockDiag T) = ∑' i, hsSq (T i) := sorry

theorem trNorm_blockDiag_le {T : ∀ i, E i →L[ℂ] F i} (h : UBdd T) :
    trNorm (blockDiag T) ≤ ∑' i, trNorm (T i) := sorry

theorem blockDiag_single [DecidableEq ι] {T : ∀ i, E i →L[ℂ] E i} (h : UBdd T) (i : ι) (u : E i) :
    blockDiag T (lp.single 2 i u) = lp.single 2 i (T i u) := by
  apply lp.ext
  funext j
  rw [blockDiag_apply h]
  by_cases hij : j = i
  · subst hij; simp
  · simp [lp.single_apply_ne _ _ _ hij]

theorem isCompactOperator_blockDiag_iff [∀ i, FiniteDimensional ℂ (E i)]
    {T : ∀ i, E i →L[ℂ] F i} (h : UBdd T) :
    IsCompactOperator (blockDiag T) ↔ Tendsto (fun i => ‖T i‖) cofinite (𝓝 0) := sorry

end BlockLemmas

/-! ## 3. Section 2 of the paper: frame errors and intertwiners -/

section FrameLemmas

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem frameError_ne_top (A B : H →L[ℂ] H) : frameError A B ≠ ⊤ := sorry

/-- (1.3) -/
theorem frameError_smul (c : ℝ) (A B : H →L[ℂ] H) :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = ENNReal.ofReal (c ^ 2) * frameError A B := sorry

/-- Replaces the joint spectral measure: a smooth-enough square partition of unity. -/
theorem exists_sq_partition (s : Set ℂ) (hs : IsCompact s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (z : Fin n → ℂ) (h : Fin n → ℂ → ℝ), (∀ k, Continuous (h k)) ∧
      (∀ w ∈ s, ∑ k, h k w ^ 2 = 1) ∧ (∀ k, ∀ w ∈ s, h k w ≠ 0 → ‖w - z k‖ ≤ δ) := by
  obtain ⟨t, -, htfin, hcov⟩ := hs.finite_cover_balls (show 0 < δ / 2 by positivity)
  let T := htfin.toFinset
  let z : Fin T.card → ℂ := fun k => (T.equivFin.symm k : ℂ)
  let g : Fin T.card → ℂ → ℝ := fun k w => max 0 (δ - ‖w - z k‖)
  let G : ℂ → ℝ := fun w => ∑ k, g k w
  have hg : ∀ k w, 0 ≤ g k w := fun k w => le_max_left _ _
  have hgc : ∀ k, Continuous (g k) := fun k => by
    simp only [g]; fun_prop
  have hGc : Continuous G := continuous_finsetSum _ fun k _ => hgc k
  have hG : ∀ w ∈ s, δ / 2 ≤ G w := by
    intro w hw
    obtain ⟨c, hc, hcw⟩ := Set.mem_iUnion₂.1 (hcov hw)
    have hcT : c ∈ T := htfin.mem_toFinset.2 hc
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => hg k w)
      (Finset.mem_univ (T.equivFin ⟨c, hcT⟩)))
    have : ‖w - c‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hcw
    simp only [g, z, Equiv.symm_apply_apply]
    exact le_max_of_le_right (by linarith)
  -- the denominator is cut off away from zero so that `h` is continuous everywhere
  refine ⟨T.card, z, fun k w => Real.sqrt (g k w / max (δ / 2) (G w)), fun k => ?_, ?_, ?_⟩
  · refine Real.continuous_sqrt.comp ((hgc k).div (by fun_prop) fun w => ?_)
    exact (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne'
  · intro w hw
    have h2 := hG w hw
    have hpos : 0 < G w := lt_of_lt_of_le (by positivity) h2
    simp only [max_eq_right h2]
    rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (div_nonneg (hg k w) hpos.le),
      ← Finset.sum_div]
    exact div_self hpos.ne'
  · intro k w _ hk
    by_contra hcon
    have : g k w = 0 := max_eq_left (by linarith)
    exact hk (by simp [this])

theorem frameError_le_frameCost {ν : Type*} [Fintype ν] (A B : H →L[ℂ] H) (ψ : ν → H)
    (hψ : IsParseval ψ) (x y : ν → ℝ) :
    frameError A B ≤ ENNReal.ofReal (frameCost A B ψ x y) := by
  let e := (Fintype.equivFin ν).symm
  refine iInf_le_of_le (Fintype.card ν) (iInf_le_of_le (ψ ∘ e) (iInf_le_of_le ?_
    (iInf_le_of_le (x ∘ e) (iInf_le_of_le (y ∘ e) (ENNReal.ofReal_le_ofReal (le_of_eq ?_))))))
  · intro u
    exact (Equiv.sum_comp e (fun i => ‖⟪ψ i, u⟫_ℂ‖ ^ 2)).trans (hψ u)
  · exact Equiv.sum_comp e (fun i => ‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2
      + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)

/-- `∑ₖ ‖fₖ(M)v‖² = ⟨v, (∑ fₖ²)(M) v⟩`. -/
theorem sum_norm_sq_cfc (M : K →L[ℂ] K) [IsStarNormal M] {n : ℕ} (f : Fin n → ℂ → ℝ)
    (hf : ∀ k, Continuous (f k)) (v : K) :
    ∑ k, ‖cfc (fun w => (f k w : ℂ)) M v‖ ^ 2
      = (⟪v, cfc (fun w => ((∑ k, f k w ^ 2 : ℝ) : ℂ)) M v⟫_ℂ).re := by
  have hc : ∀ k, Continuous fun w => (f k w : ℂ) := fun k =>
    Complex.continuous_ofReal.comp (hf k)
  have hsum : cfc (fun w => ((∑ k, f k w ^ 2 : ℝ) : ℂ)) M
      = ∑ k, cfc (fun w => (f k w : ℂ)) M * cfc (fun w => (f k w : ℂ)) M := by
    have h1 : (fun w => ((∑ k, f k w ^ 2 : ℝ) : ℂ))
        = ∑ k, fun w => (f k w : ℂ) * (f k w : ℂ) := by
      ext w; simp [sq]
    rw [h1, cfc_sum (fun k w => (f k w : ℂ) * (f k w : ℂ)) M Finset.univ
      fun k _ => ((hc k).mul (hc k)).continuousOn]
    exact Finset.sum_congr rfl fun k _ => cfc_mul _ _ M (hc k).continuousOn (hc k).continuousOn
  rw [hsum, sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsa : IsSelfAdjoint (cfc (fun w => (f k w : ℂ)) M) := by
    rw [isSelfAdjoint_iff, ← cfc_star]
    exact cfc_congr fun w _ => Complex.conj_ofReal _
  rw [mul_apply_eq_comp, ← adjoint_inner_left, ← star_eq_adjoint, hsa.star_eq,
    inner_self_eq_norm_sq_to_K]
  norm_cast

theorem reP_eq_cfc (M : K →L[ℂ] K) [IsStarNormal M] : reP M = cfc (fun w => (w.re : ℂ)) M := by
  have h : (fun w : ℂ => (w.re : ℂ)) = fun w => (2 : ℂ)⁻¹ * (w + star w) := by
    ext w; rw [Complex.star_def, Complex.add_conj]; push_cast; ring
  rw [h, cfc_const_mul _ (fun w : ℂ => w + star w) M, cfc_add M (fun w : ℂ => w) (fun w : ℂ => star w),
    cfc_star, cfc_id' ℂ M]
  rfl

theorem imP_eq_cfc (M : K →L[ℂ] K) [IsStarNormal M] : imP M = cfc (fun w => (w.im : ℂ)) M := by
  have h : (fun w : ℂ => (w.im : ℂ)) = fun w => (2 * Complex.I)⁻¹ * (w - star w) := by
    ext w; rw [Complex.star_def, Complex.sub_conj]; push_cast; field_simp
  rw [h, cfc_const_mul _ (fun w : ℂ => w - star w) M, cfc_sub (fun w : ℂ => w) (fun w : ℂ => star w) M,
    cfc_star, cfc_id' ℂ M]
  rfl

theorem norm_add_sq_le_weighted {X : Type*} [SeminormedAddCommGroup X] (a b : X) {t : ℝ}
    (ht : 0 < t) : ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + t⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : 0 ≤ t⁻¹ * (t * ‖a‖ - ‖b‖) ^ 2 := by positivity
  have h3 : t⁻¹ * (t * ‖a‖ - ‖b‖) ^ 2 = t * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + t⁻¹ * ‖b‖ ^ 2 := by
    field_simp; ring
  nlinarith

/-- One "half" of the frame constructed from the partition `P k` applied to `J`. -/
theorem sum_frame_half {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (J : H →ₗᵢ[ℂ] K) (M : K →L[ℂ] K) [IsStarNormal M] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    {n : ℕ} (h : Fin n → ℂ → ℝ) (hc : ∀ k, Continuous (h k))
    (hone : ∀ w ∈ spectrum ℂ M, ∑ k, h k w ^ 2 = 1)
    (p : ℂ → ℝ) (hp : Continuous p) (x : Fin n → ℝ) {δ t : ℝ} (ht : 0 < t)
    (hx : ∀ k, ∀ w ∈ spectrum ℂ M, h k w ≠ 0 → |p w - x k| ≤ δ) :
    ∑ k, ∑ i, ‖cfc (fun w => (h k w : ℂ)) M (J (A (e i) - (x k : ℂ) • e i))‖ ^ 2
      ≤ (1 + t) * ∑ i, ‖cfc (fun w => (p w : ℂ)) M (J (e i)) - J (A (e i))‖ ^ 2
        + (1 + t⁻¹) * (δ ^ 2 * Fintype.card ι) := by
  set C := cfc (fun w => (p w : ℂ)) M with hC
  set P : Fin n → K →L[ℂ] K := fun k => cfc (fun w => (h k w : ℂ)) M with hP
  set R : Fin n → K →L[ℂ] K := fun k => cfc (fun w => ((h k w * (p w - x k) : ℝ) : ℂ)) M with hR
  have hRP : ∀ k v, R k v = P k (C v - (x k : ℂ) • v) := by
    intro k v
    have hch : Continuous fun w => (h k w : ℂ) := Complex.continuous_ofReal.comp (hc k)
    have hcp : Continuous fun w => (p w : ℂ) := Complex.continuous_ofReal.comp hp
    have : R k = P k * (C - algebraMap ℂ (K →L[ℂ] K) (x k)) := by
      simp only [hR, hP, hC]
      rw [← cfc_const (x k : ℂ) M,
        ← cfc_sub (fun w => (p w : ℂ)) (fun _ => (x k : ℂ)) M hcp.continuousOn continuousOn_const,
        ← cfc_mul (fun w => (h k w : ℂ)) (fun w => (p w : ℂ) - (x k : ℂ)) M hch.continuousOn
          (hcp.sub continuous_const).continuousOn]
      push_cast; rfl
    rw [this, mul_apply_eq_comp, sub_apply, Algebra.algebraMap_eq_smul_one]
    rfl
  have hPsum : ∀ v, ∑ k, ‖P k v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [sum_norm_sq_cfc M h hc v]
    have : cfc (fun w => ((∑ k, h k w ^ 2 : ℝ) : ℂ)) M = 1 := by
      rw [← cfc_one ℂ M]
      exact cfc_congr fun w hw => by simp only [hone w hw, Complex.ofReal_one, Pi.one_apply]
    rw [this, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hRsum : ∀ v, ∑ k, ‖R k v‖ ^ 2 ≤ δ ^ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [hR, sum_norm_sq_cfc M (fun k w => h k w * (p w - x k))
      (fun k => (hc k).mul (hp.sub continuous_const)) v]
    set Q := cfc (fun w => ((∑ k, (h k w * (p w - x k)) ^ 2 : ℝ) : ℂ)) M with hQ
    have hQn : ‖Q‖ ≤ δ ^ 2 := by
      refine norm_cfc_le (sq_nonneg δ) fun w hw => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ∑ k, (h k w * (p w - x k)) ^ 2 ≤ ∑ k, h k w ^ 2 * δ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases h0 : h k w = 0
            · simp [h0]
            · rw [mul_pow, ← sq_abs (p w - x k)]
              gcongr
              exact hx k w hw h0
        _ = δ ^ 2 := by rw [← Finset.sum_mul, hone w hw, one_mul]
    calc (⟪v, Q v⟫_ℂ).re ≤ ‖v‖ * ‖Q v‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖v‖ * (δ ^ 2 * ‖v‖) := by
        gcongr; exact (Q.le_opNorm v).trans (by gcongr)
      _ = δ ^ 2 * ‖v‖ ^ 2 := by ring
  have key : ∀ i, ∑ k, ‖P k (J (A (e i) - (x k : ℂ) • e i))‖ ^ 2
      ≤ (1 + t) * ‖C (J (e i)) - J (A (e i))‖ ^ 2 + (1 + t⁻¹) * δ ^ 2 := by
    intro i
    have hsplit : ∀ k, P k (J (A (e i) - (x k : ℂ) • e i))
        = -(P k (C (J (e i)) - J (A (e i)))) + R k (J (e i)) := by
      intro k
      rw [hRP, map_sub J, map_smul J]
      simp only [map_sub, map_smul]
      abel
    calc _ ≤ ∑ k, ((1 + t) * ‖P k (C (J (e i)) - J (A (e i)))‖ ^ 2
              + (1 + t⁻¹) * ‖R k (J (e i))‖ ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [hsplit]
          exact (norm_add_sq_le_weighted _ _ ht).trans_eq (by rw [norm_neg])
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPsum]
        gcongr
        simpa [J.norm_map, e.orthonormal.1 i] using hRsum (J (e i))
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => key i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Lemma 2.1(i), stated for the normal operator `M = C + iD`. -/
theorem lemma_2_1_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (M : K →L[ℂ] K) [IsStarNormal M] :
    frameError A B ≤ hsSq (reP M ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsSq (imP M ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by
  set e := stdOrthonormalBasis ℂ H with he
  set J' := J.toContinuousLinearMap with hJ'
  set X := reP M ∘L J' - J' ∘L A with hX
  set Y := imP M ∘L J' - J' ∘L B with hY
  set a := ∑ i, ‖X (e i)‖ ^ 2 with ha
  set b := ∑ i, ‖Y (e i)‖ ^ 2 with hb
  have hHS : ∀ Z : H →L[ℂ] K, hsSq Z = ENNReal.ofReal (∑ i, ‖Z (e i)‖ ^ 2) := by
    intro Z
    rw [hsSq_eq_tsum e.toHilbertBasis, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [e.coe_toHilbertBasis, enorm_sq_eq_ofReal]
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  rw [hHS X, hHS Y, ← ha, ← hb, ← ENNReal.ofReal_add ha0 hb0]
  set D : ℝ := (Fintype.card (Fin (Module.finrank ℂ H)) : ℝ) with hD
  -- the estimate for a fixed mesh `δ` and weight `t`
  have main : ∀ δ t : ℝ, 0 < δ → 0 < t → frameError A B
      ≤ ENNReal.ofReal ((1 + t) * (a + b) + (1 + t⁻¹) * (2 * (δ ^ 2 * D))) := by
    intro δ t hδ ht
    obtain ⟨n, z, h, hc, hone, hsupp⟩ :=
      exists_sq_partition (spectrum ℂ M) (spectrum.isCompact ℂ M) hδ
    set P : Fin n → K →L[ℂ] K := fun k => cfc (fun w => (h k w : ℂ)) M with hP
    set Q : Fin n → H →L[ℂ] K := fun k => P k ∘L J' with hQ
    let W : Fin n → Submodule ℂ K := fun k => LinearMap.range (Q k).toLinearMap
    let v : ∀ k, OrthonormalBasis (Fin (Module.finrank ℂ (W k))) ℂ (W k) := fun k =>
      stdOrthonormalBasis ℂ (W k)
    let ψ : (Σ k, Fin (Module.finrank ℂ (W k))) → H := fun s => adjoint (Q s.1) (v s.1 s.2 : K)
    have pars : ∀ (k) (w : K), w ∈ W k → ∑ l, ‖⟪(v k l : K), w⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2 := by
      intro k w hw
      exact (v k).sum_sq_norm_inner_right ⟨w, hw⟩
    have hψ : IsParseval ψ := by
      intro u
      rw [Fintype.sum_sigma]
      have : ∀ k, ∑ l, ‖⟪ψ ⟨k, l⟩, u⟫_ℂ‖ ^ 2 = ‖P k (J u)‖ ^ 2 := by
        intro k
        simp only [ψ, adjoint_inner_left]
        exact pars k _ ⟨u, rfl⟩
      simp_rw [this]
      rw [hP, sum_norm_sq_cfc M h hc (J u)]
      have h1 : cfc (fun w => ((∑ k, h k w ^ 2 : ℝ) : ℂ)) M = 1 := by
        rw [← cfc_one ℂ M]
        exact cfc_congr fun w hw => by simp only [hone w hw, Complex.ofReal_one, Pi.one_apply]
      rw [h1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, J.norm_map]
      norm_cast
    have cost : ∀ (T : H →L[ℂ] H), IsSelfAdjoint T → ∀ (x : Fin n → ℝ) (k),
        ∑ l, ‖T (ψ ⟨k, l⟩) - (x k : ℂ) • ψ ⟨k, l⟩‖ ^ 2
          = ∑ i, ‖P k (J (T (e i) - (x k : ℂ) • e i))‖ ^ 2 := by
      intro T hT x k
      set T' : H →L[ℂ] H := T - (x k : ℂ) • 1 with hT'
      have hT'sa : adjoint T' = T' := by
        rw [← star_eq_adjoint, hT', star_sub, star_smul, star_one, hT.star_eq,
          Complex.star_def, Complex.conj_ofReal]
      have h1 : ∀ l, T (ψ ⟨k, l⟩) - (x k : ℂ) • ψ ⟨k, l⟩
          = adjoint (Q k ∘L T') (v k l : K) := by
        intro l
        rw [adjoint_comp, hT'sa]
        rfl
      simp_rw [h1, ← e.sum_sq_norm_inner_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∀ l, ‖⟪e i, adjoint (Q k ∘L T') (v k l : K)⟫_ℂ‖
          = ‖⟪(v k l : K), Q k (T' (e i))⟫_ℂ‖ := by
        intro l
        rw [adjoint_inner_right, norm_inner_symm]
        rfl
      simp_rw [h2]
      exact pars k _ ⟨T' (e i), rfl⟩
    have hre : ∀ (p : ℂ → ℝ), (∀ w u : ℂ, ‖w - u‖ ≤ δ → |p w - p u| ≤ δ) →
        ∀ k, ∀ w ∈ spectrum ℂ M, h k w ≠ 0 → |p w - p (z k)| ≤ δ :=
      fun p hp k w hw h0 => hp w (z k) (hsupp k w hw h0)
    have hxre := hre Complex.re fun w u hwu => by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hwu
    have hyim := hre Complex.im fun w u hwu => by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hwu
    refine (frameError_le_frameCost A B ψ hψ (fun s => (z s.1).re) (fun s => (z s.1).im)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 := sum_frame_half e J M A hA h hc hone Complex.re Complex.continuous_re
      (fun k => (z k).re) ht hxre
    have h2 := sum_frame_half e J M B hB h hc hone Complex.im Complex.continuous_im
      (fun k => (z k).im) ht hyim
    rw [← reP_eq_cfc M] at h1
    rw [← imP_eq_cfc M] at h2
    have h3 : frameCost A B ψ (fun s => (z s.1).re) (fun s => (z s.1).im)
        = (∑ k, ∑ i, ‖P k (J (A (e i) - ((z k).re : ℂ) • e i))‖ ^ 2)
          + ∑ k, ∑ i, ‖P k (J (B (e i) - ((z k).im : ℂ) • e i))‖ ^ 2 := by
      unfold frameCost
      rw [Finset.sum_add_distrib, Fintype.sum_sigma, Fintype.sum_sigma]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ => cost A hA (fun k => (z k).re) k)
        (Finset.sum_congr rfl fun k _ => cost B hB (fun k => (z k).im) k)
    rw [h3]
    refine (add_le_add h1 h2).trans_eq ?_
    change (1 + t) * a + (1 + t⁻¹) * (δ ^ 2 * D)
      + ((1 + t) * b + (1 + t⁻¹) * (δ ^ 2 * D)) = _
    ring
  -- let `δ → 0`, then `t → 0`
  have step : ∀ t : ℝ, 0 < t → frameError A B ≤ ENNReal.ofReal ((1 + t) * (a + b)) := by
    intro t ht
    have hlim : Filter.Tendsto
        (fun δ : ℝ => ENNReal.ofReal ((1 + t) * (a + b) + (1 + t⁻¹) * (2 * (δ ^ 2 * D))))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((1 + t) * (a + b)))) := by
      refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have : Continuous fun δ : ℝ => (1 + t) * (a + b) + (1 + t⁻¹) * (2 * (δ ^ 2 * D)) := by
        fun_prop
      simpa using this.tendsto 0
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => main δ t hδ ht)
  have hlim : Filter.Tendsto (fun t : ℝ => ENNReal.ofReal ((1 + t) * (a + b)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a + b))) := by
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun t : ℝ => (1 + t) * (a + b) := by fun_prop
    simpa using this.tendsto 0
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall step)

/-- The analysis operator `u ↦ (⟪ψ i, u⟫)ᵢ` of a frame. -/
def analysis {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => innerSL ℂ (ψ i))

/-- The diagonal operator with entries `d`. -/
def diagOp {α : Type*} [Fintype α] (d : α → ℂ) :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun a => d a * u a)
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun c u => by ext; simp [mul_left_comm] }

theorem norm_diagOp_le {α : Type*} [Fintype α] (d : α → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ a, ‖d a‖ ≤ r) : ‖diagOp d‖ ≤ r := sorry

theorem adjoint_diagOp_ofReal {α : Type*} [Fintype α] (d : α → ℝ) :
    adjoint (diagOp fun a => (d a : ℂ)) = diagOp fun a => (d a : ℂ) := sorry

/-- Lemma 2.1(ii). -/
theorem lemma_2_1_ii (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ) :
    (∀ u, ‖analysis ψ u‖ = ‖u‖) ∧
    hsSq (diagOp (fun i => (x i : ℂ)) ∘L analysis ψ - analysis ψ ∘L A)
      + hsSq (diagOp (fun i => (y i : ℂ)) ∘L analysis ψ - analysis ψ ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := sorry

/-- Near-optimal frames whose labels obey (3.2). -/
theorem exists_frame_clamped (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
      ENNReal.ofReal (frameCost A B ψ x y) ≤ frameError A B + ε ∧
      (∀ i, |x i| ≤ ‖A‖) ∧ (∀ i, |y i| ≤ ‖B‖) := sorry

end FrameLemmas

/-! ## 4. Section 3: Theorem 1.1(a) -/

/-- The compression construction (3.4), isolated from the block structure. -/
theorem compression_dilation {H K₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀) :
    let X := M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T
    let Y := adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T
    ∃ p : Dilation H, p.cost T ≤ hsSq X + hsSq Y ∧
      (hsSq X ≠ ⊤ → hsSq Y ≠ ⊤ → IsAlmostNormal p.S) ∧
      (IsCompactOperator M₀ → IsCompactOperator p.S ∧ IsCompactOperator p.M) ∧
      (TopologicalSpace.SeparableSpace K₀ → TopologicalSpace.SeparableSpace p.K) := sorry

section PartA

variable {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
  (A B : ∀ i, E i →L[ℂ] E i)

/-- `T = ⊕ (Aⱼ + i Bⱼ)`. -/
def blockT : lp E 2 →L[ℂ] lp E 2 := blockDiag (fun i => A i + Complex.I • B i)

theorem hasSeparable_lp {ι : Type*} [Countable ι] (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)] :
    TopologicalSpace.SeparableSpace (lp V 2) := sorry

theorem theorem_1_1_a_lower (hA : ∀ i, IsSelfAdjoint (A i)) (hB : ∀ i, IsSelfAdjoint (B i))
    (hT : UBdd (fun i => A i + Complex.I • B i))
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
    [IsStarNormal M] :
    ∑' i, frameError (A i) (B i) ≤ hsSq (dsum (blockT A B) S - M) := by
  classical
  let J : ∀ i, E i →ₗᵢ[ℂ] WithLp 2 (lp E 2 × K) := fun i =>
    { toLinearMap := (WithLp.linearEquiv 2 ℂ (lp E 2 × K)).symm.toLinearMap ∘ₗ
        LinearMap.inl ℂ (lp E 2) K ∘ₗ lp.lsingle 2 i
      norm_map' := fun u => by
        simp [lp.norm_single (p := 2) (E := E) (by norm_num)] }
  have hJ : OrthogonalFamily ℂ E J := by
    intro i j hij u v
    simp [J, WithLp.prod_inner_apply, lp.inner_single_left,
      lp.single_apply_ne (E := E) 2 j v hij]
  set X := dsum (blockT A B) S - M with hX
  have hsum : UBdd fun i => A i - Complex.I • B i := by
    obtain ⟨C, hC⟩ := hT
    refine ⟨C, fun i => ?_⟩
    have : A i - Complex.I • B i = adjoint (A i + Complex.I • B i) := by
      rw [← star_eq_adjoint, star_add, star_smul, (hA i).star_eq, (hB i).star_eq]
      simp [sub_eq_add_neg]
    change ‖A i - Complex.I • B i‖ ≤ C
    rw [this, LinearIsometryEquiv.norm_map]
    exact hC i
  have hZ : ∀ i u, dsum (blockT A B) S (J i u) = J i (A i u + Complex.I • B i u) := by
    intro i u
    have : blockT A B (lp.single 2 i u) = lp.single 2 i (A i u + Complex.I • B i u) := by
      rw [blockT, blockDiag_single hT]; rfl
    simp [dsum, J, this]
  have hZ' : ∀ i u, adjoint (dsum (blockT A B) S) (J i u) = J i (A i u - Complex.I • B i u) := by
    intro i u
    have hadj : adjoint (blockT A B) = blockDiag fun i => A i - Complex.I • B i := by
      rw [blockT, adjoint_blockDiag hT]
      congr 1; funext i
      rw [← star_eq_adjoint, star_add, star_smul, (hA i).star_eq, (hB i).star_eq]
      simp [sub_eq_add_neg]
    have : adjoint (blockT A B) (lp.single 2 i u)
        = lp.single 2 i (A i u - Complex.I • B i u) := by
      rw [hadj, blockDiag_single hsum]; rfl
    rw [adjoint_dsum]
    simp [dsum, J, this]
  have hre : ∀ i, reP M ∘L (J i).toContinuousLinearMap - (J i).toContinuousLinearMap ∘L A i
      = -(reP X ∘L (J i).toContinuousLinearMap) := by
    intro i
    ext1 u
    have h1 : reP (dsum (blockT A B) S) (J i u) = J i (A i u) := by
      simp only [reP, smul_apply, add_apply, star_eq_adjoint, hZ, hZ', ← map_add, ← map_smul]
      congr 1; module
    have h2 : reP X = reP (dsum (blockT A B) S) - reP M := by
      simp only [reP, hX, star_sub]; module
    simp [h2, h1]
  have him : ∀ i, imP M ∘L (J i).toContinuousLinearMap - (J i).toContinuousLinearMap ∘L B i
      = -(imP X ∘L (J i).toContinuousLinearMap) := by
    intro i
    ext1 u
    have h1 : imP (dsum (blockT A B) S) (J i u) = J i (B i u) := by
      simp only [imP, smul_apply, sub_apply, star_eq_adjoint, hZ, hZ']
      rw [← map_sub (J i), ← map_smul (J i)]
      congr 1
      rw [show (A i u + Complex.I • B i u) - (A i u - Complex.I • B i u)
          = (2 * Complex.I) • B i u by module, smul_smul,
        inv_mul_cancel₀ (by simp [Complex.I_ne_zero]), one_smul]
    have h2 : imP X = imP (dsum (blockT A B) S) - imP M := by
      simp only [imP, hX, star_sub]; module
    simp [h2, h1]
  calc ∑' i, frameError (A i) (B i)
      ≤ ∑' i, (hsSq (reP X ∘L (J i).toContinuousLinearMap)
          + hsSq (imP X ∘L (J i).toContinuousLinearMap)) := by
        refine tsum_le_tsum fun i => ?_
        refine (lemma_2_1_i (A i) (B i) (hA i) (hB i) (J i) M).trans_eq ?_
        rw [hre, him, hsSq_neg, hsSq_neg]
    _ = ∑' i, hsSq (reP X ∘L (J i).toContinuousLinearMap)
          + ∑' i, hsSq (imP X ∘L (J i).toContinuousLinearMap) := Summable.tsum_add
        CompleteLattice.summable CompleteLattice.summable
    _ ≤ hsSq (reP X) + hsSq (imP X) :=
        add_le_add (tsum_hsSq_comp_le J hJ _) (tsum_hsSq_comp_le J hJ _)
    _ = hsSq X := hsSq_reP_add_imP X

theorem theorem_1_1_a_upper (hA : ∀ i, IsSelfAdjoint (A i)) (hB : ∀ i, IsSelfAdjoint (B i))
    (hT : UBdd (fun i => A i + Complex.I • B i)) [Countable ι]
    (hsum : ∑' i, frameError (A i) (B i) ≠ ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ p : Dilation (lp E 2),
      p.cost (blockT A B) ≤ 2 * ∑' i, frameError (A i) (B i) + δ ∧
      IsAlmostNormal p.S ∧
      (IsCompactOperator (blockT A B) → IsCompactOperator p.S ∧ IsCompactOperator p.M) ∧
      TopologicalSpace.SeparableSpace p.K := by
  classical
  set d := ∑' i, frameError (A i) (B i) with hd
  obtain ⟨ε, hε0, hεsum⟩ := ENNReal.exists_pos_sum_of_countable
    (ε := δ / 2) (ENNReal.div_ne_zero.2 ⟨hδ, by norm_num⟩) ι
  choose n ψ x y hψ hcost hx hy using fun i =>
    exists_frame_clamped (A i) (B i) (hA i) (hB i) (ε := (ε i : ℝ≥0∞))
      (by simpa using (hε0 i).ne')
  let V : ι → Type := fun i => EuclideanSpace ℂ (Fin (n i))
  let Jb : ∀ i, E i →L[ℂ] V i := fun i => analysis (ψ i)
  let Cb : ∀ i, V i →L[ℂ] V i := fun i => diagOp fun a => (x i a : ℂ)
  let Db : ∀ i, V i →L[ℂ] V i := fun i => diagOp fun a => (y i a : ℂ)
  have hJb : ∀ i u, ‖Jb i u‖ = ‖u‖ := fun i =>
    (lemma_2_1_ii (A i) (B i) (hA i) (hB i) (ψ i) (hψ i) (x i) (y i)).1
  have hUJ : UBdd Jb := UBdd.of_le 1 fun i =>
    opNorm_le_bound _ zero_le_one fun u => by rw [hJb, one_mul]
  obtain ⟨c, hc⟩ := hT
  have hAc : ∀ i, ‖A i‖ ≤ c := fun i => (norm_le_norm_add_I_smul (hA i) (hB i)).1.trans (hc i)
  have hBc : ∀ i, ‖B i‖ ≤ c := fun i => (norm_le_norm_add_I_smul (hA i) (hB i)).2.trans (hc i)
  have hCn : ∀ i, ‖Cb i‖ ≤ ‖A i‖ := fun i => norm_diagOp_le _ (norm_nonneg _) fun a => by
    simpa using hx i a
  have hDn : ∀ i, ‖Db i‖ ≤ ‖B i‖ := fun i => norm_diagOp_le _ (norm_nonneg _) fun a => by
    simpa using hy i a
  have hUC : UBdd Cb := UBdd.of_le c fun i => (hCn i).trans (hAc i)
  have hUD : UBdd Db := UBdd.of_le c fun i => (hDn i).trans (hBc i)
  have hnorm : ∀ u : lp E 2, ‖blockDiag Jb u‖ = ‖u‖ := by
    intro u
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn (x := (2 : ℝ≥0∞).toReal) h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
    simp only [lp.norm_rpow_eq_tsum h2, blockDiag_apply hUJ, hJb]
  let J : lp E 2 →ₗᵢ[ℂ] lp V 2 := { toLinearMap := (blockDiag Jb).toLinearMap, norm_map' := hnorm }
  set C := blockDiag Cb with hC
  set D := blockDiag Db with hD
  set M₀ := C + Complex.I • D with hM₀
  have hCsa : IsSelfAdjoint C := by
    rw [isSelfAdjoint_iff, star_eq_adjoint, hC, adjoint_blockDiag hUC]
    congr 1; funext i
    exact adjoint_diagOp_ofReal (x i)
  have hDsa : IsSelfAdjoint D := by
    rw [isSelfAdjoint_iff, star_eq_adjoint, hD, adjoint_blockDiag hUD]
    congr 1; funext i
    exact adjoint_diagOp_ofReal (y i)
  have hcomm : Commute C D := by
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun i => ?_)
    simp only [mul_apply_eq_comp, hC, hD, blockDiag_apply hUC, blockDiag_apply hUD]
    ext a
    simp [Cb, Db, diagOp, mul_left_comm]
  have hMn : IsStarNormal M₀ := by
    constructor
    have : star M₀ = C - Complex.I • D := by
      rw [hM₀, star_add, star_smul, hCsa.star_eq, hDsa.star_eq]
      simp [sub_eq_add_neg]
    rw [this, hM₀]
    exact ((Commute.refl C).add_right (hcomm.smul_right _)).sub_left
      ((hcomm.symm.smul_left _).add_right (((Commute.refl D).smul_left _).smul_right _))
  let F : ∀ i, E i →L[ℂ] V i := fun i => Cb i ∘L Jb i - Jb i ∘L A i
  let G : ∀ i, E i →L[ℂ] V i := fun i => Db i ∘L Jb i - Jb i ∘L B i
  have hFG : UBdd (fun i => F i + Complex.I • G i) ∧ UBdd (fun i => F i - Complex.I • G i) := by
    have hb : ∀ i, ‖F i‖ + ‖G i‖ ≤ 4 * c := by
      intro i
      have hJ1 : ‖Jb i‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u => by rw [hJb, one_mul]
      have key : ∀ (P : V i →L[ℂ] V i) (Q : E i →L[ℂ] E i), ‖P‖ ≤ c → ‖Q‖ ≤ c →
          ‖P ∘L Jb i - Jb i ∘L Q‖ ≤ 2 * c := by
        intro P Q hP hQ
        have hc0 : 0 ≤ c := (norm_nonneg _).trans hP
        refine (norm_sub_le _ _).trans ?_
        have h1 := (opNorm_comp_le P (Jb i)).trans (mul_le_mul hP hJ1 (norm_nonneg _) hc0)
        have h2 := (opNorm_comp_le (Jb i) Q).trans
          (mul_le_mul hJ1 hQ (norm_nonneg _) zero_le_one)
        linarith
      have h1 := key (Cb i) (A i) ((hCn i).trans (hAc i)) (hAc i)
      have h2 := key (Db i) (B i) ((hDn i).trans (hBc i)) (hBc i)
      simp only [F, G]; linarith
    refine ⟨⟨4 * c, fun i => ?_⟩, ⟨4 * c, fun i => ?_⟩⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul]; exact hb i
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul]; exact hb i
  set T := blockT A B with hTdef
  have hTu : UBdd (fun i => A i + Complex.I • B i) := ⟨c, hc⟩
  have hX : M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T
      = blockDiag (fun i => F i + Complex.I • G i) := by
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun i => ?_)
    change (M₀ (blockDiag Jb u) - blockDiag Jb (T u)) i = _
    simp only [hM₀, hC, hD, hTdef, blockT, add_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add,
      lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, blockDiag_apply hUC,
      blockDiag_apply hUD, blockDiag_apply hUJ, blockDiag_apply hTu, blockDiag_apply hFG.1,
      F, G, sub_apply, comp_apply, map_add, map_smul]
    module
  have hTadj : adjoint T = blockDiag (fun i => A i - Complex.I • B i) := by
    rw [hTdef, blockT, adjoint_blockDiag hTu]
    congr 1; funext i
    rw [← star_eq_adjoint, star_add, star_smul, (hA i).star_eq, (hB i).star_eq]
    simp [sub_eq_add_neg]
  have hTu' : UBdd (fun i => A i - Complex.I • B i) := ⟨2 * c, fun i => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]; linarith [hAc i, hBc i]⟩
  have hMadj : adjoint M₀ = C - Complex.I • D := by
    rw [← star_eq_adjoint, hM₀, star_add, star_smul, hCsa.star_eq, hDsa.star_eq]
    simp [sub_eq_add_neg]
  have hY : adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T
      = blockDiag (fun i => F i - Complex.I • G i) := by
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun i => ?_)
    change (adjoint M₀ (blockDiag Jb u) - blockDiag Jb (adjoint T u)) i = _
    simp only [hMadj, hTadj, hC, hD, sub_apply, smul_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, blockDiag_apply hUC,
      blockDiag_apply hUD, blockDiag_apply hUJ, blockDiag_apply hTu', blockDiag_apply hFG.2,
      F, G, comp_apply, map_sub, map_smul]
    module
  have htot : hsSq (blockDiag fun i => F i + Complex.I • G i)
      + hsSq (blockDiag fun i => F i - Complex.I • G i) ≤ 2 * d + δ := by
    rw [hsSq_blockDiag hFG.1, hsSq_blockDiag hFG.2,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    calc _ ≤ ∑' i, 2 * (frameError (A i) (B i) + ε i) := by
          refine tsum_le_tsum fun i => ?_
          rw [hsSq_parallelogram]
          refine mul_le_mul' le_rfl ?_
          exact ((lemma_2_1_ii (A i) (B i) (hA i) (hB i) (ψ i) (hψ i) (x i) (y i)).2).trans_le
            (hcost i)
      _ = 2 * d + 2 * ∑' i, (ε i : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_left, Summable.tsum_add CompleteLattice.summable
            CompleteLattice.summable, mul_add]
      _ ≤ 2 * d + δ := by
          gcongr
          calc 2 * ∑' i, (ε i : ℝ≥0∞) ≤ 2 * (δ / 2) := by gcongr
            _ = δ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hfin : ∀ W : lp E 2 →L[ℂ] lp V 2, ∀ W' : lp E 2 →L[ℂ] lp V 2,
      hsSq W + hsSq W' ≤ 2 * d + δ → δ ≠ ⊤ → hsSq W ≠ ⊤ ∧ hsSq W' ≠ ⊤ := by
    intro W W' h hδt
    have : hsSq W + hsSq W' ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hsum, hδt⟩) h
    exact ENNReal.add_ne_top.1 this
  haveI := hasSeparable_lp V
  -- shrink `δ` to `1` if it is infinite, so that `X, Y ∈ S₂`
  have hXY : hsSq (blockDiag fun i => F i + Complex.I • G i) ≠ ⊤ ∧
      hsSq (blockDiag fun i => F i - Complex.I • G i) ≠ ⊤ := by
    have hFGfin : ∑' i, 2 * (hsSq (F i) + hsSq (G i)) ≠ ⊤ := by
      have hle : ∑' i, (hsSq (F i) + hsSq (G i)) ≤ d + ∑' i, (ε i : ℝ≥0∞) := by
        rw [hd, ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        exact tsum_le_tsum fun i => ((lemma_2_1_ii (A i) (B i) (hA i) (hB i) (ψ i) (hψ i)
          (x i) (y i)).2).trans_le (hcost i)
      have hε : ∑' i, (ε i : ℝ≥0∞) ≠ ⊤ := by
        rw [ENNReal.tsum_coe_ne_top_iff_summable]
        by_contra h
        have htop : ∑' i, (ε i : ℝ≥0∞) = ⊤ := by
          by_contra h'
          exact h (ENNReal.tsum_coe_ne_top_iff_summable.1 h')
        rw [htop] at hεsum
        exact (not_lt_of_ge le_top) hεsum
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (by norm_num)
        (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsum, hε⟩) hle)
    have : hsSq (blockDiag fun i => F i + Complex.I • G i)
        + hsSq (blockDiag fun i => F i - Complex.I • G i) ≠ ⊤ := by
      rw [hsSq_blockDiag hFG.1, hsSq_blockDiag hFG.2,
        ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      simpa only [hsSq_parallelogram] using hFGfin
    exact ENNReal.add_ne_top.1 this
  obtain ⟨p, hp, han, hcpt, hsep⟩ := compression_dilation T J M₀ hMn
  refine ⟨p, ?_, ?_, ?_, hsep inferInstance⟩
  · rw [hX, hY] at hp
    exact hp.trans htot
  · rw [hX, hY] at han
    exact han hXY.1 hXY.2
  · intro hTc
    refine hcpt ?_
    have hT0 := (isCompactOperator_blockDiag_iff hTu).1 hTc
    have hM : M₀ = blockDiag (fun i => Cb i + Complex.I • Db i) := by
      have hUM : UBdd (fun i => Cb i + Complex.I • Db i) := ⟨2 * c, fun i => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Complex.norm_I, one_mul]
        linarith [(hCn i).trans (hAc i), (hDn i).trans (hBc i)]⟩
      refine ContinuousLinearMap.ext fun u => lp.ext (funext fun i => ?_)
      simp only [hM₀, hC, hD, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, blockDiag_apply hUC, blockDiag_apply hUD, blockDiag_apply hUM]
    have hUM : UBdd (fun i => Cb i + Complex.I • Db i) := ⟨2 * c, fun i => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul]
      linarith [(hCn i).trans (hAc i), (hDn i).trans (hBc i)]⟩
    rw [hM, isCompactOperator_blockDiag_iff hUM]
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
      (by simpa using hT0.const_mul (2 : ℝ))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 := norm_le_norm_add_I_smul (hA i) (hB i)
    linarith [hCn i, hDn i]

/-- (1.4) -/
theorem theorem_1_1_a (hA : ∀ i, IsSelfAdjoint (A i)) (hB : ∀ i, IsSelfAdjoint (B i))
    (hT : UBdd (fun i => A i + Complex.I • B i)) [Countable ι] :
    (∑' i, frameError (A i) (B i) ≤ ⨅ p : Dilation (lp E 2), p.cost (blockT A B)) ∧
    (⨅ p : Dilation (lp E 2), p.cost (blockT A B)) ≤ 2 * ∑' i, frameError (A i) (B i) := by
  refine ⟨le_iInf fun p => ?_, ?_⟩
  · haveI := p.normal
    exact theorem_1_1_a_lower A B hA hB hT p.S p.M
  · by_cases h : ∑' i, frameError (A i) (B i) = ⊤
    · rw [h, ENNReal.mul_top (by norm_num)]
      exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨p, hp, -⟩ := theorem_1_1_a_upper A B hA hB hT h (δ := ε) (by simpa using hε.ne')
    exact (iInf_le _ p).trans hp

/-- The "in particular" clause. -/
theorem theorem_1_1_a_iff (hA : ∀ i, IsSelfAdjoint (A i)) (hB : ∀ i, IsSelfAdjoint (B i))
    (hT : UBdd (fun i => A i + Complex.I • B i)) [Countable ι] :
    (∃ p : Dilation (lp E 2), p.cost (blockT A B) ≠ ⊤) ↔
      ∑' i, frameError (A i) (B i) ≠ ⊤ := by
  constructor
  · rintro ⟨p, hp⟩
    haveI := p.normal
    exact ne_top_of_le_ne_top hp (theorem_1_1_a_lower A B hA hB hT p.S p.M)
  · intro h
    obtain ⟨p, hp, -⟩ := theorem_1_1_a_upper A B hA hB hT h (δ := 1) one_ne_zero
    exact ⟨p, ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) h, by norm_num⟩) hp⟩

end PartA

/-! ## 5. Section 4: signed shifts on the torus -/

/-- `e_a ↦ c a • e_{σ a}`. -/
def shiftOp {α : Type*} [Fintype α] (σ : α ≃ α) (c : α → ℂ) :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun a => c (σ.symm a) * u (σ.symm a))
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun z u => by ext; simp [mul_left_comm] }

abbrev Site (L : ℕ) := ZMod L × ZMod L
abbrev HL (L : ℕ) [NeZero L] := EuclideanSpace ℂ (Site L)

/-- The sign `s(p,q)`. -/
def sgn (L : ℕ) (a : Site L) : ℂ :=
  if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L / 2 then -1 else 1

variable (L : ℕ) [NeZero L]

def U : HL L →L[ℂ] HL L := shiftOp (Equiv.addRight (1, 0)) (sgn L)
def V : HL L →L[ℂ] HL L := shiftOp (Equiv.addRight (0, 1)) (fun _ => 1)
def AL : HL L →L[ℂ] HL L := reP (U L)
def BL : HL L →L[ℂ] HL L := reP (V L)

theorem U_mem_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_mem_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

instance : IsStarNormal (U L) := isStarNormal_of_mem_unitary (U_mem_unitary L)
instance : IsStarNormal (V L) := isStarNormal_of_mem_unitary (V_mem_unitary L)

/-- Lemma 4.1, first part. `8 ∣ L` ensures the two defects are distinct points. -/
theorem hsSq_comm_UV (h8 : 8 ∣ L) : hsSq (U L * V L - V L * U L) = 8 := sorry

/-- Lemma 4.1, second part. -/
theorem trNorm_comm_AB (h8 : 8 ∣ L) : trNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-! ### Loops -/

/-- Number of edges of `γ_r`. -/
abbrev loopLen (r : ℕ) := 4 * (2 * r + 1)

/-- The `t`-th vertex, counterclockwise, of the boundary of `[-r, r+1]²` in `ℤ²`. -/
def loopPt (r t : ℕ) : ℤ × ℤ :=
  let n := 2 * r + 1
  if t < n then (-r + t, -r)
  else if t < 2 * n then (r + 1, -r + (t - n : ℤ))
  else if t < 3 * n then (r + 1 - (t - 2 * n : ℤ), r + 1)
  else (-r, r + 1 - (t - 3 * n : ℤ))

def γ (r : ℕ) (t : ZMod (loopLen r)) : Site L :=
  ((loopPt r t.val).1, (loopPt r t.val).2)

theorem norm_iterate_le (n : ℕ) (θ : ZMod n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1) (v : ZMod n → ℂ)
    (j : ZMod n) (N : ℕ) :
    ‖v (j + N) - (∏ k ∈ Finset.range N, θ (j + k)) * v j‖
      ≤ ∑ k ∈ Finset.range N, ‖v (j + k + 1) - θ (j + k) * v (j + k)‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Nat.cast_succ, ← add_assoc]
    set a := v (j + N + 1) with ha
    set b := v (j + N) with hb
    set t := θ (j + N) with ht
    set P := ∏ k ∈ Finset.range N, θ (j + k)
    have : a - P * t * v j = (a - t * b) + t * (b - P * v j) := by ring
    rw [this, add_comm (∑ k ∈ Finset.range N, _)]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, ht, hθ, one_mul]
    exact ih

/-- Spectral gap of a cycle with holonomy `-1`. -/
theorem cycle_inequality (n : ℕ) [NeZero n] (θ : ZMod n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) (v : ZMod n → ℂ) :
    4 / (n : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2 := by
  set d : ZMod n → ℝ := fun i => ‖v (i + 1) - θ i * v i‖ with hd
  have hbij : ∀ j : ZMod n, ∀ {M : Type} [CommMonoid M] (f : ZMod n → M),
      ∏ k ∈ Finset.range n, f (j + k) = ∏ i, f i := by
    intro j M _ f
    refine Finset.prod_bij' (fun k _ => j + (k : ZMod n)) (fun i _ => (i - j).val)
      (fun _ _ => Finset.mem_univ _) (fun i _ => Finset.mem_range.2 (ZMod.val_lt _))
      (fun k hk => ?_) (fun i _ => ?_) (fun _ _ => rfl)
    · rw [add_sub_cancel_left, ZMod.val_cast_of_lt (Finset.mem_range.1 hk)]
    · rw [ZMod.natCast_rightInverse]; abel
  have hsumd : ∀ j : ZMod n, ∑ k ∈ Finset.range n, d (j + k) = ∑ i, d i := by
    intro j
    have := hbij j (fun i => Multiplicative.ofAdd (d i))
    simpa only [← ofAdd_sum, Multiplicative.ofAdd.apply_eq_iff_eq] using this
  have hpt : ∀ j, 2 * ‖v j‖ ≤ ∑ i, d i := by
    intro j
    have h := norm_iterate_le n θ hθ v j n
    rw [ZMod.natCast_self, add_zero, hbij j θ, hprod] at h
    rw [← hsumd j]
    refine le_trans (le_of_eq ?_) h
    rw [neg_one_mul, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_two]
  have hsq : ∀ j, 4 * ‖v j‖ ^ 2 ≤ n * ∑ i, d i ^ 2 := by
    intro j
    have h1 := pow_le_pow_left₀ (by positivity) (hpt j) 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
    rw [Finset.card_univ, ZMod.card] at h2
    linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have htot : 4 * ∑ j, ‖v j‖ ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, d i ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => hsq j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

variable (m : ℕ) [NeZero m]

theorem loops_injective :
    Function.Injective (fun a : Σ r : Fin m, ZMod (loopLen r) => γ (8 * m) a.1 a.2) := sorry

/-- The right-hand side of (4.4). -/
def edgeEnergy (ζ η : ℂ) (u : HL L) : ℝ :=
  ∑ a : Site L, (‖u (a + (1, 0)) - conj ζ * sgn L a * u a‖ ^ 2
    + ‖u (a + (0, 1)) - conj η * u a‖ ^ 2)

/-- Phases along the loops: holonomy `-1`, and the loops use disjoint sets of edges. -/
theorem loop_phases (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ θ : (r : Fin m) → ZMod (loopLen r) → ℂ,
      (∀ r t, ‖θ r t‖ = 1) ∧ (∀ r, ∏ t, θ r t = -1) ∧
      ∀ u : HL (8 * m), ∑ r : Fin m, ∑ t, ‖u (γ (8 * m) r (t + 1)) - θ r t * u (γ (8 * m) r t)‖ ^ 2
        ≤ edgeEnergy (8 * m) ζ η u := sorry

/-- The diagonal weight (4.2). -/
def wt (a : Site (8 * m)) : ℝ :=
  ∑ r : Fin m, if ∃ t, γ (8 * m) r t = a then 4 / (loopLen r : ℝ) ^ 2 else 0

def WL : HL (8 * m) →L[ℂ] HL (8 * m) := diagOp (fun a => (wt m a : ℂ))

/-- (4.3) -/
theorem log_le_sum_wt : Real.log (2 * m) / 2 ≤ ∑ a, wt m a := by
  have hcard : ∀ r : Fin m, (Finset.univ.image (γ (8 * m) r)).card = loopLen r := by
    intro r
    rw [Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
    intro s t h
    have := loops_injective m (a₁ := ⟨r, s⟩) (a₂ := ⟨r, t⟩) h
    simpa using this
  have hsum : ∑ a, wt m a = ∑ r ∈ Finset.range m, 1 / (2 * (r : ℝ) + 1) := by
    unfold wt
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have himg : ∀ a, (∃ t, γ (8 * m) r t = a) ↔ a ∈ Finset.univ.image (γ (8 * m) r) := by
      simp
    simp only [himg]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul]
    simp only [loopLen]
    push_cast
    field_simp
  have htel : ∀ n : ℕ, Real.log (2 * n + 1) / 2 ≤ ∑ r ∈ Finset.range n, 1 / (2 * (r : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0 : ℝ) < 2 * n + 1 := by positivity
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * n + 3) / (2 * n + 1) by positivity)
      rw [Real.log_div (by positivity) h1.ne'] at h2
      have h3 : (2 * (n : ℝ) + 3) / (2 * n + 1) - 1 = 2 * (1 / (2 * n + 1)) := by
        field_simp; ring
      have h4 : (2 * ((n + 1 : ℕ) : ℝ) + 1) = 2 * n + 3 := by push_cast; ring
      rw [h4]; linarith
  rw [hsum]
  refine le_trans ?_ (htel m)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  gcongr
  linarith

/-- (4.4) -/
theorem edgeEnergy_eq (L : ℕ) [NeZero L] (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    edgeEnergy L ζ η u = ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := by
  have key : ∀ (z a b : ℂ), ‖z‖ = 1 → ‖a - z * b‖ = ‖b - conj z * a‖ := by
    intro z a b hz
    have h1 : z * conj z = 1 := by rw [Complex.mul_conj']; simp [hz]
    have : a - z * b = -z * (b - conj z * a) := by linear_combination (-a) * h1
    rw [this, norm_mul, norm_neg, hz, one_mul]
  have half : ∀ (s : Site L) (c : Site L → ℂ) (z : ℂ), ‖z‖ = 1 →
      ‖shiftOp (Equiv.addRight s) c u - z • u‖ ^ 2
        = ∑ a, ‖u (a + s) - conj z * c a * u a‖ ^ 2 := by
    intro s c z hz
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (Equiv.addRight s)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (shiftOp (Equiv.addRight s) c u - z • u) (Equiv.addRight s a)
        = c a * u a - z * u (a + s) := by
      simp [shiftOp]
    rw [this, key z _ _ hz, mul_assoc]
  unfold edgeEnergy U V
  rw [half _ _ ζ hζ, half _ _ η hη, Finset.sum_add_distrib]
  simp

/-- Lemma 4.2. -/
theorem lemma_4_2 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL (8 * m)) :
    (⟪u, WL m u⟫_ℂ).re ≤ ‖U (8 * m) u - ζ • u‖ ^ 2 + ‖V (8 * m) u - η • u‖ ^ 2 := by
  obtain ⟨θ, hθ, hprod, hle⟩ := loop_phases m ζ η hζ hη
  have h1 : (⟪u, WL m u⟫_ℂ).re = ∑ a, wt m a * ‖u a‖ ^ 2 := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a => fun _ => ?_
    have : (WL m u) a = (wt m a : ℂ) * u a := by simp [WL, diagOp]
    rw [this, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hinj : ∀ r : Fin m, Function.Injective (γ (8 * m) r) := by
    intro r s t h
    have := loops_injective m (a₁ := ⟨r, s⟩) (a₂ := ⟨r, t⟩) h
    simpa using this
  have h2 : ∑ a, wt m a * ‖u a‖ ^ 2
      = ∑ r : Fin m, 4 / (loopLen r : ℝ) ^ 2 * ∑ t, ‖u (γ (8 * m) r t)‖ ^ 2 := by
    simp only [wt, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have himg : ∀ a, (∃ t, γ (8 * m) r t = a) ↔ a ∈ Finset.univ.image (γ (8 * m) r) := by
      simp
    simp only [himg, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image (hinj r).injOn, Finset.mul_sum]
  rw [h1, h2, ← edgeEnergy_eq (8 * m) ζ η hζ hη]
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) (hle u)
  exact cycle_inequality _ (θ r) (hθ r) (hprod r) (fun t => u (γ (8 * m) r t))

/-! ## 6. Section 5: logarithmic growth -/

/-- Step 1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H)
    (hY : ∀ (u : H) (x y : ℝ),
      (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := by
  refine le_iInf fun n => le_iInf fun ψ => le_iInf fun hψ => le_iInf fun x => le_iInf fun y => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have happ : ∀ (w : H) (i), analysis ψ w i = ⟪ψ i, w⟫_ℂ := fun w i => rfl
  have hiso : ∀ w, ‖analysis ψ w‖ = ‖w‖ := by
    intro w
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact hψ w
  let J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toLinearMap := (analysis ψ).toLinearMap, norm_map' := hiso }
  have htr : ∑ i, ⟪ψ i, Y (ψ i)⟫_ℂ = LinearMap.trace ℂ H Y.toLinearMap := by
    set e := stdOrthonormalBasis ℂ H
    rw [LinearMap.trace_eq_sum_inner _ e]
    have h1 : ∀ i, ⟪ψ i, Y (ψ i)⟫_ℂ = ∑ j, ⟪adjoint Y (e j), ψ i⟫_ℂ * ⟪ψ i, e j⟫_ℂ := by
      intro i
      rw [← e.sum_inner_mul_inner (ψ i) (Y (ψ i))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [adjoint_inner_left, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := J.inner_map_map (adjoint Y (e j)) (e j)
    rw [PiLp.inner_apply] at this
    rw [show ⟪e j, Y.toLinearMap (e j)⟫_ℂ = ⟪adjoint Y (e j), e j⟫_ℂ by
      rw [adjoint_inner_left]; rfl, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ⟪analysis ψ (adjoint Y (e j)) i, analysis ψ (e j) i⟫_ℂ
    rw [happ, happ, RCLike.inner_apply, inner_conj_symm, mul_comm]
  rw [← htr, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => hY (ψ i) (x i) (y i)

/-- The cut-off. `C³` on the circle; replaces the paper's `C^∞` function. -/
def bump (z : ℂ) : ℂ := ((max 0 (z.im - 1 / 2)) ^ 4 : ℝ)

def fCoeff (k : ℤ) : ℂ := AddCircle.fourierCoeff (fun t : UnitAddCircle => bump t.toCircle) k
def gCoeff (k : ℤ) : ℂ := AddCircle.fourierCoeff (fun t : UnitAddCircle => bump t.toCircle ^ 2) k
def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖fCoeff k‖
def g0 : ℝ := (gCoeff 0).re

theorem summable_Nf : Summable (fun k : ℤ => |(k : ℝ)| * ‖fCoeff k‖) := sorry
theorem summable_gCoeff : Summable (fun k : ℤ => ‖gCoeff k‖) := sorry
theorem g0_pos : 0 < g0 := sorry

/-- The spectral estimate `‖(R - ζ) f(R) v‖ ≤ 4 ‖(Re R - x) v‖`. -/
theorem cfc_bump_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hζim : 0 ≤ ζ.im) (v : H) :
    ‖R (cfc bump R v) - ζ • cfc bump R v‖ ≤ 4 * ‖reP R v - (ζ.re : ℂ) • v‖ := sorry

theorem norm_cfc_bump_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) : ‖cfc bump R‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun z hz => ?_
  have h1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hR hz
  have h2 : z.im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans_eq h1)
  have h3 : max 0 (z.im - 1 / 2) ≤ 1 := max_le zero_le_one (by linarith)
  rw [bump, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (le_max_left _ _) h3

/-- Step 2: the commutator estimate. -/
theorem hsSq_comm_cfc_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsSq (X * cfc bump R - cfc bump R * X) ≤ ENNReal.ofReal (Nf ^ 2) * hsSq (X * R - R * X) := sorry

def FL : HL L →L[ℂ] HL L := cfc bump (U L) * cfc bump (V L)
def K1 : HL L →L[ℂ] HL L := AL L * cfc bump (V L) - cfc bump (V L) * AL L
def K2 : HL L →L[ℂ] HL L := (V L * cfc bump (U L) - cfc bump (U L) * V L) * cfc bump (V L)

/-- The test operator (5.2). -/
def YL : HL (8 * m) →L[ℂ] HL (8 * m) :=
  (32 : ℂ)⁻¹ • (star (FL (8 * m)) * WL m * FL (8 * m))
    - star (K1 (8 * m)) * K1 (8 * m) - (16 : ℂ)⁻¹ • (star (K2 (8 * m)) * K2 (8 * m))

/-- Clamping a label to the numerical range does not increase the error. -/
theorem norm_sub_clamp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) (hA : ‖A‖ ≤ r) (u : H) (x : ℝ) :
    ‖A u - ((max (-r) (min r x) : ℝ) : ℂ) • u‖ ≤ ‖A u - (x : ℂ) • u‖ := by
  have expand : ∀ t : ℝ, ‖A u - (t : ℂ) • u‖ ^ 2
      = ‖A u‖ ^ 2 - 2 * t * (⟪A u, u⟫_ℂ).re + t ^ 2 * ‖u‖ ^ 2 := by
    intro t
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    ring
  have hb : |(⟪A u, u⟫_ℂ).re| ≤ r * ‖u‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq, ← mul_assoc]
    gcongr
    exact (A.le_opNorm u).trans (by gcongr)
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [expand, expand]
  rcases le_total x r with h1 | h1
  · rcases le_total (-r) x with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
    · rw [min_eq_right h1, max_eq_left h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ r * ‖u‖ ^ 2 + (⟪A u, u⟫_ℂ).re by linarith),
        mul_nonneg (sq_nonneg (x + r)) (sq_nonneg ‖u‖)]
  · rw [min_eq_left h1, max_eq_right (by linarith : -r ≤ r)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ r * ‖u‖ ^ 2 - (⟪A u, u⟫_ℂ).re by linarith),
      mul_nonneg (sq_nonneg (x - r)) (sq_nonneg ‖u‖)]

theorem norm_AL_le (L : ℕ) [NeZero L] : ‖AL L‖ ≤ 1 ∧ ‖BL L‖ ≤ 1 := by
  have h : ∀ R : HL L →L[ℂ] HL L, R ∈ unitary (HL L →L[ℂ] HL L) → ‖reP R‖ ≤ 1 := by
    intro R hR
    have h1 : ‖R‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u => by
      rw [one_mul]; exact le_of_eq (ContinuousLinearMap.norm_map_of_mem_unitary hR u)
    rw [reP, norm_smul]
    have h2 : ‖R + star R‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [star_eq_adjoint, LinearIsometryEquiv.norm_map]; linarith
    calc _ ≤ (2 : ℝ)⁻¹ * 2 := by
          refine mul_le_mul (le_of_eq ?_) h2 (norm_nonneg _) (by norm_num)
          rw [norm_inv, Complex.norm_two]
      _ = 1 := by norm_num
  exact ⟨h _ (U_mem_unitary L), h _ (V_mem_unitary L)⟩

/-- (5.1) for `Y_L`. -/
theorem YL_le (u : HL (8 * m)) (x y : ℝ) :
    (⟪u, YL m u⟫_ℂ).re ≤
      ‖AL (8 * m) u - (x : ℂ) • u‖ ^ 2 + ‖BL (8 * m) u - (y : ℂ) • u‖ ^ 2 := by
  set L := 8 * m with hL
  -- reduce to labels in `[-1, 1]`
  set x' := max (-1) (min 1 x) with hx'
  set y' := max (-1) (min 1 y) with hy'
  have hcx : ‖AL L u - (x' : ℂ) • u‖ ≤ ‖AL L u - (x : ℂ) • u‖ := by
    simpa [hx'] using norm_sub_clamp_le (AL L) zero_le_one (norm_AL_le L).1 u x
  have hcy : ‖BL L u - (y' : ℂ) • u‖ ≤ ‖BL L u - (y : ℂ) • u‖ := by
    simpa [hy'] using norm_sub_clamp_le (BL L) zero_le_one (norm_AL_le L).2 u y
  refine le_trans ?_ (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hcx 2)
    (pow_le_pow_left₀ (norm_nonneg _) hcy 2))
  have hx1 : x' ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2
    (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hy1 : y' ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2
    (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  set ζ : ℂ := ⟨x', Real.sqrt (1 - x' ^ 2)⟩ with hζdef
  set η : ℂ := ⟨y', Real.sqrt (1 - y' ^ 2)⟩ with hηdef
  have hunit : ∀ t : ℝ, t ^ 2 ≤ 1 → ‖(⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ)‖ = 1 := by
    intro t ht
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt (by linarith)]
    simp
  have hζ : ‖ζ‖ = 1 := hunit _ hx1
  have hη : ‖η‖ = 1 := hunit _ hy1
  set fU := cfc bump (U L) with hfU
  set fV := cfc bump (V L) with hfV
  set v := fV u with hv
  have h1 : ‖U L (fU v) - ζ • fU v‖ ≤ 4 * ‖AL L u - (x' : ℂ) • u‖ + 4 * ‖K1 L u‖ := by
    have e1 := cfc_bump_estimate (U L) (U_mem_unitary L) ζ hζ (Real.sqrt_nonneg _) v
    have : AL L v - (x' : ℂ) • v = fV (AL L u - (x' : ℂ) • u) + K1 L u := by
      simp only [K1, ← hfV, sub_apply, mul_apply_eq_comp, map_sub, map_smul, hv]
      abel
    have hfVn : ‖fV‖ ≤ 1 := norm_cfc_bump_le _ (V_mem_unitary L)
    change ‖U L (fU v) - ζ • fU v‖ ≤ 4 * ‖AL L v - (x' : ℂ) • v‖ at e1
    rw [this] at e1
    have e2 := (norm_add_le (fV (AL L u - (x' : ℂ) • u)) (K1 L u)).trans
      (add_le_add_left ((fV.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hfVn)) _)
    linarith
  have h2 : ‖V L (fU v) - η • fU v‖ ≤ 4 * ‖BL L u - (y' : ℂ) • u‖ + ‖K2 L u‖ := by
    have e1 := cfc_bump_estimate (V L) (V_mem_unitary L) η hη (Real.sqrt_nonneg _) u
    change ‖V L v - η • v‖ ≤ 4 * ‖BL L u - (y' : ℂ) • u‖ at e1
    have : V L (fU v) - η • fU v = fU (V L v - η • v) + K2 L u := by
      simp only [K2, ← hfU, ← hfV, sub_apply, mul_apply_eq_comp, map_sub, map_smul, hv]
      abel
    have hfUn : ‖fU‖ ≤ 1 := norm_cfc_bump_le _ (U_mem_unitary L)
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    exact ((fU.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hfUn)).trans e1
  have h3 := lemma_4_2 m ζ η hζ hη (fU v)
  have hY : (⟪u, YL m u⟫_ℂ).re = (32 : ℝ)⁻¹ * (⟪fU v, WL m (fU v)⟫_ℂ).re
      - ‖K1 L u‖ ^ 2 - (16 : ℝ)⁻¹ * ‖K2 L u‖ ^ 2 := by
    have hF : FL L u = fU v := by simp [FL, ← hfU, ← hfV, hv]
    have hsq : ∀ z : HL L, (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z => by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [YL, ← hL, sub_apply, smul_apply, mul_apply_eq_comp, inner_sub_right,
      inner_smul_right, star_eq_adjoint, adjoint_inner_right, Complex.sub_re, hF, hsq]
    have hsq2 := hsq (K2 (8 * m) u)
    norm_num [hsq2, hF, ← hL]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rfl
  rw [hY]
  have s1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (‖AL L u - (x' : ℂ) • u‖ - ‖K1 L u‖),
    sq_nonneg (4 * ‖BL L u - (y' : ℂ) • u‖ - ‖K2 L u‖)]

/-- Step 3: the diagonal of `F F*`. -/
theorem diag_FL_ge : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L → ∀ a : Site L,
    (g0 / 2) ^ 2 ≤ ‖adjoint (FL L) (EuclideanSpace.single a 1)‖ ^ 2 := sorry

theorem trace_YL_ge : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    g0 ^ 2 / 256 * Real.log (2 * m) - 17 / 2 * Nf ^ 2
      ≤ (LinearMap.trace ℂ _ (YL m).toLinearMap).re := sorry

/-- Proposition 5.1. -/
theorem proposition_5_1 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    ENNReal.ofReal (c * Real.log (8 * m) - C₀) ≤ frameError (AL (8 * m)) (BL (8 * m)) := by
  obtain ⟨m₀, h⟩ := trace_YL_ge
  have hg := g0_pos
  set c := g0 ^ 2 / 256 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, c * Real.log (8 * (m₀ + 1)) + 17 / 2 * Nf ^ 2, fun m _ => ?_⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hN : 0 ≤ 17 / 2 * Nf ^ 2 := by positivity
  by_cases hmm : m₀ ≤ m
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (trace_le_frameError _ _ (YL m) fun u x y => YL_le m u x y)
    refine le_trans ?_ (h m hmm)
    have h1 : Real.log (8 * m) = Real.log (2 * m) + Real.log 4 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; ring_nf
    have h2 : Real.log 4 ≤ Real.log (8 * (m₀ + 1)) := by
      refine Real.log_le_log (by norm_num) ?_
      have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      linarith
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    have : (m : ℝ) ≤ m₀ + 1 := by exact_mod_cast (show m ≤ m₀ + 1 by omega)
    have h2 : Real.log (8 * m) ≤ Real.log (8 * (m₀ + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]

/-! ## 7. Section 6: the compact example -/

def lam (j : ℕ) : ℝ := (2⁻¹) ^ (j + 1)
/-- Irreducible on purpose: otherwise `whnf` on `ZMod (8 * mSeq j)` tries to evaluate the tower. -/
@[irreducible] def mSeq (j : ℕ) : ℕ := 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (mSeq j) := ⟨by unfold mSeq; positivity⟩

abbrev Block (j : ℕ) := HL (8 * mSeq j)
def Aex (j : ℕ) : Block j →L[ℂ] Block j := (lam j : ℂ) • AL (8 * mSeq j)
def Bex (j : ℕ) : Block j →L[ℂ] Block j := (lam j : ℂ) • BL (8 * mSeq j)
def Tex : lp Block 2 →L[ℂ] lp Block 2 := blockT Aex Bex

/-- (1.1). -/
theorem selfComm_add_I_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    selfComm (A + Complex.I • B) = (2 * Complex.I) • (A * B - B * A) := by
  have hs : star (A + Complex.I • B) = A - Complex.I • B := by
    rw [star_add, star_smul, hA.star_eq, hB.star_eq]
    simp [sub_eq_add_neg]
  rw [selfComm, hs]
  simp only [sub_mul, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

theorem Aex_sa (j : ℕ) : IsSelfAdjoint (Aex j) ∧ IsSelfAdjoint (Bex j) := by
  have h : ∀ T : Block j →L[ℂ] Block j, IsSelfAdjoint ((lam j : ℂ) • reP T) := by
    intro T
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [star_inv₀, show star (2 : ℂ) = 2 from Complex.conj_ofNat 2]
    have hre : star (reP T) = reP T := by rw [reP, star_smul, star_add, star_star, add_comm, h2]
    rw [isSelfAdjoint_iff, star_smul, hre, Complex.star_def, Complex.conj_ofReal]
  exact ⟨h _, h _⟩

theorem Tex_bdd (j : ℕ) : ‖Aex j + Complex.I • Bex j‖ ≤ 2 * lam j := by
  have hl : 0 ≤ lam j := by unfold lam; positivity
  have h := norm_AL_le (8 * mSeq j)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, Aex, Bex, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hl]
  nlinarith [mul_le_mul_of_nonneg_left h.1 hl, mul_le_mul_of_nonneg_left h.2 hl]

theorem Tex_ubdd : UBdd (fun j => Aex j + Complex.I • Bex j) := by
  refine ⟨2, fun j => (Tex_bdd j).trans ?_⟩
  have : lam j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem Tex_compact : IsCompactOperator Tex := by
  refine (isCompactOperator_blockDiag_iff Tex_ubdd).2 ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero (fun _ => norm_nonneg _) Tex_bdd ?_
  have h : Tendsto lam atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa using h.const_mul 2
theorem Tex_almostNormal : IsAlmostNormal Tex := by
  set Z := fun j => Aex j + Complex.I • Bex j with hZ
  have hZu : UBdd Z := Tex_ubdd
  have hadj : UBdd fun j => adjoint (Z j) := by
    obtain ⟨C, hC⟩ := hZu
    exact ⟨C, fun j => by rw [LinearIsometryEquiv.norm_map]; exact hC j⟩
  have hsc : UBdd fun j => selfComm (Z j) := by
    obtain ⟨C, hC⟩ := hZu
    refine ⟨C * C + C * C, fun j => ?_⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC j)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    · refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hC0) <;>
        (try rw [norm_star]) <;> exact hC j
  have hblock : selfComm Tex = blockDiag (fun j => selfComm (Z j)) := by
    have hT : Tex = blockDiag Z := rfl
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun j => ?_)
    rw [hT]
    simp only [selfComm, star_eq_adjoint, adjoint_blockDiag hZu, sub_apply, mul_apply_eq_comp,
      lp.coeFn_sub, Pi.sub_apply, blockDiag_apply hZu, blockDiag_apply hadj]
    exact (blockDiag_apply hsc u j).symm
  have hterm : ∀ j, trNorm (selfComm (Z j)) ≤ 8 * (4 : ℝ≥0∞)⁻¹ ^ j := by
    intro j
    obtain ⟨hA, hB⟩ := Aex_sa j
    have hid : selfComm (Z j) = (2 * Complex.I * (lam j : ℂ) ^ 2) •
        (AL (8 * mSeq j) * BL (8 * mSeq j) - BL (8 * mSeq j) * AL (8 * mSeq j)) := by
      have h1 : selfComm (Z j) = (2 * Complex.I) • (Aex j * Bex j - Bex j * Aex j) :=
        selfComm_add_I_smul _ _ hA hB
      rw [h1, Aex, Bex]
      simp only [smul_mul_assoc, mul_smul_comm]
      module
    have h8 : 8 ∣ 8 * mSeq j := Dvd.intro _ rfl
    rw [hid, trNorm_smul]
    refine (mul_le_mul_right (trNorm_comm_AB _ h8) _).trans ?_
    have hl : 0 ≤ lam j := by unfold lam; positivity
    have he : ‖2 * Complex.I * (lam j : ℂ) ^ 2‖ₑ = ENNReal.ofReal (2 * lam j ^ 2) := by
      rw [← ofReal_norm]
      congr 1
      simp [abs_of_nonneg hl]
    rw [he, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : lam j ^ 2 = (4 : ℝ)⁻¹ ^ j * (1 / 4) := by
      rw [lam, ← pow_mul, mul_comm, pow_mul, pow_succ]
      norm_num
    rw [this]
    have : (0 : ℝ) ≤ 4⁻¹ ^ j := by positivity
    linarith
  refine ne_top_of_le_ne_top ?_ (hblock ▸ (trNorm_blockDiag_le hsc).trans (tsum_le_tsum hterm))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 ?_)
  exact (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by norm_num))).ne'
theorem Tex_frameError_not_summable : ∑' j, frameError (Aex j) (Bex j) = ⊤ := by
  obtain ⟨c, hc, C₀, h⟩ := proposition_5_1
  by_contra hne
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have hbig : ∀ᶠ j : ℕ in atTop, (1 : ℝ≥0∞) ≤ frameError (Aex j) (Bex j) := by
    have hlim : Tendsto (fun j : ℕ => c * Real.log 2 * 2 ^ (j + 1) - |C₀|) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop
        (mul_pos hc (Real.log_pos one_lt_two)) ?_)
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    filter_upwards [hlim.eventually_ge_atTop 1] with j hj
    rw [Aex, Bex, frameError_smul]
    refine le_trans ?_ (mul_le_mul_right (h (mSeq j)) _)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.one_le_ofReal]
    refine hj.trans ?_
    have hlam : lam j ^ 2 = (4⁻¹ : ℝ) ^ (j + 1) := by
      rw [lam, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have hlog : (8 : ℝ) ^ (j + 1) * Real.log 2 ≤ Real.log (8 * (mSeq j : ℝ)) := by
      have e : (mSeq j : ℝ) = 2 ^ (8 ^ (j + 1)) := by simp [mSeq]
      rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      linarith
    have h4 : (0 : ℝ) < 4⁻¹ ^ (j + 1) := by positivity
    have h41 : (4⁻¹ : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow : (4⁻¹ : ℝ) ^ (j + 1) * 8 ^ (j + 1) = 2 ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    rw [hlam]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hc.le) h4.le
    have h2 : (4⁻¹ : ℝ) ^ (j + 1) * C₀ ≤ |C₀| :=
      (mul_le_mul_of_nonneg_left (le_abs_self C₀) h4.le).trans
        (mul_le_of_le_one_left (abs_nonneg _) h41)
    have h3 : (4⁻¹ : ℝ) ^ (j + 1) * (c * ((8 : ℝ) ^ (j + 1) * Real.log 2))
        = c * Real.log 2 * 2 ^ (j + 1) := by
      rw [← hpow]; ring
    rw [mul_sub]
    linarith
  have hsmall : ∀ᶠ j : ℕ in atTop, frameError (Aex j) (Bex j) < 1 :=
    h0.eventually_lt_const zero_lt_one
  obtain ⟨j, h1, h2⟩ := (hbig.and hsmall).exists
  exact absurd h1 (not_le.2 h2)

/-- Theorem 1.1(b) for the explicit operator. -/
theorem theorem_1_1_b {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp Block 2 × K) →L[ℂ] WithLp 2 (lp Block 2 × K))
    [IsStarNormal M] : hsSq (dsum Tex S - M) = ⊤ := by
  have h := theorem_1_1_a_lower Aex Bex (fun j => (Aex_sa j).1) (fun j => (Aex_sa j).2)
    Tex_ubdd S M
  rw [Tex_frameError_not_summable] at h
  exact top_le_iff.1 h

universe u in
/-- Theorem 1.1(b) as stated in the paper. -/
theorem theorem_1_1_b_exists : ∃ T : lp Block 2 →L[ℂ] lp Block 2,
    IsCompactOperator T ∧ IsAlmostNormal T ∧
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Block 2 × K) →L[ℂ] WithLp 2 (lp Block 2 × K)),
      IsStarNormal M → hsSq (dsum T S - M) = ⊤ :=
  ⟨Tex, Tex_compact, Tex_almostNormal, fun _ _ _ _ S M _ => theorem_1_1_b S M⟩

/-! ## 8. Example 6.1 (not needed for Theorem 1.1) -/

def σx : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  shiftOp (Equiv.swap 0 1) (fun _ => 1)
def σz : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := diagOp ![1, -1]

theorem example_6_1 : frameError σx σz = 2 := sorry

end Voiculescu

/-! ## Audit -/
#print axioms Voiculescu.lemma_2_1_i
#print axioms Voiculescu.theorem_1_1_a
#print axioms Voiculescu.theorem_1_1_b_exists
