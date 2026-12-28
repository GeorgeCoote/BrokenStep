/-
Statement skeleton for Theorem 1.1 of
"Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class".
There are no `axiom` declarations.  Open obligations are `sorry`; two lemmas that depart
from the paper (`exists_positive_partition`, `cyclic_phase_inequality`) are proved.

NB: Mathlib's `inner ℂ x y` is linear in `y`; the paper's ⟨x, y⟩ is `inner ℂ y x`.
-/
import Mathlib

open scoped ENNReal NNReal InnerProductSpace ComplexOrder lp
open ContinuousLinearMap Filter

noncomputable section

namespace NormalDilation

/-! ## 0. Definitions missing from Mathlib -/

section Ideals
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Squared Hilbert–Schmidt norm, basis free; `⊤` iff `X` is not Hilbert–Schmidt. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → E) (_ : Orthonormal ℂ v), ∑ i, ‖X (v i)‖ₑ ^ 2

/-- `X = ∑ ⟪v n, ·⟫ u n`. -/
def IsNuclearRep (X : E →L[ℂ] F) (u : ℕ → F) (v : ℕ → E) : Prop :=
  ∀ x, HasSum (fun n => ⟪v n, x⟫_ℂ • u n) (X x)

/-- Nuclear norm. On Hilbert spaces it equals the trace norm `Tr |X|`. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨅ (u : ℕ → F) (v : ℕ → E) (_ : IsNuclearRep X u v), ∑' n, ‖u n‖ₑ * ‖v n‖ₑ

/-- `[T*, T]` is trace class. -/
def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop :=
  traceNorm (star T * T - T * star T) ≠ ⊤

theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ‖X (b i)‖ₑ ^ 2 := by sorry

theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (adjoint X) = hsSq X := by sorry

theorem hsSq_comp_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (Y : F →L[ℂ] G) (X : E →L[ℂ] F) : hsSq (Y ∘L X) ≤ ‖Y‖ₑ ^ 2 * hsSq X := by sorry

/-- S₂ · S₂* ⊆ S₁ (used to show that the summand `S` is almost normal). -/
theorem traceNorm_comp_adjoint_le [CompleteSpace E] (X Y : E →L[ℂ] F)
    (hX : hsSq X ≠ ⊤) (hY : hsSq Y ≠ ⊤) [CompleteSpace F] :
    traceNorm (X ∘L adjoint Y) ^ 2 ≤ hsSq X * hsSq Y := by sorry

end Ideals

/-! ## 1. Parseval frames and the frame error (1.2) -/

section Frames
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def IsParsevalFrame {κ : Type*} [Fintype κ] (ψ : κ → E) : Prop :=
  ∀ u : E, ∑ k, ‖⟪ψ k, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost {κ : Type*} [Fintype κ] (A B : E →L[ℂ] E) (ψ : κ → E) (x y : κ → ℝ) : ℝ≥0∞ :=
  ∑ k, (‖A (ψ k) - (x k : ℂ) • ψ k‖ₑ ^ 2 + ‖B (ψ k) - (y k : ℂ) • ψ k‖ₑ ^ 2)

/-- `d(A, B)`. Valued in `ℝ≥0∞` so that `⨅` and `∑'` never take junk values. -/
def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → E) (x : Fin n → ℝ) (y : Fin n → ℝ) (_ : IsParsevalFrame ψ),
    frameCost A B ψ x y

/-- Any finite index type may be used. -/
theorem frameError_le {κ : Type*} [Fintype κ] (A B : E →L[ℂ] E) (ψ : κ → E)
    (hψ : IsParsevalFrame ψ) (x y : κ → ℝ) : frameError A B ≤ frameCost A B ψ x y := by sorry

theorem frameError_ne_top [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) :
    frameError A B ≠ ⊤ := by sorry

/-- (1.3) -/
theorem frameError_smul (A B : E →L[ℂ] E) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = ENNReal.ofReal (l ^ 2) * frameError A B := by sorry

/-- A test operator bounds the frame error from below (Step 1 of Prop. 5.1). -/
theorem trace_le_frameError [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E)
    (hY : ∀ (u : E) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
      ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ E (Y : E →ₗ[ℂ] E)).re ≤ frameError A B := by sorry

end Frames

/-! ## 2. Lemma 2.1 -/

section Lemma21
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Analysis operator `u ↦ (⟨u, ψ_ν⟩)_ν` of a Parseval frame. -/
def analysis {n : ℕ} (ψ : Fin n → E) (hψ : IsParsevalFrame ψ) :
    E →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun u := WithLp.toLp 2 fun k => ⟪ψ k, u⟫_ℂ
  map_add' u v := by ext; simp [inner_add_right]
  map_smul' c u := by ext; simp [inner_smul_right]
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact hψ u

def diagOp {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal a)

/-- Lemma 2.1(ii). -/
theorem hsSq_analysis {n : ℕ} [FiniteDimensional ℂ E] (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (ψ : Fin n → E) (hψ : IsParsevalFrame ψ)
    (x y : Fin n → ℝ) :
    let J := (analysis ψ hψ).toContinuousLinearMap
    hsSq (diagOp (fun k => (x k : ℂ)) ∘L J - J ∘L A) +
      hsSq (diagOp (fun k => (y k : ℂ)) ∘L J - J ∘L B) = frameCost A B ψ x y := by sorry

/-! Tent functions on the integer grid -/
def hat (t : ℝ) : ℝ := max 0 (1 - |t|)
lemma hat_nonneg (t : ℝ) : 0 ≤ hat t := le_max_left _ _
lemma continuous_hat : Continuous hat := by unfold hat; fun_prop
lemma hat_ne_zero {t : ℝ} (h : hat t ≠ 0) : |t| ≤ 1 := by
  by_contra h'
  exact h (max_eq_left (by linarith))

lemma sum_hat (K : ℤ) (t : ℝ) (h1 : -(K:ℝ) ≤ t) (h2 : t < K) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-K) K, g k * hat (t - k)
      = g ⌊t⌋ * (1 - Int.fract t) + g (⌊t⌋ + 1) * Int.fract t := by
  have ha : -K ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; linarith)
  have hb : ⌊t⌋ < K := Int.floor_lt.2 h2
  have f0 := Int.fract_nonneg t
  have f1 := Int.fract_lt_one t
  have ft : t - ⌊t⌋ = Int.fract t := rfl
  have e1 : hat (t - ⌊t⌋) = 1 - Int.fract t := by
    rw [ft, hat, abs_of_nonneg f0, max_eq_right (by linarith)]
  have e2 : hat (t - (⌊t⌋ + 1 : ℤ)) = Int.fract t := by
    have : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = Int.fract t - 1 := by push_cast; rw [← ft]; ring
    rw [this, hat, abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  rw [Finset.sum_eq_add_of_mem ⌊t⌋ (⌊t⌋ + 1) (by simp; omega) (by simp; omega) (by omega),
    e1, e2]
  rintro k - ⟨hk1, hk2⟩
  have : hat (t - k) = 0 := by
    refine max_eq_left ?_
    rcases lt_or_gt_of_ne hk1 with h | h
    · have : (k:ℝ) ≤ ⌊t⌋ - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (⌊t⌋:ℝ) + 2 ≤ k := by exact_mod_cast (show ⌊t⌋ + 2 ≤ k by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  rw [this, mul_zero]

/-- Replaces the joint spectral measure in the proof of Lemma 2.1(i): a positive (not
projection-valued) partition of `1`, from tent functions on a δ-grid applied to `C + iD`. -/
theorem exists_positive_partition {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ k, 0 ≤ P k) ∧ ∑ k, P k = 1 ∧
      ∑ k, (x k : ℂ) • P k = C ∧ ∑ k, (y k : ℂ) • P k = D ∧
      ∑ k, (C - (x k : ℂ) • 1) * P k * (C - (x k : ℂ) • 1) ≤ ((δ ^ 2 : ℝ) : ℂ) • 1 ∧
      ∑ k, (D - (y k : ℂ) • 1) * P k * (D - (y k : ℂ) • 1) ≤ ((δ ^ 2 : ℝ) : ℂ) • 1 := by
  set N : K →L[ℂ] K := C + Complex.I • D with hN
  have hsN : star N = C - Complex.I • D := by
    simp [hN, star_add, star_smul, hC.star_eq, hD.star_eq, sub_eq_add_neg]
  have hNn : IsStarNormal N := ⟨by
    rw [hsN, hN]
    exact ((Commute.refl C).add_right (hCD.smul_right _)).sub_left
      ((hCD.symm.smul_left _).add_right ((Commute.refl D).smul_left _ |>.smul_right _))⟩
  -- coordinates of the spectrum
  have hre : cfc (fun z : ℂ => ((z.re : ℝ) : ℂ)) N = C := by
    have : (fun z : ℂ => ((z.re : ℝ) : ℂ)) = fun z => (2:ℂ)⁻¹ * (z + star z) := by
      funext z; rw [Complex.star_def, Complex.add_conj]; push_cast; ring
    rw [this, cfc_const_mul _ (fun z : ℂ => z + star z) N, cfc_add N (fun z : ℂ => z) (fun z => star z),
      cfc_star, cfc_id' ℂ N, hsN, hN]
    module
  have him : cfc (fun z : ℂ => ((z.im : ℝ) : ℂ)) N = D := by
    have : (fun z : ℂ => ((z.im : ℝ) : ℂ)) = fun z => (2 * Complex.I)⁻¹ * (z - star z) := by
      funext z; rw [Complex.star_def, Complex.sub_conj]
      have := Complex.I_ne_zero
      push_cast; field_simp
    rw [this, cfc_const_mul _ (fun z : ℂ => z - star z) N, cfc_sub (fun z : ℂ => z) (fun z => star z) N,
      cfc_star, cfc_id' ℂ N, hsN, hN]
    have : (C + Complex.I • D) - (C - Complex.I • D) = (2 * Complex.I) • D := by module
    rw [this, inv_smul_smul₀ (by simp [Complex.I_ne_zero])]
  -- the grid
  obtain ⟨M, hM⟩ := exists_nat_gt (‖N‖ / δ)
  set s : Finset ℤ := Finset.Icc (-(M:ℤ)) M with hs
  have hbound : ∀ z ∈ spectrum ℂ N, ∀ t : ℝ, |t| ≤ ‖z‖ → -((M:ℤ):ℝ) ≤ t / δ ∧ t / δ < ((M:ℤ):ℝ) := by
    intro z hz t ht
    have h2 : ‖z‖ ≤ ‖N‖ := spectrum.norm_le_norm_of_mem hz
    have h3 : |t / δ| < M := by
      rw [abs_div, abs_of_pos hδ]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (ht.trans h2) hδ.le) hM
    push_cast
    exact ⟨(abs_lt.1 h3).1.le, (abs_lt.1 h3).2⟩
  have one : ∀ t : ℝ, -((M:ℤ):ℝ) ≤ t → t < ((M:ℤ):ℝ) → ∑ k ∈ s, hat (t - k) = 1 := by
    intro t h1 h2
    have := sum_hat M t h1 h2 (fun _ => 1)
    simp only [one_mul, sub_add_cancel] at this
    exact this
  have lin : ∀ t : ℝ, -((M:ℤ):ℝ) ≤ t → t < ((M:ℤ):ℝ) → ∑ k ∈ s, (k:ℝ) * hat (t - k) = t := by
    intro t h1 h2
    rw [hs, sum_hat M t h1 h2 (fun k => (k:ℝ))]
    have := Int.floor_add_fract t
    push_cast
    linear_combination this
  -- the partition
  let I := s ×ˢ s
  let f : ℤ × ℤ → ℂ → ℝ := fun k z => hat (z.re / δ - k.1) * hat (z.im / δ - k.2)
  have hf : ∀ k, Continuous fun z => (f k z : ℂ) := fun k => by
    have := continuous_hat
    fun_prop
  have hsum : ∀ (g h : ℤ → ℝ), ∀ z : ℂ, ∑ k ∈ I, g k.1 * h k.2 * f k z
      = (∑ a ∈ s, g a * hat (z.re / δ - a)) * (∑ b ∈ s, h b * hat (z.im / δ - b)) := by
    intro g h z
    rw [Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp only [f]; ring
  have cfcsum : ∀ (g : ℤ × ℤ → ℂ → ℂ), (∀ k, Continuous (g k)) →
      ∑ k ∈ I, cfc (g k) N = cfc (fun z => ∑ k ∈ I, g k z) N := by
    intro g hg
    rw [← cfc_sum g N I fun k _ => (hg k).continuousOn]
    congr 1; funext z; simp
  set e := I.equivFin
  have reindex : ∀ F : ℤ × ℤ → K →L[ℂ] K, ∑ i, F (e.symm i) = ∑ k ∈ I, F k := fun F => by
    rw [← Finset.sum_coe_sort I]
    exact e.symm.sum_comp fun k => F k
  set P : ℤ × ℤ → K →L[ℂ] K := fun k => cfc (fun z => (f k z : ℂ)) N with hP
  -- a coordinate `c`, with grid index `π`
  have coord : ∀ (c : ℂ → ℝ) (_ : Continuous c) (_ : ∀ z, |c z| ≤ ‖z‖) (π : ℤ × ℤ → ℤ)
      (T : K →L[ℂ] K) (_ : cfc (fun z => (c z : ℂ)) N = T)
      (_ : ∀ z ∈ spectrum ℂ N, ∑ k ∈ I, δ * π k * f k z = c z)
      (_ : ∀ k z, f k z ≠ 0 → |c z / δ - π k| ≤ 1),
      ∑ k ∈ I, ((δ * π k : ℝ) : ℂ) • P k = T ∧
      ∑ k ∈ I, (T - ((δ * π k : ℝ) : ℂ) • 1) * P k * (T - ((δ * π k : ℝ) : ℂ) • 1)
        ≤ ((δ ^ 2 : ℝ) : ℂ) • 1 := by
    intro c hc hcn π T hT hlin hsupp
    have hc' : Continuous fun z => (c z : ℂ) := by fun_prop
    constructor
    · have : ∀ k, ((δ * π k : ℝ) : ℂ) • P k
          = cfc (fun z => ((δ * π k : ℝ) : ℂ) * (f k z : ℂ)) N := fun k => by
        rw [cfc_const_mul _ _ N (hf k).continuousOn]
      simp_rw [this]
      rw [cfcsum (fun k z => ((δ * π k : ℝ) : ℂ) * (f k z : ℂ)) (fun k => continuous_const.mul (hf k)), ← hT]
      refine cfc_congr fun z hz => ?_
      simp only [← hlin z hz]
      push_cast; rfl
    · have hsub : ∀ a : ℝ, T - (a : ℂ) • 1 = cfc (fun z => (c z : ℂ) - a) N := fun a => by
        rw [cfc_sub (fun z => (c z : ℂ)) (fun _ => (a:ℂ)) N hc'.continuousOn, hT,
          cfc_const _ N, Algebra.algebraMap_eq_smul_one]
      have hg : ∀ k, Continuous fun z => ((c z : ℂ) - (δ * π k : ℝ)) * (f k z : ℂ)
          * ((c z : ℂ) - (δ * π k : ℝ)) := fun k =>
        ((hc'.sub continuous_const).mul (hf k)).mul (hc'.sub continuous_const)
      have : ∀ k, (T - ((δ * π k : ℝ) : ℂ) • 1) * P k * (T - ((δ * π k : ℝ) : ℂ) • 1)
          = cfc (fun z => ((c z : ℂ) - (δ * π k : ℝ)) * (f k z : ℂ)
              * ((c z : ℂ) - (δ * π k : ℝ))) N := fun k => by
        have hs' : Continuous fun z => (c z : ℂ) - (δ * π k : ℝ) := hc'.sub continuous_const
        rw [hsub, hP]
        dsimp only
        rw [← cfc_mul _ _ N hs'.continuousOn (hf k).continuousOn,
          ← cfc_mul (fun z => ((c z : ℂ) - (δ * π k : ℝ)) * (f k z : ℂ)) _ N
            (hs'.mul (hf k)).continuousOn hs'.continuousOn]
      simp_rw [this]
      rw [cfcsum (fun k z => ((c z : ℂ) - (δ * π k : ℝ)) * (f k z : ℂ) * ((c z : ℂ) - (δ * π k : ℝ))) hg, ← Algebra.algebraMap_eq_smul_one, ← cfc_const ((δ^2 : ℝ) : ℂ) N]
      refine cfc_mono (fun z hz => ?_) (continuous_finsetSum _ fun k _ => hg k).continuousOn
      have h1 : ∑ k ∈ I, f k z = 1 := by
        have := hsum (fun _ => 1) (fun _ => 1) z
        simp only [one_mul] at this
        have a := hbound z hz _ (Complex.abs_re_le_norm z)
        have b := hbound z hz _ (Complex.abs_im_le_norm z)
        rw [this, one _ a.1 a.2, one _ b.1 b.2, one_mul]
      have h2 : ∑ k ∈ I, (c z - δ * π k) ^ 2 * f k z ≤ δ ^ 2 := by
        calc _ ≤ ∑ k ∈ I, δ ^ 2 * f k z := Finset.sum_le_sum fun k _ => by
              by_cases h : f k z = 0
              · simp [h]
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hat_nonneg _) (hat_nonneg _))
              have : |c z - δ * π k| ≤ δ := by
                have e1 : c z - δ * π k = δ * (c z / δ - π k) := by field_simp
                rw [e1, abs_mul, abs_of_pos hδ]
                exact mul_le_of_le_one_right hδ.le (hsupp k z h)
              exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
          _ = δ ^ 2 := by rw [← Finset.mul_sum, h1, mul_one]
      have h3 := Complex.real_le_real.2 h2
      rw [Complex.ofReal_sum] at h3
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h3
      push_cast; ring
  have cx := coord (fun z => z.re) Complex.continuous_re Complex.abs_re_le_norm Prod.fst C hre
    (fun z hz => by
      have a := hbound z hz _ (Complex.abs_re_le_norm z)
      have b := hbound z hz _ (Complex.abs_im_le_norm z)
      have := hsum (fun a => δ * a) (fun _ => 1) z
      simp only [mul_one, one_mul, mul_assoc δ, ← Finset.mul_sum] at this ⊢
      rw [this, lin _ a.1 a.2, one _ b.1 b.2]; field_simp)
    (fun k z h => hat_ne_zero (left_ne_zero_of_mul h))
  have cy := coord (fun z => z.im) Complex.continuous_im Complex.abs_im_le_norm Prod.snd D him
    (fun z hz => by
      have a := hbound z hz _ (Complex.abs_re_le_norm z)
      have b := hbound z hz _ (Complex.abs_im_le_norm z)
      have := hsum (fun _ => 1) (fun b => δ * b) z
      simp only [one_mul, mul_assoc δ, ← Finset.mul_sum] at this ⊢
      rw [this, lin _ b.1 b.2, one _ a.1 a.2]; field_simp)
    (fun k z h => hat_ne_zero (right_ne_zero_of_mul h))
  refine ⟨I.card, fun i => P (e.symm i), fun i => δ * (e.symm i).1.1,
    fun i => δ * (e.symm i).1.2, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cfc_nonneg fun z _ => by
      exact_mod_cast mul_nonneg (hat_nonneg _) (hat_nonneg _)
  · rw [reindex P, cfcsum _ hf, ← cfc_one ℂ N]
    refine cfc_congr fun z hz => ?_
    have a := hbound z hz _ (Complex.abs_re_le_norm z)
    have b := hbound z hz _ (Complex.abs_im_le_norm z)
    have := hsum (fun _ => 1) (fun _ => 1) z
    simp only [one_mul] at this
    rw [one _ a.1 a.2, one _ b.1 b.2, one_mul] at this
    simp only [Pi.one_apply]
    exact_mod_cast this
  · rw [reindex fun k => ((δ * k.1 : ℝ) : ℂ) • P k]; exact cx.1
  · rw [reindex fun k => ((δ * k.2 : ℝ) : ℂ) • P k]; exact cy.1
  · rw [reindex fun k => (C - ((δ * k.1 : ℝ) : ℂ) • 1) * P k * (C - ((δ * k.1 : ℝ) : ℂ) • 1)]
    exact cx.2
  · rw [reindex fun k => (D - ((δ * k.2 : ℝ) : ℂ) • 1) * P k * (D - ((δ * k.2 : ℝ) : ℂ) • 1)]
    exact cy.2

/-- A positive partition of `1` in finite dimensions is a Parseval frame (ψ = √G_k b_l). -/
theorem exists_frame_of_partition [FiniteDimensional ℂ E] {n : ℕ} (G : Fin n → E →L[ℂ] E)
    (hG : ∀ k, 0 ≤ G k) (hsum : ∑ k, G k = 1) :
    ∃ ψ : Fin n × Fin (Module.finrank ℂ E) → E, IsParsevalFrame ψ ∧
      ∀ (k) (X : E →L[ℂ] E), ∑ l, ‖X (ψ (k, l))‖ ^ 2 =
        (LinearMap.trace ℂ E (X ∘L G k ∘L adjoint X : E →L[ℂ] E).toLinearMap).re := by sorry

/-- Lemma 2.1(i). -/
theorem frameError_le_intertwining [FiniteDimensional ℂ E] [CompleteSpace K]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (J : E →ₗᵢ[ℂ] K)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by sorry

end Lemma21

/-! ## 3. Block diagonal operators and Theorem 1.1(a) -/

/-- `T ⊕ S` on the Hilbert sum `H ⊕ K`. -/
def opSum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- Uniformly bounded self-adjoint pairs on finite-dimensional blocks. -/
structure BlockPair (E : ℕ → Type*) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)] where
  A : ∀ j, E j →L[ℂ] E j
  B : ∀ j, E j →L[ℂ] E j
  selfAdjoint_A : ∀ j, IsSelfAdjoint (A j)
  selfAdjoint_B : ∀ j, IsSelfAdjoint (B j)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_le : ∀ j, ‖A j + Complex.I • B j‖ ≤ bound

namespace BlockPair
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)] (P : BlockPair E)

/-- `T = ⨁ (A_j + i B_j)` on `ℓ²`-sum of the blocks. -/
def T : lp E 2 →L[ℂ] lp E 2 :=
  lp.mapCLM 2 (fun j => P.A j + Complex.I • P.B j) P.bound_nonneg P.norm_le

def totalError : ℝ≥0∞ := ∑' j, frameError (P.A j) (P.B j)

theorem isCompactOperator_T_iff :
    IsCompactOperator P.T ↔
      Tendsto (fun j => ‖P.A j + Complex.I • P.B j‖) atTop (nhds 0) := by sorry

/-- Theorem 1.1(a), lower bound. -/
theorem lower_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
    (hM : IsStarNormal M) : P.totalError ≤ hsSq (opSum P.T S - M) := by sorry

/-- Step 1 of the upper bound: an almost intertwiner with a normal operator. -/
theorem exists_intertwiner (hfin : P.totalError ≠ ⊤) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (_ : TopologicalSpace.SeparableSpace K₀)
      (J : lp E 2 →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀),
      IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L P.T) +
        hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint P.T)
        ≤ 2 * P.totalError + ε ∧
      (IsCompactOperator P.T → IsCompactOperator M₀) := by sorry

end BlockPair

/-- Step 2 of the upper bound, for an arbitrary operator: compress to `(range J)ᗮ`. -/
theorem dilation_of_intertwiner {H K₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [TopologicalSpace.SeparableSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀)
    (hF : hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) ≠ ⊤)
    (hG : hsSq (adjoint M₀ ∘L J.toContinuousLinearMap -
      J.toContinuousLinearMap ∘L adjoint T) ≠ ⊤) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧ IsAlmostNormal S ∧
      hsSq (opSum T S - M) ≤
        hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) := by sorry

section MainA
-- `Type` (universe 0) here because `dilation_of_intertwiner` is stated there; `ULift` if needed.
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)] (P : BlockPair E)

/-- `inf_{K,S,M} ‖T ⊕ S − M‖₂²`. -/
def dilationDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : TopologicalSpace.SeparableSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hsSq (opSum T S - M)

/-- (1.4) -/
theorem theorem_1_1a : P.totalError ≤ dilationDist P.T ∧ dilationDist P.T ≤ 2 * P.totalError := by
  sorry

/-- The "in particular" and "in that case" clauses. -/
theorem theorem_1_1a_iff :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
      IsStarNormal M ∧ hsSq (opSum P.T S - M) ≠ ⊤) ↔ P.totalError ≠ ⊤ := by sorry

theorem theorem_1_1a_extra (hfin : P.totalError ≠ ⊤) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
      IsStarNormal M ∧ hsSq (opSum P.T S - M) ≠ ⊤ ∧ IsAlmostNormal S ∧
      (IsCompactOperator P.T → IsCompactOperator S ∧ IsCompactOperator M) := by sorry

end MainA

/-! ## 4. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

variable {L}

def e (z : Torus L) : HL L := EuclideanSpace.single z 1

def sgn (z : Torus L) : ℂ := if z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ L / 2 then -1 else 1

variable (L)

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def U : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun z => sgn (z.1 - 1, z.2) * u (z.1 - 1, z.2)
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun c u => by ext; simp [mul_left_comm] }

/-- `V e_{p,q} = e_{p,q+1}` -/
def V : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun z => u (z.1, z.2 - 1)
      map_add' := fun u v => by ext; simp
      map_smul' := fun c u => by ext; simp }

def AL : HL L →L[ℂ] HL L := (2 : ℂ)⁻¹ • (U L + star (U L))
def BL : HL L →L[ℂ] HL L := (2 : ℂ)⁻¹ • (V L + star (V L))

theorem U_apply_e (z : Torus L) : U L (e z) = sgn z • e (z.1 + 1, z.2) := by sorry
theorem V_apply_e (z : Torus L) : V L (e z) = e (z.1, z.2 + 1) := by sorry
theorem U_mem_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := by sorry
theorem V_mem_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := by sorry

/-- Lemma 4.1 (`8 ∣ L`, `0 < L`). -/
theorem hsSq_comm_UV (h : 8 ∣ L) : hsSq (U L * V L - V L * U L) = 8 := by sorry
theorem traceNorm_comm_AB (h : 8 ∣ L) : traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := by sorry

end Torus

/-- The one-loop Poincaré inequality, stripped of the torus. -/
theorem cyclic_phase_inequality (n : ℕ) [NeZero n] (θ v : ZMod n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) :
    4 * ∑ i, ‖v i‖ ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, ‖v i - θ i * v (i - 1)‖ ^ 2 := by
  set d : ZMod n → ℂ := fun i => v i - θ i * v (i - 1) with hd
  -- going once around the loop from `i`
  have around : ∀ (i : ZMod n) (g : ZMod n → ℝ), ∑ k ∈ Finset.range n, g (i - k) = ∑ j, g j := by
    intro i g
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (i - k))]
    exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k => by
      simp only [Equiv.subLeft_apply]
      exact congrArg g (congrArg (i - ·) (ZMod.natCast_zmod_val (n := m + 1) k))
  have aroundP : ∀ i : ZMod n, ∏ k ∈ Finset.range n, θ (i - k) = -1 := by
    intro i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [← Fin.prod_univ_eq_prod_range (fun k => θ (i - k)), ← hprod]
    exact Fintype.prod_equiv (Equiv.subLeft i) _ _ fun k => by
      simp only [Equiv.subLeft_apply]
      exact congrArg θ (congrArg (i - ·) (ZMod.natCast_zmod_val (n := m + 1) k))
  have key : ∀ i, 2 * ‖v i‖ ≤ ∑ j, ‖d j‖ := by
    intro i
    set w : ℕ → ℂ := fun k => (∏ t ∈ Finset.range k, θ (i - t)) * v (i - k) with hw
    have htel : ∑ k ∈ Finset.range n, (w k - w (k + 1)) = 2 * v i := by
      rw [Finset.sum_range_sub' w]
      simp only [hw, aroundP, ZMod.natCast_self, sub_zero, Finset.range_zero,
        Finset.prod_empty, Nat.cast_zero]
      ring
    have hstep : ∀ k, ‖w k - w (k + 1)‖ = ‖d (i - k)‖ := by
      intro k
      have : w k - w (k + 1) = (∏ t ∈ Finset.range k, θ (i - t)) * d (i - k) := by
        simp only [hw, hd, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← sub_sub]
        ring
      rw [this, norm_mul, norm_prod, Finset.prod_eq_one (fun t _ => hθ _), one_mul]
    calc 2 * ‖v i‖ = ‖∑ k ∈ Finset.range n, (w k - w (k + 1))‖ := by rw [htel]; simp
      _ ≤ ∑ k ∈ Finset.range n, ‖w k - w (k + 1)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖d (i - k)‖ := Finset.sum_congr rfl fun k _ => hstep k
      _ = ∑ j, ‖d j‖ := around i fun j => ‖d j‖
  have each : ∀ i, 4 * ‖v i‖ ^ 2 ≤ (n : ℝ) * ∑ j, ‖d j‖ ^ 2 := by
    intro i
    have h1 := pow_le_pow_left₀ (by positivity) (key i) 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖d j‖)
    rw [Finset.card_univ, ZMod.card] at h2
    nlinarith
  calc 4 * ∑ i, ‖v i‖ ^ 2 = ∑ i, 4 * ‖v i‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : ZMod n, (n : ℝ) * ∑ j, ‖d j‖ ^ 2 := Finset.sum_le_sum fun i _ => each i
    _ = (n : ℝ) ^ 2 * ∑ j, ‖d j‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

/-- Length `ℓ_r` of the boundary of `[-r, r+1]²`. -/
abbrev len (r : ℕ) : ℕ := 4 * (2 * r + 1)

instance (r : ℕ) : NeZero (len r) := ⟨by unfold len; omega⟩

/-- `γ_r`, counterclockwise from `(-r,-r)`. -/
def loop (L r : ℕ) (i : ZMod (len r)) : Torus L :=
  let k : ℤ := i.val
  let s : ℤ := 2 * r + 1
  let p : ℤ × ℤ :=
    if k < s then (-r + k, -r)
    else if k < 2 * s then (r + 1, -r + (k - s))
    else if k < 3 * s then (r + 1 - (k - 2 * s), r + 1)
    else (-r, r + 1 - (k - 3 * s))
  (p.1, p.2)

theorem loop_injective {m r : ℕ} (hr : r < m) : Function.Injective (loop (8 * m) r) := by sorry

theorem loop_disjoint {m r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (Set.range (loop (8 * m) r)) (Set.range (loop (8 * m) r')) := by sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r`, as its diagonal. -/
def weight (m : ℕ) (z : Torus (8 * m)) : ℝ :=
  ∑ r ∈ Finset.range m,
    Set.indicator (Set.range (loop (8 * m) r)) (fun _ => 4 / (len r : ℝ) ^ 2) z

def WL (m : ℕ) [NeZero m] : HL (8 * m) →L[ℂ] HL (8 * m) := diagOp fun z => (weight m z : ℂ)

/-- (4.3) -/
theorem log_le_sum_weight (m : ℕ) [NeZero m] :
    Real.log (2 * m) / 2 ≤ ∑ z, weight m z := by sorry

/-- Lemma 4.2. -/
theorem weight_le (m : ℕ) [NeZero m] (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL (8 * m)) :
    ∑ z, weight m z * ‖u z‖ ^ 2 ≤
      ‖U (8 * m) u - ζ • u‖ ^ 2 + ‖V (8 * m) u - η • u‖ ^ 2 := by sorry

/-! ## 5. Logarithmic growth of the frame error -/

/-- Cut-off `(Im z − 1/2)₊`: 1-Lipschitz, replaces the paper's smooth `f`. -/
def bump (z : ℂ) : ℂ := ((max 0 (z.im - 1 / 2) : ℝ) : ℂ)

/-- `g₀ = ∫ |f|²` over the circle. -/
def g₀ : ℝ := Real.circleAverage (fun z => ‖bump z‖ ^ 2) 0 1

theorem g₀_pos : 0 < g₀ := by sorry

/-- Spectral inequality behind (5.1). -/
theorem norm_sub_bump_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (R : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζim : 0 ≤ ζ.im) (v : E) :
    haveI := FiniteDimensional.completeSpace ℂ E
    ‖R (cfc bump R v) - ζ • cfc bump R v‖ ≤
      4 * ‖((2 : ℂ)⁻¹ • (R + star R)) v - (ζ.re : ℂ) • v‖ := by sorry

/-- Schur multiplier bound in S₂; replaces the Fourier-series estimate of Step 2. -/
theorem hsSq_commutator_cfc_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (R X : E →L[ℂ] E) (f : ℂ → ℂ) (hf : LipschitzWith 1 f) :
    haveI := FiniteDimensional.completeSpace ℂ E
    IsStarNormal R → hsSq (X * cfc f R - cfc f R * X) ≤ hsSq (X * R - R * X) := by sorry

section Step3
variable (L : ℕ) [NeZero L]

/-- Low moments vanish on the diagonal. -/
theorem inner_e_U_pow (z : Torus L) (k : ℕ) (hk : 0 < k) (hkL : k < L) :
    ⟪e z, (U L ^ k) (e z)⟫_ℂ = 0 := by sorry
theorem inner_e_V_pow (z : Torus L) (k : ℕ) (hk : 0 < k) (hkL : k < L) :
    ⟪e z, (V L ^ k) (e z)⟫_ℂ = 0 := by sorry

def FL : HL L →L[ℂ] HL L := cfc bump (U L) * cfc bump (V L)

end Step3

/-- Step 3: uniform lower bound on the diagonal of `F F*`. -/
theorem eventually_le_norm_adjoint_FL :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L → ∀ z : Torus L,
      g₀ ^ 2 / 4 ≤ ‖adjoint (FL L) (e z)‖ ^ 2 := by sorry

/-- `f(U)` preserves rows and `f(V)` preserves columns. -/
theorem cfc_U_apply_eq_zero (L : ℕ) [NeZero L] (f : ℂ → ℂ) (z w : Torus L) (h : w.2 ≠ z.2) :
    cfc f (U L) (e z) w = 0 := by sorry
theorem cfc_V_apply_eq_zero (L : ℕ) [NeZero L] (f : ℂ → ℂ) (z w : Torus L) (h : w.1 ≠ z.1) :
    cfc f (V L) (e z) w = 0 := by sorry

/-- The test operator (5.2). -/
def YL (m : ℕ) [NeZero m] : HL (8 * m) →L[ℂ] HL (8 * m) :=
  let F := FL (8 * m)
  let K₁ := AL (8 * m) * cfc bump (V (8 * m)) - cfc bump (V (8 * m)) * AL (8 * m)
  let K₂ := (V (8 * m) * cfc bump (U (8 * m)) - cfc bump (U (8 * m)) * V (8 * m))
    * cfc bump (V (8 * m))
  (32 : ℂ)⁻¹ • (adjoint F * WL m * F) - adjoint K₁ * K₁ - (16 : ℂ)⁻¹ • (adjoint K₂ * K₂)

/-- (5.1) -/
theorem YL_le (m : ℕ) [NeZero m] (u : HL (8 * m)) (x y : ℝ) :
    (⟪u, YL m u⟫_ℂ).re ≤
      ‖AL (8 * m) u - (x : ℂ) • u‖ ^ 2 + ‖BL (8 * m) u - (y : ℂ) • u‖ ^ 2 := by sorry

/-- Step 2. -/
theorem hsSq_K_le (L : ℕ) [NeZero L] (h : 8 ∣ L) :
    hsSq (AL L * cfc bump (V L) - cfc bump (V L) * AL L) ≤ 8 ∧
    hsSq ((V L * cfc bump (U L) - cfc bump (U L) * V L) * cfc bump (V L)) ≤ 8 := by sorry

/-- Steps 2 and 3 combined. -/
theorem le_trace_YL : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    g₀ ^ 2 / 256 * Real.log (2 * m) - 17 / 2 ≤
      (LinearMap.trace ℂ _ (YL m : HL (8 * m) →ₗ[ℂ] HL (8 * m))).re := by sorry

/-- Proposition 5.1. -/
theorem prop_5_1 : ∃ c C₀ : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    ENNReal.ofReal (c * Real.log (8 * m) - C₀) ≤ frameError (AL (8 * m)) (BL (8 * m)) := by sorry

/-! ## 6. The compact example and Example 6.1 -/

/-- Block `j` (from 0) is the paper's block `j+1`. -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩
def lam (j : ℕ) : ℝ := (2⁻¹) ^ (j + 1)

def example_b : BlockPair (fun j => HL (Lseq j)) where
  A j := (lam j : ℂ) • AL (Lseq j)
  B j := (lam j : ℂ) • BL (Lseq j)
  selfAdjoint_A := by sorry
  selfAdjoint_B := by sorry
  bound := 2
  bound_nonneg := by norm_num
  norm_le := by sorry

/-- Used for almost normality of `T`. -/
theorem traceNorm_selfCommutator_T_le {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)] (P : BlockPair E) :
    haveI := fun j => FiniteDimensional.completeSpace ℂ (E j)
    traceNorm (star P.T * P.T - P.T * star P.T) ≤
      ∑' j, 2 * traceNorm (P.A j * P.B j - P.B j * P.A j) := by sorry

theorem example_b_compact : IsCompactOperator example_b.T := by sorry
theorem example_b_almostNormal : IsAlmostNormal example_b.T := by sorry
theorem example_b_totalError : example_b.totalError = ⊤ := by sorry

/-- Theorem 1.1(b). -/
theorem theorem_1_1b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H),
      IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → hsSq (opSum T S - M) = ⊤ := by sorry

/-- Example 6.1. -/
def σx : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0]
def σz : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]

theorem frameError_pauli : frameError σx σz = 2 := by sorry

theorem example_6_1 (l : ℕ → ℝ) (P : BlockPair (fun _ => EuclideanSpace ℂ (Fin 2)))
    (hA : ∀ j, P.A j = (l j : ℂ) • σx) (hB : ∀ j, P.B j = (l j : ℂ) • σz) :
    (P.totalError ≠ ⊤ ↔ Summable fun j => l j ^ 2) ∧
    (IsAlmostNormal P.T ↔ Summable fun j => l j ^ 2) := by sorry

end NormalDilation
