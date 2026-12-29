import Mathlib

/-!
# Plan: Hilbert–Schmidt normal dilations of block diagonal operators (Theorem 1.1)

Everything is stated with `sorry`; the file type-checks.  `axiom`s are used only for standard
facts on Schatten ideals (not in Mathlib) and for one standard Fourier-analysis fact.
-/

open scoped InnerProductSpace ENNReal NNReal
noncomputable section
namespace Voiculescu

/-! ## §0  Schatten classes (not in Mathlib): definitions -/

section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` ∈ [0,∞], basis free: sup over finite orthonormal families of `∑ ‖X eᵢ‖²`. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, (‖X (e i)‖₊ : ℝ≥0∞) ^ 2

/-- `‖X‖₁ ∈ [0,∞]`: sup over pairs of finite orthonormal families of `∑ |⟨X eᵢ, fᵢ⟩|`. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, (‖inner ℂ (f i) (X (e i))‖₊ : ℝ≥0∞)

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞
/-- almost normal: `[T*,T] ∈ S₁` -/
def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop := IsTraceClass ⁅star T, T⁆

/-! ### Easy lemmas, provable from the definitions -/

/-- For a finite orthonormal basis `hsSq` is the usual sum (extend a finite orthonormal family
to an ONB: `Orthonormal.exists_orthonormalBasis_extension`). -/
lemma hsSq_eq_sum [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (X : E →L[ℂ] F) : hsSq X = ∑ i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry

lemma traceNorm_rankOne_le (a : F) (b : E) :
    traceNorm (InnerProductSpace.rankOne ℂ a b : E →L[ℂ] F) ≤ ‖a‖₊ * ‖b‖₊ := sorry

lemma hsSq_neg (X : E →L[ℂ] F) : hsSq (-X) = hsSq X := sorry
lemma hsSq_smul (c : ℂ) (X : E →L[ℂ] F) : hsSq (c • X) = (‖c‖₊ : ℝ≥0∞) ^ 2 * hsSq X := sorry
lemma traceNorm_smul (c : ℂ) (X : E →L[ℂ] F) : traceNorm (c • X) = ‖c‖₊ * traceNorm X := sorry
lemma hsSq_isometry_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : E →L[ℂ] F) (J : G →ₗᵢ[ℂ] E) : hsSq (X.comp J.toContinuousLinearMap) ≤ hsSq X := sorry

/-! ### Standard facts on Schatten ideals (axioms: textbook, e.g. Simon, *Trace ideals*) -/

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

axiom hsSq_adjoint (X : E →L[ℂ] F) : hsSq (ContinuousLinearMap.adjoint X) = hsSq X
axiom hsSq_parallelogram (X Y : E →L[ℂ] F) :
  hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y
axiom hsSq_comp_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) : hsSq (X ∘L Y) ≤ (‖X‖₊ : ℝ≥0∞) ^ 2 * hsSq Y
/-- Bessel-type inequality: orthogonal ranges. -/
axiom hsSq_tsum_le {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℂ (V i)] (J : ∀ i, V i →ₗᵢ[ℂ] E)
  (hJ : ∀ i k, i ≠ k → ∀ u v, inner ℂ (J i u) (J k v) = 0) (X : E →L[ℂ] F) :
  ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X
axiom traceNorm_add_le (X Y : E →L[ℂ] F) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y
axiom traceNorm_comp_le (A : F →L[ℂ] G) (X : E →L[ℂ] F) :
  traceNorm (A ∘L X) ≤ ‖A‖₊ * traceNorm X
/-- `‖XY‖₁ ≤ ‖X‖₂‖Y‖₂` squared. -/
axiom traceNorm_comp_sq_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
  traceNorm (X ∘L Y) ^ 2 ≤ hsSq X * hsSq Y
axiom traceNorm_adjoint (X : E →L[ℂ] F) : traceNorm (ContinuousLinearMap.adjoint X) = traceNorm X
end Schatten

/-! ## §1  Frame error, block diagonal operators, the dilation distance -/

section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval frame: `∑ |⟨u,ψ_ν⟩|² = ‖u‖²` -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖inner ℂ u (ψ ν)‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error `d(A,B)` (1.2), valued in `[0,∞]`. -/
def frameError (A B : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → H) (_ : IsParseval ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
                          ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2))

/-- (1.3) -/
lemma frameError_smul (c : ℝ) (A B : H →L[ℂ] H) :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = ENNReal.ofReal (c ^ 2) * frameError A B := sorry

lemma frameError_le_sum_basis [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) :
    frameError A B < ∞ := sorry

end Frames

section Blocks
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, CompleteSpace (H j)]

/-- `T = ⨁ⱼ X j` on the Hilbert sum `ℓ²(H)`; boundedness of `T` is encoded by `T` existing. -/
def IsBlockDiag (T : lp H 2 →L[ℂ] lp H 2) (X : ∀ j, H j →L[ℂ] H j) : Prop :=
  ∀ (x : lp H 2) (j : ℕ), T x j = X j (x j)

/-- boundedly-normed families give a block diagonal operator -/
lemma exists_blockDiag (X : ∀ j, H j →L[ℂ] H j) (C : ℝ) (hC : ∀ j, ‖X j‖ ≤ C) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockDiag T X := sorry
/-- if `‖X j‖ → 0` the sum is compact (norm limit of finite-rank truncations) -/
lemma isCompactOperator_blockDiag (T : lp H 2 →L[ℂ] lp H 2) (X : ∀ j, H j →L[ℂ] H j)
    (hT : IsBlockDiag T X) (h0 : Filter.Tendsto (fun j => ‖X j‖) Filter.atTop (nhds 0)) :
    IsCompactOperator T := sorry
/-- `‖⨁ Xⱼ‖₁ ≤ ∑ ‖Xⱼ‖₁` (axiom-level standard fact; or prove from the definition of `traceNorm`) -/
axiom traceNorm_blockDiag_le (T : lp H 2 →L[ℂ] lp H 2) (X : ∀ j, H j →L[ℂ] H j)
    (hT : IsBlockDiag T X) : traceNorm T ≤ ∑' j, traceNorm (X j)

instance : TopologicalSpace.SeparableSpace (lp H 2) := sorry  -- countable Hilbert sum of f.d. spaces
 
/-- the inclusion of the `j`-th block -/
def blockIncl (j : ℕ) : H j →ₗᵢ[ℂ] lp H 2 :=
  { lp.singleContinuousLinearMap ℂ H 2 j with norm_map' := sorry }

/-- direct sum of two operators on the `ℓ²`-sum `E ⊕₂ K` -/
def dsum {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : E →L[ℂ] E) (S : K →L[ℂ] K) :
    WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ E K).toContinuousLinearMap

/-- `inf_{S,M} ‖T ⊕ S − M‖₂²` of (1.4); `K` ranges over separable Hilbert spaces. -/
def dilationDist (T : lp H 2 →L[ℂ] lp H 2) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
    (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) (_ : IsStarNormal M),
    hsSq (dsum T S - M)

end Blocks

/-! ## §2  Lemma 2.1 -/

section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Diagonal operator on `ℂⁿ` with real labels -/
def diagCLM {n : ℕ} (x : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))

/-- Frame ↦ isometry `J u = (⟨u,ψ_ν⟩)_ν` -/
def frameIso {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  { toFun := fun u => WithLp.toLp 2 (fun ν => inner ℂ (ψ ν) u)
    map_add' := sorry
    map_smul' := sorry
    norm_map' := sorry }

/-- Lemma 2.1 (ii) -/
lemma lemma21_ii (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    hsSq (diagCLM x ∘L (frameIso ψ hψ).toContinuousLinearMap
            - (frameIso ψ hψ).toContinuousLinearMap ∘L A)
    + hsSq (diagCLM y ∘L (frameIso ψ hψ).toContinuousLinearMap
            - (frameIso ψ hψ).toContinuousLinearMap ∘L B)
    = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
                          ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)) := sorry

/-- Lemma 2.1 (i).  NB: Mathlib has no joint spectral measure; the finite Borel partition of the
paper is replaced by a continuous partition of unity `∑ χ_k = 1` on the compact spectrum of
`N = C + iD` subordinate to `δ`-balls, with `R_k = cfc (√χ_k) N` (see plan). -/
lemma lemma21_i (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
                    + hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Step used in (i): finite partition of unity `∑ R_k² = 1` with `R_k(C-x_k) = Z_k R_k`, `‖Z_k‖ ≤ δ`
(for `R_k = cfc √χ_k N` one takes `Z_k = cfc (Re z - x_k) N`, norm ≤ δ on `supp χ_k`). -/
lemma lemma21_i_discrete (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) {ι : Type*} [Fintype ι]
    (R : ι → (K →L[ℂ] K)) (hR : ∀ k, IsSelfAdjoint (R k)) (hsum : ∑ k, R k * R k = 1)
    (x y : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (C D : K →L[ℂ] K)
    (hRC : ∀ k, ∃ Z : K →L[ℂ] K, ‖Z‖ ≤ δ ∧ R k * (C - (x k : ℂ) • 1) = Z * R k)
    (hRD : ∀ k, ∃ Z : K →L[ℂ] K, ‖Z‖ ≤ δ ∧ R k * (D - (y k : ℂ) • 1) = Z * R k) :
    (frameError A B).toReal.sqrt ≤
      (hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)).toReal.sqrt
      + 2 * δ * (Module.finrank ℂ H : ℝ).sqrt := sorry
end Lemma21

/-! ## §3  Theorem 1.1(a) -/

section PartA
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, FiniteDimensional ℂ (H j)]

/-- Lower bound (first half of (1.4)): for every `S`, `M`. -/
theorem lower_bound (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) [IsStarNormal M] :
    ∑' j, frameError (A j) (B j) ≤ hsSq (dsum T S - M) := sorry

/-- `Re E, Im E` in HS: `‖Re E‖₂² + ‖Im E‖₂² = ‖E‖₂²` (from parallelogram + adjoint). -/
lemma hsSq_realPart_add_imaginaryPart {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (E : G →L[ℂ] G) :
    hsSq (realPart E : G →L[ℂ] G) + hsSq (imaginaryPart E : G →L[ℂ] G) = hsSq E := sorry

/-- Abstract step of the upper bound.  Given an isometry `J : H → K₀` and a normal `M₀` on `K₀`
produce `K = (ran J)ᗮ`, `S = Q M₀|_K`, `M = W* M₀ W` with `W (u,v) = J u + v`. -/
def complementCompression {E K₀ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (J : E →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) :
    (LinearMap.range J.toLinearMap)ᗮ →L[ℂ] (LinearMap.range J.toLinearMap)ᗮ := sorry
  -- = Q ∘ M₀ ∘ subtype, with Q = orthogonal projection onto (ran J)ᗮ  (need `CompleteSpace (range J)`)

theorem exists_dilation_of_intertwiner {E K₀ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (T : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) [IsStarNormal M₀] :
    ∃ M : WithLp 2 (E × (LinearMap.range J.toLinearMap)ᗮ) →L[ℂ]
        WithLp 2 (E × (LinearMap.range J.toLinearMap)ᗮ),
      IsStarNormal M ∧
      hsSq (dsum T (complementCompression J M₀) - M) ≤
        hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      ((hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) < ∞ ∧
        hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) < ∞) →
        IsAlmostNormal (complementCompression J M₀)) ∧
      (IsCompactOperator M₀ → IsCompactOperator (complementCompression J M₀) ∧ IsCompactOperator M)
      := sorry

/-- Near-optimal frames, glued: `J = ⨁ Jⱼ : H → ⨁ ℂ^{nⱼ}`, `M₀ = ⨁ (Cⱼ + i Dⱼ)` with
`∑ εⱼ ≤ ∑ d + δ`.  Gives the data fed into `exists_dilation_of_intertwiner`. -/
theorem exists_global_intertwiner (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    (hsum : ∑' j, frameError (A j) (B j) < ∞) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (_ : TopologicalSpace.SeparableSpace K₀) (J : lp H 2 →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀),
      IsStarNormal M₀ ∧
      (hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T)
        ≤ 2 * ∑' j, frameError (A j) (B j) + 2 * ENNReal.ofReal δ) ∧
      (IsCompactOperator T → IsCompactOperator M₀) := sorry

/-- **Theorem 1.1(a)**, the two-sided estimate (1.4). -/
theorem thm_a_estimate (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j)) :
    ∑' j, frameError (A j) (B j) ≤ dilationDist T ∧
    dilationDist T ≤ 2 * ∑' j, frameError (A j) (B j) := sorry

/-- Theorem 1.1(a), the "in particular" and the additional properties. -/
theorem thm_a_iff (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j)) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) (_ : IsStarNormal M),
        IsHS (dsum T S - M)) ↔ ∑' j, frameError (A j) (B j) < ∞ := sorry

theorem thm_a_extra (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    (h : ∑' j, frameError (A j) (B j) < ∞) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) (_ : IsStarNormal M),
        IsHS (dsum T S - M) ∧ IsAlmostNormal S ∧
        (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
end PartA

/-! ## §4  Signed shifts on the torus -/

section Torus
variable (m : ℕ) [NeZero m]

abbrev Torus := ZMod (8 * m) × ZMod (8 * m)
abbrev HL := EuclideanSpace ℂ (Torus m)

/-- the sign `s(p,q)`; here `L/2 = 4m` -/
def sgn (a : Torus m) : ℝ := if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ 4 * m then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a matrix -/
def Umat : Matrix (Torus m) (Torus m) ℂ := fun a b => if a = (b.1 + 1, b.2) then (sgn m b : ℂ) else 0
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vmat : Matrix (Torus m) (Torus m) ℂ := fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def U : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Umat m)
def V : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Vmat m)
def AL : HL m →L[ℂ] HL m := (realPart (U m) : HL m →L[ℂ] HL m)
def BL : HL m →L[ℂ] HL m := (realPart (V m) : HL m →L[ℂ] HL m)

lemma U_apply_single (p q : ZMod (8 * m)) :
    U m (EuclideanSpace.single (p, q) 1) = (sgn m (p, q) : ℂ) • EuclideanSpace.single (p + 1, q) 1 := sorry
lemma V_apply_single (p q : ZMod (8 * m)) :
    V m (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry
lemma U_unitary : U m ∈ unitary (HL m →L[ℂ] HL m) := sorry
lemma V_unitary : V m ∈ unitary (HL m →L[ℂ] HL m) := sorry
lemma AL_selfAdjoint : IsSelfAdjoint (AL m) := sorry
lemma BL_selfAdjoint : IsSelfAdjoint (BL m) := sorry
lemma norm_AL_le : ‖AL m‖ ≤ 1 := sorry
lemma norm_BL_le : ‖BL m‖ ≤ 1 := sorry

/-- Lemma 4.1 -/
lemma hsSq_commutator_UV : hsSq ⁅U m, V m⁆ = 8 := sorry
lemma traceNorm_commutator_AB : traceNorm ⁅AL m, BL m⁆ ≤ 4 := sorry

/-- lattice boundary of `[-r, r+1]²` and its image on the torus; `γ_r`. -/
def latticeBdry (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(r : ℤ)) (r + 1)) ×ˢ (Finset.Icc (-(r : ℤ)) (r + 1))).filter
    fun a => a.1 = -r ∨ a.1 = r + 1 ∨ a.2 = -r ∨ a.2 = r + 1
def loop (r : ℕ) : Finset (Torus m) :=
  (latticeBdry r).image fun a => ((a.1 : ZMod (8 * m)), (a.2 : ZMod (8 * m)))

lemma card_loop {r : ℕ} (hr : r < m) : (loop m r).card = 4 * (2 * r + 1) := sorry
lemma loop_disjoint {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop m r) (loop m s) := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` (diagonal) -/
def WL : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ)
    (Matrix.diagonal fun a => ((∑ r ∈ Finset.range m,
      if a ∈ loop m r then 4 / ((4 * (2 * r + 1) : ℕ) : ℝ) ^ 2 else 0 : ℝ) : ℂ))

lemma WL_nonneg : 0 ≤ WL m := sorry
/-- (4.3) -/
lemma trace_WL_ge : (1 / 2 : ℝ) * Real.log (8 * m / 4) ≤ (LinearMap.trace ℂ (HL m) (WL m)).re := sorry

/-- Lemma 4.2 -/
lemma lemma42 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (inner ℂ u (WL m u)).re ≤ ‖(U m - ζ • 1) u‖ ^ 2 + ‖(V m - η • 1) u‖ ^ 2 := sorry
-- sub-lemmas: (a) edge-form identity (4.4); (b) holonomy of γ_r is −1; (c) `ℓ‖(1-R)v‖ ≥ 2‖v‖`.

/-! ## §5  Logarithmic growth of the frame error -/

/-- Test function data: `f(z) = ∑ c_k z^k` real, `0 ≤ f ≤ 1` on `𝕋`, supported in `Im z ≥ 1/2`,
`≢ 0`, with `N_f = ∑ |k||c_k| < ∞`. -/
structure TestFn where
  c : ℤ → ℂ
  summable : Summable fun k : ℤ => (1 + |(k : ℝ)|) * ‖c k‖
  ne_zero : ∃ k, c k ≠ 0
  real_in_unit : ∀ z : ℂ, ‖z‖ = 1 → (∑' k : ℤ, c k * z ^ k).im = 0 ∧
      0 ≤ (∑' k : ℤ, c k * z ^ k).re ∧ (∑' k : ℤ, c k * z ^ k).re ≤ 1
  support : ∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → ∑' k : ℤ, c k * z ^ k = 0

def TestFn.eval (f : TestFn) (z : ℂ) : ℂ := ∑' k : ℤ, f.c k * z ^ k
def TestFn.N (f : TestFn) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖f.c k‖
/-- `g₀ = ∑ |c_k|² = ∫|f|²` -/
def TestFn.g0 (f : TestFn) : ℝ := ∑' k : ℤ, ‖f.c k‖ ^ 2
lemma TestFn.g0_pos (f : TestFn) : 0 < f.g0 := sorry

/-- `f(R)` through the continuous functional calculus -/
def TestFn.op (f : TestFn) {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (R : G →L[ℂ] G) : G →L[ℂ] G := cfc f.eval R

/-- Existence of a smooth bump on the circle with absolutely summable `∑|k||c_k|`
(standard: `Real.smoothTransition`/`ContDiffBump` + decay of Fourier coefficients of `C²`
functions, cf. `fourierCoeffOn_of_hasDerivAt`).  Could be proved; otherwise kept as axiom. -/
axiom exists_testFn : Nonempty TestFn

/-- `f.op R` agrees with `∑ c_k R^k` for unitary `R`. -/
lemma TestFn.op_eq_tsum (f : TestFn) {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (R : unitary (G →L[ℂ] G)) :
    f.op (R : G →L[ℂ] G) = ∑' k : ℤ, f.c k • ((R ^ k : unitary (G →L[ℂ] G)) : G →L[ℂ] G) := sorry

/-- Step 1: the test-operator principle, general finite-dimensional `A,B`. -/
lemma frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) (hY : IsSelfAdjoint Y)
    (hY' : ∀ (u : H) (x y : ℝ), (inner ℂ u (Y u)).re ≤
      ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ H Y).re ≤ frameError A B := sorry
-- (the clamping `x ↦ x'` of the paper is done inside the proof of `YL_spec` below instead:)

variable (f : TestFn)
def Fop : HL m →L[ℂ] HL m := f.op (U m) * f.op (V m)
def K1 : HL m →L[ℂ] HL m := ⁅AL m, f.op (V m)⁆
def K2 : HL m →L[ℂ] HL m := ⁅V m, f.op (U m)⁆ * f.op (V m)
def YL : HL m →L[ℂ] HL m :=
  (1 / 32 : ℂ) • (star (Fop m f) * WL m * Fop m f) - star (K1 m f) * K1 m f
    - (1 / 16 : ℂ) • (star (K2 m f) * K2 m f)

/-- (5.1) for `YL`, all real `x, y` (including the clamping argument and the spectral estimates
`‖(U-ζ) f(U) v‖ ≤ 4 ‖(AL-x) v‖` via `cfc_mono`). -/
lemma YL_spec (u : HL m) (x y : ℝ) :
    (inner ℂ u (YL m f u)).re ≤ ‖(AL m - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL m - (y : ℂ) • 1) u‖ ^ 2 := sorry
lemma YL_selfAdjoint : IsSelfAdjoint (YL m f) := sorry

/-- Step 2: for unitary `R`, `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`. -/
lemma hsSq_comm_fop_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (R : unitary (G →L[ℂ] G)) (X : G →L[ℂ] G) :
    hsSq ⁅X, f.op (R : G →L[ℂ] G)⁆ ≤ ENNReal.ofReal (f.N ^ 2) * hsSq ⁅X, (R : G →L[ℂ] G)⁆ := sorry
lemma hsSq_K1_le : hsSq (K1 m f) ≤ ENNReal.ofReal (8 * f.N ^ 2) := sorry
lemma hsSq_K2_le : hsSq (K2 m f) ≤ ENNReal.ofReal (8 * f.N ^ 2) := sorry

/-- Step 3: diagonal of `F F*`; `τ_L → 0`. -/
lemma exists_L0 : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ a : Torus m,
    f.g0 ^ 2 / 4 ≤ ‖star (Fop m f) (EuclideanSpace.single a 1)‖ ^ 2 := sorry

/-- Proposition 5.1 (precise form). -/
lemma trace_YL_ge : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    f.g0 ^ 2 / 256 * Real.log (8 * m / 4) - 17 / 2 * f.N ^ 2 ≤ (LinearMap.trace ℂ (HL m) (YL m f)).re := sorry

theorem prop51 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ (frameError (AL m) (BL m)).toReal := sorry
end Torus

/-! ## §6  Theorem 1.1(b) -/

section PartB
/-- block sizes `L_j = 8 m_j`, `m_j = 2^(8^j)` -/
def mseq (j : ℕ) : ℕ := 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (mseq j) := ⟨by unfold mseq; positivity⟩

abbrev Hb (j : ℕ) : Type := HL (mseq j)
def lam (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))

lemma commutator_star_add_I_smul {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (A B : G →L[ℂ] G) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ⁅star (A + Complex.I • B), A + Complex.I • B⁆ = (2 * Complex.I) • ⁅A, B⁆ := sorry

/-- blocks `λ_j (A_{L_j} + i B_{L_j})` -/
def blockT (j : ℕ) : Hb j →L[ℂ] Hb j := (lam j : ℂ) • (AL (mseq j) + Complex.I • BL (mseq j))

lemma frameError_blocks_not_summable :
    ∑' j, frameError ((lam j : ℂ) • AL (mseq j)) ((lam j : ℂ) • BL (mseq j)) = ∞ := sorry
-- from `frameError_smul`, `prop51`, and `4^{-j}(c·log(8·2^{8^j}) - C₀) ≥ c 2^j log 2 - 4^{-j}C₀ → ∞`.

/-- **Theorem 1.1(b)** -/
theorem thm_b :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (T : E →L[ℂ] E),
      IsCompactOperator T ∧ IsTraceClass ⁅star T, T⁆ ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)), IsStarNormal M →
          ¬ IsHS (dsum T S - M) := sorry

/-- Example 6.1 -/
def pauliA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
lemma frameError_pauli :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliA)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliB) = 2 := sorry
end PartB

end Voiculescu
