import Mathlib

open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

universe u

namespace NormalDilation

/-! # 0. Hilbert–Schmidt / trace class (not in Mathlib) -/
section Schatten
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `‖X‖₂² ∈ [0,∞]`, as a sup over finite orthonormal families (basis-free). -/
noncomputable def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, (‖X v‖₊ : ℝ≥0∞) ^ 2

def IsHS (X : E →L[ℂ] F) : Prop := hsNormSq X < ∞

/-- Trace class = product of two Hilbert–Schmidt operators. -/
def IsTraceClass (X : E →L[ℂ] E) : Prop :=
  ∃ Y Z : E →L[ℂ] E, IsHS Y ∧ IsHS Z ∧ X = Y * Z

/-- almost normal: `[T*,T] ∈ S₁`. -/
def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop :=
  IsTraceClass (star T * T - T * star T)

/-- Trace norm of an operator on a finite-dimensional space: `Tr |X|`. -/
noncomputable def traceNorm [FiniteDimensional ℂ E] (X : E →L[ℂ] E) : ℝ :=
  RCLike.re (LinearMap.trace ℂ E (CFC.abs X).toLinearMap)

-- Basic calculus of `hsNormSq` (all provable; the Hilbert-basis formula is the workhorse)
theorem hsNormSq_eq_tsum {ι : Type*} [CompleteSpace E] (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsNormSq X = ∑' i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry
theorem hsNormSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsNormSq (ContinuousLinearMap.adjoint X) = hsNormSq X := sorry
theorem hsNormSq_comp_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsNormSq (X ∘L Y) ≤ (‖X‖₊ : ℝ≥0∞) ^ 2 * hsNormSq Y := sorry
theorem hsNormSq_comp_le' (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsNormSq (X ∘L Y) ≤ (‖Y‖₊ : ℝ≥0∞) ^ 2 * hsNormSq X := sorry  -- via adjoint (complete spaces)
/-- parallelogram law in `S₂` -/
theorem hsNormSq_add_add_sub (X Y : E →L[ℂ] F) :
    hsNormSq (X + Y) + hsNormSq (X - Y) = 2 * hsNormSq X + 2 * hsNormSq Y := sorry
/-- `‖Re E‖₂² + ‖Im E‖₂² = ‖E‖₂²` -/
theorem hsNormSq_re_add_im [CompleteSpace E] (X : E →L[ℂ] E) :
    hsNormSq (realPart X : E →L[ℂ] E) + hsNormSq (imaginaryPart X : E →L[ℂ] E) = hsNormSq X := sorry
/-- splitting along an orthogonal projection `P` in the domain -/
theorem hsNormSq_split [CompleteSpace E] (X : E →L[ℂ] F) (P : E →L[ℂ] E)
    (hP : IsSelfAdjoint P) (hP2 : P * P = P) :
    hsNormSq X = hsNormSq (X ∘L P) + hsNormSq (X ∘L (1 - P)) := sorry
/-- orthogonal ranges: `∑ⱼ ‖X Jⱼ‖₂² ≤ ‖X‖₂²` for isometries `Jⱼ` with orthogonal ranges -/
theorem tsum_hsNormSq_le {ι : Type*} (J : ι → E →ₗᵢ[ℂ] F) -- here E is the block, F the big space
    (hJ : ∀ i j, i ≠ j → ∀ x y, ⟪J i x, J j y⟫_ℂ = 0) (X : F →L[ℂ] G) :
    ∑' i, hsNormSq (X ∘L (J i).toContinuousLinearMap) ≤ hsNormSq X := sorry
/-- invariance under unitary conjugation -/
theorem hsNormSq_unitary_conj [CompleteSpace E] [CompleteSpace F] (W : E ≃ₗᵢ[ℂ] F) (X : E →L[ℂ] E) :
    hsNormSq (W.toContinuousLinearEquiv.toContinuousLinearMap ∘L X ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap) = hsNormSq X := sorry
theorem IsHS.comp_isHS_left [CompleteSpace E] {X : E →L[ℂ] E} (hX : IsHS X) (Y : E →L[ℂ] E) :
    IsHS (X * Y) := sorry
end Schatten

/-! # 1. Frame error, direct sums, dilations -/
/-- diagonal operator on `ℂⁿ`-type spaces -/
noncomputable def diagCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal w)

section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- `(ψ ν)` Parseval frame (the paper's `⟨u,ψ⟩` convention is irrelevant: only `|⟨u,ψ⟩|` appears). -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- frame error `d(A,B)` (1.2), valued in `[0,∞]` so that `tsum` is always meaningful -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → H) (_ : IsParsevalFrame ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ENNReal.ofReal (∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2))

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = ENNReal.ofReal (l ^ 2) * frameError A B := sorry
/-- Example 6.1 (Pauli matrices) -/
theorem frameError_pauli :
    frameError (H := EuclideanSpace ℂ (Fin 2))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0])
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := sorry
end Frames

section DirectSums
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `T ⊕ S` on `H ⊕ K = WithLp 2 (H × K)` -/
noncomputable def dirSum (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L (T.prodMap S) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap
end DirectSums

/-- A pair `(S, M)` as in Theorem 1.1: Hilbert space `K : Type u`, bounded `S` on `K`, bounded
normal `M` on `H ⊕ K`.  (Separable `K` suffices; the infimum over all `K` equals that over
separable `K`.) -/
structure Dilation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) where
  K : Type u
  [normK : NormedAddCommGroup K]
  [innerK : InnerProductSpace ℂ K]
  [completeK : CompleteSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Dilation.normK Dilation.innerK Dilation.completeK

section
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- `‖T ⊕ S − M‖₂²` -/
noncomputable def Dilation.err {T : H →L[ℂ] H} (D : Dilation T) : ℝ≥0∞ :=
  hsNormSq (dirSum T D.S - D.M)
end

/-! # 2. Block diagonal operators -/
section BlockDiag
variable {ι : Type} [DecidableEq ι] (E : ι → Type u) [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]

/-- `T = ⨁ Xᵢ` on `ℓ²-⨁ Eᵢ`. -/
def IsBlockDiag (T : lp E 2 →L[ℂ] lp E 2) (X : ∀ i, E i →L[ℂ] E i) : Prop :=
  ∀ i (v : E i), T (lp.single 2 i v) = lp.single 2 i (X i v)

/-- existence/uniqueness of the block diagonal operator for a uniformly bounded family -/
theorem exists_blockDiag (X : ∀ i, E i →L[ℂ] E i) (hX : ∃ C, ∀ i, ‖X i‖ ≤ C) :
    ∃! T : lp E 2 →L[ℂ] lp E 2, IsBlockDiag E T X := sorry

/-- bounded block diagonal operators: `‖Xᵢ‖ ≤ ‖T‖` -/
theorem norm_block_le {T} {X : ∀ i, E i →L[ℂ] E i} (h : IsBlockDiag E T X) (i : ι) :
    ‖X i‖ ≤ ‖T‖ := sorry
/-- compact block diagonal ⇒ `‖Xᵢ‖ → 0`; conversely `‖Xᵢ‖ → 0` ⇒ compact -/
theorem tendsto_norm_of_isCompactOperator {T} {X : ∀ i, E i →L[ℂ] E i} (h : IsBlockDiag E T X)
    (hT : IsCompactOperator T) : Filter.Tendsto (fun i => ‖X i‖) Filter.cofinite (nhds 0) := sorry
theorem isCompactOperator_of_tendsto_norm {T} {X : ∀ i, E i →L[ℂ] E i} (h : IsBlockDiag E T X)
    (hX : Filter.Tendsto (fun i => ‖X i‖) Filter.cofinite (nhds 0)) : IsCompactOperator T := sorry
/-- summable trace norms ⇒ trace class (polar decomposition blockwise `Xᵢ = Yᵢ Zᵢ`,
`‖Yᵢ‖₂ ‖Zᵢ‖₂ = ‖Xᵢ‖₁`). -/
theorem isTraceClass_of_summable_traceNorm {T} {X : ∀ i, E i →L[ℂ] E i} (h : IsBlockDiag E T X)
    (hs : Summable fun i => traceNorm (X i)) : IsTraceClass T := sorry
end BlockDiag

/-! # 3. Lemma 2.1 and the spectral-theorem input -/
section Lemma21
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Standard fact (spectral theorem / Borel functional calculus for a commuting pair of bounded
self-adjoint operators), **not in Mathlib**. -/
axiom spectral_approx {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧ (∀ k l, k ≠ l → E k * E l = 0) ∧
      ∑ k, E k = 1 ∧ ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Lemma 2.1(ii) -/
theorem lemma21_ii {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      hsNormSq ((diagCLM fun ν => (x ν : ℂ)) ∘L J.toContinuousLinearMap
          - J.toContinuousLinearMap ∘L A)
      + hsNormSq ((diagCLM fun ν => (y ν : ℂ)) ∘L J.toContinuousLinearMap
          - J.toContinuousLinearMap ∘L B)
      = ENNReal.ofReal (∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)) := sorry

/-- Lemma 2.1(i), first the case of finite spectrum, then general case by `spectral_approx`. -/
theorem lemma21_i_finite_spectrum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) {m : ℕ} (E : Fin m → K →L[ℂ] K)
    (x y : Fin m → ℝ) (hE : ∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k)
    (hE' : ∀ k l, k ≠ l → E k * E l = 0) (hsum : ∑ k, E k = 1) :
    frameError A B ≤
      hsNormSq ((∑ k, (x k : ℂ) • E k) ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsNormSq ((∑ k, (y k : ℂ) • E k) ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

theorem lemma21_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry
end Lemma21

/-! # 4. Theorem 1.1(a) -/
section PartA
variable {ι : Type} [DecidableEq ι] (H : ι → Type u) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]

-- normal ⇔ real and imaginary part commute (Mathlib: `isStarNormal_iff_commute_realPart_imaginaryPart`);
-- used to write `M = C + iD`.

/-- Lower bound. -/
theorem lowerBound (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag H T fun j => A j + Complex.I • B j) (D : Dilation T) :
    ∑' j, frameError (A j) (B j) ≤ D.err := sorry

/-- Labels may be clamped to `[-‖A‖,‖A‖]` (spectral theorem in finite dimensions). -/
theorem frameError_clamped {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (A B : G →L[ℂ] G) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ (n : ℕ) (ψ : Fin n → G) (_ : IsParsevalFrame ψ) (x y : Fin n → ℝ),
      (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) ∧
      ENNReal.ofReal (∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2))
        ≤ frameError A B + ENNReal.ofReal δ := sorry

/-- Upper bound, step 1: a global isometry intertwining with a bounded normal operator. -/
theorem exists_intertwiner (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag H T fun j => A j + Complex.I • B j)
    (hsum : ∑' j, frameError (A j) (B j) < ∞) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K0 : Type u) (_ : NormedAddCommGroup K0) (_ : InnerProductSpace ℂ K0) (_ : CompleteSpace K0)
      (J : lp H 2 →ₗᵢ[ℂ] K0) (M0 : K0 →L[ℂ] K0), IsStarNormal M0 ∧
      hsNormSq (realPart M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L (realPart T : _ →L[ℂ] _))
      + hsNormSq (imaginaryPart M0 ∘L J.toContinuousLinearMap
            - J.toContinuousLinearMap ∘L (imaginaryPart T : _ →L[ℂ] _))
        ≤ ∑' j, frameError (A j) (B j) + ENNReal.ofReal δ := sorry
-- (in the proof: `M0 = ⨁ (Cⱼ + iDⱼ)` on `lp (fun j => EuclideanSpace ℂ (Fin nⱼ)) 2`; also gives
-- `‖Cⱼ+iDⱼ‖ ≤ ‖Tⱼ‖`-type bounds, so `M0` is compact when `T` is, via `isCompactOperator_of_tendsto_norm`.)

/-- Upper bound, step 2 (abstract, any Hilbert space): `K = (ran J)ᗮ`, `S = Q M0|_K`. -/
theorem dilation_of_intertwiner {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) {K0 : Type u} [NormedAddCommGroup K0]
    [InnerProductSpace ℂ K0] [CompleteSpace K0] (J : H →ₗᵢ[ℂ] K0) (M0 : K0 →L[ℂ] K0)
    [IsStarNormal M0] :
    ∃ D : Dilation T,
      D.err ≤ hsNormSq (M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
            + hsNormSq (star M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      -- extra properties
      (IsHS (M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) →
        IsHS (star M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) →
        IsAlmostNormal D.S) ∧
      (IsCompactOperator M0 → IsCompactOperator D.S ∧ IsCompactOperator D.M) := sorry

theorem thm_1_1_a (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag H T fun j => A j + Complex.I • B j) :
    ∑' j, frameError (A j) (B j) ≤ ⨅ D : Dilation T, D.err ∧
    ⨅ D : Dilation T, D.err ≤ 2 * ∑' j, frameError (A j) (B j) := sorry

theorem thm_1_1_a_iff (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag H T fun j => A j + Complex.I • B j) :
    (∃ D : Dilation T, IsHS (dirSum T D.S - D.M)) ↔ ∑' j, frameError (A j) (B j) < ∞ := sorry

theorem thm_1_1_a_extra (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag H T fun j => A j + Complex.I • B j)
    (hsum : ∑' j, frameError (A j) (B j) < ∞) :
    ∃ D : Dilation T, IsHS (dirSum T D.S - D.M) ∧ IsAlmostNormal D.S ∧
      (IsCompactOperator T → IsCompactOperator D.S ∧ IsCompactOperator D.M) := sorry
end PartA

/-! # 5. Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]

abbrev HL := EuclideanSpace ℂ (ZMod L × ZMod L)

/-- the sign `s(p,q)` -/
def sgn (p q : ZMod L) : ℝ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
noncomputable def Ush : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := ZMod L × ZMod L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn L b.1 b.2 : ℂ) else 0)
/-- `V e_{p,q} = e_{p,q+1}` -/
noncomputable def Vsh : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := ZMod L × ZMod L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0)

noncomputable def AL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (Ush L + star (Ush L))
noncomputable def BL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (Vsh L + star (Vsh L))

theorem Ush_single (p q : ZMod L) :
    Ush L (EuclideanSpace.single (p, q) 1) = (sgn L p q : ℂ) • EuclideanSpace.single (p + 1, q) 1 := sorry
theorem Vsh_single (p q : ZMod L) :
    Vsh L (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry
theorem Ush_unitary : Ush L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vsh_unitary : Vsh L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
theorem BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry
theorem norm_AL_le : ‖AL L‖ ≤ 1 := sorry
theorem norm_BL_le : ‖BL L‖ ≤ 1 := sorry

/-- Lemma 4.1 (for `8 ∣ L`). -/
theorem lemma41 (hL : 8 ∣ L) :
    hsNormSq (Ush L * Vsh L - Vsh L * Ush L) = 8 ∧ traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- the loop `γ_r ⊂ ℤ²`: boundary of the lattice square `[-r, r+1]²`; `|γ_r| = 4(2r+1)` -/
def loopZ (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) (r + 1) ×ˢ Finset.Icc (-(r : ℤ)) (r + 1)).filter fun a =>
    a.1 = -(r : ℤ) ∨ a.1 = r + 1 ∨ a.2 = -(r : ℤ) ∨ a.2 = r + 1
/-- its image on the torus -/
def loop (r : ℕ) : Finset (ZMod L × ZMod L) := (loopZ r).image fun a => ((a.1 : ZMod L), (a.2 : ZMod L))

theorem card_loopZ (r : ℕ) : (loopZ r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (m : ℕ) (hL : L = 8 * m) {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry
theorem card_loop (m : ℕ) (hL : L = 8 * m) {r : ℕ} (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` (diagonal, nonnegative) -/
noncomputable def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := ZMod L × ZMod L) (𝕜 := ℂ) <|
    Matrix.diagonal fun v => ∑ r ∈ Finset.range m,
      if v ∈ loop L r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2 else 0

theorem WL_nonneg (m : ℕ) : 0 ≤ WL L m := sorry
/-- (4.3) -/
theorem trace_WL (m : ℕ) (hL : L = 8 * m) :
    (1 / 2) * Real.log (2 * m + 1) ≤ RCLike.re (LinearMap.trace ℂ _ (WL L m).toLinearMap) := sorry

/-- Lemma 4.2 -/
theorem lemma42 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    RCLike.re ⟪u, WL L m u⟫_ℂ ≤ ‖(Ush L - ζ • 1) u‖ ^ 2 + ‖(Vsh L - η • 1) u‖ ^ 2 := sorry
-- proof pieces: `edge_phase_product : θ₁⋯θ_ℓ = -1` (holonomy of γ_r), then
-- `‖v‖ ≤ (ℓ/2)‖(I-R)v‖` from `R^ℓ = -I` (elementary), and edge-disjointness of the loops.
end Torus

/-! # 6. Logarithmic growth of the frame error -/
section Growth
open Complex

/-- Standard fact (smooth bump with absolutely summable `k·ĉ_k`; Fourier coefficients of a `C^∞`
function on the circle decay rapidly) — can probably be derived from Mathlib's `ContDiffBump` and
`fourierCoeff` API, otherwise taken as an axiom. -/
axiom exists_bump :
  ∃ c : ℤ → ℂ, Summable (fun k : ℤ => (|(k : ℝ)|) * ‖c k‖) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      (∑' k : ℤ, c k * z ^ k).im = 0 ∧ 0 ≤ (∑' k : ℤ, c k * z ^ k).re ∧
        (∑' k : ℤ, c k * z ^ k).re ≤ 1 ∧ (z.im < 1 / 2 → ∑' k : ℤ, c k * z ^ k = 0)) ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∑' k : ℤ, c k * z ^ k ≠ 0

/-- cfc-domination: if `|g| ≤ C|h|` on the spectrum of a normal `N` then `‖g(N)v‖ ≤ C‖h(N)v‖`.
Proof: `cfc_mono` on `|g|² ≤ C²|h|²`, and `‖g(N)v‖² = ⟨cfc |g|² v, v⟩`. -/
theorem norm_cfc_le_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : E →L[ℂ] E) [IsStarNormal N] (g h : ℂ → ℂ) (hg : ContinuousOn g (spectrum ℂ N))
    (hh : ContinuousOn h (spectrum ℂ N)) (C : ℝ) (hC : ∀ z ∈ spectrum ℂ N, ‖g z‖ ≤ C * ‖h z‖)
    (v : E) : ‖cfc g N v‖ ≤ C * ‖cfc h N v‖ := sorry

/-- `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for `f = ∑ c_k z^k`, `R` unitary, `N_f = ∑ |k||c_k|`. -/
theorem hsNormSq_commutator_series_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (c : ℤ → ℂ) (hc : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    (R : unitary (E →L[ℂ] E)) (X : E →L[ℂ] E) :
    hsNormSq (X * (∑' k : ℤ, c k • ((R ^ k : unitary _) : E →L[ℂ] E))
              - (∑' k : ℤ, c k • ((R ^ k : unitary _) : E →L[ℂ] E)) * X)
      ≤ ENNReal.ofReal ((∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2) * hsNormSq (X * (R : E →L[ℂ] E) - (R : E →L[ℂ] E) * X) := sorry

/-- Step 1: test operators.  If `Y` is self-adjoint with `⟨Yu,u⟩ ≤ ‖(A-x)u‖²+‖(B-y)u‖²` for all
`u, x, y` then `Tr Y ≤ d(A,B)`. -/
theorem frameError_ge_trace {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (A B Y : G →L[ℂ] G) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : G) (x y : ℝ), RCLike.re ⟪u, Y u⟫_ℂ ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    ENNReal.ofReal (RCLike.re (LinearMap.trace ℂ G Y.toLinearMap)) ≤ frameError A B := sorry

/-- Proposition 5.1 -/
theorem prop51 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    ENNReal.ofReal (c * Real.log L - C₀) ≤ frameError (AL L) (BL L) := sorry
/- Proof outline (in separate lemmas, with `f = ∑ c_k z^k` from `exists_bump`, `F = f(U) f(V)`):
 * `testOperator L m : HL L →L[ℂ] HL L := (1/32) F* W F - K₁* K₁ - (1/16) K₂* K₂`
 * `testOperator_spec : ⟨Yu,u⟩ ≤ ‖(AL-x)u‖²+‖(BL-y)u‖²`   (cfc domination + lemma42 + commutators)
 * `hsNormSq K₁ ≤ 8 N_f²`, `hsNormSq K₂ ≤ 8 N_f²`        (hsNormSq_commutator_series_le, lemma41)
 * `diag_lower_bound : L ≥ L₀ → ∀ p q, g₀²/4 ≤ ‖F† e_{p,q}‖²`  (U^L e_{p,q} = ±e_{p,q}, row/column orthogonality)
 * `trace_testOperator ≥ (g₀²/256) log(L/4) - 17/2 N_f²`. -/
end Growth

/-! # 7. Theorem 1.1(b) -/
section PartB

/-- `L_j = 8 · 2^(8^j)` -/
def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by unfold Lj; positivity⟩
/-- `λ_j = 2^{-j}` -/
noncomputable def lam (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

/-- blocks `λ_j (A_{L_j} + i B_{L_j})` on `ℓ²-⨁ HL (L_j)` -/
noncomputable def blocks (j : ℕ) : HL (Lj j) →L[ℂ] HL (Lj j) :=
  (lam j : ℂ) • (AL (Lj j) + Complex.I • BL (Lj j))

theorem thm_1_1_b :
    ∃ T : lp (fun j => HL (Lj j)) 2 →L[ℂ] lp (fun j => HL (Lj j)) 2,
      IsBlockDiag (fun j => HL (Lj j)) T blocks ∧ IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ D : Dilation.{0} T, ¬ IsHS (dirSum T D.S - D.M) := sorry
/- Proof: `exists_blockDiag` (‖blocks j‖ ≤ 2 λ_j); compact by `isCompactOperator_of_tendsto_norm`;
   `[T*,T] = ⊕ λ_j² · 2i [A,B]` (1.1) and `traceNorm ≤ 8 · 4^{-j}`, then
   `isTraceClass_of_summable_traceNorm`; `frameError_smul` + `prop51` give
   `d(blocks j) ≥ ofReal (c 2^j log 2 - 4^{-j} C₀) → ∞`, so `∑' = ∞`, and by `thm_1_1_a_iff`
   no `D` with `IsHS`. -/
end PartB

end NormalDilation
