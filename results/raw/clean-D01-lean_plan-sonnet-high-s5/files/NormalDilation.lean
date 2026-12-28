import Mathlib

/-!
# Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class

Formalisation plan (statements only; every `sorry` is a result proved in the paper or an
elementary lemma, every `axiom` is a standard result that is not in Mathlib).

Convention.  Mathlib's `⟪x, y⟫_ℂ` is *conjugate-linear in the first variable* (the paper is
linear in the first).  Only norms / real parts of such pairings occur, so nothing changes, but
one must be careful when copying formulas.
-/

open scoped ENNReal InnerProductSpace ComplexConjugate
open Complex

noncomputable section

namespace NormalDilation

/-! ## 0. Schatten classes `S₁`, `S₂` (absent from Mathlib) -/

section Schatten

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `‖E‖₂²` (in `[0,∞]`), defined basis-free as the supremum of `∑ ‖E v‖²` over finite
orthonormal families `(eᵢ)`. -/
def hsSq (E : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ENNReal.ofReal (‖E (e i)‖ ^ 2)

/-- `E ∈ S₂`. -/
def IsHS (E : H →L[ℂ] K) : Prop := hsSq E < ∞

/-- `‖X‖₁` (in `[0,∞]`): supremum of `|∑ᵢ ⟨X eᵢ, fᵢ⟩|` over finite orthonormal families
`(eᵢ)` in `H` and `(fᵢ)` in `K` of equal length. -/
def traceNorm (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal ‖∑ i, ⟪f i, X (e i)⟫_ℂ‖

/-- `X ∈ S₁`. -/
def IsTraceClass (X : H →L[ℂ] K) : Prop := traceNorm X < ∞

end Schatten

/-! ## 1. Frame error -/

section FrameError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- `(ψ ν)` is a Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The set of admissible values in (1.2). -/
def frameCosts (A B : H →L[ℂ] H) : Set ℝ :=
  {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)}

/-- The frame error `d(A,B)` of (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ := sInf (frameCosts A B)

/-- (sanity) the infimum is over a non-empty set (orthonormal bases are Parseval frames);
it is bounded below by `0`. -/
theorem frameCosts_nonempty (A B : H →L[ℂ] H) : (frameCosts A B).Nonempty := by
  sorry

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := by
  sorry

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := by
  sorry

end FrameError

/-! ## 2. Operators on `H ⊕ K`, block diagonal operators -/

section Dilation

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Hilbert direct sum `H ⊕ K` (ℓ²-sum of two spaces). -/
abbrev DSum (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] := WithLp 2 (H × K)

/-- `T ⊕ S` acting on `H ⊕ K`. -/
def dsum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : DSum H K →L[ℂ] DSum H K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

end Dilation

section Block

/-- Hilbert sum of the blocks `H j`. -/
abbrev BlockSpace {ι : Type} (H : ι → Type) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] := lp H 2

variable {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℂ (H j)]

/-- `T` acts as `T j` on the `j`-th summand. -/
def IsBlockDiag (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) : Prop :=
  ∀ (x : lp H 2) (j : ι), T x j = Tj j (x j)

/-- Existence of the bounded block diagonal operator from a uniform bound. -/
theorem exists_blockDiag (Tj : ∀ j, H j →L[ℂ] H j) (c : ℝ) (hc : ∀ j, ‖Tj j‖ ≤ c) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockDiag T Tj ∧ ‖T‖ ≤ c := by
  sorry

end Block


/-! ## 0'. Standard facts on `S₁`, `S₂` (stated as axioms; all textbook) -/

section SchattenFacts

variable {H K G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

axiom hsSq_adjoint (E : H →L[ℂ] K) : hsSq (ContinuousLinearMap.adjoint E) = hsSq E
axiom hsSq_comp_le (X : K →L[ℂ] G) (E : H →L[ℂ] K) :
    hsSq (X ∘L E) ≤ ENNReal.ofReal (‖X‖ ^ 2) * hsSq E
axiom hsSq_parallelogram (E F : H →L[ℂ] K) :
    hsSq (E + F) + hsSq (E - F) = 2 * hsSq E + 2 * hsSq F
axiom hsSq_I_smul (E : H →L[ℂ] K) : hsSq ((Complex.I) • E) = hsSq E
/-- `∑ₙ ‖X Jₙ‖₂² ≤ ‖X‖₂²` for isometries `Jₙ` with mutually orthogonal ranges. -/
axiom tsum_hsSq_comp_le {ι : Type} {Hs : ι → Type} [∀ i, NormedAddCommGroup (Hs i)]
    [∀ i, InnerProductSpace ℂ (Hs i)] (J : ∀ i, Hs i →ₗᵢ[ℂ] K)
    (hJ : ∀ i k, i ≠ k → ∀ x y, ⟪J i x, J k y⟫_ℂ = 0) (X : K →L[ℂ] G) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X
/-- `‖X‖₂² = ‖J*X‖₂² + ‖(1-JJ*)X‖₂²` for an isometry `J`. -/
axiom hsSq_split (J : H →ₗᵢ[ℂ] K) (X : G →L[ℂ] K) :
    hsSq X = hsSq (ContinuousLinearMap.adjoint J.toContinuousLinearMap ∘L X) +
      hsSq ((1 - J.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint J.toContinuousLinearMap) ∘L X)
/-- Finite dimensional domain: `‖E‖₂² = ∑ᵢ ‖E bᵢ‖²` for any orthonormal basis. -/
axiom hsSq_eq_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (E : H →L[ℂ] K) :
    hsSq E = ∑ i, ENNReal.ofReal (‖E (b i)‖ ^ 2)

axiom traceNorm_add_le (X Y : H →L[ℂ] K) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y
axiom traceNorm_comp_le (X : K →L[ℂ] G) (Y : H →L[ℂ] K) (Z : G →L[ℂ] G) :
    traceNorm (Z ∘L X ∘L Y) ≤ ENNReal.ofReal ‖Z‖ * ENNReal.ofReal ‖X‖ * traceNorm Y
/-- Hölder: `S₂ · S₂ ⊆ S₁` (`‖YZ‖₁ ≤ ‖Y‖₂‖Z‖₂`). -/
axiom isTraceClass_comp_of_isHS (Y : K →L[ℂ] G) (Z : H →L[ℂ] K) (hY : IsHS Y) (hZ : IsHS Z) :
    IsTraceClass (Y ∘L Z)
axiom isTraceClass_add {X Y : H →L[ℂ] K} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (X + Y)
axiom isTraceClass_neg {X : H →L[ℂ] K} (hX : IsTraceClass X) : IsTraceClass (-X)

axiom traceNorm_comp_right_le (X : K →L[ℂ] G) (Y : H →L[ℂ] K) :
    traceNorm (X ∘L Y) ≤ traceNorm X * ENNReal.ofReal ‖Y‖
/-- `‖⊕ Xⱼ‖₁ ≤ ∑ⱼ ‖Xⱼ‖₁` (Gram-matrix argument). -/
axiom traceNorm_blockDiag_le {ι : Type} {Hs : ι → Type} [∀ j, NormedAddCommGroup (Hs j)]
    [∀ j, InnerProductSpace ℂ (Hs j)] [∀ j, CompleteSpace (Hs j)]
    (X : lp Hs 2 →L[ℂ] lp Hs 2) (Xj : ∀ j, Hs j →L[ℂ] Hs j)
    (hX : ∀ (x : lp Hs 2) (j : ι), X x j = Xj j (x j)) :
    traceNorm X ≤ ∑' j, traceNorm (Xj j)

end SchattenFacts

/-- The block inclusion `H j → ⊕ₖ H k`. -/
def blockIncl {ι : Type} [DecidableEq ι] {H : ι → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] (j : ι) : H j →ₗᵢ[ℂ] lp H 2 :=
  { lp.lsingle 2 j with norm_map' := fun x => lp.norm_single (by norm_num) j x }

/-! ## 2. Frame errors and intertwiners (Lemma 2.1) -/

/-- Standard result (spectral theorem / Borel functional calculus for a commuting pair):
a commuting pair of bounded self-adjoint operators is norm-approximable by "simple"
pairs `∑ xₖ Eₖ, ∑ yₖ Eₖ` for a finite partition of unity by orthogonal projections. -/
axiom spectral_approx {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (E : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ k, IsStarProjection (E k)) ∧ (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

section Lemma21

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The analysis operator `J u = (⟨u, ψ ν⟩)ν` of a Parseval frame. -/
def frameMap {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun u := WithLp.toLp 2 (fun ν => ⟪ψ ν, u⟫_ℂ)
  map_add' := by intro u v; ext ν; simp [inner_add_right]
  map_smul' := by intro c u; ext ν; simp [inner_smul_right]
  norm_map' := by
    -- `‖J u‖² = ∑ ν |⟪ψ ν, u⟫|² = ‖u‖²` by the Parseval hypothesis `hψ`
    sorry

/-- diagonal operator on `ℂⁿ` with real entries -/
def diagOp {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))

variable [CompleteSpace H]

/-- Lemma 2.1 (ii). -/
theorem lemma21_ii (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    hsSq (diagOp x ∘L (frameMap ψ hψ).toContinuousLinearMap -
            (frameMap ψ hψ).toContinuousLinearMap ∘L A) +
    hsSq (diagOp y ∘L (frameMap ψ hψ).toContinuousLinearMap -
            (frameMap ψ hψ).toContinuousLinearMap ∘L B) =
    ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
                          ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)) := by
  sorry

/-- Lemma 2.1 (i). -/
theorem lemma21_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by
  sorry

end Lemma21

/-! ## 3. The summability criterion (Theorem 1.1 (a)) -/

/-- The set of all values `‖T ⊕ S − M‖₂²` (S bounded on some Hilbert space `K`, `M` bounded
normal on `H ⊕ K`).  (`K : Type` fixes a universe; harmless since `K` may be taken separable.) -/
def dilationCosts {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Set ℝ≥0∞ :=
  {r | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : DSum H K →L[ℂ] DSum H K),
        IsStarNormal M ∧ r = hsSq (dsum T S - M)}

section Compression

/-- **Abstract compression step** (the construction (3.4) of the proof of the upper bound). -/
theorem compress_normal {H0 K0 : Type} [NormedAddCommGroup H0] [InnerProductSpace ℂ H0]
    [CompleteSpace H0] (T : H0 →L[ℂ] H0)
     [NormedAddCommGroup K0] [InnerProductSpace ℂ K0]
    [CompleteSpace K0] (J : H0 →ₗᵢ[ℂ] K0) (M0 : K0 →L[ℂ] K0) [IsStarNormal M0] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : DSum H0 K →L[ℂ] DSum H0 K),
      IsStarNormal M ∧
      hsSq (dsum T S - M) ≤
        hsSq (M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (star M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      (IsHS (M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) →
        IsHS (star M0 ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) →
        IsTraceClass ⁅star S, S⁆) ∧
      (IsCompactOperator M0 → IsCompactOperator S ∧ IsCompactOperator M) := by
  sorry

end Compression

section MainA

variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)] [∀ j, CompleteSpace (H j)]
  (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
  (T : lp H 2 →L[ℂ] lp H 2) (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))

include hA hB hT

/-- Re `T` and Im `T` are the block diagonal operators of `A j`, `B j`. -/
theorem realPart_blockDiag : IsBlockDiag (realPart T : lp H 2 →L[ℂ] lp H 2) A := by sorry

/-- **Theorem 1.1(a), lower bound.**  -/
theorem thm11a_lower :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ sInf (dilationCosts T) := by
  sorry

/-- Near-optimal frames with labels in `[-‖A‖,‖A‖]`, `[-‖B‖,‖B‖]` (the clipping step (3.2)). -/
theorem exists_clipped_frame (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → H j) (hψ : IsParseval ψ) (x y : Fin n → ℝ),
      (∀ ν, |x ν| ≤ ‖A j‖ ∧ |y ν| ≤ ‖B j‖) ∧
      ∑ ν, (‖(A j - (x ν : ℂ) • (1 : H j →L[ℂ] H j)) (ψ ν)‖ ^ 2 +
            ‖(B j - (y ν : ℂ) • (1 : H j →L[ℂ] H j)) (ψ ν)‖ ^ 2) ≤ frameError (A j) (B j) + ε := by
  sorry

/-- The block construction: `K0 = ⊕ⱼ ℂ^{nⱼ}`, `J = ⊕ Jⱼ`, `C = ⊕ Cⱼ`, `D = ⊕ Dⱼ`. -/
theorem exists_block_intertwiner (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K0 : Type) (_ : NormedAddCommGroup K0) (_ : InnerProductSpace ℂ K0) (_ : CompleteSpace K0)
      (J : lp H 2 →ₗᵢ[ℂ] K0) (C D : K0 →L[ℂ] K0),
      IsSelfAdjoint C ∧ IsSelfAdjoint D ∧ Commute C D ∧
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L (realPart T : lp H 2 →L[ℂ] lp H 2)) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L (imaginaryPart T : lp H 2 →L[ℂ] lp H 2))
        ≤ ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ ∧
      (IsCompactOperator T → IsCompactOperator (C + Complex.I • D)) := by
  sorry

/-- **Theorem 1.1(a), upper bound.** -/
theorem thm11a_upper :
    sInf (dilationCosts T) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := by
  sorry

/-- **Theorem 1.1(a), "in particular".** -/
theorem thm11a_iff :
    (∃ r ∈ dilationCosts T, r < ∞) ↔ ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞ := by
  sorry

/-- **Theorem 1.1(a), additional properties.** -/
theorem thm11a_additional (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : DSum (lp H 2) K →L[ℂ] DSum (lp H 2) K),
      IsStarNormal M ∧ IsHS (dsum T S - M) ∧ IsTraceClass ⁅star S, S⁆ ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := by
  sorry

end MainA


/-! ## 4. Signed shifts on a torus `(ℤ/Lℤ)²`, `L = 8m` -/

section Torus

variable (m : ℕ) [NeZero m]

/-- the torus `(ℤ/8mℤ)²` -/
abbrev Tor := ZMod (8 * m) × ZMod (8 * m)

/-- `H_L = ℓ²((ℤ/Lℤ)²)`, `L = 8m`. -/
abbrev HL := EuclideanSpace ℂ (Tor m)

/-- the sign `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2` (representatives in `[0,L)`). -/
def sgn (p q : ZMod (8 * m)) : ℝ := if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ 4 * m then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def Ush : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Tor m) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn m b.1 b.2 : ℂ) else 0)

/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vsh : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Tor m) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1, b.2 + 1) then (1 : ℂ) else 0)

theorem Ush_mem_unitary : Ush m ∈ unitary (HL m →L[ℂ] HL m) := by sorry
theorem Vsh_mem_unitary : Vsh m ∈ unitary (HL m →L[ℂ] HL m) := by sorry

/-- `A_L = Re U`, `B_L = Re V`. -/
def AL : HL m →L[ℂ] HL m := (2⁻¹ : ℂ) • (Ush m + star (Ush m))
def BL : HL m →L[ℂ] HL m := (2⁻¹ : ℂ) • (Vsh m + star (Vsh m))

theorem AL_selfAdjoint : IsSelfAdjoint (AL m) := by sorry
theorem BL_selfAdjoint : IsSelfAdjoint (BL m) := by sorry
theorem norm_AL_le : ‖AL m‖ ≤ 1 := by sorry
theorem norm_BL_le : ‖BL m‖ ≤ 1 := by sorry

/-- **Lemma 4.1.** -/
theorem lemma41_hs : hsSq ⁅Ush m, Vsh m⁆ = 8 := by sorry
theorem lemma41_trace : traceNorm ⁅AL m, BL m⁆ ≤ 4 := by sorry

/-! ### The loops `γ_r` and the weight `W_L` -/

/-- number of edges of `γ_r`: `ℓ_r = 4(2r+1)` -/
def ell (r : ℕ) : ℕ := 4 * (2 * r + 1)
instance (r : ℕ) : NeZero (ell r) := ⟨by unfold ell; omega⟩

/-- lattice points of the boundary of the square `[-r, r+1]²` in `ℤ²`. -/
def loopZ (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(r : ℤ)) (r + 1)) ×ˢ (Finset.Icc (-(r : ℤ)) (r + 1))).filter
    fun a => a.1 = -(r : ℤ) ∨ a.1 = r + 1 ∨ a.2 = -(r : ℤ) ∨ a.2 = r + 1

/-- the loop `γ_r` as a set of vertices of the torus -/
def loop (r : ℕ) : Finset (Tor m) :=
  (loopZ r).image fun a => ((a.1 : ZMod (8 * m)), (a.2 : ZMod (8 * m)))

/-- cyclic parametrisation of `γ_r` by `ZMod ℓ_r` (counter-clockwise, starting at `(-r,-r)`) -/
def loopPath (r : ℕ) : ZMod (ell r) → ℤ × ℤ := sorry

theorem loopPath_step (r : ℕ) (i : ZMod (ell r)) :
    (loopPath r (i + 1) - loopPath r i) ∈ ({(1,0), (-1,0), (0,1), (0,-1)} : Finset (ℤ × ℤ)) := by
  sorry
theorem loopPath_range (r : ℕ) : Finset.univ.image (loopPath r) = loopZ r := by sorry
theorem loopPath_injective_torus (r : ℕ) (hr : r < m) :
    Function.Injective fun i => (((loopPath r i).1 : ZMod (8 * m)), ((loopPath r i).2 : ZMod (8 * m))) := by
  sorry
theorem loops_disjoint {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop m r) (loop m r') := by sorry
theorem loop_card {r : ℕ} (hr : r < m) : (loop m r).card = ell r := by sorry

/-- diagonal operator with real weights -/
def diagR (w : Tor m → ℝ) : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Tor m) (𝕜 := ℂ) (Matrix.diagonal fun a => (w a : ℂ))

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r`  (4.2). -/
def WL : HL m →L[ℂ] HL m :=
  diagR m fun a => ∑ r ∈ Finset.range m, if a ∈ loop m r then 4 / (ell r : ℝ) ^ 2 else 0

theorem WL_nonneg : 0 ≤ WL m := by sorry

/-- (4.3) -/
theorem trace_WL : (LinearMap.trace ℂ _ (WL m).toLinearMap) =
    ∑ r ∈ Finset.range m, (1 : ℂ) / (2 * r + 1) := by sorry
theorem trace_WL_ge : (1 / 2 : ℝ) * Real.log (8 * m / 4) ≤
    (LinearMap.trace ℂ _ (WL m).toLinearMap).re := by sorry

/-! ### Lemma 4.2 -/

/-- Elementary core: a closed walk with total phase `-1` costs `≥ 4/ℓ²` per unit mass.
(`R^ℓ = -1`, `2v = (1 + R + ⋯ + R^{ℓ-1})(1-R)v`.) -/
theorem cycle_inequality {ℓ : ℕ} [NeZero ℓ] (w θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖w i‖ ^ 2 ≤ ∑ i, ‖w i - θ i * w (i - 1)‖ ^ 2 := by
  sorry

/-- phase attached to the oriented edge `a → b` of the torus (ζ̄ s on horizontal, η̄ on vertical,
inverse phases on reversed edges). -/
def edgePhase (ζ η : ℂ) (a b : Tor m) : ℂ :=
  if b = (a.1 + 1, a.2) then conj ζ * sgn m a.1 a.2
  else if a = (b.1 + 1, b.2) then ζ * sgn m b.1 b.2
  else if b = (a.1, a.2 + 1) then conj η
  else if a = (b.1, b.2 + 1) then η else 1

/-- (4.4): the left side of Lemma 4.2 is a sum over edges. -/
theorem norm_sq_edges (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    ‖(Ush m - ζ • 1) u‖ ^ 2 + ‖(Vsh m - η • 1) u‖ ^ 2 =
      ∑ a : Tor m, (‖u (a.1 + 1, a.2) - conj ζ * sgn m a.1 a.2 * u a‖ ^ 2 +
                    ‖u (a.1, a.2 + 1) - conj η * u a‖ ^ 2) := by
  sorry

/-- the total phase around `γ_r` is `-1` (the one place where the sign string enters). -/
theorem loop_phase_product {r : ℕ} (hr : r < m) (ζ η : ℂ) :
    ∏ i : ZMod (ell r), edgePhase m ζ η (((loopPath r i).1 : ZMod (8 * m)), ((loopPath r i).2 : ZMod (8 * m)))
      (((loopPath r (i+1)).1 : ZMod (8 * m)), ((loopPath r (i+1)).2 : ZMod (8 * m))) = -1 := by
  sorry

/-- **Lemma 4.2.** -/
theorem lemma42 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (⟪u, WL m u⟫_ℂ).re ≤ ‖(Ush m - ζ • 1) u‖ ^ 2 + ‖(Vsh m - η • 1) u‖ ^ 2 := by
  sorry

end Torus

/-! ## 5. Logarithmic growth of the frame error -/

section Growth

/-- Step 1 (test operator): if `⟨Y u,u⟩ ≤ ‖(A-x)u‖² + ‖(B-y)u‖²` for all `u, x, y`, then
`d(A,B) ≥ Tr Y`. -/
theorem frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
      ‖(A - (x : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2 + ‖(B - (y : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := by
  sorry

/-- For a Parseval frame, `∑ ν ⟨X ψ_ν, ψ_ν⟩ = Tr X`. -/
theorem parseval_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (X : H →L[ℂ] H) :
    ∑ ν, ⟪ψ ν, X (ψ ν)⟫_ℂ = LinearMap.trace ℂ H X.toLinearMap := by
  sorry

/-- The cut-off function `f ∈ C^∞(T)` of Step 1, in the form in which it is used:
a continuous real function with absolutely summable `k·c_k` Fourier coefficients. -/
structure Bump where
  f : ℂ → ℝ
  cont : Continuous f
  range : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z ∧ f z ≤ 1
  supp : ∀ z : ℂ, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im
  nonzero : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0
  c : ℤ → ℂ
  summable : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖
  fourier : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)

/-- Existence (a standard smooth bump; the `ℓ¹` condition follows from `C²` by
`fourierCoeffOn_of_hasDerivAt` and Parseval `tsum_sq_fourierCoeff` + Cauchy–Schwarz). -/
theorem exists_bump : Nonempty Bump := by sorry

variable (φ : Bump)

/-- `Nf = ∑ |k||c_k|` -/
def Bump.N : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖φ.c k‖
/-- `g₀ = ∑ |c_k|²` = constant Fourier coefficient of `|f|²`. -/
def Bump.g0 : ℝ := ∑' k : ℤ, ‖φ.c k‖ ^ 2
theorem Bump.g0_pos : 0 < φ.g0 := by sorry

section Functional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- `f(R)` for a unitary `R`, by the continuous functional calculus. -/
def Bump.op (R : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun z : ℂ => (φ.f z : ℂ)) R

/-- Spectral theorem step: `‖(u-ζ) f(u) v‖ ≤ 4 ‖(Re u - Re ζ) v‖` (for `Im ζ ≥ 0`). -/
theorem Bump.spectral_bound (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζim : 0 ≤ ζ.im) (v : H) :
    ‖((u - ζ • 1) * φ.op u) v‖ ≤
      4 * ‖((2⁻¹ : ℂ) • (u + star u) - (ζ.re : ℂ) • 1) v‖ := by
  sorry

/-- `f(R) = ∑ c_k R^k` (norm convergent). -/
theorem Bump.op_eq_tsum (u : unitary (H →L[ℂ] H)) :
    HasSum (fun k : ℤ => φ.c k • ((u ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (φ.op (u : H →L[ℂ] H)) := by
  sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`. -/
theorem Bump.hsSq_comm_le (X R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsSq ⁅X, φ.op R⁆ ≤ ENNReal.ofReal (φ.N ^ 2) * hsSq ⁅X, R⁆ := by
  sorry

end Functional

section Main51

variable (m : ℕ) [NeZero m]

/-- the test operator `Y_L` of (5.2) -/
def YL : HL m →L[ℂ] HL m :=
  let F := φ.op (Ush m) * φ.op (Vsh m)
  let K1 := ⁅AL m, φ.op (Vsh m)⁆
  let K2 := ⁅Vsh m, φ.op (Ush m)⁆ * φ.op (Vsh m)
  (1 / 32 : ℂ) • (star F * WL m * F) - star K1 * K1 - (1 / 16 : ℂ) • (star K2 * K2)

theorem YL_selfAdjoint : IsSelfAdjoint (YL φ m) := by sorry

/-- Step 1: `Y_L` satisfies (5.1). -/
theorem YL_test (u : HL m) (x y : ℝ) :
    (⟪u, YL φ m u⟫_ℂ).re ≤ ‖(AL m - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL m - (y : ℂ) • 1) u‖ ^ 2 := by
  sorry

/-- Step 2 consequence: `‖K₁‖₂² ≤ 8N²`, `‖K₂‖₂² ≤ 8N²`; hence `Tr K₁*K₁ + Tr K₂*K₂/16 ≤ 17/2 N²`. -/
theorem trace_commutator_terms_le :
    (LinearMap.trace ℂ _ (star (⁅AL m, φ.op (Vsh m)⁆) *
        ⁅AL m, φ.op (Vsh m)⁆).toLinearMap).re ≤ 8 * φ.N ^ 2 := by
  sorry

theorem trace_commutator_terms_le' :
    (LinearMap.trace ℂ _ (star (⁅Vsh m, φ.op (Ush m)⁆ * φ.op (Vsh m)) *
        (⁅Vsh m, φ.op (Ush m)⁆ * φ.op (Vsh m))).toLinearMap).re ≤ 8 * φ.N ^ 2 := by
  sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4` once `τ_L ≤ g₀/2`. -/
theorem exists_L0_diag : ∃ m0 : ℕ, ∀ (m : ℕ) [NeZero m], m0 ≤ m → ∀ a : Tor m,
    φ.g0 ^ 2 / 4 ≤
      ‖(star (φ.op (Ush m) * φ.op (Vsh m)))
        (EuclideanSpace.single a 1)‖ ^ 2 := by
  sorry

end Main51

/-- **Proposition 5.1.** -/
theorem prop51 : ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C0 ≤ frameError (AL m) (BL m) := by
  sorry

end Growth

/-! ## 6. The compact example (Theorem 1.1 (b)) -/

section PartB

/-- `λ_j = 2^{-(j+1)}`, `L_j = 8 · 2^{8^{j+1}}` (the paper's index `j ≥ 1` shifted to `j ≥ 0`). -/
def lam (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)
def mj (j : ℕ) : ℕ := 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (mj j) := ⟨by unfold mj; positivity⟩

/-- the `j`-th block -/
abbrev Hb (j : ℕ) := HL (mj j)

/-- blocks `λ_j (A_{L_j} + i B_{L_j})` -/
def blockOp (j : ℕ) : Hb j →L[ℂ] Hb j := (lam j : ℂ) • (AL (mj j) + Complex.I • BL (mj j))

theorem commutator_formula {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ⁅star (A + Complex.I • B), A + Complex.I • B⁆ = (2 * Complex.I) • ⁅A, B⁆ := by sorry

theorem blockOp_bound (j : ℕ) : ‖blockOp j‖ ≤ 2 * lam j := by sorry

/-- the frame errors of the blocks are not summable -/
theorem blocks_not_summable :
    ∑' j, ENNReal.ofReal (frameError ((lam j : ℂ) • AL (mj j)) ((lam j : ℂ) • BL (mj j))) = ∞ := by
  sorry

/-- Part (b) of the theorem follows from the lower bound of (a): non-summable frame errors
rule out every dilation. -/
theorem no_hs_dilation_of_not_summable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)] [∀ j, CompleteSpace (H j)]
    (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp H 2 →L[ℂ] lp H 2) (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) = ∞) :
    ∀ r ∈ dilationCosts T, r = ∞ := by
  intro r hr
  have h1 := thm11a_lower A B hA hB T hT
  have h2 : sInf (dilationCosts T) ≤ r := sInf_le hr
  rw [hsum] at h1
  exact top_le_iff.mp (h1.trans h2)

/-- compactness of a block diagonal operator with block norms tending to `0`. -/
theorem isCompactOperator_blockDiag {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)]
    (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) (hT : IsBlockDiag T Tj)
    (hlim : Filter.Tendsto (fun j => ‖Tj j‖) Filter.cofinite (nhds 0)) : IsCompactOperator T := by
  sorry

/-- converse direction (used in the "compact" clause of (a)): compact `T` has `‖Tⱼ‖ → 0`. -/
theorem tendsto_norm_blocks_of_compact {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)]
    (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) (hT : IsBlockDiag T Tj)
    (hc : IsCompactOperator T) : Filter.Tendsto (fun j => ‖Tj j‖) Filter.cofinite (nhds 0) := by
  sorry

/-- **Theorem 1.1 (b).** -/
theorem thm11b :
    ∃ (H0 : Type) (_ : NormedAddCommGroup H0) (_ : InnerProductSpace ℂ H0) (_ : CompleteSpace H0)
      (T : H0 →L[ℂ] H0),
      IsCompactOperator T ∧ IsTraceClass ⁅star T, T⁆ ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : DSum H0 K →L[ℂ] DSum H0 K),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := by
  sorry

/-! ### Example 6.1 (optional) -/

def A2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0]
def B2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]

theorem frameError_A2_B2 : frameError A2 B2 = 2 := by sorry

end PartB

end NormalDilation
