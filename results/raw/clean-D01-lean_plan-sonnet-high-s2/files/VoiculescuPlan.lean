import Mathlib
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal BigOperators
noncomputable section
namespace Voiculescu

/-! # §0  Schatten classes (absent from Mathlib) -/
section Schatten
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Squared Hilbert–Schmidt norm in `[0,∞]`; basis-free (sup over finite orthonormal families). -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, (‖X (e i)‖₊ : ℝ≥0∞) ^ 2

/-- Trace norm in `[0,∞]`. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, (‖⟪f i, X (e i)⟫_ℂ‖₊ : ℝ≥0∞)

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞

/-- commutator `[X,Y] = XY - YX` -/
def comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (X Y : E →L[ℂ] E) :
    E →L[ℂ] E := X * Y - Y * X

/-! Toolkit (standard; to be proved from the definitions) -/
theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry
theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (ContinuousLinearMap.adjoint X) = hsSq X := sorry
theorem hsSq_parallelogram (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := sorry
theorem hsSq_smul (c : ℂ) (X : E →L[ℂ] F) : hsSq (c • X) = (‖c‖₊ : ℝ≥0∞) ^ 2 * hsSq X := sorry
theorem hsSq_comp_left_le (Y : F →L[ℂ] G) (X : E →L[ℂ] F) : hsSq (Y ∘L X) ≤ (‖Y‖₊ : ℝ≥0∞) ^ 2 * hsSq X := sorry
theorem hsSq_comp_right_le (Y : F →L[ℂ] G) (X : E →L[ℂ] F) : hsSq (Y ∘L X) ≤ (‖X‖₊ : ℝ≥0∞) ^ 2 * hsSq Y := sorry
/-- `‖X+Y‖₂ ≤ ‖X‖₂ + ‖Y‖₂` (stated for the square roots) -/
theorem hsSq_add_rpow_le (X Y : E →L[ℂ] F) :
    hsSq (X + Y) ^ (1/2 : ℝ) ≤ hsSq X ^ (1/2 : ℝ) + hsSq Y ^ (1/2 : ℝ) := sorry
/-- orthogonal-range pieces: `∑ ‖E J_j‖₂² ≤ ‖E‖₂²` when the `J_j` are isometries with mutually
orthogonal ranges. -/
theorem hsSq_tsum_comp_le {ι : Type*} (J : ι → E →ₗᵢ[ℂ] F)
    (hJ : Pairwise fun i j => ∀ x y, ⟪J i x, J j y⟫_ℂ = 0) (X : F →L[ℂ] G) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X := sorry
/-- finite-dimensional case: `‖X‖₂² = Tr X†X` -/
theorem hsSq_eq_trace [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (X : E →L[ℂ] F) :
    hsSq X = ENNReal.ofReal (LinearMap.trace ℂ E
      (ContinuousLinearMap.adjoint X ∘L X).toLinearMap).re := sorry
theorem traceNorm_add_le (X Y : E →L[ℂ] F) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := sorry
theorem traceNorm_comp_unitary_le (X : E →L[ℂ] F) (V : F →L[ℂ] F) (W : E →L[ℂ] E) :
    traceNorm (V ∘L X ∘L W) ≤ (‖V‖₊ : ℝ≥0∞) * (‖W‖₊ : ℝ≥0∞) * traceNorm X := sorry
/-- rank-one operators `u ↦ ⟪y,u⟫ x` -/
theorem traceNorm_rankOne_le [CompleteSpace E] (x : F) (y : E) :
    traceNorm ((InnerProductSpace.toDual ℂ E y).smulRight x) ≤ ‖x‖₊ * ‖y‖₊ := sorry
end Schatten

/-! # §1  Frame error -/
section FrameError
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- `(ψ ν)` is a Parseval frame -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the sum in (1.2) -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error `d(A,B)` of (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
    IsParsevalFrame ψ ∧ frameCost A B ψ x y = r}

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- analysis operator `Ju = (⟪u,ψ_ν⟫)_ν` (Mathlib's inner product is linear in the 2nd slot) -/
def frameMap {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun ν => ⟪ψ ν, u⟫_ℂ
      map_add' := by intro u v; ext ν; simp [inner_add_right]
      map_smul' := by intro c u; ext ν; simp [inner_smul_right] }

/-- diagonal operator `diag(x)` on `ℂⁿ` -/
def diagOp {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))

/-- Lemma 2.1(ii) (first half: `J` is an isometry) -/
theorem frameMap_norm {n : ℕ} {ψ : Fin n → H} (hψ : IsParsevalFrame ψ) (u : H) :
    ‖frameMap ψ u‖ = ‖u‖ := sorry

/-- Lemma 2.1(ii) -/
theorem lemma_2_1_ii (A B : H →L[ℂ] H) {n : ℕ} {ψ : Fin n → H} (hψ : IsParsevalFrame ψ)
    (x y : Fin n → ℝ) :
    hsSq (diagOp x ∘L frameMap ψ - frameMap ψ ∘L A) + hsSq (diagOp y ∘L frameMap ψ - frameMap ψ ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := sorry

/-- STANDARD RESULT, not in Mathlib: spectral theorem for commuting bounded self-adjoint
operators, in the form "approximation by finite joint spectral sums". -/
axiom exists_finite_spectral_approx {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (C D : G →L[ℂ] G) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (E : Fin n → G →L[ℂ] G) (x y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧ (∀ k l, k ≠ l → E k * E l = 0) ∧
      ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Lemma 2.1(i) -/
theorem lemma_2_1_i {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] G) (C D : G →L[ℂ] G)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- clipping labels (3.2): can assume the labels lie in `[-‖A‖,‖A‖]`, `[-‖B‖,‖B‖]` -/
theorem exists_near_optimal_frame (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
      frameCost A B ψ x y ≤ frameError A B + ε ∧ (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) := sorry
end FrameError

/-! # §2  Direct sums, dilations, and compression to a dilation -/
section Dilations

/-- direct sum `T ⊕ S` on `H ⊕ K = WithLp 2 (H × K)` -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- A pair `(S, M)` as in Theorem 1.1: `S` bounded on a Hilbert space `K`, `M` bounded normal on
`H ⊕ K`. (K is not required to be separable; the proof produces separable K and the lower
bound works for all K.) -/
structure Dilation.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) where
  K : Type u
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [cs : CompleteSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

attribute [instance] Dilation.nacg Dilation.ips Dilation.cs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T ⊕ S - M` -/
def Dilation.diff {T : H →L[ℂ] H} (D : Dilation T) :
    WithLp 2 (H × D.K) →L[ℂ] WithLp 2 (H × D.K) := dsum T D.S - D.M

/-- `inf_{S,M} ‖T ⊕ S - M‖₂²` -/
def dilationCost (T : H →L[ℂ] H) : ℝ≥0∞ := ⨅ D : Dilation T, hsSq D.diff

/-- The compression step in the upper bound of §3: given an isometry `J : H → G` and a bounded
normal `M₀` on `G`, take `K = (range J)ᗮ`, `S = Q M₀|_K`, `M = W* M₀ W`; then (3.4) and the
parallelogram law give the bound.  Also covers "S almost normal" and "compact". -/
theorem exists_dilation_of_intertwiner.{u} {H G : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] G) (M₀ : G →L[ℂ] G) (hM₀ : IsStarNormal M₀) :
    ∃ D : Dilation T,
      hsSq D.diff ≤ hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      (IsHS (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) →
        IsHS (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) →
        IsTraceClass (comm (star D.S) D.S)) ∧
      (IsCompactOperator M₀ → IsCompactOperator D.S ∧ IsCompactOperator D.M) := sorry

end Dilations

/-! # §3  Block diagonal operators and Theorem 1.1(a) -/
section BlockDiag
variable (H : ℕ → Type) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

/-- `T` is the block diagonal operator `⨁ T j` on the Hilbert sum `lp H 2`. -/
def IsBlockDiag (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) : Prop :=
  ∀ (x : lp H 2) j, (T x) j = Tj j (x j)

/-- Existence of the block-diagonal operator for uniformly bounded blocks. -/
theorem exists_blockDiag (Tj : ∀ j, H j →L[ℂ] H j) (C : ℝ) (hC : ∀ j, ‖Tj j‖ ≤ C) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockDiag H T Tj := sorry

/-- the inclusion `J_j : H_j → ⨁ H_i` -/
def blockIncl (j : ℕ) : H j →ₗᵢ[ℂ] lp H 2 := sorry  -- `lp.single` + norm computation

theorem isBlockDiag_adjoint {T : lp H 2 →L[ℂ] lp H 2} {Tj} (h : IsBlockDiag H T Tj) :
    IsBlockDiag H (star T) (fun j => star (Tj j)) := sorry

theorem traceNorm_blockDiag_le {T : lp H 2 →L[ℂ] lp H 2} {Tj} (h : IsBlockDiag H T Tj) :
    traceNorm T ≤ ∑' j, traceNorm (Tj j) := sorry

theorem isCompact_blockDiag {T : lp H 2 →L[ℂ] lp H 2} {Tj} (h : IsBlockDiag H T Tj)
    (hlim : Filter.Tendsto (fun j => ‖Tj j‖) Filter.atTop (nhds 0)) : IsCompactOperator T := sorry

variable (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
  (T : lp H 2 →L[ℂ] lp H 2) (hT : IsBlockDiag H T (fun j => A j + Complex.I • B j))
include hA hB hT

/-- Lower bound in (1.4): for *every* `S, M`. -/
theorem theorem_1_1a_lower (D : Dilation T) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq D.diff := sorry

/-- The upper bound's construction: block frames → isometry `J`, commuting `C, D`, with
`F = CJ-JA`, `G = DJ-JB`, `‖F‖₂²+‖G‖₂² ≤ ∑ d + δ`; `M₀ = C + iD`. -/
theorem exists_intertwiner (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (J : lp H 2 →ₗᵢ[ℂ] G) (M₀ : G →L[ℂ] G), IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
      hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T)
        ≤ 2 * (∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ) ∧
      (IsCompactOperator T → IsCompactOperator M₀) := sorry

/-- **Theorem 1.1(a)**, inequality (1.4). -/
theorem theorem_1_1a :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationCost T ∧
    dilationCost T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry

/-- Theorem 1.1(a), "in particular" and the supplements. -/
theorem theorem_1_1a_supplement :
    (∃ D : Dilation T, IsHS D.diff) ↔ ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞ := sorry

theorem theorem_1_1a_supplement' (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) :
    ∃ D : Dilation T, IsHS D.diff ∧ IsTraceClass (comm (star D.S) D.S) ∧
      (IsCompactOperator T → IsCompactOperator D.S ∧ IsCompactOperator D.M) := sorry
end BlockDiag

/-! # §4  Signed shifts on a torus -/
section Torus
variable (L : ℕ) [NeZero L]

abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- the sign `s(p,q)`: `-1` iff `p = 0` and `1 ≤ q ≤ L/2` (residues in `0..L-1`). -/
def sgn (p q : ZMod L) : ℝ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def Uop : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Tor L => if a = (b.1 + 1, b.2) then (sgn L b.1 b.2 : ℂ) else 0)

/-- `V e_{p,q} = e_{p,q+1}` -/
def Vop : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Tor L => if a = (b.1, b.2 + 1) then (1 : ℂ) else 0)

/-- real part `(R + R*)/2` -/
def reOp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (R : G →L[ℂ] G) : G →L[ℂ] G := (1 / 2 : ℂ) • (R + star R)

def AL : HL L →L[ℂ] HL L := reOp (Uop L)
def BL : HL L →L[ℂ] HL L := reOp (Vop L)

theorem Uop_single (p q : ZMod L) :
    Uop L (EuclideanSpace.single (p, q) 1) = (sgn L p q : ℂ) • EuclideanSpace.single (p + 1, q) 1 := sorry
theorem Vop_single (p q : ZMod L) :
    Vop L (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry
theorem Uop_unitary : Uop L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vop_unitary : Vop L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (`L = 8m`, `m ≥ 1`) -/
theorem lemma_4_1 (hL : 8 ∣ L) :
    hsSq (comm (Uop L) (Vop L)) = 8 ∧ traceNorm (comm (AL L) (BL L)) ≤ 4 := sorry

/-! ### The loops `γ_r` and the weight `W_L` -/

/-- lattice boundary of the square `[-r, r+1]²` in `ℤ²` -/
def loopZ (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) (r + 1) ×ˢ Finset.Icc (-(r : ℤ)) (r + 1)).filter
    fun a => a.1 = -(r : ℤ) ∨ a.1 = r + 1 ∨ a.2 = -(r : ℤ) ∨ a.2 = r + 1

/-- number of edges `ℓ_r = 4(2r+1)` -/
def ell (r : ℕ) : ℕ := 4 * (2 * r + 1)
instance (r : ℕ) : NeZero (ell r) := ⟨by unfold ell; omega⟩
theorem card_loopZ (r : ℕ) : (loopZ r).card = ell r := sorry

/-- cyclic parametrisation of `γ_r` (counterclockwise from `(-r,-r)`) -/
def loopPath (r : ℕ) : ZMod (ell r) → ℤ × ℤ := sorry
theorem loopPath_step (r : ℕ) (i : ZMod (ell r)) :
    (loopPath r (i + 1)).1 - (loopPath r i).1 = 0 ∧ |(loopPath r (i + 1)).2 - (loopPath r i).2| = 1 ∨
    (loopPath r (i + 1)).2 - (loopPath r i).2 = 0 ∧ |(loopPath r (i + 1)).1 - (loopPath r i).1| = 1 := sorry
theorem loopPath_image (r : ℕ) : Finset.univ.image (loopPath r) = loopZ r := sorry
theorem loopPath_injective (r : ℕ) : Function.Injective (loopPath r) := sorry

/-- image in the torus -/
def loop (r : ℕ) : Finset (Tor L) := (loopZ r).image fun a => ((a.1 : ZMod L), (a.2 : ZMod L))

/-- the loops `γ_r`, `r < m`, `L = 8m`, are pairwise vertex-disjoint -/
theorem loop_disjoint {m : ℕ} (hL : L = 8 * m) {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` (diagonal) -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun a : Tor L =>
    ∑ r ∈ Finset.range m, if a ∈ loop L r then (4 / (ell r : ℂ) ^ 2) else 0)

/-- (4.3) -/
theorem trace_WL {m : ℕ} (hL : L = 8 * m) (hm : 1 ≤ m) :
    (1 / 2) * Real.log (L / 4) ≤ (LinearMap.trace ℂ (HL L) (WL L m).toLinearMap).re := sorry

/-- Abstract core of Lemma 4.2: a unimodular cycle with holonomy `-1` has a spectral gap. -/
theorem cycle_gap {ℓ : ℕ} [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) (v : ZMod ℓ → ℂ) :
    (4 / (ℓ : ℝ) ^ 2) * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v i - θ i * v (i - 1)‖ ^ 2 := sorry

/-- Combinatorial core: the loop `γ_r` crosses the signed string exactly once, so the product of
edge phases (the factors `ζ̄`, `η̄` cancel) equals `-1`. -/
theorem loop_holonomy {m : ℕ} (hL : L = 8 * m) {r : ℕ} (hr : r < m) (ζ η : ℂ)
    (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∏ i : ZMod (ell r),
      (let a := loopPath r (i - 1); let b := loopPath r i
       if b.1 = a.1 + 1 then conj ζ * (sgn L (a.1 : ZMod L) (a.2 : ZMod L) : ℂ)
       else if b.1 = a.1 - 1 then ζ * (sgn L (b.1 : ZMod L) (b.2 : ZMod L) : ℂ)
       else if b.2 = a.2 + 1 then conj η else η) = -1 := sorry

/-- **Lemma 4.2** -/
theorem lemma_4_2 {m : ℕ} (hL : L = 8 * m) (hm : 1 ≤ m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    (inner ℂ u (WL L m u)).re ≤
      ‖Uop L u - ζ • u‖ ^ 2 + ‖Vop L u - η • u‖ ^ 2 := sorry
end Torus

/-! # §5  Logarithmic growth of the frame error -/
section Growth

/-- Fourier calculus on a unitary: `f(R) = ∑_k c_k R^k`. -/
def upow {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (R : G →L[ℂ] G) : ℤ → (G →L[ℂ] G)
  | (n : ℕ) => R ^ n
  | Int.negSucc n => (star R) ^ (n + 1)

def fcalc {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (c : ℤ → ℂ) (R : G →L[ℂ] G) : G →L[ℂ] G := ∑' k : ℤ, c k • upow R k

/-- symbol `f(z) = ∑ c_k z^k` -/
def symbol (c : ℤ → ℂ) (z : ℂ) : ℂ := ∑' k : ℤ, c k * z ^ k

/-- STANDARD RESULT, not in Mathlib in this form: a smooth bump on the circle supported in
`{Im z ≥ 1/2}` has rapidly decaying Fourier coefficients (in particular `∑ |k||c_k| < ∞`). -/
axiom exists_bump : ∃ c : ℤ → ℂ, Summable (fun k => ‖c k‖) ∧ Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖) ∧
  (∃ k, c k ≠ 0) ∧
  (∀ z : ℂ, ‖z‖ = 1 → (symbol c z).im = 0 ∧ 0 ≤ (symbol c z).re ∧ (symbol c z).re ≤ 1) ∧
  (∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → symbol c z = 0)

section Fcalc
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [FiniteDimensional ℂ G]

/-- `f(R) = cfc f R` (spectral side) -/
theorem fcalc_eq_cfc {c : ℤ → ℂ} (hc : Summable fun k => ‖c k‖) {R : G →L[ℂ] G}
    (hR : R ∈ unitary (G →L[ℂ] G)) : fcalc c R = cfc (symbol c) R := sorry

/-- `|φ| ≤ M|ψ|` on the spectrum of the normal `R` ⟹ `‖φ(R)v‖ ≤ M‖ψ(R)v‖` -/
theorem cfc_norm_le {R : G →L[ℂ] G} (hR : IsStarNormal R) {φ ψ : ℂ → ℂ} {M : ℝ}
    (hφ : ContinuousOn φ (spectrum ℂ R)) (hψ : ContinuousOn ψ (spectrum ℂ R))
    (h : ∀ z ∈ spectrum ℂ R, ‖φ z‖ ≤ M * ‖ψ z‖) (v : G) :
    ‖cfc φ R v‖ ≤ M * ‖cfc ψ R v‖ := sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`, `N_f = ∑ |k||c_k|` -/
theorem hs_comm_fcalc_le {c : ℤ → ℂ} (hc : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    {R : G →L[ℂ] G} (hR : R ∈ unitary (G →L[ℂ] G)) (X : G →L[ℂ] G) :
    hsSq (comm X (fcalc c R)) ≤ ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2 * hsSq (comm X R) := sorry
end Fcalc

section Test
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Step 1: a test operator `Y` as in (5.1) gives `d(A,B) ≥ Tr Y`. -/
theorem frameError_ge_trace (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (inner ℂ u (Y u)).re ≤
      ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := sorry
end Test

section Prop51
variable (L : ℕ) [NeZero L]

/-- the test operator `Y_L` of (5.2), for the Fourier coefficients `c` of the bump `f`. -/
def testOp (c : ℤ → ℂ) (m : ℕ) : HL L →L[ℂ] HL L :=
  let F := fcalc c (Uop L) * fcalc c (Vop L)
  let K1 := comm (AL L) (fcalc c (Vop L))
  let K2 := comm (Vop L) (fcalc c (Uop L)) * fcalc c (Vop L)
  (1 / 32 : ℂ) • (star F * WL L m * F) - star K1 * K1 - (1 / 16 : ℂ) • (star K2 * K2)

/-- Step 1 (pointwise inequality (5.1) for `Y_L`), from Lemma 4.2 + `cfc_norm_le`. -/
theorem testOp_property {c : ℤ → ℂ} (hc : Summable fun k => ‖c k‖)
    (hc1 : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → (symbol c z).im = 0 ∧ 0 ≤ (symbol c z).re ∧ (symbol c z).re ≤ 1)
    (hsupp : ∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → symbol c z = 0)
    {m : ℕ} (hm : 1 ≤ m) (hL : L = 8 * m) (u : HL L) (x y : ℝ) :
    (inner ℂ u (testOp L c m u)).re ≤
      ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2 := sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4` for `L` large, where
`g₀ = ∑ |c_k|²`.  (Uses `U^L e_{p,q} = σ_q e_{p,q}` and absolute summability of `g = |f|²`.) -/
theorem diag_lower {c : ℤ → ℂ} (hc : Summable fun k => ‖c k‖) (h0 : ∃ k, c k ≠ 0) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 ∣ L → ∀ a : Tor L,
      (∑' k, ‖c k‖ ^ 2) ^ 2 / 4 ≤
        ‖star (fcalc c (Uop L) * fcalc c (Vop L)) (EuclideanSpace.single a 1)‖ ^ 2 := sorry

/-- **Proposition 5.1** -/
theorem prop_5_1 : ∃ c : ℝ, 0 < c ∧ ∃ C₀ : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
end Prop51
end Growth

/-! # §6  The compact example and Theorem 1.1(b) -/
section Compact

def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- the blocks `λ_j (A_{L_j} + i B_{L_j})`, `λ_j = 2^{-j}` -/
def blocks (j : ℕ) : HL (Lseq j) →L[ℂ] HL (Lseq j) :=
  ((1 / 2 : ℂ) ^ j) • (AL (Lseq j) + Complex.I • BL (Lseq j))

/-- **Theorem 1.1(b)** -/
theorem theorem_1_1b :
    ∃ T : lp (fun j : ℕ => HL (Lseq j)) 2 →L[ℂ] lp (fun j : ℕ => HL (Lseq j)) 2,
      IsBlockDiag (fun j => HL (Lseq j)) T blocks ∧
      IsCompactOperator T ∧ IsTraceClass (comm (star T) T) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp (fun j : ℕ => HL (Lseq j)) 2 × K) →L[ℂ]
          WithLp 2 (lp (fun j : ℕ => HL (Lseq j)) 2 × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry

/-- Example 6.1 -/
theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (𝕜 := ℂ) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
               (Matrix.toEuclideanCLM (𝕜 := ℂ) (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) = 2 := sorry
end Compact

end Voiculescu
