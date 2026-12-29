import Mathlib

open scoped InnerProductSpace ENNReal ComplexConjugate
open ContinuousLinearMap

noncomputable section
namespace NormalDilation

/-! # 0. Schatten classes (not in Mathlib): basis-free definitions -/
section Schatten
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `‖X‖₂²  ∈ [0,∞]` : sup over finite orthonormal families of `∑ ‖X e‖²`. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ (fun e : s => (e : E))), ∑ e ∈ s, ENNReal.ofReal (‖X e‖ ^ 2)

/-- `‖X‖₁ ∈ [0,∞]` : sup over finite orthonormal families of `∑ |⟨X eᵢ, fᵢ⟩|`. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ENNReal.ofReal ‖⟪f i, X (e i)⟫_ℂ‖

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞

/-- the self-commutator `[S*, S] = S*S - SS*`. -/
def selfComm [CompleteSpace E] (S : E →L[ℂ] E) : E →L[ℂ] E := adjoint S * S - S * adjoint S

-- API to be proved (all standard, but not in Mathlib):
theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ENNReal.ofReal (‖X (b i)‖ ^ 2) := sorry
theorem hsSq_eq_sum_onb {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑ i, ENNReal.ofReal (‖X (b i)‖ ^ 2) := sorry
theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (adjoint X) = hsSq X := sorry
theorem hsSq_parallelogram (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := sorry
theorem hsSq_comp_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsSq (X ∘L Y) ≤ ENNReal.ofReal (‖X‖ ^ 2) * hsSq Y := sorry
theorem hsSq_comp_le' (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsSq (X ∘L Y) ≤ hsSq X * ENNReal.ofReal (‖Y‖ ^ 2) := sorry
/-- orthogonal ranges: `∑ⱼ ‖X Jⱼ‖₂² ≤ ‖X‖₂²`-/
theorem hsSq_sum_orthogonal {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] (J : ∀ i, H i →ₗᵢ[ℂ] E)
    (hJ : OrthogonalFamily ℂ H J) (X : E →L[ℂ] F) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X := sorry
/-- equality when the `J i` form a Hilbert sum -/
theorem hsSq_sum_hilbertSum [CompleteSpace E] {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] {J : ∀ i, H i →ₗᵢ[ℂ] E}
    (hJ : IsHilbertSum ℂ H J) (X : E →L[ℂ] F) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) = hsSq X := sorry
/-- lower semicontinuity of the trace norm under WOT limits of finite sums -/
theorem traceNorm_le_of_tendsto (X : E →L[ℂ] F) (Xn : ℕ → E →L[ℂ] F) (c : ℝ≥0∞)
    (h : ∀ e f, Filter.Tendsto (fun n => ⟪f, Xn n e⟫_ℂ) Filter.atTop (nhds ⟪f, X e⟫_ℂ))
    (hc : ∀ n, traceNorm (Xn n) ≤ c) : traceNorm X ≤ c := sorry
theorem traceNorm_add_le (X Y : E →L[ℂ] F) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := sorry
end Schatten

/-! # 1. Frame error -/
section FrameError
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval frame (Mathlib's inner product is conjugate linear in the FIRST slot; only norms
occur so no conjugation issue). -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- `d(A,B)` of (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)}

variable [FiniteDimensional ℂ H]

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
theorem frameError_smul (A B : H →L[ℂ] H) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := sorry   -- (1.3)

/-- Lemma 2.1 (i). -/
theorem frameError_le_of_intertwiner {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] L) (C D : L →L[ℂ] L)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- diagonal matrix as operator on `ℂⁿ` -/
def diagCLM {n : ℕ} (x : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))

/-- Lemma 2.1 (ii): the analysis map of a Parseval frame -/
def frameIsometry {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) :
    H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  sorry -- u ↦ (⟪ψ ν, u⟫)_ν

theorem frameIsometry_intertwiner {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ)
    (x y : Fin n → ℝ) (A B : H →L[ℂ] H) :
    hsSq (diagCLM x ∘L (frameIsometry ψ hψ).toContinuousLinearMap -
          (frameIsometry ψ hψ).toContinuousLinearMap ∘L A) +
    hsSq (diagCLM y ∘L (frameIsometry ψ hψ).toContinuousLinearMap -
          (frameIsometry ψ hψ).toContinuousLinearMap ∘L B) =
    ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)) := sorry

/-- Trace test: Step 1 of Prop 5.1. -/
theorem frameError_ge_trace (A B Y : H →L[ℂ] H)
    (hY : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
      ‖(A - (x : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2 + ‖(B - (y : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := sorry
end FrameError

/-! # 2. Block diagonal operators and the direct sum `T ⊕ S` -/
section Blocks

/-- `T ⊕ S` on `H ⊕₂ K`. -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- `T = ⊕ⱼ (Aⱼ + i Bⱼ)` w.r.t. the Hilbert-sum decomposition `V` of `H`. -/
structure IsBlockDiag {ι : Type*} {G : ι → Type*} {H : Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : ∀ i, G i →ₗᵢ[ℂ] H) (A B : ∀ i, G i →L[ℂ] G i) (T : H →L[ℂ] H) : Prop where
  isHilbertSum : IsHilbertSum ℂ G V
  selfAdjA : ∀ i, IsSelfAdjoint (A i)
  selfAdjB : ∀ i, IsSelfAdjoint (B i)
  intertwine : ∀ i, T ∘L (V i).toContinuousLinearMap =
    (V i).toContinuousLinearMap ∘L (A i + Complex.I • B i)

/-- inclusion of the `i`-th summand into `lp G 2` as a linear isometry -/
def lpIncl {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] (i : ι) : G i →ₗᵢ[ℂ] lp G 2 :=
  { (lp.singleContinuousLinearMap ℂ G 2 i : G i →L[ℂ] lp G 2) with
    norm_map' := fun x => lp.norm_single (by norm_num) i x }

/-- existence of the block diagonal sum on `lp` -/
theorem exists_blockDiag {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
    (A B : ∀ i, G i →L[ℂ] G i) (hA : ∀ i, IsSelfAdjoint (A i)) (hB : ∀ i, IsSelfAdjoint (B i))
    (hbdd : ∃ C, ∀ i, ‖A i‖ ≤ C ∧ ‖B i‖ ≤ C) :
    ∃ T : lp G 2 →L[ℂ] lp G 2, IsBlockDiag (lpIncl G) A B T := sorry
end Blocks


/-! # 3. Theorem 1.1 (a) -/
section PartA

/-- `inf_{S,M} ‖T ⊕ S − M‖₂²`, over all Hilbert spaces `K` and bounded `S`, normal `M`. -/
def dilationDefect {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hsSq (dsum T S - M)

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, FiniteDimensional ℂ (G i)]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ∀ i, G i →ₗᵢ[ℂ] H} {A B : ∀ i, G i →L[ℂ] G i} {T : H →L[ℂ] H}

/-- Lower bound in (1.4). Proof: Lemma 2.1(i) with `J = (inclusion of H into H ⊕ K) ∘ Vⱼ`,
`hsSq_sum_orthogonal`, and `‖Re E‖₂² + ‖Im E‖₂² = ‖E‖₂²` (parallelogram + adjoint). -/
theorem lower_bound (hT : IsBlockDiag V A B T) (K : Type) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (S : K →L[ℂ] K)
    (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) [IsStarNormal M] :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (dsum T S - M) := sorry

/-- Abstract dilation step (second half of the upper bound).  Given an isometry `J : H → K₀` and a
normal `M₀` on `K₀`, with `K = (range J)ᗮ`, `S = Q M₀|_K`, `M = W* M₀ W`. -/
theorem dilation_of_isometry {K₀ : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) [IsStarNormal M₀] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧
      hsSq (dsum T S - M) ≤
        hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T) ∧
      (IsHS (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) →
       IsHS (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T) →
       IsTraceClass (selfComm S)) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-- Upper bound, first half: near optimal frames glue to `J : H → ⊕ⱼ ℂ^{nⱼ}`, `M₀ = C + iD`
with `‖CJ − JA‖₂² + ‖DJ − JB‖₂² ≤ ∑ d + δ`. -/
theorem exists_normal_intertwiner (hT : IsBlockDiag V A B T)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀), IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
      hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T)
        ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ ∧
      (IsCompactOperator T → IsCompactOperator M₀) := sorry

/-- **Theorem 1.1 (a)**, (1.4). -/
theorem theorem_1_1_a (hT : IsBlockDiag V A B T) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationDefect T ∧
    dilationDefect T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry

/-- Theorem 1.1 (a), the "in particular" and the extra properties. -/
theorem theorem_1_1_a_exists (hT : IsBlockDiag V A B T)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M) ∧ IsTraceClass (selfComm S) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
end PartA

/-! # 4. Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]

abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- sign `s(p,q)`: `-1` iff `p = 0` and `1 ≤ q ≤ L/2` (representatives in `0..L-1`). -/
def sgn (x : Tor L) : ℝ := if x.1 = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def Ushift : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.of fun x y => if x = y + (1, 0) then (sgn L y : ℂ) else 0)
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vshift : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.of fun x y => if x = y + (0, 1) then (1 : ℂ) else 0)

def AL : HL L →L[ℂ] HL L := (2⁻¹ : ℂ) • (Ushift L + adjoint (Ushift L))
def BL : HL L →L[ℂ] HL L := (2⁻¹ : ℂ) • (Vshift L + adjoint (Vshift L))

theorem Ushift_unitary : Ushift L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vshift_unitary : Vshift L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
theorem BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry

/-- Lemma 4.1 -/
theorem lemma_4_1 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (Ushift L * Vshift L - Vshift L * Ushift L) = 8 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- integer boundary of the square `[-r, r+1]²` -/
def loopZ (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) (r + 1) ×ˢ Finset.Icc (-(r : ℤ)) (r + 1)).filter
    fun p => p.1 = -(r : ℤ) ∨ p.1 = r + 1 ∨ p.2 = -(r : ℤ) ∨ p.2 = r + 1
/-- its image `γ_r` in the torus -/
def loop (r : ℕ) : Finset (Tor L) := (loopZ r).image fun p => ((p.1 : ZMod L), (p.2 : ZMod L))

theorem card_loop (m r : ℕ) (hL : L = 8 * m) (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (m : ℕ) (hL : L = 8 * m) {r s : ℕ} (hr : r < m) (hs : s < m) (hrs : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` (4.2), `ℓ_r = 4(2r+1)` -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.diagonal fun x => ∑ r ∈ Finset.range m,
      if x ∈ loop L r then ((4 : ℝ) / (4 * (2 * r + 1)) ^ 2 : ℝ) else (0 : ℂ))

/-- (4.3) -/
theorem trace_WL (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    (1 / 2 : ℝ) * Real.log (L / 4) ≤ (LinearMap.trace ℂ (HL L) (WL L m : HL L →ₗ[ℂ] HL L)).re := sorry

/-- Core of Lemma 4.2: a unimodular cycle with holonomy `-1` (`2‖v‖ ≤ ℓ‖(1-R)v‖`). -/
theorem cycle_lemma {ℓ : ℕ} [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) (v : ZMod ℓ → ℂ) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v i - θ i * v (i - 1)‖ ^ 2 := sorry

/-- Lemma 4.2 -/
theorem lemma_4_2 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (⟪u, WL L m u⟫_ℂ).re ≤
      ‖(Ushift L - ζ • (1 : HL L →L[ℂ] HL L)) u‖ ^ 2 +
      ‖(Vshift L - η • (1 : HL L →L[ℂ] HL L)) u‖ ^ 2 := sorry
end Torus

/-! # 5. Logarithmic growth -/
section LogGrowth

/-- STANDARD FACT (not in Mathlib; smooth bump on the circle has `∑|k||c_k| < ∞`). -/
axiom exists_bump : ∃ (f : ℂ → ℂ) (c : ℤ → ℂ),
    Continuous f ∧
    (∀ z : ℂ, ‖z‖ = 1 → (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1 ∧ (f z ≠ 0 → 1 / 2 ≤ z.im)) ∧
    (∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0) ∧
    Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖) ∧
    ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for unitary `R` (in finite dimension), `f = ∑ c_k z^k`. -/
theorem hsSq_comm_fourier {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) (c : ℤ → ℂ)
    (hc : Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖)) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) :
    hsSq (X * cfc f R - cfc f R * X) ≤
      ENNReal.ofReal ((∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2) * hsSq (X * R - R * X) := sorry

/-- Step 1 pointwise estimate: if `|g| ≤ 4 |Re z - x|` on `T` then `‖g(U) v‖ ≤ 4 ‖(Re U - x) v‖`. -/
theorem cfc_unitary_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) (g : ℂ → ℂ)
    (x : ℝ) (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ 4 * |z.re - x|) (v : E) :
    ‖cfc g U v‖ ≤ 4 * ‖((2⁻¹ : ℂ) • (U + adjoint U) - (x : ℂ) • 1) v‖ := sorry

/-- **Proposition 5.1** -/
theorem proposition_5_1 : ∃ c : ℝ, 0 < c ∧ ∃ C₀ : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
end LogGrowth

/-! # 6. Part (b) -/
section PartB

/-- `Lⱼ = 8 · 2^(8^j)` , `λⱼ = 2^{-j}` -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩
def lam (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

/-- the Hilbert space `⊕ⱼ ℓ²(Tor Lⱼ)` and the operator `T = ⊕ⱼ λⱼ (A_{Lⱼ} + i B_{Lⱼ})` -/
abbrev Hb := lp (fun j : ℕ => HL (Lseq j)) 2
theorem exists_T : ∃ T : Hb →L[ℂ] Hb,
    IsBlockDiag (lpIncl (fun j : ℕ => HL (Lseq j)))
      (fun j => (lam j : ℂ) • AL (Lseq j)) (fun j => (lam j : ℂ) • BL (Lseq j)) T := sorry

theorem blockDiag_compact {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ∀ i, G i →ₗᵢ[ℂ] H} {A B : ∀ i, G i →L[ℂ] G i} {T : H →L[ℂ] H}
    (hT : IsBlockDiag V A B T) (h : Filter.Tendsto (fun i => ‖A i‖ + ‖B i‖) Filter.cofinite (nhds 0)) :
    IsCompactOperator T := sorry

/-- `[T*,T] = 2i ∑ⱼ λⱼ² [Aⱼ,Bⱼ]` is trace class when `∑ λⱼ² ‖[Aⱼ,Bⱼ]‖₁ < ∞` -/
theorem blockDiag_selfComm_traceClass {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ∀ i, G i →ₗᵢ[ℂ] H} {A B : ∀ i, G i →L[ℂ] G i} {T : H →L[ℂ] H}
    (hT : IsBlockDiag V A B T) (h : ∑' i, traceNorm (A i * B i - B i * A i) < ∞) :
    IsTraceClass (selfComm T) := sorry

/-- unbounded frame errors of the blocks -/
theorem not_summable_frameError :
    ¬ Summable (fun j : ℕ => frameError ((lam j : ℂ) • AL (Lseq j)) ((lam j : ℂ) • BL (Lseq j))) := sorry

/-- **Theorem 1.1 (b)** -/
theorem theorem_1_1_b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsTraceClass (selfComm T) ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
        ¬ IsHS (dsum T S - M) := sorry

/-- Example 6.1 -/
def pauliA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0]
def pauliB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]
theorem example_6_1 : frameError pauliA pauliB = 2 := sorry
end PartB

end NormalDilation
