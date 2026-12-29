import Mathlib

open scoped ComplexConjugate ENNReal InnerProductSpace ComplexStarModule
open Finset

noncomputable section
namespace NormalDilation

/-! ## 0. Infrastructure missing from Mathlib: Hilbert–Schmidt and trace class -/

section Schatten
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `‖X‖₂²`, basis free: the supremum of `∑ ‖X vᵢ‖²` over finite orthonormal families. -/
def hsNormSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → H) (_ : Orthonormal ℂ v), ∑ i, (‖X (v i)‖₊ : ℝ≥0∞) ^ 2

/-- `‖X‖₁`, basis free: sup of `∑ |⟪vᵢ, X uᵢ⟫|` over pairs of finite orthonormal families. -/
def trNorm (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → H) (v : Fin n → K) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, (‖⟪v i, X (u i)⟫_ℂ‖₊ : ℝ≥0∞)

def IsHS (X : H →L[ℂ] K) : Prop := hsNormSq X < ∞
def IsTraceClass (X : H →L[ℂ] K) : Prop := trNorm X < ∞

/-- almost normal: `[T*, T] ∈ S₁` -/
def IsAlmostNormal (T : H →L[ℂ] H) : Prop := IsTraceClass (star T * T - T * star T)

/-- the Hilbert direct sum `T ⊕ S` on `WithLp 2 (H × K)`. -/
def dsum {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-! Facts about `hsNormSq`, `trNorm` to be proved (elementary, via the definitions) -/

/-- basis independence: agrees with `∑' i, ‖X (b i)‖²` for every Hilbert basis -/
theorem hsNormSq_eq_tsum {ι : Type} (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] K) :
    hsNormSq X = ∑' i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry

theorem hsNormSq_adjoint (X : H →L[ℂ] K) :
    hsNormSq (X.adjoint) = hsNormSq X := sorry

theorem hsNormSq_add_le_parallelogram (X Y : H →L[ℂ] K) :
    hsNormSq (X + Y) + hsNormSq (X - Y) = 2 * (hsNormSq X + hsNormSq Y) := sorry

theorem hsNormSq_comp_le (X : H →L[ℂ] K) {H' : Type} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (W : H' →L[ℂ] H) :
    hsNormSq (X ∘L W) ≤ (‖W‖₊ : ℝ≥0∞) ^ 2 * hsNormSq X := sorry
theorem hsNormSq_comp_le' {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    (X : H →L[ℂ] K) (W : K →L[ℂ] K') :
    hsNormSq (W ∘L X) ≤ (‖W‖₊ : ℝ≥0∞) ^ 2 * hsNormSq X := sorry

theorem hsNormSq_isometry_comp (X : H →L[ℂ] K) {H' : Type} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (J : H' →ₗᵢ[ℂ] H) :
    hsNormSq (X ∘L J.toContinuousLinearMap) ≤ hsNormSq X := sorry

/-- for selfadjoint `R, I`: `‖R + iI‖₂² = ‖R‖₂² + ‖I‖₂²` (used in the lower bound of (a)) -/
theorem hsNormSq_re_im (E : H →L[ℂ] H) :
    hsNormSq E = hsNormSq (ℜ E : H →L[ℂ] H) + hsNormSq (ℑ E : H →L[ℂ] H) := sorry

/-- columns along a family of isometries with mutually orthogonal ranges -/
theorem sum_hsNormSq_comp_le {ι : Type} {G : ι → Type} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] (J : ∀ i, G i →ₗᵢ[ℂ] H)
    (hJ : ∀ i j, i ≠ j → ∀ x y, ⟪J i x, J j y⟫_ℂ = 0) (X : H →L[ℂ] K) :
    ∑' i, hsNormSq (X ∘L (J i).toContinuousLinearMap) ≤ hsNormSq X := sorry

theorem trNorm_add_le (X Y : H →L[ℂ] K) : trNorm (X + Y) ≤ trNorm X + trNorm Y := sorry
/-- invariance under unitaries (all that is needed in Lemma 4.1) -/
theorem trNorm_unitary_conj (X : H →L[ℂ] H) (U W : H ≃ₗᵢ[ℂ] H) :
    trNorm (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L X ∘L
      W.toContinuousLinearEquiv.toContinuousLinearMap) = trNorm X := sorry
-- direct sums of trace class operators: `‖⊕ Xⱼ‖₁ ≤ ∑ ‖Xⱼ‖₁` (stated in §5)
end Schatten

/-! ## 1. Frame error -/

section FrameError
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- diagonal operator `diag(x)` on `ℂⁿ` -/
def diagOp {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))

/-- Parseval frame `(ψ ν)_{ν < n}` -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- `d(A,B)` of (1.2): infimum over finite Parseval frames and real labels. -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  ⨅ (c : Σ n : ℕ, { ψ : Fin n → H // IsParsevalFrame ψ } × (Fin n → ℝ) × (Fin n → ℝ)),
    ∑ ν, (‖A (c.2.1.1 ν) - (c.2.2.1 ν : ℂ) • c.2.1.1 ν‖ ^ 2
        + ‖B (c.2.1.1 ν) - (c.2.2.2 ν : ℂ) • c.2.1.1 ν‖ ^ 2)

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
theorem frameError_smul (A B : H →L[ℂ] H) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := sorry   -- (1.3)

theorem isParsevalFrame_iff_trace {n : ℕ} (ψ : Fin n → H) :
    IsParsevalFrame ψ ↔ ∀ X : H →L[ℂ] H, ∑ ν, ⟪ψ ν, X (ψ ν)⟫_ℂ = LinearMap.trace ℂ H X := sorry

/-- analysis operator `J u = (⟨u, ψ ν⟩)_ν` -/
def analysis {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun ν => ⟪ψ ν, u⟫_ℂ)
      map_add' := fun u v => by ext ν; simp [inner_add_right]
      map_smul' := fun c u => by ext ν; simp [inner_smul_right] }

/-- **Lemma 2.1 (ii)** -/
theorem lemma21_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    (∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n), J.toContinuousLinearMap = analysis ψ) ∧
    hsNormSq (diagOp x ∘L analysis ψ - analysis ψ ∘L A)
    + hsNormSq (diagOp y ∘L analysis ψ - analysis ψ ∘L B)
    = ENNReal.ofReal (∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)) :=
  sorry

/-- STANDARD RESULT (spectral theorem, Borel functional calculus for a commuting pair):
commuting selfadjoint `C, D` are within `δ` in norm of a commuting pair with finite joint spectrum. -/
axiom spectral_finite_approx {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → K →L[ℂ] K) (x y : ι → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧ (∀ k l, k ≠ l → E k * E l = 0) ∧
      ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- **Lemma 2.1 (i)** -/
theorem lemma21_i {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry
end FrameError

/-! ## 2. Block diagonal operators, the dilation distance, Theorem 1.1(a) -/

section PartA
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

/-- `⊕ⱼ Tⱼ` on `ℓ²-⨁ Hⱼ` -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ j, ‖T j‖ ≤ C) :
    lp H 2 →L[ℂ] lp H 2 := lp.mapCLM 2 T hC hT

/-- `inf_{S,M} ‖T ⊕ S − M‖₂²` (K ranges over `Type`; separable `K` suffice, see notes) -/
def dilationDist {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hsNormSq (dsum T S - M)

/-- normal ⟺ real and imaginary parts commute (bridge to Mathlib's `IsStarNormal`) -/
theorem isStarNormal_iff_commute {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : K →L[ℂ] K) :
    IsStarNormal M ↔ Commute (ℜ M : K →L[ℂ] K) (ℑ M : K →L[ℂ] K) := sorry

/-! ### Lower bound -/
theorem partA_lower (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ j, ‖A j + Complex.I • B j‖ ≤ C) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤
      dilationDist (blockDiag (fun j => A j + Complex.I • B j) C hC hT) := sorry

/-! ### Upper bound; abstract compression lemma (the end of the proof, (3.4)) -/

/-- Given an isometry `J : H → K₀`, a bounded normal `M₀` on `K₀` with `F = M₀J − JT`,
`F' = M₀*J − JT*` : there are `K, S, M` with `‖T⊕S−M‖₂² ≤ ‖F‖₂² + ‖F'‖₂²`; moreover `S` is
almost normal if `F, F'` are HS, and `S, M` compact if `T, M₀` are. -/
theorem compression_lemma {H K₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
      hsNormSq (dsum T S - M) ≤
          hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsNormSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      (IsHS (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) →
        IsHS (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) →
        IsAlmostNormal S) ∧
      (IsCompactOperator T → IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) :=
  sorry

/-- Choice of near-optimal frames, with `εⱼ ≤ d + δ 2⁻ʲ`; gives the global `J, C, D` and (3.3).
The conclusion packages `K₀ = ⨁ ℂ^{nⱼ}`, `J = ⊕ Jⱼ`, `M₀ = C + iD`. -/
theorem partA_construction (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ j, ‖A j + Complex.I • B j‖ ≤ C) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) :
    ∃ (n : ℕ → ℕ) (J : lp H 2 →ₗᵢ[ℂ] lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2)
      (M₀ : lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2 →L[ℂ] lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2),
      IsStarNormal M₀ ∧
      hsNormSq (M₀ ∘L J.toContinuousLinearMap
          - J.toContinuousLinearMap ∘L blockDiag (fun j => A j + Complex.I • B j) C hC hT)
        + hsNormSq (star M₀ ∘L J.toContinuousLinearMap
          - J.toContinuousLinearMap ∘L star (blockDiag (fun j => A j + Complex.I • B j) C hC hT))
      ≤ 2 * (∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ) := sorry

/-- **Theorem 1.1(a)** -/
theorem theorem_1_1_a (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ j, ‖A j + Complex.I • B j‖ ≤ C) :
    let T := blockDiag (fun j => A j + Complex.I • B j) C hC hT
    (∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationDist T ∧
      dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j))) ∧
    ((∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) (_ : IsStarNormal M),
        IsHS (dsum T S - M)) ↔ ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) ∧
    (∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞ →
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) (_ : IsStarNormal M),
        IsHS (dsum T S - M) ∧ IsAlmostNormal S ∧
        (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M)) := sorry
end PartA

/-! ## 3. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- the sign `s(p,q)`: `-1` iff `p = 0` and `1 ≤ q ≤ L/2` -/
def sgn (x : Torus L) : ℂ := if x.1 = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a matrix -/
def Umat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun x y => if x = (y.1 + 1, y.2) then sgn L y else 0
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vmat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun x y => if x = (y.1, y.2 + 1) then 1 else 0

def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Vmat L)
def AL : HL L →L[ℂ] HL L := (ℜ (U L) : HL L →L[ℂ] HL L)
def BL : HL L →L[ℂ] HL L := (ℜ (V L) : HL L →L[ℂ] HL L)

theorem U_mem_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_mem_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- **Lemma 4.1** (`8 ∣ L`) -/
theorem lemma41 (hL : 8 ∣ L) :
    hsNormSq (U L * V L - V L * U L) = 8 ∧ trNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- boundary loop `γ_r` of the square `[-r, r+1]²`, as a finset of the torus -/
def loop (r : ℕ) : Finset (Torus L) :=
  ((Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1) ×ˢ Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)).filter
    fun z : ℤ × ℤ => z.1 = -(r : ℤ) ∨ z.1 = (r : ℤ) + 1 ∨ z.2 = -(r : ℤ) ∨ z.2 = (r : ℤ) + 1).image
    fun z => ((z.1 : ZMod L), (z.2 : ZMod L))

def loopLen (r : ℕ) : ℝ := 4 * (2 * r + 1)

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r`, `m = L/8` -/
def WL : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.diagonal fun x => ∑ r ∈ range (L / 8), if x ∈ loop L r then ((4 / loopLen r ^ 2 : ℝ) : ℂ) else 0)

theorem loop_card (hL : 8 ∣ L) (r : ℕ) (hr : r < L / 8) : (loop L r).card = 4 * (2 * r + 1) := sorry
theorem loops_disjoint (hL : 8 ∣ L) (r s : ℕ) (hr : r < L / 8) (hs : s < L / 8) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

theorem WL_nonneg : 0 ≤ WL L := sorry   -- positivity in the C*-order
/-- (4.3) -/
theorem trace_WL (hL : 8 ∣ L) :
    (1 / 2 : ℝ) * Real.log (L / 4) ≤ (LinearMap.trace ℂ (HL L) (WL L)).re := sorry

/-- **Lemma 4.2** -/
theorem lemma42 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (⟪u, WL L u⟫_ℂ).re ≤ ‖(U L - ζ • 1) u‖ ^ 2 + ‖(V L - η • 1) u‖ ^ 2 := sorry
end Torus

/-! ## 4. Logarithmic growth of the frame error (Prop. 5.1) -/
section Growth
variable (L : ℕ) [NeZero L]

/-- step 1: a test operator bounds `d` from below by its trace -/
theorem frameError_ge_trace (Y : HL L →L[ℂ] HL L) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : HL L) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ (HL L) Y).re ≤ frameError (AL L) (BL L) := sorry

/-- A fixed smooth symbol, given by an absolutely convergent Fourier series with `∑|k||cₖ| < ∞`,
`0 ≤ f ≤ 1`, supported in `Im z ≥ 1/2`, `f ≢ 0`.  Existence is a routine fact about smooth
bump functions on the circle (decay of Fourier coefficients); may be taken as an axiom. -/
structure Symbol where
  c : ℤ → ℂ
  summable : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖
  f : ℂ → ℂ := fun z => ∑' k : ℤ, c k * z ^ k
  real_range : ∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ f z = t
  support : ∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0
  nonzero : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0

axiom exists_symbol : Nonempty Symbol

variable (σ : Symbol)
/-- `f(R)` by the continuous functional calculus (unitary `R`, `f` continuous on the spectrum) -/
def fcalc (R : HL L →L[ℂ] HL L) : HL L →L[ℂ] HL L := cfc σ.f R

/-- `f(R) = ∑ cₖ Rᵏ` for unitary `R` -/
theorem fcalc_eq_tsum (R : HL L →L[ℂ] HL L) (hR : R ∈ unitary _) :
    fcalc L σ R = ∑' k : ℤ, σ.c k • (((⟨R, hR⟩ : unitary (HL L →L[ℂ] HL L)) ^ k : unitary (HL L →L[ℂ] HL L)) : HL L →L[ℂ] HL L) := sorry

/-- Step 2, `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` -/
theorem comm_fcalc_le (R X : HL L →L[ℂ] HL L) (hR : R ∈ unitary _) :
    hsNormSq (X * fcalc L σ R - fcalc L σ R * X)
      ≤ ENNReal.ofReal ((∑' k : ℤ, |(k : ℝ)| * ‖σ.c k‖) ^ 2) * hsNormSq (X * R - R * X) := sorry

/-- the test operator (5.2) -/
def YL : HL L →L[ℂ] HL L :=
  let F := fcalc L σ (U L) * fcalc L σ (V L)
  let K1 := AL L * fcalc L σ (V L) - fcalc L σ (V L) * AL L
  let K2 := (V L * fcalc L σ (U L) - fcalc L σ (U L) * V L) * fcalc L σ (V L)
  (1 / 32 : ℂ) • (star F * WL L * F) - star K1 * K1 - (1 / 16 : ℂ) • (star K2 * K2)

/-- Step 1: `Y_L` satisfies (5.1) (uses Lemma 4.2 and the functional calculus) -/
theorem YL_test (hL : 8 ∣ L) (u : HL L) (x y : ℝ) :
    (⟪u, YL L σ u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2 := sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4`, `g₀ = ∫|f|²`, for `L ≥ L₀`  -/
theorem diag_FFstar_lower : ∃ (g₀ : ℝ) (L₀ : ℕ), 0 < g₀ ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L →
    ∀ x : Torus L, g₀ ^ 2 / 4 ≤
      ‖(fcalc L σ (U L) * fcalc L σ (V L)).adjoint (EuclideanSpace.single x 1)‖ ^ 2 := sorry

/-- **Proposition 5.1** -/
theorem prop51 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
end Growth

/-! ## 5. Part (b) -/
section PartB

def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by unfold Lj; positivity⟩
abbrev Hb (j : ℕ) := HL (Lj (j + 1))
def lam (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j + 1 : ℤ))

/-- the block operator `T_j = λ_j (A_{L_j} + i B_{L_j})` -/
def Tb (j : ℕ) : Hb j →L[ℂ] Hb j :=
  (lam (j + 1) : ℂ) • (AL (Lj (j + 1)) + Complex.I • BL (Lj (j + 1)))

theorem Tb_norm_le (j : ℕ) : ‖Tb j‖ ≤ 2 * lam (j + 1) := sorry
theorem Tb_norm_le_one (j : ℕ) : ‖Tb j‖ ≤ 1 := sorry
/-- the counterexample `T = ⊕ⱼ λⱼ (A_{Lⱼ} + i B_{Lⱼ})` -/
def Tcounter : lp Hb 2 →L[ℂ] lp Hb 2 := lp.mapCLM 2 Tb zero_le_one Tb_norm_le_one

theorem Tcounter_compact : IsCompactOperator Tcounter := sorry   -- norm limit of finite rank; blocks → 0
/-- `‖⊕ Xⱼ‖₁ ≤ ∑ ‖Xⱼ‖₁` for block diagonal operators -/
theorem trNorm_blockDiag_le : trNorm (star Tcounter * Tcounter - Tcounter * star Tcounter)
    ≤ ∑' j, trNorm (star (Tb j) * Tb j - Tb j * star (Tb j)) := sorry
/-- by (1.1), (1.3), Lemma 4.1: `‖[T*,T]‖₁ ≤ 8 ∑ 4⁻ʲ` -/
theorem Tcounter_almostNormal : IsAlmostNormal Tcounter := sorry
/-- by (1.3), Prop 5.1 : `d(λA, λB) ≥ c 2ʲ log 2 − 4⁻ʲ C₀ → ∞` -/
theorem frameError_blocks_not_summable :
    ¬ Summable fun j => frameError ((lam (j + 1) : ℂ) • AL (Lj (j + 1)))
                                   ((lam (j + 1) : ℂ) • BL (Lj (j + 1))) := sorry

/-- **Theorem 1.1(b)** -/
theorem theorem_1_1_b :
    IsCompactOperator Tcounter ∧ IsAlmostNormal Tcounter ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Hb 2 × K) →L[ℂ] WithLp 2 (lp Hb 2 × K)),
      IsStarNormal M → ¬ IsHS (dsum Tcounter S - M) := sorry
  -- proof: Theorem 1.1(a) (`theorem_1_1_a`) + `frameError_blocks_not_summable`
  --        (note `Re (λ(A+iB)) = λA`, `Im = λB`)

end PartB
end NormalDilation
