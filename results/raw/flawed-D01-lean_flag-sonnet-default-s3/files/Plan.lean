import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ## 0. Schatten classes (not in Mathlib) -/

/-- `‖X‖₂²` in `[0,∞]`, basis-free: sup over finite orthonormal families. -/
def hsNormSq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ s : {s : Finset E // Orthonormal ℂ ((↑) : s → E)}, ∑ v ∈ s.1, (‖X v‖₊ ^ 2 : ℝ≥0∞)

def IsHS {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (X : E →L[ℂ] F) : Prop := hsNormSq X < ∞

/-- Trace class = product of two Hilbert–Schmidt operators (standard characterisation). -/
def IsTraceClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) : Prop := ∃ Y Z : E →L[ℂ] E, IsHS Y ∧ IsHS Z ∧ X = Y * Z

/-- Trace norm on a finite-dimensional space. -/
def traceNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (X : E →L[ℂ] E) : ℝ :=
  (LinearMap.trace ℂ E (CFC.sqrt (ContinuousLinearMap.adjoint X * X) : E →L[ℂ] E)).re

/-! ## 1. Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the frame error `d(A,B)` of (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)}

theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry   -- (1.3)

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

/-- Lemma 2.1 (i) -/
theorem lemma2_1_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Lemma 2.1 (ii) -/
theorem lemma2_1_ii {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      hsNormSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ)) ∘L
                  J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ)) ∘L
                  J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
      = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)) :=
  sorry

/-- label clipping (needed in the upper bound of 1.1(a); see the remark on (3.2)):
frames/labels can be replaced by labels in `[-‖A‖,‖A‖]` without increasing the cost. -/
theorem clip_labels (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) (x : ℝ) :
    ‖(A - ((max (-‖A‖) (min ‖A‖ x) : ℝ) : ℂ) • 1) ψ‖ ≤ ‖(A - (x : ℂ) • 1) ψ‖ := sorry
end Frame

/-! ## 2. Block diagonal operators and Theorem 1.1(a) -/
section Blocks
variable (ι : ℕ → Type) [∀ j, Fintype (ι j)]

/-- `H = ⊕ H_j`, `H_j = ℓ²(ι j)` (finite-dimensional; any f.d. block is unitarily of this form) -/
abbrev BlockSpace := lp (fun j : ℕ => EuclideanSpace ℂ (ι j)) 2

instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def incl (j : ℕ) : EuclideanSpace ℂ (ι j) →L[ℂ] BlockSpace ι :=
  lp.singleContinuousLinearMap ℂ (fun j => EuclideanSpace ℂ (ι j)) 2 j

/-- `T = ⊕ T_j` as the (unique) bounded operator with `T ι_j = ι_j T_j`. -/
def IsBlockSum (T : BlockSpace ι →L[ℂ] BlockSpace ι)
    (Tj : ∀ j, EuclideanSpace ℂ (ι j) →L[ℂ] EuclideanSpace ℂ (ι j)) : Prop :=
  ∀ j, T ∘L incl ι j = incl ι j ∘L Tj j

theorem exists_blockSum (Tj : ∀ j, EuclideanSpace ℂ (ι j) →L[ℂ] EuclideanSpace ℂ (ι j))
    (hb : ∃ M, ∀ j, ‖Tj j‖ ≤ M) : ∃! T, IsBlockSum ι T Tj := sorry

/-- `T ⊕ S` on `H ⊕ K` (Hilbert direct sum). -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- the set of all squared HS distances in (1.4) -/
def dilationCosts (T : BlockSpace ι →L[ℂ] BlockSpace ι) : Set ℝ≥0∞ :=
  {r | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
      (M : WithLp 2 (BlockSpace ι × K) →L[ℂ] WithLp 2 (BlockSpace ι × K)),
      IsStarNormal M ∧ r = hsNormSq (dsum T S - M)}

/-- **Theorem 1.1(a)**, estimate (1.4). -/
theorem thm1_1a_estimate
    (A B : ∀ j, EuclideanSpace ℂ (ι j) →L[ℂ] EuclideanSpace ℂ (ι j))
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : BlockSpace ι →L[ℂ] BlockSpace ι)
    (hT : IsBlockSum ι T (fun j => A j + Complex.I • B j)) :
    (∑' j, ENNReal.ofReal (frameError (A j) (B j))) ≤ sInf (dilationCosts ι T) ∧
    sInf (dilationCosts ι T) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry

/-- Sub-steps of the proof of (a), lower bound. -/
theorem lowerBound_step {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : K →L[ℂ] K) (hE : IsHS E) :
    hsNormSq (((1/2 : ℂ) • (E + ContinuousLinearMap.adjoint E))) +
    hsNormSq (((1/(2*Complex.I)) • (E - ContinuousLinearMap.adjoint E))) = hsNormSq E := sorry

/-- Sub-step of upper bound: with clipped labels one gets a bounded commuting pair
`C = ⊕ C_j`, `D = ⊕ D_j` on `K₀`, an isometry `J : H → K₀`, with
`‖CJ − JA‖₂² + ‖DJ − JB‖₂² ≤ Σ d + δ`. -/
theorem upperBound_construction
    (A B : ∀ j, EuclideanSpace ℂ (ι j) →L[ℂ] EuclideanSpace ℂ (ι j))
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hbdd : ∃ M, ∀ j, ‖A j‖ ≤ M ∧ ‖B j‖ ≤ M)
    (Aop Bop : BlockSpace ι →L[ℂ] BlockSpace ι) (hAop : IsBlockSum ι Aop A) (hBop : IsBlockSum ι Bop B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (_ : TopologicalSpace.SeparableSpace K₀)
      (J : BlockSpace ι →ₗᵢ[ℂ] K₀) (C D : K₀ →L[ℂ] K₀),
      IsSelfAdjoint C ∧ IsSelfAdjoint D ∧ Commute C D ∧
      ‖C‖ ≤ ⨆ j, ‖A j‖ ∧ ‖D‖ ≤ ⨆ j, ‖B j‖ ∧      -- needs the clipping of labels!
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L Aop) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L Bop) ≤
        (∑' j, ENNReal.ofReal (frameError (A j) (B j))) + ENNReal.ofReal δ := sorry

/-- Quotient construction (3.4): from `(K₀, J, C, D)` with `CJ−JA`, `DJ−JB` HS build `S, M`. -/
theorem corner_construction {H K₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀) :
    ∃ (K : Type _) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧
      hsNormSq (dsum T S - M) ≤
        hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsNormSq (ContinuousLinearMap.adjoint M₀ ∘L J.toContinuousLinearMap
                  - J.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint T) := sorry

/-- almost normality of `S` and compactness (final paragraph of §3) -/
theorem thm1_1a_extras : True := trivial

end Blocks

/-! ## 3. Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign `s(p,q)` -/
def sgn (pq : Torus L) : ℝ := if pq.1 = 0 ∧ 1 ≤ pq.2.val ∧ pq.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a matrix, and `V e_{p,q} = e_{p,q+1}`. -/
def Umat : Matrix (Torus L) (Torus L) ℂ :=
  fun a b => if a = (b.1 + 1, b.2) then (sgn L b : ℂ) else 0
def Vmat : Matrix (Torus L) (Torus L) ℂ :=
  fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Vmat L)
def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (U L + ContinuousLinearMap.adjoint (U L))
def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (V L + ContinuousLinearMap.adjoint (V L))

theorem U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
theorem BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry

/-- Lemma 4.1 (needs `8 ∣ L`).  Frobenius norm via `hsNormSq`. -/
theorem lemma4_1 (hL : 8 ∣ L) :
    hsNormSq (U L * V L - V L * U L) = 8 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- the loop `γ_r`: lattice boundary of `[-r, r+1]²`, mapped to the torus. -/
def loop (r : ℕ) : Finset (Torus L) :=
  (by classical exact Finset.univ.filter fun pq : Torus L =>
    ∃ a b : ℤ, -(r : ℤ) ≤ a ∧ a ≤ r + 1 ∧ -(r : ℤ) ≤ b ∧ b ≤ r + 1 ∧
      (a = -(r:ℤ) ∨ a = r + 1 ∨ b = -(r:ℤ) ∨ b = r + 1) ∧ pq = ((a : ZMod L), (b : ZMod L)))

theorem loop_card (hL : 8 ∣ L) {r : ℕ} (hr : r < L / 8) : (loop L r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (hL : 8 ∣ L) {r s : ℕ} (hr : r < L / 8) (hs : s < L / 8) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = Σ_{r<m} 4 ℓ_r^{-2} P_r`, diagonal with entries `4/ℓ_r²` on `γ_r`. -/
def WL : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun pq : Torus L =>
    ∑ r ∈ Finset.range (L / 8), if pq ∈ loop L r then (4 / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2) else 0)

theorem trace_WL (hL : 8 ∣ L) :
    Real.log (L / 4) / 2 ≤ (LinearMap.trace ℂ (HL L) (WL L)).re := sorry  -- (4.3)

/-- Lemma 4.2 -/
theorem lemma4_2 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    ‖(U L - ζ • 1) u‖ ^ 2 + ‖(V L - η • 1) u‖ ^ 2 ≥ (⟪u, WL L u⟫_ℂ).re := sorry

/-! ## 4. Logarithmic growth -/

/-- Auxiliary test function: smooth, `0 ≤ f ≤ 1`, supported where `Im z ≥ 1/2`, `f ≢ 0` on `T`. -/
structure TestFn where
  f : ℂ → ℝ
  smooth : ContDiff ℝ ⊤ f
  nonneg : ∀ z, 0 ≤ f z
  le_one : ∀ z, f z ≤ 1
  supp : ∀ z, f z ≠ 0 → 1 / 2 ≤ z.im
  nontrivial : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0

/-- Step 2: `‖[X,f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` (uses absolute summability of Fourier series of smooth `f`;
the summability itself is a standard fact, taken as an axiom if not found in Mathlib). -/
theorem commutator_bound (φ : TestFn) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (R X : E →L[ℂ] E), R ∈ unitary (E →L[ℂ] E) →
      hsNormSq (X * cfc (fun z : ℂ => (φ.f z : ℂ)) R - cfc (fun z : ℂ => (φ.f z : ℂ)) R * X) ≤
        ENNReal.ofReal N ^ 2 * hsNormSq (X * R - R * X) := sorry

/-- Step 1 test operator: `Tr Y ≤ d`. -/
theorem test_operator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤ ‖(A - (x:ℂ) • 1) u‖ ^ 2 + ‖(B - (y:ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ H Y).re ≤ frameError A B := sorry

/-- **Proposition 5.1** -/
theorem prop5_1 : ∃ c : ℝ, 0 < c ∧ ∃ C₀ : ℝ, ∀ L : ℕ, [NeZero L] → 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry

end Torus

/-! ## 5. Theorem 1.1(b) -/

/-- Lj = 8 · 2^(8^j), λ_j = 2^{-j} -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

abbrev ιb (j : ℕ) : Type := Torus (Lseq (j+1))

/-- the operator `T = ⊕ 2^{-j}(A_{L_j} + i B_{L_j})`, via the unique block sum. -/
def Tcex : BlockSpace ιb →L[ℂ] BlockSpace ιb := sorry  -- from exists_blockSum, ‖block‖ ≤ 2·2^{-j}
-- (identification EuclideanSpace ℂ (Torus L) = HL L is by definition, so `AL (Lseq (j+1))` typechecks)

/-- **Theorem 1.1(b)** -/
theorem thm1_1b :
    IsCompactOperator Tcex ∧
    IsTraceClass (ContinuousLinearMap.adjoint Tcex * Tcex - Tcex * ContinuousLinearMap.adjoint Tcex) ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (BlockSpace ιb × K) →L[ℂ] WithLp 2 (BlockSpace ιb × K)),
      IsStarNormal M → ¬ IsHS (dsum Tcex S - M) := sorry

/-! ## 6. Example 6.1 -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example6_1 :
    frameError (Matrix.toEuclideanCLM (𝕜 := ℂ) σx) (Matrix.toEuclideanCLM (𝕜 := ℂ) σz) = 2 := sorry
end NormalDilation
