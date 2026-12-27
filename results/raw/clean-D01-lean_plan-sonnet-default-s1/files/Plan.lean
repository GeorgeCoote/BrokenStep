import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ## Hilbert–Schmidt norm (not in Mathlib) -/
section HS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `‖X‖₂²` in `[0,∞]`, basis free: sup over finite orthonormal families. -/
def hsNormSq (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ ((↑) : s → H)), ∑ v ∈ s, ENNReal.ofReal (‖X v‖ ^ 2)

def IsHS (X : H →L[ℂ] H) : Prop := hsNormSq X < ∞

/-- Trace class, via the standard characterisation `S₁ = S₂ · S₂`. -/
def IsTraceClass (X : H →L[ℂ] H) : Prop := ∃ Y Z : H →L[ℂ] H, IsHS Y ∧ IsHS Z ∧ X = Y * Z
end HS

/-! ## Frame error -/
section Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Finite Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → E) : Prop := ∀ u : E, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the sum in (1.2) -/
def frameCost (A B : E →ₗ[ℂ] E) {n : ℕ} (ψ : Fin n → E) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2 + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)

/-- Frame error `d(A,B)` (1.2). -/
def frameError (A B : E →ₗ[ℂ] E) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

theorem frameError_nonneg (A B : E →ₗ[ℂ] E) : 0 ≤ frameError A B := sorry
theorem frameError_smul (A B : E →ₗ[ℂ] E) (c : ℝ) :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = c ^ 2 * frameError A B := sorry   -- (1.3)

/-- Hilbert–Schmidt norm squared of a map out of a finite-dimensional space. -/
def hsFin {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (X : E →ₗ[ℂ] K) : ℝ :=
  ∑ i, ‖X (stdOrthonormalBasis ℂ E i)‖ ^ 2

/-- Lemma 2.1 (i) -/
theorem frameError_le_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : E →ₗ[ℂ] E) (J : E →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤
      hsFin ((C : K →ₗ[ℂ] K) ∘ₗ J.toLinearMap - J.toLinearMap ∘ₗ A) +
      hsFin ((D : K →ₗ[ℂ] K) ∘ₗ J.toLinearMap - J.toLinearMap ∘ₗ B) := sorry

/-- Lemma 2.1 (ii) -/
theorem parseval_isometry {n : ℕ} (ψ : Fin n → E) (h : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : E →ₗ[ℂ] E) :
    ∃ J : E →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u i, J u i = ⟪ψ i, u⟫_ℂ) ∧
      hsFin ((Matrix.toEuclideanLin (Matrix.diagonal fun i => (x i : ℂ))) ∘ₗ J.toLinearMap
              - J.toLinearMap ∘ₗ A) +
      hsFin ((Matrix.toEuclideanLin (Matrix.diagonal fun i => (y i : ℂ))) ∘ₗ J.toLinearMap
              - J.toLinearMap ∘ₗ B) = frameCost A B ψ x y := sorry
end Frame

/-! ## Direct sums, block-diagonal operators -/
section Blocks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T ⊕ S` on `H ⊕₂ K`. -/
def dirSum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- "T is the orthogonal direct sum of blocks on finite-dimensional subspaces `V j`":
the `V j` are mutually orthogonal, span `H`, are finite-dimensional, and reduce `T`.
(Avoids constructing `⨁ⱼ Aⱼ + iBⱼ` on `ℓ²`; any family of finite matrices with bounded
direct sum is of this form, via `lp`.) -/
structure BlockDecomp (T : H →L[ℂ] H) (ι : Type*) where
  V : ι → Submodule ℂ H
  fd : ∀ j, FiniteDimensional ℂ (V j)
  orth : OrthogonalFamily ℂ (fun j => V j) (fun j => (V j).subtypeₗᵢ)
  span : (⨆ j, V j) = ⊤
  inv : ∀ j, ∀ v ∈ V j, T v ∈ V j
  invAdj : ∀ j, ∀ v ∈ V j, (ContinuousLinearMap.adjoint T) v ∈ V j

namespace BlockDecomp
variable {T : H →L[ℂ] H} {ι : Type*} (D : BlockDecomp T ι)

/-- real/imag parts of the block `T|_{V j}` -/
def A (j : ι) : D.V j →ₗ[ℂ] D.V j :=
  (1/2 : ℂ) • ((T.toLinearMap.restrict (D.inv j)) +
    ((ContinuousLinearMap.adjoint T).toLinearMap.restrict (D.invAdj j)))
def B (j : ι) : D.V j →ₗ[ℂ] D.V j :=
  (1/(2*I)) • ((T.toLinearMap.restrict (D.inv j)) -
    ((ContinuousLinearMap.adjoint T).toLinearMap.restrict (D.invAdj j)))

/-- `d(A_j,B_j)` with the finite-dimensionality instance supplied. -/
def blockError (j : ι) : ℝ := by
  haveI := D.fd j
  exact frameError (D.A j) (D.B j)
end BlockDecomp

/-- **Theorem 1.1(a)**, lower bound. -/
theorem thm1_1a_lower {T : H →L[ℂ] H} {ι : Type*} (D : BlockDecomp T ι)
    {K : Type _} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (hM : IsStarNormal M) :
    ENNReal.ofReal (∑' j, D.blockError j) ≤ hsNormSq (dirSum T S - M) ∧
    (¬ Summable D.blockError → ¬ IsHS (dirSum T S - M)) := sorry

/-- **Theorem 1.1(a)**, upper bound. -/
theorem thm1_1a_upper {T : H →L[ℂ] H} {ι : Type*} [Countable ι] (D : BlockDecomp T ι)
    (hsum : Summable D.blockError) :
    ∃ (K : Type _) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧
      hsNormSq (dirSum T S - M) ≤ ENNReal.ofReal (2 * ∑' j, D.blockError j) ∧
      -- S almost normal: [S*,S] trace class
      IsTraceClass (star S * S - S * star S) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

end Blocks

/-! ## Part (b): signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]
abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign `s(p,q)` -/
def sgn (x : Torus L) : ℂ := if x.1 = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def U : HL L →ₗ[ℂ] HL L :=
  Matrix.toEuclideanLin (Matrix.of fun x y : Torus L => if x = (y.1 + 1, y.2) then sgn L y else 0)
/-- `V e_{p,q} = e_{p,q+1}` -/
def V : HL L →ₗ[ℂ] HL L :=
  Matrix.toEuclideanLin (Matrix.of fun x y : Torus L => if x = (y.1, y.2 + 1) then 1 else 0)

def AL : HL L →ₗ[ℂ] HL L := (1/2 : ℂ) • (U L + LinearMap.adjoint (U L))
def BL : HL L →ₗ[ℂ] HL L := (1/2 : ℂ) • (V L + LinearMap.adjoint (V L))

/-- trace norm of an operator on a finite-dimensional space: `Tr |X|` -/
def traceNorm (X : HL L →ₗ[ℂ] HL L) : ℝ :=
  ((LinearMap.toContinuousLinearMap X).adjoint * LinearMap.toContinuousLinearMap X |> CFC.sqrt |>.toLinearMap |> LinearMap.trace ℂ _).re

/-- Lemma 4.1 -/
theorem lemma4_1 (hL : 8 ∣ L) :
    hsFin (U L * V L - V L * U L) = 8 ∧ traceNorm L (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- loops `γ_r`: boundary of the lattice square `[-r, r+1]²` in the torus (as a Finset) -/
def loop (r : ℕ) : Finset (Torus L) :=
  (Finset.Icc (-(r:ℤ)) ((r:ℤ)+1) ×ˢ Finset.Icc (-(r:ℤ)) ((r:ℤ)+1)).filter
    (fun x => x.1 = -(r:ℤ) ∨ x.1 = (r:ℤ)+1 ∨ x.2 = -(r:ℤ) ∨ x.2 = (r:ℤ)+1) |>.image
    (fun x => ((x.1 : ZMod L), (x.2 : ZMod L)))

/-- `W_L = Σ_{r<m} 4 ℓ_r⁻² P_r`, as a diagonal operator, `L = 8m` -/
def WL : HL L →ₗ[ℂ] HL L :=
  Matrix.toEuclideanLin (Matrix.diagonal fun x : Torus L =>
    ∑ r ∈ Finset.range (L / 8), if x ∈ loop L r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2 else 0)

theorem trace_WL (hL : 8 ∣ L) :
    (1/2 : ℝ) * Real.log (2 * (L / 8 : ℕ) + 1) ≤ (LinearMap.trace ℂ _ (WL L)).re := sorry

/-- Lemma 4.2 -/
theorem lemma4_2 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (inner ℂ u (WL L u)).re ≤ ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry

/-- **Theorem 1.1(b)**.  Construction: `H = ℓ²-sum_j HL (Lj)`, `Lj = 8·2^(8^j)`,
`T = ⊕ 2^{-j}(A_{Lj} + i B_{Lj})` (a `BlockDecomp` with `V j = lp.single`-range).
Statement of the result: -/
theorem thm1_1b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → ¬ IsHS (dirSum T S - M) := sorry
end Torus
end NormalDilation
