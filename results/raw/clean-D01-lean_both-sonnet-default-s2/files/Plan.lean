import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

namespace Voiculescu

/-! ## Basic notions (Hilbert–Schmidt / trace norms are not in Mathlib: basis-free definitions) -/

section Norms
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `‖X‖₂² ∈ [0,∞]`, as a sup over finite orthonormal families. -/
noncomputable def hsSq (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ENNReal.ofReal (∑ i, ‖X (e i)‖ ^ 2)

/-- `‖X‖₁ ∈ [0,∞]`. -/
noncomputable def traceNorm (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal (∑ i, ‖⟪f i, X (e i)⟫_ℂ‖)

def IsHS (X : H →L[ℂ] H) : Prop := hsSq X < ∞
def IsTraceClass (X : H →L[ℂ] H) : Prop := traceNorm X < ∞
/-- `[T*,T] ∈ S₁`. -/
def AlmostNormal (T : H →L[ℂ] H) : Prop :=
  IsTraceClass (ContinuousLinearMap.adjoint T * T - T * ContinuousLinearMap.adjoint T)
end Norms

/-! ## Frame error (1.2) -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The cost of a frame with labels. -/
noncomputable def frameCost {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- `d(A,B)`. -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

/-! ### Lemma 2.1 -/
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- (i) `J` an isometry, `C D` commuting self-adjoint bounded. HS norms as `ℝ≥0∞`
    (the inequality is only informative when they are finite; `toReal` is fine here because
    `H` finite-dim makes `C J - J A` finite rank, hence HS). -/
theorem lemma2_1_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    frameError A B ≤
      (∑ i : Fin (Module.finrank ℂ H),
        (‖C (J ((stdOrthonormalBasis ℂ H) i)) - J (A ((stdOrthonormalBasis ℂ H) i))‖ ^ 2 +
         ‖D (J ((stdOrthonormalBasis ℂ H) i)) - J (B ((stdOrthonormalBasis ℂ H) i))‖ ^ 2)) := sorry
-- (finrank-indexed basis: `stdOrthonormalBasis ℂ H : OrthonormalBasis (Fin finrank) ℂ H`;
--  the right side is ‖CJ-JA‖₂²+‖DJ-JB‖₂² computed in that basis.)

/-- (ii) Parseval frame ↔ isometry into `ℂⁿ`; identity of costs. -/
theorem lemma2_1_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪u, ψ ν⟫_ℂ) ∧
      ∑ i : Fin (Module.finrank ℂ H),
        (‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ)))
            (J ((stdOrthonormalBasis ℂ H) i)) - J (A ((stdOrthonormalBasis ℂ H) i))‖ ^ 2 +
         ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ)))
            (J ((stdOrthonormalBasis ℂ H) i)) - J (B ((stdOrthonormalBasis ℂ H) i))‖ ^ 2)
        = frameCost A B ψ x y := sorry
end Frame

/-! ## Theorem 1.1(a), via an orthogonal-block formulation.
`T` on `𝓗` is "a bounded direct sum of finite matrices" iff there is an orthogonal family of
finite-dimensional subspaces `V j` with dense span, each reducing `T`. -/
section PartA
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  [TopologicalSpace.SeparableSpace 𝓗]

/-- Re / Im parts. -/
noncomputable def reP (T : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 := (1/2 : ℂ) • (T + ContinuousLinearMap.adjoint T)
noncomputable def imP (T : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 := (1/(2 * Complex.I)) • (T - ContinuousLinearMap.adjoint T)

/-- Block decomposition data. -/
structure BlockDecomp (T : 𝓗 →L[ℂ] 𝓗) where
  V : ℕ → Submodule ℂ 𝓗
  fd : ∀ j, FiniteDimensional ℂ (V j)
  orth : OrthogonalFamily ℂ (fun j => V j) (fun j => (V j).subtypeₗᵢ)
  dense : (⨆ j, V j).topologicalClosure = ⊤
  inv : ∀ j, ∀ v ∈ V j, T v ∈ V j
  invAdj : ∀ j, ∀ v ∈ V j, ContinuousLinearMap.adjoint T v ∈ V j

/-- The `j`-th block `A_j = (Re T)|_{V j}` as an operator on `V j`. -/
noncomputable def BlockDecomp.reBlock {T : 𝓗 →L[ℂ] 𝓗} (D : BlockDecomp T) (j : ℕ) :
    (D.V j) →L[ℂ] (D.V j) := sorry   -- restrict `reP T` using `D.inv`, `D.invAdj`
noncomputable def BlockDecomp.imBlock {T : 𝓗 →L[ℂ] 𝓗} (D : BlockDecomp T) (j : ℕ) :
    (D.V j) →L[ℂ] (D.V j) := sorry

/-- The set of attainable HS distances: `S` on `K`, `M` normal on `𝓗 × K` (as `WithLp 2`). -/
noncomputable def dilationDist (T : 𝓗 →L[ℂ] 𝓗) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : (WithLp 2 (𝓗 × K)) →L[ℂ] (WithLp 2 (𝓗 × K)))
    (_ : IsStarNormal M),
    hsSq (sorry /- T ⊕ S - M -/ : (WithLp 2 (𝓗 × K)) →L[ℂ] (WithLp 2 (𝓗 × K)))
-- (universe-level: quantify over `K : Type` — suffices because everything is separable.)

/-- **Theorem 1.1(a)**. -/
theorem theorem1_1a (T : 𝓗 →L[ℂ] 𝓗) (D : BlockDecomp T) :
    ENNReal.ofReal 0 + (∑' j, ENNReal.ofReal (frameError (D.reBlock j) (D.imBlock j))) ≤
        dilationDist T ∧
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (D.reBlock j) (D.imBlock j)) := sorry
-- Supplements (state separately, same data):
--   (summable → ∃ S M, T⊕S−M ∈ S₂ ∧ S almost normal), and (T compact → S, M compact).
end PartA

/-! ## Section 4: signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]
abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2`. -/
def sgn (p q : ZMod L) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
noncomputable def Umat : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1 + 1, b.2) then sgn L b.1 b.2 else 0)
/-- `V e_{p,q} = e_{p,q+1}`. -/
noncomputable def Vmat : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0)

noncomputable def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Umat L + ContinuousLinearMap.adjoint (Umat L))
noncomputable def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Vmat L + ContinuousLinearMap.adjoint (Vmat L))

lemma Umat_unitary : Umat L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma Vmat_unitary : Vmat L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (L = 8m, m ≥ 1). `‖·‖₂²` is `hsSq`, `‖·‖₁` is `traceNorm`. -/
lemma lemma4_1 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (Umat L * Vmat L - Vmat L * Umat L) = 8 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

open Classical in
/-- The loop `γ_r`: boundary of the lattice square `[-r, r+1]²`. -/
noncomputable def loop (r : ℕ) : Finset (Tor L) :=
  Finset.univ.filter fun a : Tor L =>
    ∃ (x y : ℤ), (a = ((x : ZMod L), (y : ZMod L))) ∧ -(r:ℤ) ≤ x ∧ x ≤ r + 1 ∧ -(r:ℤ) ≤ y ∧ y ≤ r + 1 ∧
      (x = -(r:ℤ) ∨ x = r + 1 ∨ y = -(r:ℤ) ∨ y = r + 1)

lemma loop_card (m r : ℕ) (hL : L = 8 * m) (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := sorry
lemma loop_disjoint (m r s : ℕ) (hL : L = 8 * m) (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = Σ_r 4 ℓ_r⁻² P_r`, diagonal; as a diagonal matrix. -/
noncomputable def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Matrix.diagonal fun a =>
    ∑ r ∈ Finset.range m, if a ∈ loop L r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ)^2 else 0)

lemma trace_WL (m : ℕ) (hL : L = 8 * m) (hm : 1 ≤ m) :
    (1/2 : ℝ) * Real.log (L / 4) ≤ (LinearMap.trace ℂ _ (WL L m).toLinearMap).re := sorry

/-- Lemma 4.2. -/
lemma lemma4_2 (m : ℕ) (hL : L = 8 * m) (hm : 1 ≤ m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    (⟪u, (WL L m) u⟫_ℂ).re ≤ ‖Umat L u - ζ • u‖ ^ 2 + ‖Vmat L u - η • u‖ ^ 2 := sorry
-- Sub-lemmas for the proof: phase of the edge, product of phases on γ_r = -1,
-- `R^ℓ = -1 ⇒ 2‖v‖ ≤ ℓ‖(1-R)v‖` for a unitary `R` on a finite-dim space (general lemma).
lemma cyclic_unitary_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) (l : ℕ) (hl : 0 < l) (h : R ^ l = -1) (v : E) :
    2 * ‖v‖ ≤ l * ‖v - R v‖ := sorry

/-! ## Section 5 -/
/-- Step 1: test-operator lemma. -/
lemma frameError_ge_trace (Y : HL L →L[ℂ] HL L) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : HL L) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
        ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ _ Y.toLinearMap).re ≤ frameError (AL L) (BL L) := sorry

/-- Proposition 5.1. -/
theorem prop5_1 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (m : ℕ) (hm : 1 ≤ m) (L : ℕ) [NeZero L] (hL : L = 8 * m),
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
end Torus

/-! ## Section 6 -/
/-- Theorem 1.1(b): there is a compact almost normal block-diagonal `T` with no dilation. -/
theorem theorem1_1b : ∃ (𝓗 : Type) (_ : NormedAddCommGroup 𝓗) (_ : InnerProductSpace ℂ 𝓗)
    (_ : CompleteSpace 𝓗) (T : 𝓗 →L[ℂ] 𝓗), IsCompactOperator T ∧ AlmostNormal T ∧
    dilationDist T = ∞ := sorry

end Voiculescu
