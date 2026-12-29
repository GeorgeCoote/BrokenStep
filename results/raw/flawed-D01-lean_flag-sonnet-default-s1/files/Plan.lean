import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ### Hilbert–Schmidt / trace class (not in Mathlib) -/
section HS
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` in `[0,∞]`, as a sup over finite orthonormal families (basis free). -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, ENNReal.ofReal (‖X v‖ ^ 2)

def IsHS (X : E →L[ℂ] F) : Prop := hsNormSq X < ∞

/-- Trace class = product of two Hilbert–Schmidt operators. -/
def IsTraceClass (X : E →L[ℂ] E) : Prop :=
  ∃ Y Z : E →L[ℂ] E, IsHS Y ∧ IsHS Z ∧ X = Y * Z

/-- Trace norm in finite dimension: `Tr |X|`. -/
def trNorm [FiniteDimensional ℂ E] (X : E →L[ℂ] E) : ℝ :=
  (LinearMap.trace ℂ E (CFC.sqrt (star X * X) : E →L[ℂ] E)).re

end HS

/-! ### Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- `d(A,B)` of (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
    IsParseval ψ ∧ r = frameCost A B ψ x y}

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- Lemma 2.1(i): `J` is an isometry into `K`, `C D` commuting self-adjoint. -/
theorem frameError_le_intertwiner (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ (hsNormSq (C.comp J - J.comp A)  + hsNormSq (D.comp J - J.comp B)).toReal := sorry
    -- (HS norms are finite here since H is finite-dimensional; or state with ENNReal)

/-- Lemma 2.1(ii) (frame ↦ diagonal intertwiner). -/
theorem frame_to_intertwiner (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →L[ℂ] EuclideanSpace ℂ (Fin n), (∀ u, ‖J u‖ = ‖u‖) ∧
      frameCost A B ψ x y =
        (hsNormSq ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))).comp J - J.comp A)
         + hsNormSq ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (y i : ℂ))).comp J - J.comp B)).toReal := sorry

/-- Label clamping (needed to repair (3.2), see report):
labels may be taken in `[-‖A‖, ‖A‖]`. -/
theorem frameError_clamped (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
      (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) ∧
      frameCost A B ψ x y ≤ frameError A B + δ := sorry

end Frame

/-! ### Block diagonal operators -/
section Block
variable {ι : Type} (H : ι → Type) [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)]

/-- `⊕_j T j` on `ℓ²(ι, H j)` for uniformly bounded blocks (build via `mkContinuous`). -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (hT : ∃ C, ∀ j, ‖T j‖ ≤ C) :
    lp H 2 →L[ℂ] lp H 2 := sorry

/-- `T ⊕ S` on `WithLp 2 (E × K)`. -/
def dsum {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : E →L[ℂ] E) (S : K →L[ℂ] K) :
    WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K) := sorry

/-- The set of Hilbert–Schmidt distances in Theorem 1.1(a). -/
def dilationDistSet (T : lp H 2 →L[ℂ] lp H 2) : Set ℝ≥0∞ :=
  {r | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ r = hsNormSq (dsum T S - M)}

/-- Theorem 1.1(a), the two inequalities (1.4). -/
theorem thm1_1a
    (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hbd : ∃ C, ∀ j, ‖A j + Complex.I • B j‖ ≤ C) :
    let T := blockDiag H (fun j => A j + Complex.I • B j) hbd
    ENNReal.ofReal (∑' j, frameError (A j) (B j)) ≤ sInf (dilationDistSet H T) ∧
    sInf (dilationDistSet H T) ≤ 2 * ENNReal.ofReal (∑' j, frameError (A j) (B j)) := sorry
    -- (needs Summable hypotheses or ENNReal-valued tsum: use ∑' j, ENNReal.ofReal (frameError ..))

end Block

/-! ### Signed shifts on the torus -/
section Torus
variable (m : ℕ) [NeZero m]
instance : NeZero (8 * m) := ⟨by have := NeZero.ne m; omega⟩
abbrev Torus := ZMod (8 * m) × ZMod (8 * m)
abbrev HL := EuclideanSpace ℂ (Torus m)

/-- `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2`. -/
def sgn (x : Torus m) : ℝ := if x.1 = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ 4 * m then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def Ushift : HL m →L[ℂ] HL m := sorry
/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vshift : HL m →L[ℂ] HL m := sorry
def AL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Ushift m + star (Ushift m))
def BL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Vshift m + star (Vshift m))

theorem U_unitary : Ushift m ∈ unitary (HL m →L[ℂ] HL m) := sorry
theorem V_unitary : Vshift m ∈ unitary (HL m →L[ℂ] HL m) := sorry

/-- Lemma 4.1. -/
theorem lemma4_1 :
    hsNormSq (Ushift m * Vshift m - Vshift m * Ushift m) = 8 ∧
    trNorm (AL m * BL m - BL m * AL m) ≤ 4 := sorry

/-- Loop `γ_r`: lattice boundary of `[-r, r+1]²` mapped to the torus. -/
def loop (r : ℕ) : Finset (Torus m) := sorry
theorem loop_card (r : ℕ) (hr : r < m) : (loop m r).card = 4 * (2 * r + 1) := sorry
theorem loops_disjoint {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop m r) (loop m r') := sorry

/-- `W_L` of (4.2), as a diagonal operator. -/
def WL : HL m →L[ℂ] HL m := sorry
theorem WL_nonneg : 0 ≤ WL m := sorry
theorem trace_WL : (1/2 : ℝ) * Real.log (2 * m + 1) ≤ (LinearMap.trace ℂ (HL m) (WL m : HL m →ₗ[ℂ] HL m)).re := sorry

/-- Lemma 4.2 (the holonomy / loop argument). -/
theorem lemma4_2 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (re ⟪u, WL m u⟫_ℂ) ≤
      ‖(Ushift m - ζ • 1) u‖ ^ 2 + ‖(Vshift m - η • 1) u‖ ^ 2 := sorry

/-- Proposition 5.1. -/
theorem prop5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (AL m) (BL m) := sorry

end Torus

/-! ### Theorem 1.1(b) -/
/-- Standard test-operator step: if `Y` self-adjoint satisfies (5.1) then `Tr Y ≤ d`. -/
theorem frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), re ⟪u, Y u⟫_ℂ ≤ ‖A u - (x:ℂ) • u‖ ^ 2 + ‖B u - (y:ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := sorry

/-- the blocks `HL (2^(8^j))`, i.e. `L_j = 8 * 2^(8^j)`. -/
abbrev Blk (j : ℕ) := HL (2 ^ (8 ^ j))
instance (j : ℕ) : NeZero (2 ^ (8 ^ j)) := ⟨by positivity⟩

theorem thm1_1b :
    ∃ T : lp Blk 2 →L[ℂ] lp Blk 2,
      IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp Blk 2 × K) →L[ℂ] WithLp 2 (lp Blk 2 × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry

end NormalDilation
