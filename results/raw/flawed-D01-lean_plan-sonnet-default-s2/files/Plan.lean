import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ### Hilbert–Schmidt norm (not in Mathlib): squared norm in `ℝ≥0∞`, via any Hilbert basis -/
section HS
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `‖X‖₂²` using the Hilbert basis `Classical.choose (exists_hilbertBasis ℂ H)`. -/
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ∑' i : (Classical.choose (exists_hilbertBasis ℂ H) : Set H),
    (‖X i‖₊ ^ 2 : ℝ≥0∞)

def IsHS (X : H →L[ℂ] K) : Prop := hsSq X < ∞

/-- Basis independence (standard; prove via Parseval, or axiomatise). -/
theorem hsSq_eq_of_basis {ι : Type*} (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] K) :
    hsSq X = ∑' i, (‖X (b i)‖₊ ^ 2 : ℝ≥0∞) := sorry
theorem hsSq_adjoint (X : H →L[ℂ] K) : hsSq (ContinuousLinearMap.adjoint X) = hsSq X := sorry
theorem hsSq_add_le (X Y : H →L[ℂ] K) :
    hsSq (X + Y) ^ (1/2 : ℝ) ≤ hsSq X ^ (1/2:ℝ) + hsSq Y ^ (1/2:ℝ) := sorry
theorem hsSq_comp_le_left (X : H →L[ℂ] K) (Y : K →L[ℂ] K) : hsSq (Y ∘L X) ≤ ‖Y‖₊^2 * hsSq X := sorry
end HS

/-! ### Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame indexed by `Fin n`. -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- `d(A,B)` of (1.2).  `A B : H →L[ℂ] H` self-adjoint (hypotheses carried by the theorems). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)}

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry   -- (1.3)

/-- Lemma 2.1 (i) -/
theorem frameError_le_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Lemma 2.1 (ii): analytic content is the identity of the `Fin n`-frame analysis operator. -/
theorem frame_analysis_isometry {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n), ∀ u ν, J u ν = ⟪u, ψ ν⟫_ℂ := sorry
end Frame

/-! ### Theorem 1.1(a) -/
section PartA
/-- Block diagonal operator on `lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2` (the Hilbert sum). -/
abbrev HSum (n : ℕ → ℕ) := lp (fun j => EuclideanSpace ℂ (Fin (n j))) 2

/-- bounded block-diagonal operator from blocks with uniformly bounded norms -/
def blockDiag (n : ℕ → ℕ) (T : ∀ j, EuclideanSpace ℂ (Fin (n j)) →L[ℂ] EuclideanSpace ℂ (Fin (n j)))
    (hT : ∃ M, ∀ j, ‖T j‖ ≤ M) : HSum n →L[ℂ] HSum n := sorry

/-- A bounded operator `Z` on `HSum n ⊕ K` (as `WithLp 2 (_ × K)`) -/
abbrev DSum (E K : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] := WithLp 2 (E × K)

/-- direct sum `T ⊕ S` -/
def dsum {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : E →L[ℂ] E) (S : K →L[ℂ] K) : DSum E K →L[ℂ] DSum E K := sorry

/-- the set of attained `‖T ⊕ S - M‖₂²` ; universe-fixed: `K : Type` -/
def dilationDist (n : ℕ) : Prop := True  -- placeholder, see `Part a` statement below

variable (n : ℕ → ℕ)
  (A B : ∀ j, EuclideanSpace ℂ (Fin (n j)) →L[ℂ] EuclideanSpace ℂ (Fin (n j)))
  (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
  (hbdd : ∃ M, ∀ j, ‖A j + Complex.I • B j‖ ≤ M)

/-- the infimum in (1.4), over `K : Type` (separable can be assumed; `Type` suffices for the formal statement). -/
def dilationInf : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : DSum (HSum n) K →L[ℂ] DSum (HSum n) K) (_ : IsStarNormal M),
    hsSq (dsum (blockDiag n (fun j => A j + Complex.I • B j) hbdd) S - M)

theorem partA_bounds :
    ENNReal.ofReal (∑' j, frameError (A j) (B j)) ≤ dilationInf n A B hbdd ∧
    dilationInf n A B hbdd ≤ 2 * ENNReal.ofReal (∑' j, frameError (A j) (B j)) := sorry
-- (use `ENNReal.ofReal (∑' ..)` carefully: state with `∑' j, ENNReal.ofReal (frameError ..)` instead.)

theorem partA_iff :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
       (S : K →L[ℂ] K) (M : DSum (HSum n) K →L[ℂ] DSum (HSum n) K), IsStarNormal M ∧
       IsHS (dsum (blockDiag n (fun j => A j + Complex.I • B j) hbdd) S - M)) ↔
    Summable (fun j => frameError (A j) (B j)) := sorry
end PartA

/-! ### Signed shifts on a torus (L = 8m) -/
section Torus
abbrev Tor (L : ℕ) := ZMod L × ZMod L
abbrev HL (L : ℕ) [NeZero L] := EuclideanSpace ℂ (Tor L)

def sgn (L : ℕ) (p q : ZMod L) : ℂ :=
  if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

variable (L : ℕ) [NeZero L]

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`; build as a `LinearIsometryEquiv` (permutation with phases). -/
def Ush : HL L →L[ℂ] HL L := sorry
def Vsh : HL L →L[ℂ] HL L := sorry
theorem Ush_apply (p q : ZMod L) :
  Ush L (EuclideanSpace.single (p,q) 1) = sgn L p q • EuclideanSpace.single (p+1,q) 1 := sorry
theorem Vsh_apply (p q : ZMod L) :
  Vsh L (EuclideanSpace.single (p,q) 1) = EuclideanSpace.single (p,q+1) 1 := sorry
theorem Ush_unitary : Ush L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vsh_unitary : Vsh L ∈ unitary (HL L →L[ℂ] HL L) := sorry

def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Ush L + star (Ush L))
def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Vsh L + star (Vsh L))
theorem AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
theorem BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry

/-- Lemma 4.1 (needs `8 ∣ L`; in fact only `L ≥ 4`, even). -/
theorem commutator_hs (h8 : 8 ∣ L) :
    hsSq (Ush L * Vsh L - Vsh L * Ush L) = 8 := sorry

/-- trace norm `‖X‖₁ = Tr |X|` (finite-dimensional). -/
def traceNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (X : E →L[ℂ] E) : ℝ := (LinearMap.trace ℂ E (CFC.sqrt (star X * X) : E →L[ℂ] E)).re
theorem commutator_trace (h8 : 8 ∣ L) : traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- loop γ_r: lattice boundary of `[-r, r+1]²` mapped to the torus (`r < m = L/8`). -/
def loop (r : ℕ) : Finset (Tor L) := sorry
theorem loop_card (h8 : 8 ∣ L) (r : ℕ) (hr : r < L / 8) : (loop L r).card = 4 * (2*r+1) := sorry
theorem loop_disjoint (h8 : 8 ∣ L) (r s : ℕ) (hr : r < L/8) (hs : s < L/8) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = ∑_r 4 ℓ_r⁻² P_r`, diagonal and ≥ 0. -/
def WL : HL L →L[ℂ] HL L := sorry
theorem WL_nonneg : 0 ≤ WL L := sorry   -- (needs `StarOrderedRing` on operators; else via inner products)
theorem trace_WL (h8 : 8 ∣ L) :
    (1/2) * Real.log (2 * (L/8 : ℕ) + 1) ≤ (LinearMap.trace ℂ (HL L) (WL L)).re := sorry
theorem WL_diag (p q : ZMod L) : ⟪WL L (EuclideanSpace.single (p,q) 1), EuclideanSpace.single (p,q) 1⟫_ℂ = 
    ((WL L (EuclideanSpace.single (p,q) 1)) (p,q)) := sorry

/-- Lemma 4.2 (holonomy `-1` around each loop). -/
theorem lemma_4_2 (h8 : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    re ⟪WL L u, u⟫_ℂ ≤ ‖(Ush L - ζ • 1) u‖^2 + ‖(Vsh L - η • 1) u‖^2 := sorry
end Torus

/-! ### Proposition 5.1 -/
theorem prop_5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry

/-- Step 1 test-operator principle -/
theorem frameError_ge_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : E) (x y : ℝ), re ⟪Y u, u⟫_ℂ ≤ ‖(A - (x:ℂ) • 1) u‖^2 + ‖(B - (y:ℂ) • 1) u‖^2) :
    (LinearMap.trace ℂ E Y).re ≤ frameError A B := sorry

/-- Step 2: commutator with smooth function of a unitary, `Nf = ∑ |k||c_k|`. -/
theorem hs_commutator_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (R : unitary (E →L[ℂ] E)) (X : E →L[ℂ] E)
    (c : ℤ → ℂ) (hc : Summable fun k : ℤ => |(k:ℝ)| * ‖c k‖) :
    (hsSq (X * (∑' k : ℤ, c k • ((R ^ k : unitary (E →L[ℂ] E)) : E →L[ℂ] E)) -
      (∑' k : ℤ, c k • ((R ^ k : unitary (E →L[ℂ] E)) : E →L[ℂ] E)) * X)).toReal ^ (1/2:ℝ) ≤
      (∑' k : ℤ, |(k:ℝ)| * ‖c k‖) * (hsSq (X * (R : E →L[ℂ] E) - (R : E →L[ℂ] E) * X)).toReal ^ (1/2:ℝ) := sorry

/-! ### Theorem 1.1(b) -/
def Tex : ℕ → ℕ := fun j => (8 * 2 ^ (8 ^ j)) ^ 2   -- block sizes (L_j = 8·2^{8^j}, m_j = 2^{8^j})

theorem partB :
    ∃ (n : ℕ → ℕ) (A B : ∀ j, EuclideanSpace ℂ (Fin (n j)) →L[ℂ] EuclideanSpace ℂ (Fin (n j)))
      (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
      (hbdd : ∃ M, ∀ j, ‖A j + Complex.I • B j‖ ≤ M),
      IsCompactOperator (blockDiag n (fun j => A j + Complex.I • B j) hbdd) ∧
      (∃ M, ∀ j, ‖A j * B j - B j * A j‖ ≤ M) ∧   -- plus: trace-class commutator (Σ_j traceNorm < ∞)
      ¬ (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
          (S : K →L[ℂ] K) (M : DSum (HSum n) K →L[ℂ] DSum (HSum n) K), IsStarNormal M ∧
          IsHS (dsum (blockDiag n (fun j => A j + Complex.I • B j) hbdd) S - M)) := sorry

end NormalDilation
