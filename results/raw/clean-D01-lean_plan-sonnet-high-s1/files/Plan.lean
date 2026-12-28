import Mathlib

/-!
# Plan: normal dilations of block diagonal operators modulo the Hilbert–Schmidt class

Skeleton with definitions and statements (proofs are `sorry`).
-/

open scoped ENNReal InnerProductSpace ComplexConjugate
open ContinuousLinearMap

noncomputable section

namespace NormalDilation

/-! ## 0. Hilbert–Schmidt and trace class (not in Mathlib) -/

section HS
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `‖X‖₂²` in `[0,∞]`, basis free: sup over finite orthonormal families. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, (‖X v‖₊ : ℝ≥0∞) ^ 2

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞

/-! Standard facts to prove (all elementary; fall back to `axiom` if needed). -/
theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry
theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (adjoint X) = hsSq X := sorry
theorem hsSq_comp_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsSq (X ∘L Y) ≤ (‖X‖₊ : ℝ≥0∞) ^ 2 * hsSq Y := sorry
theorem hsSq_comp_le' (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsSq (X ∘L Y) ≤ hsSq X * (‖Y‖₊ : ℝ≥0∞) ^ 2 := sorry
/-- `‖X+Y‖₂ ≤ ‖X‖₂+‖Y‖₂` (Minkowski) -/
theorem hsSq_add_sqrt_le (X Y : E →L[ℂ] F) :
    (hsSq (X + Y)) ^ (1 / 2 : ℝ) ≤ (hsSq X) ^ (1 / 2 : ℝ) + (hsSq Y) ^ (1 / 2 : ℝ) := sorry
/-- parallelogram law -/
theorem hsSq_parallelogram (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := sorry
/-- `‖F + iG‖₂² + ‖F − iG‖₂² = 2‖F‖₂²+2‖G‖₂²` is the same law with `Y = i G`, using
`hsSq (c • X) = ‖c‖² hsSq X`. -/
theorem hsSq_smul (c : ℂ) (X : E →L[ℂ] F) : hsSq (c • X) = (‖c‖₊ : ℝ≥0∞) ^ 2 * hsSq X := sorry
/-- orthogonal decomposition of the domain: if `J i` are isometries with orthogonal ranges
then `∑ ‖X J i‖₂² ≤ ‖X‖₂²` (equality if they span). -/
theorem tsum_hsSq_comp_le {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] (J : ∀ i, H i →ₗᵢ[ℂ] E)
    (hJ : OrthogonalFamily ℂ H J) (X : E →L[ℂ] F) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X := sorry
/-- `2×2` block decomposition for `E ×₂ K`, used for (3.4): the HS norm squared of an operator
is the sum of those of its four corners (here only the version for column / row splitting). -/
theorem hsSq_split_domain [CompleteSpace E] (P : E →L[ℂ] E) (hP : IsSelfAdjoint P) (hP2 : P * P = P)
    (X : E →L[ℂ] F) : hsSq X = hsSq (X ∘L P) + hsSq (X ∘L (1 - P)) := sorry

end HS

section Trace
universe u
variable {E F G : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Trace norm as the factorisation norm `inf ‖Y‖₂‖Z‖₂` over `X = Y Z` (avoids polar
decomposition). -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨅ (G : Type u) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (Y : G →L[ℂ] F) (Z : E →L[ℂ] G) (_ : X = Y ∘L Z), (hsSq Y * hsSq Z) ^ (1 / 2 : ℝ)

def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞

theorem traceNorm_add_le (X Y : E →L[ℂ] F) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y :=
  sorry
theorem traceNorm_rankOne (x : F) (y : E) :
    traceNorm (InnerProductSpace.rankOne ℂ x y) ≤ ‖x‖₊ * ‖y‖₊ := sorry
/-- trace norm is invariant under multiplication by contractions / unitary -/
theorem traceNorm_comp_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    traceNorm (X ∘L Y) ≤ ‖X‖₊ * traceNorm Y := sorry
end Trace

/-! ## 1. Frame error (1.2) -/

section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- A Parseval frame indexed by `Fin n`. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error `d(A,B)` of a pair of self-adjoint operators. -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  ⨅ (n : ℕ) (ψ : Fin n → H) (_ : IsParseval ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- Example 6.1: `d = 2` for the Pauli pair (optional). -/
theorem frameError_pauli : True := trivial
end Frame

/-! ## 2. Lemma 2.1 : frame errors and intertwiners -/

section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- diagonal operator `diag(x)` on `ℂⁿ` -/
def diagCLM {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.diagonal fun i => (x i : ℂ))

/-- (ii): the analysis operator of a Parseval frame, as an isometry `H → ℂⁿ`, together with the
identity for the HS norm. -/
theorem lemma21_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u i, J u i = ⟪u, ψ i⟫_ℂ) ∧
      (hsSq (diagCLM x ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsSq (diagCLM y ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
       = ENNReal.ofReal (∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2
            + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2))) :=
  sorry

/-- (i): *Frame error ≤ cost of intertwining with a commuting pair.*
Here `C, D` are given as `Re M, Im M` of a normal operator `M`.  Proof plan: partition of unity
`φ_k` on `ℂ` of mesh `δ`, `Φ_k = √φ_k(M)` via `cfc`; build the Parseval frame
`(Φ_k J)* v_{k,l}`; no spectral measure is needed. -/
theorem lemma21_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (M : K →L[ℂ] K) (hM : IsStarNormal M) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq ((realPart M : K →L[ℂ] K) ∘L J.toContinuousLinearMap
              - J.toContinuousLinearMap ∘L A)
      + hsSq ((imaginaryPart M : K →L[ℂ] K) ∘L J.toContinuousLinearMap
              - J.toContinuousLinearMap ∘L B) := sorry
end Lemma21

/-! ## 3. Direct sums and Theorem 1.1(a) -/

section Direct
universe u

/-- `T ⊕ S` on `E ×₂ K` -/
def dsum {E K : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : E →L[ℂ] E) (S : K →L[ℂ] K) : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E K).symm.toContinuousLinearMap ∘L (T.prodMap S) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ E K).toContinuousLinearMap

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `inf_{S,M} ‖T ⊕ S − M‖₂²`, as in (1.4). -/
def dilationCost (T : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)) (_ : IsStarNormal M),
    hsSq (dsum T S - M)

/-- Data of a block diagonal operator `T = ⊕ (A_j + i B_j)`: `E` is the Hilbert sum of the finite
dimensional `H j` (via `J`), the `A j, B j` are self-adjoint, and `T J_j = J_j (A_j + iB_j)`. -/
structure BlockDiag (H : ℕ → Type u) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)]
    (T : E →L[ℂ] E) where
  J : ∀ j, H j →ₗᵢ[ℂ] E
  hJ : IsHilbertSum ℂ H J
  A : ∀ j, H j →L[ℂ] H j
  B : ∀ j, H j →L[ℂ] H j
  hA : ∀ j, IsSelfAdjoint (A j)
  hB : ∀ j, IsSelfAdjoint (B j)
  hT : ∀ j, T ∘L (J j).toContinuousLinearMap
        = (J j).toContinuousLinearMap ∘L (A j + Complex.I • B j)

variable {H : ℕ → Type u} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)]

/-- Existence of `⊕ T_j` on the concrete `ℓ²` sum when `sup ‖T_j‖ < ∞`; needed for (b). -/
theorem exists_blockDiag (Tj : ∀ j, H j →L[ℂ] H j) (c : ℝ) (hc : ∀ j, ‖Tj j‖ ≤ c) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, ∀ j (x : H j), T (lp.single 2 j x) = lp.single 2 j (Tj j x) := sorry

/-- **Theorem 1.1(a), lower bound**. -/
theorem lower_bound {T : E →L[ℂ] E} (D : BlockDiag H T)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)) [IsStarNormal M] :
    ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j)) ≤ hsSq (dsum T S - M) := sorry

/-- **Theorem 1.1(a), upper bound** with the extra properties: `S` almost normal; compact if
`T` is. -/
theorem upper_bound {T : E →L[ℂ] E} (D : BlockDiag H T)
    (hsum : ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j)) < ∞) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)) (_ : IsStarNormal M),
      hsSq (dsum T S - M) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j)) + ENNReal.ofReal δ
      ∧ IsTraceClass (star S * S - S * star S)
      ∧ (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-- **Theorem 1.1(a)**, as (1.4). -/
theorem theorem_1_1_a {T : E →L[ℂ] E} (D : BlockDiag H T) :
    ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j)) ≤ dilationCost T ∧
    dilationCost T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j)) := sorry

theorem theorem_1_1_a_iff {T : E →L[ℂ] E} (D : BlockDiag H T) :
    (∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)) (_ : IsStarNormal M),
        IsHS (dsum T S - M)) ↔ Summable fun j => frameError (D.A j) (D.B j) := sorry

end Direct

/-! ## 4. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign `s(p,q) = -1` iff `p = 0`, `1 ≤ q ≤ L/2` -/
def sgn (x : Torus L) : ℂ := if x.1.val = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def U : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.of fun x y => if x = y + (1, 0) then sgn L y else 0)
/-- `V e_{p,q} = e_{p,q+1}` -/
def V : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.of fun x y => if x = y + (0, 1) then 1 else 0)

def AL : HL L →L[ℂ] HL L := (realPart (U L) : HL L →L[ℂ] HL L)
def BL : HL L →L[ℂ] HL L := (realPart (V L) : HL L →L[ℂ] HL L)

theorem U_mem_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_mem_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (for `L = 8m`). -/
theorem lemma_4_1 (m : ℕ) (hm : 1 ≤ m) (L : ℕ) [NeZero L] (hL : L = 8 * m) :
    hsSq (U L * V L - V L * U L) = 8 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

open scoped Classical in
/-- Loops `γ_r` : lattice boundary of `[-r, r+1]²` (as a `Finset (Torus L)`) -/
def loop (r : ℕ) : Finset (Torus L) :=
  Finset.univ.filter fun x => ∃ (a b : ℤ),
    (x.1 = (a : ZMod L) ∧ x.2 = (b : ZMod L)) ∧
    (-(r : ℤ) ≤ a ∧ a ≤ r + 1 ∧ -(r : ℤ) ≤ b ∧ b ≤ r + 1) ∧
    (a = -(r : ℤ) ∨ a = r + 1 ∨ b = -(r : ℤ) ∨ b = r + 1)

theorem card_loop (m r : ℕ) (hr : r < m) (L : ℕ) [NeZero L] (hL : L = 8 * m) :
    (loop L r).card = 4 * (2 * r + 1) := sorry
theorem loops_disjoint (m : ℕ) (L : ℕ) [NeZero L] (hL : L = 8 * m) {r s : ℕ} (hr : r < m)
    (hs : s < m) (h : r ≠ s) : Disjoint (loop L r) (loop L s) := sorry

/-- diagonal weight `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.diagonal fun x => ∑ r ∈ Finset.range m,
      if x ∈ loop L r then (4 : ℂ) / (4 * (2 * r + 1) : ℕ) ^ 2 else 0)

/-- (4.3) `Tr W_L = ∑ 1/(2r+1) ≥ ½ log(L/4)`. -/
theorem trace_WL (m : ℕ) (L : ℕ) [NeZero L] (hL : L = 8 * m) :
    (LinearMap.trace ℂ (HL L) (WL L m).toLinearMap).re ≥ (1 / 2) * Real.log (L / 4) := sorry

/-- Lemma 4.2 (loops carry holonomy `-1`). -/
theorem lemma_4_2 (m : ℕ) (L : ℕ) [NeZero L] (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1)
    (hη : ‖η‖ = 1) (u : HL L) :
    (⟪WL L m u, u⟫_ℂ).re ≤ ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := sorry

/-! ## 5. Logarithmic growth -/

/-- The cutoff `f`: a smooth function on the circle with absolutely summable `k·c_k`. -/
structure Cutoff where
  f : ℂ → ℂ
  c : ℤ → ℂ
  cont : Continuous f
  range : ∀ z, ‖z‖ = 1 → 0 ≤ (f z).re ∧ (f z).im = 0 ∧ (f z).re ≤ 1
  supp : ∀ z, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im
  nonzero : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0
  fourier : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)
  summable : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖

theorem exists_cutoff : Nonempty Cutoff := sorry   -- smooth bump; Fourier decay of C² functions

/-- (a) `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` -/
theorem commutator_cfc_le (f : Cutoff) {n : Type*} [Fintype n] (X R : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (hR : R ∈ unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) :
    (hsSq (X * cfc f.f R - cfc f.f R * X)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖f.c k‖) * (hsSq (X * R - R * X)) ^ (1 / 2 : ℝ) :=
  sorry

/-- (5.1)–(5.2): the test operator and the inequality `⟨Y u,u⟩ ≤ ‖(A-x)u‖²+‖(B-y)u‖²`. -/
theorem test_operator (f : Cutoff) (L : ℕ) [NeZero L] (m : ℕ) (hL : L = 8 * m) :
    ∃ Y : HL L →L[ℂ] HL L, IsSelfAdjoint Y ∧
      (∀ (u : HL L) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤
          ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2) ∧
      (LinearMap.trace ℂ (HL L) Y.toLinearMap).re ≥
        (∑' k : ℤ, ‖f.c k‖ ^ 2) ^ 2 / 256 * (Real.log (L / 4)) - 17 / 2 * (∑' k : ℤ, |(k : ℝ)| * ‖f.c k‖) ^ 2
  := sorry   -- shape of the constants is indicative

/-- (5.1) ⇒ `d ≥ Tr Y`. -/
theorem frameError_ge_trace (Y : HL L →L[ℂ] HL L)
    (hY : ∀ (u : HL L) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤
          ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ (HL L) Y.toLinearMap).re ≤ frameError (AL L) (BL L) := sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ (L : ℕ) [NeZero L], L = 8 * m →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry

/-! ## 6. Theorem 1.1(b) -/

/-- block sizes `L_j = 8 · 2^(8^j)` and weights `λ_j = 2^{-j}` -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- the blocks of `T` are `λ_j (A_{L_j} + i B_{L_j})`; their frame errors are not summable
(uses (1.3), Prop 5.1 and `Lemma 4.1` for the commutator sum `∑ 4^{-j}`). -/
theorem blocks_not_summable :
    ¬ Summable fun j : ℕ => frameError (((1 / 2 : ℝ) ^ j : ℂ) • AL (Lseq j))
                                      (((1 / 2 : ℝ) ^ j : ℂ) • BL (Lseq j)) := sorry

/-- **Theorem 1.1(b)** -/
theorem theorem_1_1_b :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (T : E →L[ℂ] E), IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)), IsStarNormal M →
        ¬ IsHS (dsum T S - M) := sorry

end Torus
end NormalDilation
