import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Finset

noncomputable section
namespace NormalDilation

/-! ### Schatten norms (not in Mathlib): defined as sups over finite orthonormal families -/
section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- squared Hilbert–Schmidt norm, `∞` if not HS. -/
def hs2 (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, (‖X v‖₊ : ℝ≥0∞) ^ 2

/-- trace norm, `∞` if not trace class. -/
def tr1 (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ENNReal.ofReal ‖∑ i, ⟪v i, X (u i)⟫_ℂ‖

def IsHS (X : E →L[ℂ] F) : Prop := hs2 X ≠ ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := tr1 X ≠ ∞
end Schatten

/-! ### Frame error (finite-dimensional) -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame indexed by `Fin n`. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- `d(A,B)` of (1.2); `A B` self-adjoint as `IsSelfAdjoint`. -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)}

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry
end Frame

/-! ### Standard facts used as axioms -/
/-- Joint spectral theorem, in the discretised form used in Lemma 2.1(i):
commuting bounded self-adjoint `C D` can be approximated in norm by `∑ x_k E_k`, `∑ y_k E_k`
with `E_k` a finite orthogonal resolution of the identity. -/
axiom joint_spectral_approx {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-! ### Section 2 -/
section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1(i) -/
theorem frameError_le_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hs2 (C.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp A) +
      hs2 (D.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp B) := sorry

/-- Lemma 2.1(ii): the isometry `J u = (⟨u,ψ_ν⟩)_ν : H → ℂ^n`, with `C,D` diagonal. -/
def frameIso {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := sorry

/-- diagonal operator `diag(x_ν)` on `ℂ^n` -/
def diagOp {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := sorry

theorem frameIso_cost {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    (hs2 ((diagOp x).comp (frameIso ψ hψ).toContinuousLinearMap
            - (frameIso ψ hψ).toContinuousLinearMap.comp A)
     + hs2 ((diagOp y).comp (frameIso ψ hψ).toContinuousLinearMap
            - (frameIso ψ hψ).toContinuousLinearMap.comp B))
    = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)) := sorry
end Lemma21

/-! ### Block diagonal operators and Theorem 1.1(a) -/
section Block
variable {ι : Type*} (H : ι → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

/-- `⨁ T_j` on `ℓ²-⨁ H_j`, for uniformly bounded blocks. -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (hT : ∃ c, ∀ j, ‖T j‖ ≤ c) :
    lp H 2 →L[ℂ] lp H 2 := sorry

/-- `T ⊕ S` on `H ⊕ K` (orthogonal sum). -/
def dirSum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) := sorry

/-- Theorem 1.1(a).  `A j, B j` self-adjoint; `T = ⨁ (A j + i B j)` bounded. -/
theorem theorem_1_1a [Countable ι] (A B : ∀ j, H j →L[ℂ] H j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hbd : ∃ c, ∀ j, ‖A j + Complex.I • B j‖ ≤ c) :
    let T := blockDiag H (fun j => A j + Complex.I • B j) hbd
    -- lower bound
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
       (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
       IsStarNormal M →
       (∑' j, ENNReal.ofReal (frameError (A j) (B j))) ≤ hs2 (dirSum T S - M)) ∧
    -- upper bound
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
       (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
       IsStarNormal M ∧
       hs2 (dirSum T S - M) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j))) := sorry
-- (the `∃ K` in the upper bound is only needed when the sum is finite; the sup/inf form
--  of (1.4) can be stated equally with `⨅`.  Almost-normality of S, compactness: separate lemma.)

end Block

/-! ### Sections 4–5 : signed shifts -/
section Torus
variable (m : ℕ) [NeZero m]
abbrev Tor (m : ℕ) [NeZero m] := ZMod (8 * m) × ZMod (8 * m)
abbrev HL (m : ℕ) [NeZero m] := EuclideanSpace ℂ (Tor m)

def sgn (m : ℕ) [NeZero m] (p q : ZMod (8 * m)) : ℂ :=
  if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ 4 * m then -1 else 1

/-- adjoint on `HL m` -/
def adjL (m : ℕ) [NeZero m] (X : HL m →L[ℂ] HL m) : HL m →L[ℂ] HL m := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HL m) (F := HL m) X

def Ushift (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m := sorry   -- U e_{p,q} = s(p,q) e_{p+1,q}
def Vshift (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m := sorry   -- V e_{p,q} = e_{p,q+1}
def AL (m : ℕ) [NeZero m] := (1/2 : ℂ) • (Ushift m + adjL m (Ushift m))
def BL (m : ℕ) [NeZero m] := (1/2 : ℂ) • (Vshift m + adjL m (Vshift m))

theorem Ushift_unitary (m : ℕ) [NeZero m] : (adjL m (Ushift m)).comp (Ushift m) = 1 ∧ (Ushift m).comp (adjL m (Ushift m)) = 1 := sorry
theorem Vshift_unitary (m : ℕ) [NeZero m] : (adjL m (Vshift m)).comp (Vshift m) = 1 ∧ (Vshift m).comp (adjL m (Vshift m)) = 1 := sorry

/-- Lemma 4.1 -/
theorem lemma_4_1  :
    hs2 ((Ushift m).comp (Vshift m) - (Vshift m).comp (Ushift m)) = 8 ∧
    tr1 ((AL m).comp (BL m) - (BL m).comp (AL m)) ≤ 4 := sorry

/-- loop `γ_r`: lattice boundary of `[-r,r+1]²` pushed to the torus -/
def loop (m r : ℕ) [NeZero m] : Finset (Tor m) := sorry
theorem loop_card (m r : ℕ) [NeZero m] (hr : r < m) : (loop m r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (m : ℕ) [NeZero m] {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop m r) (loop m s) := sorry

/-- `W_L = ∑_r 4 ℓ_r^{-2} P_r` as a diagonal weight. -/
def Wweight (m : ℕ) [NeZero m] (a : Tor m) : ℝ :=
  ∑ r ∈ Finset.range m, if a ∈ loop m r then 4 / ((4 * (2 * r + 1) : ℝ)) ^ 2 else 0
def WL (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m := sorry -- diagonal operator with entries `Wweight m`

/-- (4.3) -/
theorem trace_WL (m : ℕ) [NeZero m]  :
    (1/2) * Real.log (2 * m + 1) ≤ (LinearMap.trace ℂ (HL m) (WL m)).re := sorry   -- real part

/-- Lemma 4.2 -/
theorem lemma_4_2 (m : ℕ) [NeZero m]  (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (⟪WL m u, u⟫_ℂ).re ≤ ‖(Ushift m - ζ • 1) u‖ ^ 2 + ‖(Vshift m - η • 1) u‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (AL m) (BL m) := sorry

/-- Step 1 test-operator principle -/
theorem frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤ ‖(A - (x:ℂ) • 1) u‖ ^ 2 + ‖(B - (y:ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ H Y).re ≤ frameError A B := sorry
end Torus

end NormalDilation
