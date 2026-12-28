import Mathlib
open scoped ENNReal InnerProductSpace
open Matrix

noncomputable section
namespace NormalDilation

/-! ## 0. Hilbert–Schmidt and trace class (not in Mathlib): basis-free definitions -/
section HS
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `‖X‖₂² ∈ [0,∞]` as a sup over finite orthonormal families. -/
def hs2 (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ (fun x : s => (x : H))), ∑ x ∈ s, (‖X x‖₊ ^ 2 : ℝ≥0∞)

def IsHS (X : H →L[ℂ] K) : Prop := hs2 X < ∞
/-- trace class = product of two Hilbert–Schmidt operators. -/
def IsTraceClass (X : H →L[ℂ] H) : Prop :=
  ∃ Y Z : H →L[ℂ] H, IsHS Y ∧ IsHS Z ∧ X = Y * Z

/-- `[T*,T]` -/
def selfComm (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint T * T - T * ContinuousLinearMap.adjoint T
def AlmostNormal (T : H →L[ℂ] H) : Prop := IsTraceClass (selfComm T)
def IsNormal (M : H →L[ℂ] H) : Prop := selfComm M = 0

/-- standard facts, needed (provable, or cite literature): -/
axiom hs2_adjoint (X : H →L[ℂ] K) : hs2 (ContinuousLinearMap.adjoint X) = hs2 X
axiom hs2_comp_le (X : H →L[ℂ] K) (Y : K →L[ℂ] K) : hs2 (Y ∘L X) ≤ (‖Y‖₊ ^ 2 : ℝ≥0∞) * hs2 X
end HS

/-! ## 1. Frame error -/
section Frame
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
        ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)

/-- (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {c | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ c = frameCost A B ψ x y}

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :     -- (1.3)
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- Lemma 2.1 (i): `J : H → K` isometry (`‖J u‖ = ‖u‖`), `C D` commuting self-adjoint.
  Here `hs2` is in ℝ≥0∞ so we state it with `.toReal` after showing finiteness (H finite-dim). -/
theorem lemma_2_1_i {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤ hs2 (C ∘L J - J ∘L A) + hs2 (D ∘L J - J ∘L B) := sorry

/-- Lemma 2.1 (ii) -/
theorem lemma_2_1_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ∃ (J : H →L[ℂ] EuclideanSpace ℂ (Fin n)) (C D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      (∀ u, ‖J u‖ = ‖u‖) ∧ (∀ u, J u = WithLp.toLp 2 (fun ν => ⟪u, ψ ν⟫_ℂ)) ∧
      (∀ v ν, (C v) ν = (x ν : ℂ) * v ν) ∧ (∀ v ν, (D v) ν = (y ν : ℂ) * v ν) ∧
      hs2 (C ∘L J - J ∘L A) + hs2 (D ∘L J - J ∘L B) = ENNReal.ofReal (frameCost A B ψ x y) := sorry
end Frame

/-! ## 2. Theorem 1.1(a) -/
section PartA
variable {ι : Type} (H : ι → Type) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

abbrev 𝓗 := lp H 2

/-- bounded direct sum of operators `⊕ T j`. -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (hT : ∃ c, ∀ j, ‖T j‖ ≤ c) : 𝓗 H →L[ℂ] 𝓗 H := sorry
theorem blockDiag_apply (T : ∀ j, H j →L[ℂ] H j) (hT) (u : 𝓗 H) (j : ι) :
    (blockDiag H T hT u) j = T j (u j) := sorry

/-- orthogonal sum `T ⊕ S` on `H ⊕ K`, and its type. -/
abbrev dsum (X Y : Type) := WithLp 2 (X × Y)
def dsumMap {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) : dsum X Y →L[ℂ] dsum X Y := sorry

variable (A B : ∀ j, H j →L[ℂ] H j)

/-- `inf_{S,M} ‖T ⊕ S - M‖₂²` over bounded `S` on some `K` and bounded normal `M` on `H ⊕ K`. -/
def dilationDist (T : 𝓗 H →L[ℂ] 𝓗 H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : dsum (𝓗 H) K →L[ℂ] dsum (𝓗 H) K) (_ : IsNormal M),
    hs2 (dsumMap T S - M)

/-- **Theorem 1.1(a)**, (1.4). -/
theorem thm_1_1_a
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : ∃ c, ∀ j, ‖A j + Complex.I • B j‖ ≤ c) :
    (∑' j, ENNReal.ofReal (frameError (A j) (B j))) ≤
        dilationDist H (blockDiag H (fun j => A j + Complex.I • B j) hT) ∧
    dilationDist H (blockDiag H (fun j => A j + Complex.I • B j) hT) ≤
        2 * (∑' j, ENNReal.ofReal (frameError (A j) (B j))) := sorry

/-- Corollary: existence of `S, M` with `T ⊕ S - M ∈ S₂` iff `Σ d < ∞`; `S` can be taken almost normal;
compact `T` gives compact `S, M`. -/
theorem thm_1_1_a_cor
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : ∃ c, ∀ j, ‖A j + Complex.I • B j‖ ≤ c) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : dsum (𝓗 H) K →L[ℂ] dsum (𝓗 H) K),
        IsNormal M ∧ IsHS (dsumMap (blockDiag H (fun j => A j + Complex.I • B j) hT) S - M))
    ↔ Summable (fun j => frameError (A j) (B j)) := sorry
-- plus: in that case `S` may be chosen `AlmostNormal`; if `blockDiag ..` is compact then `S`, `M` compact.
end PartA

/-! ## 3. Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]
abbrev Torus := ZMod L × ZMod L

/-- sign function `s(p,q)` -/
def sgn (p q : ZMod L) : ℝ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, as a matrix `U_{(p+1,q),(p,q)} = s(p,q)`. -/
def Umat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn L b.1 b.2 : ℂ) else 0
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vmat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0

abbrev Op := EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L)
def U : Op L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Umat L)
def V : Op L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Vmat L)
def AL : Op L := (1/2 : ℂ) • (U L + ContinuousLinearMap.adjoint (U L))
def BL : Op L := (1/2 : ℂ) • (V L + ContinuousLinearMap.adjoint (V L))

/-- trace norm of a finite matrix / operator: `Tr |X|` -/
def traceNorm (X : Op L) : ℝ := (LinearMap.trace ℂ _ (CFC.sqrt (ContinuousLinearMap.adjoint X * X) : Op L).toLinearMap).re

def comm (X Y : Op L) : Op L := X * Y - Y * X

/-- Lemma 4.1 (`8 ∣ L`).  `‖·‖₂² = Tr X*X`. -/
theorem lemma_4_1 (hL : 8 ∣ L) :
    (LinearMap.trace ℂ _ (ContinuousLinearMap.adjoint (comm L (U L) (V L)) * comm L (U L) (V L) : Op L).toLinearMap).re = 8
    ∧ traceNorm L (comm L (AL L) (BL L)) ≤ 4 := sorry

open Classical in
/-- the loop `γ_r`: lattice boundary of `[-r, r+1]²`, mapped to the torus. -/
def loop (r : ℕ) : Finset (Torus L) :=
  Finset.univ.filter fun a =>
    ∃ (x y : ℤ), (x : ZMod L) = a.1 ∧ (y : ZMod L) = a.2 ∧ -(r:ℤ) ≤ x ∧ x ≤ r + 1 ∧ -(r:ℤ) ≤ y ∧ y ≤ r + 1 ∧
      (x = -(r:ℤ) ∨ x = r + 1 ∨ y = -(r:ℤ) ∨ y = r + 1)

/-- `W_L = Σ_{r<m} 4 ℓ_r⁻² P_r`, `ℓ_r = 4(2r+1)`, diagonal; `m = L/8`. -/
def WL : Op L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.diagonal fun a => ∑ r ∈ Finset.range (L / 8),
       if a ∈ loop L r then (4 : ℂ) / (4 * (2 * r + 1)) ^ 2 else 0)

theorem loops_disjoint (hL : 8 ∣ L) {r r' : ℕ} (hr : r < L / 8) (hr' : r' < L / 8) (h : r ≠ r') :
    Disjoint (loop L r) (loop L r') := sorry
theorem loop_card (hL : 8 ∣ L) {r : ℕ} (hr : r < L / 8) : (loop L r).card = 4 * (2 * r + 1) := sorry

/-- (4.3) -/
theorem trace_WL (hL : 8 ∣ L) :
    (LinearMap.trace ℂ _ (WL L).toLinearMap).re ≥ (1/2) * Real.log (L / 4) := sorry

/-- Lemma 4.2 -/
theorem lemma_4_2 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : EuclideanSpace ℂ (Torus L)) :
    (inner ℂ u (WL L u)).re ≤ ‖(U L - ζ • 1) u‖ ^ 2 + ‖(V L - η • 1) u‖ ^ 2 := sorry

/-! ## 4. Logarithmic growth -/
/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ c > (0:ℝ), ∃ C₀ : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
-- Proof components: Step 1 (test operator `Y ≤ …` ⇒ `frameError ≥ Tr Y`),
--  Step 2 (`‖[X,f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`, via Fourier series), Step 3 (`F F*` diagonal ≥ g₀²/4).
-- Mathlib gives: continuous functional calculus for unitaries, `AddCircle`/Fourier series, smooth ⇒ summable |k||c_k|.
-- Standard-literature axiom: Fourier coefficients of a C^∞ function on the circle are rapidly decaying.
end Torus

/-! ## 5. Theorem 1.1(b) -/
/-- the compact example: blocks `2^{-j}(A_{L_j} + i B_{L_j})`, `L_j = 8·2^{8^j}`. -/
abbrev ExSpace := lp (fun j : ℕ => EuclideanSpace ℂ (Torus (8 * 2 ^ 8 ^ (j+1)))) 2

theorem thm_1_1_b :
    ∃ T : ExSpace →L[ℂ] ExSpace, IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : dsum ExSpace K →L[ℂ] dsum ExSpace K),
        IsNormal M → ¬ IsHS (dsumMap T S - M) := sorry

end NormalDilation
