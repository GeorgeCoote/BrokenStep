import Mathlib
open scoped ENNReal InnerProductSpace ComplexConjugate
open Complex

namespace NormalDilation
universe u

/-! ### Schatten classes (not in Mathlib): HS norm via finite orthonormal families -/
section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` in `[0,∞]`, basis independent. -/
noncomputable def hs2 (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ e ∈ s, ENNReal.ofReal (‖X e‖ ^ 2)

def IsHS (X : E →L[ℂ] F) : Prop := hs2 X < ∞

/-- trace class := product of two Hilbert–Schmidt operators (standard characterisation) -/
def IsTraceClass (X : E →L[ℂ] E) : Prop :=
  ∃ A B : E →L[ℂ] E, IsHS A ∧ IsHS B ∧ X = A * B
end Schatten

/-- trace norm of an operator on a finite-dimensional space: `Tr |X|`. -/
noncomputable def traceNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (X : E →L[ℂ] E) : ℝ :=
  (LinearMap.trace ℂ E (CFC.sqrt (ContinuousLinearMap.adjoint X * X) : E →L[ℂ] E)).re

/-- commutator -/
def comm {R : Type*} [Ring R] (x y : R) : R := x * y - y * x

/-! ### Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame indexed by `Fin n`. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- values `∑ ‖(A-x_ν)ψ_ν‖²+‖(B-y_ν)ψ_ν‖²` over frames and real labels. -/
def frameCosts (A B : H →L[ℂ] H) : Set ℝ :=
  {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ i, (‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2 + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)}

/-- frame error `d(A,B)` (1.2) -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ := sInf (frameCosts A B)

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := sorry

/-- Lemma 2.1 (i) -/
theorem lemma21_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hs2 (C.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp A) +
      hs2 (D.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp B) := sorry

/-- Lemma 2.1 (ii), `J u = (⟪u,ψ_ν⟫)_ν`. -/
theorem lemma21_ii {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u i, J u i = ⟪ψ i, u⟫_ℂ) ∧
      hs2 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))).comp
              J.toContinuousLinearMap - J.toContinuousLinearMap.comp A)
      + hs2 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (y i : ℂ))).comp
              J.toContinuousLinearMap - J.toContinuousLinearMap.comp B)
      = ENNReal.ofReal (∑ i, (‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2 + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)) :=
  sorry
end Frame

/-! ### Block diagonal operators and Theorem 1.1 (a) -/
section Main
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- `T = ⊕ T_j`: mutually orthogonal finite-dim reducing blocks `V j` with dense sum. -/
structure BlockDecomp (T : H →L[ℂ] H) (ι : Type*) where
  V : ι → Submodule ℂ H
  fd : ∀ j, FiniteDimensional ℂ (V j)
  orth : Pairwise fun i j => V i ⟂ V j
  dense : (⨆ j, V j)ᗮ = ⊥
  inv : ∀ j, ∀ v ∈ V j, T v ∈ V j

namespace BlockDecomp
variable {T : H →L[ℂ] H} {ι : Type*} (D : BlockDecomp T ι)

instance (D : BlockDecomp T ι) (j : ι) : FiniteDimensional ℂ (D.V j) := D.fd j

/-- the block `T_j` as an operator on `V j` -/
noncomputable def blk (j : ι) : D.V j →L[ℂ] D.V j := T.restrict (D.inv j)
/-- `A_j = Re T_j`, `B_j = Im T_j` -/
noncomputable def A (j : ι) : D.V j →L[ℂ] D.V j :=
  (1 / 2 : ℂ) • (D.blk j + ContinuousLinearMap.adjoint (D.blk j))
noncomputable def B (j : ι) : D.V j →L[ℂ] D.V j :=
  (1 / (2 * Complex.I)) • (D.blk j - ContinuousLinearMap.adjoint (D.blk j))
/-- `d(A_j,B_j)` (needs the instance `fd j`) -/
noncomputable def d (j : ι) : ℝ := frameError (D.A j) (D.B j)
end BlockDecomp

/-- `T ⊕ S` on `H × K` (L²-product). -/
noncomputable def dsum {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) := sorry
  -- := (prodContinuousLinearEquiv).symm ∘ (T.prodMap S) ∘ (prodContinuousLinearEquiv)

variable {T : H →L[ℂ] H} {ι : Type*} (D : BlockDecomp T ι)

/-- Theorem 1.1(a), lower bound: `∑ d_j ≤ ‖T ⊕ S - M‖₂²` for every `S, M`. -/
theorem thm1a_lower {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (hM : IsStarNormal M) :
    ∑' j, ENNReal.ofReal (D.d j) ≤ hs2 (dsum T S - M) := sorry

/-- Theorem 1.1(a), upper bound: for `δ>0` there are `K, S, M` with
`‖T ⊕ S - M‖₂² ≤ 2 ∑ d_j + δ`, `S` almost normal; compact if `T` is. -/
theorem thm1a_upper (hsum : ∑' j, ENNReal.ofReal (D.d j) < ∞) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧ hs2 (dsum T S - M) ≤ 2 * ∑' j, ENNReal.ofReal (D.d j) + δ ∧
      IsTraceClass (comm (ContinuousLinearMap.adjoint S) S) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-- the "in particular" -/
theorem thm1a_iff :
    (∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M)) ↔ ∑' j, ENNReal.ofReal (D.d j) < ∞ := sorry
end Main

/-! ### Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]
abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- sign function `s(p,q)` -/
def sgn (x : Tor L) : ℝ := if x.1 = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
noncomputable def U : HL L →L[ℂ] HL L :=
  (Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.of fun x y => if x = y + (1, 0) then (sgn L y : ℂ) else 0))
/-- `V e_{p,q} = e_{p,q+1}` -/
noncomputable def V : HL L →L[ℂ] HL L :=
  (Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.of fun x y => if x = y + (0, 1) then (1 : ℂ) else 0))
noncomputable def AL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (U L + ContinuousLinearMap.adjoint (U L))
noncomputable def BL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (V L + ContinuousLinearMap.adjoint (V L))

theorem U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (L = 8m) -/
theorem lemma41 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hs2 (comm (U L) (V L)) = 8 ∧ traceNorm (comm (AL L) (BL L)) ≤ 4 := sorry

/-- vertices of the loop `γ_r`: boundary of `[-r, r+1]²` mapped to the torus -/
noncomputable def gamma (r : ℕ) : Finset (Tor L) :=
  (((Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)) ×ˢ (Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1))).filter
    fun ab => ab.1 = -(r : ℤ) ∨ ab.1 = (r : ℤ) + 1 ∨ ab.2 = -(r : ℤ) ∨ ab.2 = (r : ℤ) + 1)
    |>.image fun ab => ((ab.1 : ZMod L), (ab.2 : ZMod L))

/-- `W_L = ∑_r 4 ℓ_r⁻² P_r`, `ℓ_r = 4(2r+1)`, diagonal in the standard basis -/
noncomputable def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) <| Matrix.diagonal fun x =>
    ∑ r ∈ Finset.range m, if x ∈ gamma L r then (4 : ℂ) / (4 * (2 * r + 1)) ^ 2 else 0

theorem gamma_card (m r : ℕ) (hL : L = 8 * m) (hr : r < m) :
    (gamma L r).card = 4 * (2 * r + 1) := sorry
theorem gamma_disjoint (m r s : ℕ) (hL : L = 8 * m) (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (gamma L r) (gamma L s) := sorry
/-- (4.3) -/
theorem trace_WL (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    (1 / 2 : ℝ) * Real.log (L / 4) ≤ (LinearMap.trace ℂ (HL L) (WL L m : HL L →ₗ[ℂ] HL L)).re := sorry

/-- Lemma 4.2 -/
theorem lemma42 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    (⟪u, WL L m u⟫_ℂ).re ≤ ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop51 : ∃ c > 0, ∃ C₀ : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
-- (needs `NeZero (8*m)` instance; in the real file take `L` with `hL : L = 8*m` as hypothesis)

/-- Step 1 of Prop. 5.1 (test operator): any self-adjoint `Y` with (5.1) satisfies `d ≥ Tr Y`. -/
theorem test_operator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := sorry

/-- Step 2: for a unitary `R`, `‖[X,f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`, `N_f = ∑ |k||c_k|` -/
theorem comm_fcalc_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) (f : ℂ → ℂ)
    (hf : ContDiff ℝ ⊤ f) (c : ℤ → ℂ) (hc : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) :
    (hs2 (comm X (cfc f R))).toReal ^ (1/2 : ℝ) ≤
      (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) * (hs2 (comm X R)).toReal ^ (1/2 : ℝ) := sorry
-- Step 3: diagonal entries ‖F* e_{p,q}‖² ≥ g₀²/4 for L ≥ L₀(f); `Tr (F* W F) ≥ (g₀²/4) Tr W`.
end Torus

/-! ### Theorem 1.1 (b) -/
theorem thm1b {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [Module.Free ℂ H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ T : H →L[ℂ] H, IsCompactOperator T ∧
      IsTraceClass (comm (ContinuousLinearMap.adjoint T) T) ∧
      ∀ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry

/-- Example 6.1: `d(σₓ, σ_z) = 2`. -/
theorem example61 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0])
               (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := sorry
end NormalDilation
