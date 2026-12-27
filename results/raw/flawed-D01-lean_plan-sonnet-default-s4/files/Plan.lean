import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ### Schatten norms (not in Mathlib), basis free -/
section Schatten
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `‖T‖₂²` in `[0,∞]`: sup over finite orthonormal families. -/
def hsNormSq (T : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ENNReal.ofReal (‖T (e i)‖ ^ 2)

/-- `‖T‖₁ ∈ [0,∞]`. -/
def traceNorm (T : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ENNReal.ofReal ‖⟪f i, T (e i)⟫_ℂ‖

def IsHS (T : H →L[ℂ] K) : Prop := hsNormSq T ≠ ∞
def IsTrace (T : H →L[ℂ] K) : Prop := traceNorm T ≠ ∞
end Schatten

/-! ### Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error `d(A,B)` (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)}

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

/-- Lemma 2.1 (i): `K` any Hilbert space, `J` isometry, `C D` commuting self-adjoint. -/
theorem frameError_le_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    frameError A B ≤
      ((hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)).toReal +
       (hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)).toReal) := sorry

/-- Lemma 2.1 (ii) -/
theorem frameError_intertwiner_eq {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪u, ψ ν⟫_ℂ) ∧
      (hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
          ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)).toReal +
      (hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
          ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)).toReal =
      ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2) := sorry
end Frame

/-! ### Theorem 1.1(a) -/
section PartA
/-- `T` on `H` is block diagonal w.r.t. finite-dimensional blocks `Hj`:
orthogonal isometric embeddings `ι j`, dense total span, intertwining `T`. -/
structure BlockDecomp (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Hj : ℕ → Type) [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
    [∀ j, FiniteDimensional ℂ (Hj j)] (T : H →L[ℂ] H) (Tj : ∀ j, Hj j →L[ℂ] Hj j) where
  ι : ∀ j, Hj j →ₗᵢ[ℂ] H
  orth : ∀ i j, i ≠ j → ∀ u v, ⟪ι i u, ι j v⟫_ℂ = 0
  dense : (⨆ j, LinearMap.range (ι j).toLinearMap).topologicalClosure = ⊤
  comm : ∀ j, T ∘L (ι j).toContinuousLinearMap = (ι j).toContinuousLinearMap ∘L Tj j

/-- Direct sum `T ⊕ S` on the Hilbert sum `H ⊕ K` (`WithLp 2 (H × K)`). -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) := sorry

/-- normal operator -/
def IsNormalOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) : Prop := (ContinuousLinearMap.adjoint M) * M = M * (ContinuousLinearMap.adjoint M)

/-- Re / Im of an operator -/
def reOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    H →L[ℂ] H := (1/2 : ℂ) • (T + (ContinuousLinearMap.adjoint T))
def imOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    H →L[ℂ] H := (1/(2*Complex.I)) • (T - (ContinuousLinearMap.adjoint T))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, FiniteDimensional ℂ (Hj j)]

/-- Set of attainable distances. -/
def dilationDist (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsNormalOp M),
    hsNormSq (dsum T S - M)

/-- Key reduction: lower bound. -/
theorem lower_bound (T : H →L[ℂ] H) (Tj : ∀ j, Hj j →L[ℂ] Hj j) (D : BlockDecomp H Hj T Tj) :
    ENNReal.ofReal (∑' j, frameError (reOp (Tj j)) (imOp (Tj j))) ≤ dilationDist T := sorry
    -- (needs Summable; state with ENNReal tsum of ofReal instead when writing for real)

/-- upper bound -/
theorem upper_bound (T : H →L[ℂ] H) (Tj : ∀ j, Hj j →L[ℂ] Hj j) (D : BlockDecomp H Hj T Tj) :
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (reOp (Tj j)) (imOp (Tj j))) := sorry

/-- extra: S almost normal; compact. -/
theorem exists_almost_normal_summand (T : H →L[ℂ] H) (Tj : ∀ j, Hj j →L[ℂ] Hj j)
    (D : BlockDecomp H Hj T Tj) (hs : Summable fun j => frameError (reOp (Tj j)) (imOp (Tj j))) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsNormalOp M ∧ IsHS (dsum T S - M) ∧ IsTrace ((ContinuousLinearMap.adjoint S) * S - S * (ContinuousLinearMap.adjoint S)) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
end PartA

/-! ### Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]
abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign function `s(p,q)` -/
def sgn (p q : ZMod L) : ℝ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

def Uop : HL L →L[ℂ] HL L := sorry  -- (U u)(p,q) = s(p-1,q) u(p-1,q)
def Vop : HL L →L[ℂ] HL L := sorry  -- (V u)(p,q) = u(p,q-1)
def AL : HL L →L[ℂ] HL L := reOp (Uop L)
def BL : HL L →L[ℂ] HL L := reOp (Vop L)

lemma Uop_unitary : Uop L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma Vop_unitary : Vop L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 -/
lemma comm_UV (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsNormSq (Uop L * Vop L - Vop L * Uop L) = 8 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- diagonal weight `W_L` (4.2), via the loops γ_r -/
def loop (L r : ℕ) : Finset (Torus L) := sorry   -- boundary of [-r,r+1]²
def WL (L : ℕ) [NeZero L] : HL L →L[ℂ] HL L := sorry -- ∑_{r<L/8} 4 ℓ_r⁻² P_r

lemma loops_disjoint (m : ℕ) (hL : L = 8 * m) :
    ∀ r s, r < m → s < m → r ≠ s → Disjoint (loop L r) (loop L s) := sorry
lemma trace_WL (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    (1/2 : ℝ) * Real.log (L / 4) ≤ (LinearMap.trace ℂ _ (WL L).toLinearMap).re := sorry

/-- Lemma 4.2 -/
lemma WL_le (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    ‖(Uop L - ζ • 1) u‖ ^ 2 + ‖(Vop L - η • 1) u‖ ^ 2 ≥ (inner ℂ (WL L u) u).re := sorry

/-- Proposition 5.1 -/
theorem frameError_torus_log :
    ∃ c > 0, ∃ C₀ : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
      frameError (AL L) (BL L) ≥ c * Real.log L - C₀ := sorry
end Torus

/-! ### Theorem 1.1(b) -/
/-- Final statement: abstract form (blocks `Hj`, `T` the direct sum). -/
theorem part_b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsTrace ((ContinuousLinearMap.adjoint T) * T - T * (ContinuousLinearMap.adjoint T)) ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)), IsNormalOp M →
        ¬ IsHS (dsum T S - M) := sorry

end NormalDilation
