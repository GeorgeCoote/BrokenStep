import Mathlib
open scoped ComplexConjugate BigOperators ENNReal
open Finset Classical

noncomputable section
namespace NormalDilation

/-! ### Schatten norms (not in Mathlib): basis-free definitions -/
section Schatten
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `‖X‖₂²` in `[0,∞]`: sup over finite orthonormal families. -/
def hs2 (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → H) (_ : Orthonormal ℂ v), ENNReal.ofReal (∑ i, ‖X (v i)‖ ^ 2)

/-- Trace norm in `[0,∞]`: sup of `∑ |⟪X u_i, v_i⟫|` over finite orthonormal families. -/
def tr1 (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → H) (_ : Orthonormal ℂ u) (v : Fin n → H) (_ : Orthonormal ℂ v),
    ENNReal.ofReal (∑ i, ‖(inner ℂ (v i) (X (u i)))‖)

def IsHS (X : H →L[ℂ] H) : Prop := hs2 X < ∞
def IsTraceClass (X : H →L[ℂ] H) : Prop := tr1 X < ∞
/-- almost normal -/
def AlmostNormal (T : H →L[ℂ] H) : Prop := IsTraceClass (star T * T - T * star T)
end Schatten

/-! ### Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖(inner ℂ (u) (ψ ν))‖ ^ 2 = ‖u‖ ^ 2

/-- the sum in (1.2) -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error `d(A,B)` (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- Lemma 2.1(i) -/
theorem frameError_le_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    frameError A B ≤ (∑ i, ‖(C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        ((stdOrthonormalBasis ℂ H) i)‖ ^ 2) +
      (∑ i, ‖(D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        ((stdOrthonormalBasis ℂ H) i)‖ ^ 2) := sorry
-- (HS norm on finite-dim H written via an orthonormal basis; spectral-measure
--  approximation by finite-valued C_δ,D_δ is the technical step.)

/-- Lemma 2.1(ii) -/
theorem intertwiner_of_frame {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) : ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u i, J u i = (inner ℂ (u) (ψ i))) ∧
      (∑ i, ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))) ∘L
          J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) ((stdOrthonormalBasis ℂ H) i)‖ ^ 2)
      + (∑ i, ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (y i : ℂ))) ∘L
          J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) ((stdOrthonormalBasis ℂ H) i)‖ ^ 2)
      = frameCost A B ψ x y := sorry
end Frame

/-! ### Block diagonal operators and Theorem 1.1(a) -/

/-- `T = ⊕ T j` on `H`: orthogonal, dense family of isometric embeddings intertwining. -/
structure BlockDecomp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) where
  ι : Type
  Hj : ι → Type
  [nacg : ∀ j, NormedAddCommGroup (Hj j)]
  [ips : ∀ j, InnerProductSpace ℂ (Hj j)]
  [fd : ∀ j, FiniteDimensional ℂ (Hj j)]
  Tj : ∀ j, Hj j →L[ℂ] Hj j
  J : ∀ j, Hj j →ₗᵢ[ℂ] H
  orth : ∀ j k, j ≠ k → ∀ u v, (inner ℂ (J j u) (J k v)) = 0
  dense : (⨆ j, LinearMap.range (J j).toLinearMap).topologicalClosure = ⊤
  intertwine : ∀ j u, T (J j u) = J j (Tj j u)

attribute [instance] BlockDecomp.nacg BlockDecomp.ips BlockDecomp.fd

/-- real and imaginary parts `A = Re T`, `B = Im T`. -/
def reP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (1/2 : ℂ) • (T + star T)
def imP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (1/(2*Complex.I)) • (T - star T)

/-- `T ⊕ S` on `WithLp 2 (H × K)`. -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  sorry -- conjugate `T.prodMap S` by `WithLp.prodContinuousLinearEquiv`

/-- the quantity `inf_{S,M} ‖T ⊕ S − M‖₂²` of Theorem 1.1 -/
def dilationDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hs2 (dsum T S - M)
-- (universe: K : Type suffices since H is separable; note this in the write-up.)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem thm1_1a_lower {T : H →L[ℂ] H} (D : BlockDecomp H T) :
    ENNReal.ofReal (∑' j, frameError (reP (D.Tj j)) (imP (D.Tj j))) ≤ dilationDist T := sorry
    -- (needs summability of the d's too: state via `⨆` over finite sums / ENNReal tsum)

theorem thm1_1a_upper {T : H →L[ℂ] H} (D : BlockDecomp H T) :
    dilationDist T ≤ 2 * ENNReal.ofReal (∑' j, frameError (reP (D.Tj j)) (imP (D.Tj j))) := sorry

/-- Theorem 1.1(a), summability form, with the extra conclusions. -/
theorem thm1_1a_iff {T : H →L[ℂ] H} (D : BlockDecomp H T) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
       (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
       IsStarNormal M ∧ IsHS (dsum T S - M)) ↔
    Summable (fun j => frameError (reP (D.Tj j)) (imP (D.Tj j))) := sorry

theorem thm1_1a_extra {T : H →L[ℂ] H} (D : BlockDecomp H T)
    (h : Summable (fun j => frameError (reP (D.Tj j)) (imP (D.Tj j)))) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
       (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
       IsStarNormal M ∧ IsHS (dsum T S - M) ∧ AlmostNormal S ∧
       (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-! ### Signed shifts on the torus -/
section Torus
variable (L : ℕ) [NeZero L]
abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign function `s` -/
def sgn (p q : ZMod L) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def U : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun pq => sgn L (pq.1 - 1) pq.2 * u (pq.1 - 1, pq.2)
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
/-- `V e_{p,q} = e_{p,q+1}` -/
def V : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun pq => u (pq.1, pq.2 - 1)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

def AL : HL L →L[ℂ] HL L := reP (U L)
def BL : HL L →L[ℂ] HL L := reP (V L)

theorem U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 -/
theorem lemma4_1 (h8 : 8 ∣ L) :
    hs2 (U L * V L - V L * U L) = 8 ∧ tr1 (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- loop `γ_r`: lattice boundary of `[-r, r+1]²` mapped to torus. -/
def loop (r : ℕ) : Finset (Torus L) :=
  (Finset.univ : Finset (Torus L)).filter fun pq =>
    ∃ a b : ℤ, (a : ZMod L) = pq.1 ∧ (b : ZMod L) = pq.2 ∧ -(r:ℤ) ≤ a ∧ a ≤ r + 1 ∧ -(r:ℤ) ≤ b ∧ b ≤ r + 1 ∧
      (a = -(r:ℤ) ∨ a = r + 1 ∨ b = -(r:ℤ) ∨ b = r + 1)

/-- `W_L = ∑ 4 ℓ_r⁻² P_r`, as a diagonal operator, `ℓ_r = 4(2r+1)`. -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) <| Matrix.diagonal fun pq =>
    ((∑ r ∈ Finset.range m, if pq ∈ loop L r then 4 / ((4 * (2 * (r:ℝ) + 1)) ^ 2) else 0 : ℝ) : ℂ)

theorem loops_disjoint (m : ℕ) (hL : L = 8 * m) :
    ∀ r ∈ Finset.range m, ∀ r' ∈ Finset.range m, r ≠ r' → Disjoint (loop L r) (loop L r') := sorry
theorem trace_WL (m : ℕ) (hL : L = 8 * m) (hm : 1 ≤ m) :
    Real.log (L / 4) / 2 ≤ (LinearMap.trace ℂ (HL L) (WL L m).toLinearMap).re := sorry

/-- Lemma 4.2 -/
theorem lemma4_2 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    ‖(U L - ζ • 1) u‖ ^ 2 + ‖(V L - η • 1) u‖ ^ 2 ≥ (inner ℂ (WL L m u) u).re := sorry
-- core combinatorial step: holonomy of loop = -1  ⇒  ‖(I-R)v‖ ≥ (2/ℓ)‖v‖ for R^ℓ = -I
-- (isolate as: unitary R on finite-dim with R^ℓ = -1 ⇒ 2‖v‖ ≤ ℓ‖(1-R)v‖)

/-- Proposition 5.1 -/
theorem prop5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ (m : ℕ),
    frameError (AL (8 * (m + 1))) (BL (8 * (m + 1))) ≥ c * Real.log (8 * (m + 1)) - C₀ := sorry
-- sub-steps: test operator Y_L ⇒ d ≥ Tr Y (trace_test); smooth cutoff f (ContDiff on circle,
-- Fourier series: Nf < ∞ — needs absolutely convergent Fourier series of smooth function,
-- a standard result: axiom); commutator bound ‖[X,f(R)]‖₂ ≤ N_f‖[X,R]‖₂;
-- diagonal lower bound ‖F* e‖² ≥ g₀²/4.

/-! ### Theorem 1.1(b) -/
/-- the direct sum of the blocks `λ_j (A_{L_j} + i B_{L_j})`, `λ_j = 2^{-j}`, `L_j = 8·2^{8^j}`. -/
theorem thm1_1b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry
end Torus
end NormalDilation
