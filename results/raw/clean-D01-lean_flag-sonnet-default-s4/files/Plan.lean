import Mathlib
open scoped ENNReal ComplexConjugate BigOperators
open Module

noncomputable section
namespace NormalDilation

/-! ## Hilbert–Schmidt / trace norms (not in Mathlib) -/
section Norms
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Squared HS norm, basis-free: sup over finite orthonormal families of Σ‖Xe‖². -/
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ ((↑) : s → H)), ∑ e ∈ s, (‖X e‖₊ ^ 2 : ℝ≥0∞)

def IsHS (X : H →L[ℂ] K) : Prop := hsSq X ≠ ∞

/-- trace norm: sup of Σ |⟨X e_i, f_i⟩| over finite orthonormal families e, f. -/
def traceNorm (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, (‖inner ℂ (f i) (X (e i))‖₊ : ℝ≥0∞)

def IsTraceClass (X : H →L[ℂ] K) : Prop := traceNorm X ≠ ∞

-- basic facts to prove (or import) :
lemma hsSq_adjoint [CompleteSpace H] [CompleteSpace K] (X : H →L[ℂ] K) :
    hsSq (ContinuousLinearMap.adjoint X) = hsSq X := sorry
lemma hsSq_comp_le [CompleteSpace H] [CompleteSpace K] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (X : H →L[ℂ] K) (Y : K →L[ℂ] G) :
    hsSq (Y.comp X) ≤ (‖Y‖₊ ^ 2 : ℝ≥0∞) * hsSq X := sorry
/-- orthogonal-range additivity (used for the lower bound):
 Σ_j ‖X J_j‖₂² ≤ ‖X‖₂² when the J_j are isometries with pairwise orthogonal ranges. -/
lemma tsum_hsSq_le {ι G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : H →L[ℂ] K) (J : ι → G →L[ℂ] H) (hJ : ∀ i, Isometry (J i))
    (horth : ∀ i j, i ≠ j → ∀ u v, inner ℂ (J i u) (J j v) = 0) :
    ∑' i, hsSq (X.comp (J i)) ≤ hsSq X := sorry
/-- real and imaginary parts of an operator -/
def reOp [CompleteSpace H] (E : H →L[ℂ] H) : H →L[ℂ] H :=
  (1/2 : ℂ) • (E + ContinuousLinearMap.adjoint E)
def imOp [CompleteSpace H] (E : H →L[ℂ] H) : H →L[ℂ] H :=
  (1/(2*Complex.I) : ℂ) • (E - ContinuousLinearMap.adjoint E)
/-- Tr[X,Y]=0 for HS X,Y, hence ‖E‖₂² = ‖Re E‖₂²+‖Im E‖₂² when E is HS. -/
lemma hsSq_re_im [CompleteSpace H] (E : H →L[ℂ] H) (hE : IsHS E) :
    hsSq E = hsSq (reOp E) + hsSq (imOp E) := sorry
end Norms

section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖inner ℂ u (ψ ν)‖ ^ 2 = ‖u‖ ^ 2
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}
lemma frameError_smul (A B : H →L[ℂ] H) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := sorry
lemma frameError_le_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    frameError A B ≤ (hsSq (C.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp A)).toReal
      + (hsSq (D.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp B)).toReal := sorry
end Frame

section PartA
variable {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, FiniteDimensional ℂ (Hj j)]

def blockSum (T : ∀ j, Hj j →L[ℂ] Hj j) (hT : ∃ c, ∀ j, ‖T j‖ ≤ c) :
    lp Hj 2 →L[ℂ] lp Hj 2 := sorry

def IsNormalOp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : K →L[ℂ] K) : Prop := Commute M (ContinuousLinearMap.adjoint M)

def AlmostNormal {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : K →L[ℂ] K) : Prop :=
  IsTraceClass (ContinuousLinearMap.adjoint T * T - T * ContinuousLinearMap.adjoint T)

def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) := sorry

def dilationDist (T : lp Hj 2 →L[ℂ] lp Hj 2) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K)) (_ : IsNormalOp M),
    hsSq (dsum T S - M)

theorem thm_a (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hbd : ∃ c, ∀ j, ‖A j + Complex.I • B j‖ ≤ c)
    (T : lp Hj 2 →L[ℂ] lp Hj 2) (hT : T = blockSum (fun j => A j + Complex.I • B j) hbd) :
    (∑' j, ENNReal.ofReal (frameError (A j) (B j))) ≤ dilationDist T ∧
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry
end PartA

section Torus
abbrev L (m : ℕ) : ℕ := 8 * (m+1)
abbrev Torus (m : ℕ) := ZMod (L m) × ZMod (L m)
abbrev HL (m : ℕ) := EuclideanSpace ℂ (Torus m)
instance (m : ℕ) : NeZero (L m) := ⟨by simp [L]⟩

def sgn (m : ℕ) (a : Torus m) : ℂ :=
  if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L m / 2 then -1 else 1
def Umat (m : ℕ) : Matrix (Torus m) (Torus m) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then sgn m b else 0
def Vmat (m : ℕ) : Matrix (Torus m) (Torus m) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0
def Uop (m : ℕ) : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Umat m)
def Vop (m : ℕ) : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Vmat m)
def AL (m : ℕ) : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Uop m + ContinuousLinearMap.adjoint (Uop m))
def BL (m : ℕ) : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Vop m + ContinuousLinearMap.adjoint (Vop m))

lemma comm_UV (m : ℕ) : hsSq (Uop m * Vop m - Vop m * Uop m) = 8 := sorry
lemma comm_AB (m : ℕ) : traceNorm (AL m * BL m - BL m * AL m) ≤ 4 := sorry

open Classical in
def loop (m r : ℕ) : Finset (Torus m) :=
  Finset.univ.filter fun a : Torus m =>
    ∃ p q : ℤ, a = ((p : ZMod (L m)), (q : ZMod (L m))) ∧
      -(r:ℤ) ≤ p ∧ p ≤ r + 1 ∧ -(r:ℤ) ≤ q ∧ q ≤ r + 1 ∧
      (p = -(r:ℤ) ∨ p = r + 1 ∨ q = -(r:ℤ) ∨ q = r + 1)
open Classical in
def WL (m : ℕ) : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ)
    (Matrix.diagonal fun a => ∑ r ∈ Finset.range m,
      if a ∈ loop m r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ)^2 else 0)

lemma trace_WL (m : ℕ) :
    (1/2 : ℝ) * Real.log (2 * (m+1) + 1) ≤ (LinearMap.trace ℂ (HL m) (WL m : HL m →ₗ[ℂ] HL m)).re := sorry
lemma holonomy (m : ℕ) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (inner ℂ u (WL m u)).re ≤ ‖(Uop m - ζ • 1) u‖ ^ 2 + ‖(Vop m - η • 1) u‖ ^ 2 := sorry
lemma cycle_gap {ℓ : ℕ} [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) (v : ZMod ℓ → ℂ) :
    (2 / ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v i - θ i * v (i - 1)‖ ^ 2 := sorry
theorem prop_5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ m : ℕ,
    c * Real.log (L m) - C₀ ≤ frameError (AL m) (BL m) := sorry

def A2 : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
def B2 : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
lemma example_6_1 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A2)
               (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) B2) = 2 := sorry

theorem thm_b : ∃ T : lp (fun j : ℕ => HL (2 ^ (8 ^ (j+1)) - 1)) 2 →L[ℂ]
      lp (fun j : ℕ => HL (2 ^ (8 ^ (j+1)) - 1)) 2,
    IsCompactOperator T ∧ AlmostNormal T ∧ dilationDist T = ∞ := sorry
end Torus
end NormalDilation
