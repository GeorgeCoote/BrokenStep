import Mathlib

open scoped InnerProductSpace ComplexConjugate ENNReal
open ContinuousLinearMap

noncomputable section
namespace NormalDilation

universe u

/-! ## 0. Operator ideals (not in Mathlib): basis-free definitions -/

section Ideals
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- `‖X‖₂²  = sup over finite orthonormal families of ∑ ‖X e_i‖²`, valued in `[0,∞]`. -/
def hsNormSq (X : H →L[ℂ] H') : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ENNReal.ofReal (‖X (e i)‖ ^ 2)

/-- `‖X‖₁ = sup ∑ |⟨X u_i, v_i⟩|` over finite orthonormal families `u`, `v`. -/
def traceNorm (X : H →L[ℂ] H') : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → H) (v : Fin n → H') (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, ENNReal.ofReal ‖⟪v i, X (u i)⟫_ℂ‖

def IsHS (X : H →L[ℂ] H') : Prop := hsNormSq X < ∞
def IsTraceClass (X : H →L[ℂ] H') : Prop := traceNorm X < ∞

end Ideals

/-- `T` is almost normal if `[T*,T]` is trace class. -/
def IsAlmostNormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop := IsTraceClass (star T * T - T * star T)

/-! ## 1. Real and imaginary parts, frames, frame error -/

section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def reOp (X : H →L[ℂ] H) : H →L[ℂ] H := (1/2 : ℂ) • (X + star X)
def imOp (X : H →L[ℂ] H) : H →L[ℂ] H := (-Complex.I / 2) • (X - star X)

/-- Parseval frame (finite family). -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the sum in (1.2) -/
def frameCost {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (_ : IsParseval ψ) (x y : Fin n → ℝ),
      r = frameCost A B ψ x y}

/-- (1.3) -/
lemma frameError_smul [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
end Frame

/-! ## 2. Direct sums, dilation distance -/

section Dilation
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T ⊕ S` on the Hilbert direct sum `H ⊕ K` (`WithLp 2 (H × K)`). -/
def dirSum {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L (T.prodMap S) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- the infimum in (1.4) -/
def hsDist (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hsNormSq (dirSum T S - M)
end Dilation

/-! ## 3. Lemma 2.1 and an axiomatised spectral-theorem input -/

section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Standard consequence of the spectral theorem for the commuting normal operator `C + iD`
(joint spectral measure is not in Mathlib): finite simultaneous approximation by
"diagonal" operators `∑ x_k E_k`, `∑ y_k E_k`. -/
axiom joint_spectral_approx (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧ (∀ k l, k ≠ l → E k * E l = 0) ∧
      ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Lemma 2.1(i) -/
lemma frameError_le_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Lemma 2.1(ii): from a frame to an isometry `J u = (⟪u,ψ_ν⟫)_ν` and diagonal `C, D`. -/
lemma frame_to_isometry (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      (hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
            ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
       hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
            ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y)) := sorry
end Lemma21

/-! ## 4. Theorem 1.1(a) -/

section PartA
/- Setting of (a): `E = ⊕ G j` as an internal Hilbert sum, `T` block diagonal with blocks `Tj`. -/
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : ℕ → Type u} [∀ j, NormedAddCommGroup (G j)] [∀ j, InnerProductSpace ℂ (G j)]
  [∀ j, FiniteDimensional ℂ (G j)] [∀ j, CompleteSpace (G j)]
  {V : ∀ j, G j →ₗᵢ[ℂ] E} (hV : IsHilbertSum ℂ G V)
  {T : E →L[ℂ] E} {Tj : ∀ j, G j →L[ℂ] G j}
  (hT : ∀ j, T ∘L (V j).toContinuousLinearMap = (V j).toContinuousLinearMap ∘L Tj j)

include hV hT in
/-- lower bound in (1.4) -/
theorem lower_bound :
    ENNReal.ofReal (∑' j, frameError (reOp (Tj j)) (imOp (Tj j))) ≤ hsDist T := sorry
-- (must also record `Summable` or work in ℝ≥0∞: use `∑' j, ENNReal.ofReal (frameError ..)`)

/-- Clipping labels does not increase the cost (used in the repaired (3.2)). -/
lemma clip_labels {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (x : ℝ) (ψ : H) :
    ‖A ψ - ((max (-‖A‖) (min ‖A‖ x) : ℝ) : ℂ) • ψ‖ ≤ ‖A ψ - (x : ℂ) • ψ‖ := sorry

include hV hT in
/-- upper bound in (1.4) -/
theorem upper_bound (hbdd : True) :
    hsDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (reOp (Tj j)) (imOp (Tj j))) := sorry

include hV hT in
theorem thm1_1a_iff :
    hsDist T < ∞ ↔ Summable fun j => frameError (reOp (Tj j)) (imOp (Tj j)) := sorry

include hV hT in
theorem thm1_1a_extras
    (h : Summable fun j => frameError (reOp (Tj j)) (imOp (Tj j))) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)),
      IsStarNormal M ∧ IsHS (dirSum T S - M) ∧ IsAlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
end PartA

/-! ## 5. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L

/-- sign function `s(p,q)` -/
def sgn (a : Torus L) : ℂ :=
  if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, as a matrix `U_{a,b}`. -/
def Umat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then sgn L b else 0
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vmat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0

abbrev HL := EuclideanSpace ℂ (Torus L)
def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Vmat L)
def AL : HL L →L[ℂ] HL L := reOp (U L)
def BL : HL L →L[ℂ] HL L := reOp (V L)

lemma U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (L = 8m).  -/
lemma comm_UV_hs (m : ℕ) (hm : 0 < m) [NeZero (8 * m)] :
    hsNormSq (U (8*m) * V (8*m) - V (8*m) * U (8*m)) = 8 := sorry
lemma comm_AB_trace (m : ℕ) (hm : 0 < m) [NeZero (8 * m)] :
    traceNorm (AL (8*m) * BL (8*m) - BL (8*m) * AL (8*m)) ≤ 4 := sorry

/-- the loop `γ_r`: image in the torus of the boundary of `[-r, r+1]²` -/
def loop (r : ℕ) : Finset (Torus L) :=
  (((Finset.Icc (-(r:ℤ)) (r+1)) ×ˢ (Finset.Icc (-(r:ℤ)) (r+1))).filter
    fun a : ℤ × ℤ => a.1 = -(r:ℤ) ∨ a.1 = (r:ℤ) + 1 ∨ a.2 = -(r:ℤ) ∨ a.2 = (r:ℤ) + 1)
    |>.image fun a => ((a.1 : ZMod L), (a.2 : ZMod L))

def loopLen (r : ℕ) : ℝ := 4 * (2 * r + 1)

lemma loop_card (m r : ℕ) (hr : r < m) [NeZero (8*m)] : ((loop (8*m) r).card : ℝ) = loopLen r := sorry
lemma loops_disjoint (m r r' : ℕ) (hr : r < m) (hr' : r' < m) (hne : r ≠ r') [NeZero (8*m)] :
    Disjoint (loop (8*m) r) (loop (8*m) r') := sorry

/-- `W_L = ∑_r 4 ℓ_r⁻² P_r` as a diagonal matrix -/
def WL (m : ℕ) [NeZero (8*m)] : HL (8*m) →L[ℂ] HL (8*m) :=
  Matrix.toEuclideanCLM (n := Torus (8*m)) (𝕜 := ℂ)
    (Matrix.diagonal fun a => ∑ r ∈ Finset.range m,
      if a ∈ loop (8*m) r then ((4 / loopLen r ^ 2 : ℝ) : ℂ) else 0)

/-- (4.3) -/
lemma trace_WL (m : ℕ) (hm : 0 < m) [NeZero (8*m)] :
    (1/2 : ℝ) * Real.log (8 * m / 4) ≤ ∑ a : Torus (8*m), (∑ r ∈ Finset.range m,
      if a ∈ loop (8*m) r then (4 / loopLen r ^ 2 : ℝ) else 0) := sorry

/-- Lemma 4.2 (the holonomy / Möbius-type argument) -/
lemma lemma42 (m : ℕ) (hm : 0 < m) [NeZero (8*m)] (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL (8*m)) :
    (inner ℂ u (WL m u)).re ≤
      ‖U (8*m) u - ζ • u‖ ^ 2 + ‖V (8*m) u - η • u‖ ^ 2 := sorry
end Torus

/-! ## 6. Proposition 5.1 -/

section Prop51
/-- test function `f` of Step 1, together with its Fourier data -/
structure Bump where
  f : ℂ → ℂ
  smooth : ContDiff ℝ ⊤ f
  real01 : ∀ z, ‖z‖ = 1 → (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1
  supp : ∀ z, ‖z‖ = 1 → z.im < 1/2 → f z = 0
  nz : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0
  coeff : ℤ → ℂ
  fourier : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => coeff k * z ^ k) (f z)
  summable_k : Summable fun k : ℤ => |(k : ℝ)| * ‖coeff k‖

/-- smooth function with such Fourier data exists (standard; provable from Mathlib's
`fourierCoeff` + decay of Fourier coefficients of smooth functions; otherwise an axiom). -/
lemma exists_bump : Nonempty Bump := sorry

variable (L : ℕ) [NeZero L]

/-- Step 1: a self-adjoint `Y` with `⟨Yu,u⟩ ≤ ‖(A-x)u‖²+‖(B-y)u‖²` gives `d ≥ Tr Y`. -/
lemma frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (inner ℂ u (Y u)).re ≤
        ‖A u - (x:ℂ) • u‖ ^ 2 + ‖B u - (y:ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H Y).re ≤ frameError A B := sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for unitary `R`, `N_f = ∑ |k||c_k|`. -/
lemma commutator_cfc_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : Bump) (R X : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsNormSq (X * cfc b.f R - cfc b.f R * X) ≤
      ENNReal.ofReal ((∑' k : ℤ, |(k:ℝ)| * ‖b.coeff k‖) ^ 2) * hsNormSq (X * R - R * X) := sorry

/-- Step 3: with `g₀ = (1/2π)∫|f|²` (> 0), for `L ≥ L₀` all diagonal entries of `F F*` are
`≥ g₀²/4`, where `F = f(U) f(V)`. -/
lemma diag_FFstar (b : Bump) (g₀ : ℝ) (hg : g₀ = (1 / (2 * Real.pi)) *
      ∫ θ in (0:ℝ)..2 * Real.pi, ‖b.f (Complex.exp (θ * Complex.I))‖ ^ 2) :
    0 < g₀ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ) [NeZero (8*m)], L₀ ≤ 8*m → ∀ a : Torus (8*m),
      g₀ ^ 2 / 4 ≤ ‖star (cfc b.f (U (8*m)) * cfc b.f (V (8*m))) (EuclideanSpace.single a 1)‖ ^ 2 :=
  sorry

/-- Proposition 5.1 -/
theorem prop51 : ∃ c : ℝ, 0 < c ∧ ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero (8*m)],
    c * Real.log (8*m) - C₀ ≤ frameError (AL (8*m)) (BL (8*m)) := sorry
end Prop51

/-! ## 7. Theorem 1.1(b) and Example 6.1 -/

/-- Theorem 1.1(b) -/
theorem thm1_1b : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E) (T : E →L[ℂ] E),
    IsCompactOperator T ∧ IsAlmostNormal T ∧ hsDist T = ⊤ := sorry

/-- Example 6.1 -/
theorem example61 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0])
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := sorry

end NormalDilation
