import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex
open scoped Classical

noncomputable section
namespace NormalDilation

/-! ## 0. Schatten norms (not in Mathlib): basis-free definitions in `ℝ≥0∞` -/

section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` : sup over finite orthonormal families of `∑ ‖X v‖²` (`∞` if not Hilbert–Schmidt). -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, (‖X v‖₊ : ℝ≥0∞) ^ 2

/-- `‖X‖₁` : sup over pairs of finite orthonormal families of `∑ |⟪X u_i, v_i⟫|`. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, (‖⟪v i, X (u i)⟫_ℂ‖₊ : ℝ≥0∞)

def IsHS (X : E →L[ℂ] F) : Prop := hsNormSq X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞
end Schatten

/-- commutator -/
def comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (X Y : E →L[ℂ] E) := X * Y - Y * X

/-- `T` is almost normal: `[T*,T]` trace class. -/
def AlmostNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : Prop := IsTraceClass (comm (ContinuousLinearMap.adjoint T) T)

/-! ## 1. Frame error -/

section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Finite Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)}

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := by sorry

/-- (1.3) -/
lemma frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := by sorry
end Frame

/-! ## 2. Frames and intertwiners (Lemma 2.1) -/

section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- STANDARD RESULT (spectral theorem for a commuting pair of bounded self-adjoint operators,
in the form used in Lemma 2.1(i)): approximation in norm by finite joint spectral sums. -/
axiom joint_spectral_approx (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
  (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
  ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
    (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
    (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧
    ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Lemma 2.1(ii): the isometry `J u = (⟪u, ψ_ν⟫)_ν` attached to a Parseval frame. -/
def frameIsometry {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) :
    H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := sorry

lemma frameIsometry_identity {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) (A B : H →L[ℂ] H) :
    hsNormSq ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (x i : ℂ))).comp
        (frameIsometry ψ hψ).toContinuousLinearMap - (frameIsometry ψ hψ).toContinuousLinearMap.comp A)
    + hsNormSq ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun i => (y i : ℂ))).comp
        (frameIsometry ψ hψ).toContinuousLinearMap - (frameIsometry ψ hψ).toContinuousLinearMap.comp B)
    = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)) := by
  sorry

/-- Lemma 2.1(i). -/
lemma frameError_le_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp A) +
      hsNormSq (D.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp B) := by
  -- special case: C, D finite spectral sums (frame ψ_{k,l} = J* v_{k,l}), then approximate
  sorry
end Lemma21

/-! ## 3. Summability criterion: Theorem 1.1(a) -/

section PartA
universe u
variable {ι : Type} [Countable ι]
  {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, FiniteDimensional ℂ (Hj j)]

/-- `T` on `H` is the block diagonal operator `⨁ (A_j + i B_j)`: there are isometric embeddings
`J_j : H_j → H` with mutually orthogonal ranges spanning `H`, intertwining the blocks. -/
structure IsBlockDiag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (T : H →L[ℂ] H) where
  J : ∀ j, Hj j →ₗᵢ[ℂ] H
  orth : ∀ i j, i ≠ j → ∀ u v, ⟪J i u, J j v⟫_ℂ = 0
  dense : (⨆ j, LinearMap.range (J j).toLinearMap).topologicalClosure = ⊤
  intertwine : ∀ j, T.comp (J j).toContinuousLinearMap =
      (J j).toContinuousLinearMap.comp (A j + Complex.I • B j)

/-- Orthogonal direct sum of operators `T ⊕ S` on `WithLp 2 (H × K)`. -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- Quantity `inf_{S,M} ‖T ⊕ S − M‖₂²` of (1.4). -/
def dilationDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K))
    (_ : Commute (ContinuousLinearMap.adjoint M) M),
    hsNormSq (dsum T S - M)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lower bound in (1.4): from `E = T⊕S−M ∈ S₂`, use Lemma 2.1(i) with `C = Re M`, `D = Im M`
and `J_j`; orthogonal ranges give `∑_j ‖E J_j‖² ≤ ‖E‖²`. -/
theorem lower_bound' (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : H →L[ℂ] H) (hT : Nonempty (IsBlockDiag A B T)) :
    ∑' j, (ENNReal.ofReal (frameError (A j) (B j))) ≤ dilationDist T := by sorry

/-- Upper bound in (1.4), with the extra conclusions (S almost normal, S and M compact if T is). -/
theorem upper_bound (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : H →L[ℂ] H) (hT : Nonempty (IsBlockDiag A B T)) :
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := by
  -- near-optimal frames (δ 2^{-j}), clip labels (3.2), M₀ = C + iD on ⨁ ℂ^{n_j},
  -- J = ⨁ J_j, F = CJ − JA, G = DJ − JB, Q = 1 − JJ*, K = Q K₀, S = Q M₀|_K,
  -- block matrix (3.4), parallelogram law
  sorry

theorem exists_S_M_of_summable (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : H →L[ℂ] H) (hT : Nonempty (IsBlockDiag A B T))
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      Commute (ContinuousLinearMap.adjoint M) M ∧ IsHS (dsum T S - M) ∧ AlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := by
  -- [S*,S] = QM₀PM₀*Q − QM₀*PM₀Q, with QM₀P, QM₀*P Hilbert–Schmidt;
  -- compactness: ‖C_j + iD_j‖ → 0 by (3.2)
  sorry

/-- Theorem 1.1(a), (1.4). -/
theorem theorem_1_1_a (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : H →L[ℂ] H) (hT : Nonempty (IsBlockDiag A B T)) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationDist T ∧
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) :=
  ⟨lower_bound' A B hA hB T hT, upper_bound A B hA hB T hT⟩
end PartA

/-! ## 4. Signed shifts on a torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2`. -/
def sgn (a : Torus L) : ℂ := if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def Ushift : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1 + 1, b.2) then sgn L b else 0)
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vshift : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0)

def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Ushift L + ContinuousLinearMap.adjoint (Ushift L))
def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Vshift L + ContinuousLinearMap.adjoint (Vshift L))

lemma Ushift_unitary : Ushift L ∈ unitary (HL L →L[ℂ] HL L) := by sorry
lemma Vshift_unitary : Vshift L ∈ unitary (HL L →L[ℂ] HL L) := by sorry
lemma AL_selfAdjoint : IsSelfAdjoint (AL L) := by sorry
lemma BL_selfAdjoint : IsSelfAdjoint (BL L) := by sorry

/-- Lemma 4.1 (the first part needs `8 ∣ L`; the commutator has exactly two nonzero
singular values `2`, at `(0,0)` and `(0,L/2)`). -/
lemma comm_UV_hs (hL : 8 ∣ L) : hsNormSq (comm (Ushift L) (Vshift L)) = 8 := by sorry
lemma comm_AB_trace (hL : 8 ∣ L) : traceNorm (comm (AL L) (BL L)) ≤ 4 := by
  -- [U,V*] = −V*[U,V]V*, [U*,V] = −U*[U,V]U*, [U*,V*] = −[U,V]*; four terms of trace norm 4
  sorry

/-- `m`-th loop `γ_r`: lattice boundary of the square `[-r, r+1]²`, as a set of torus points
(the `4(2r+1)` vertices), `L = 8m`, `0 ≤ r < m`. -/
def loop (r : ℕ) : Finset (Torus L) :=
  (Finset.univ : Finset (Torus L)).filter fun a =>
    ∃ p q : ℤ, (a.1 : ZMod L) = p ∧ (a.2 : ZMod L) = q ∧
      -(r : ℤ) ≤ p ∧ p ≤ r + 1 ∧ -(r : ℤ) ≤ q ∧ q ≤ r + 1 ∧
      (p = -(r : ℤ) ∨ p = r + 1 ∨ q = -(r : ℤ) ∨ q = r + 1)

lemma loop_card (m : ℕ) (hL : L = 8 * m) (r : ℕ) (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := by sorry
lemma loop_disjoint (m : ℕ) (hL : L = 8 * m) {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := by sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r`, diagonal with entries `4/ℓ_r²` on `γ_r`. -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.diagonal fun a => ∑ r ∈ Finset.range m,
      if a ∈ loop L r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2 else 0)

lemma WL_nonneg (m : ℕ) : 0 ≤ WL L m := by sorry
/-- (4.3) -/
lemma trace_WL (m : ℕ) (hL : L = 8 * m) :
    (1 / 2 : ℝ) * Real.log (2 * m + 1) ≤ (LinearMap.trace ℂ _ (WL L m).toLinearMap).re := by sorry

/-- Lemma 4.2: holonomy `-1` around each `γ_r` gives `‖(U-ζ)u‖²+‖(V-η)u‖² ≥ ⟨W_L u,u⟩`. -/
lemma lemma_4_2 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (⟪(WL L m) u, u⟫_ℂ).re ≤ ‖(Ushift L - ζ • 1) u‖ ^ 2 + ‖(Vshift L - η • 1) u‖ ^ 2 := by
  -- edge-sum rewriting (4.4); phases around γ_r multiply to −1 (top edge carries the sign,
  -- bottom edge does not); R^ℓ = −1 ⇒ 2‖v‖ ≤ ℓ‖(I−R)v‖; loops are edge-disjoint
  sorry
end Torus

/-! ## 5. Logarithmic growth of the frame error -/

section Growth
/-- the test function `f`: smooth, `0 ≤ f ≤ 1`, supported where `Im z ≥ 1/2`, `f ≢ 0` -/
structure TestFn where
  f : ℂ → ℂ
  smooth : ContDiff ℝ ⊤ f
  range01 : ∀ z, ‖z‖ = 1 → 0 ≤ (f z).re ∧ (f z).re ≤ 1 ∧ (f z).im = 0
  supp : ∀ z, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0
  ne : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0

lemma exists_testFn : Nonempty TestFn := by sorry

/-- Step 1: a test operator `Y` with `⟨Yu,u⟩ ≤ ‖(A-x)u‖²+‖(B-y)u‖²` gives `d ≥ Tr Y`. -/
lemma frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤ ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := by sorry

variable (φ : TestFn) (L : ℕ) [NeZero L]
/-- `F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)`, and `Y_L` of (5.2). -/
def Fop : HL L →L[ℂ] HL L := cfc φ.f (Ushift L) * cfc φ.f (Vshift L)
def K1 : HL L →L[ℂ] HL L := comm (AL L) (cfc φ.f (Vshift L))
def K2 : HL L →L[ℂ] HL L := comm (Vshift L) (cfc φ.f (Ushift L)) * cfc φ.f (Vshift L)
def YL (m : ℕ) : HL L →L[ℂ] HL L :=
  (1 / 32 : ℂ) • (ContinuousLinearMap.adjoint (Fop φ L) * WL L m * Fop φ L)
    - ContinuousLinearMap.adjoint (K1 φ L) * K1 φ L
    - (1 / 16 : ℂ) • (ContinuousLinearMap.adjoint (K2 φ L) * K2 φ L)

lemma YL_satisfies (hL : 8 ∣ L) (m : ℕ) (hm : L = 8 * m) (x y : ℝ) (u : HL L) :
    (⟪YL φ L m u, u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2 := by
  -- clip x,y to [-1,1]; ζ,η ∈ 𝕋 with Re ζ = x, Re η = y, Im ≥ 0; 2z(Re z − x) = (z−ζ)(z−ζ̄)
  -- ⇒ |(z−ζ)f(z)| ≤ 4|Re z − x|; apply Lemma 4.2 to F u; (a+b)² ≤ 2a²+2b²
  sorry

/-- Step 2 : Fourier-multiplier commutator estimate. -/
lemma comm_cfc_hs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) (c : ℤ → ℂ)
    (hc : Summable fun k : ℤ => (|(k : ℝ)|) * ‖c k‖) (f : ℂ → ℂ)
    (hf : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) :
    (hsNormSq (comm X (cfc f R))).toReal ^ (1 / 2 : ℝ) ≤
      (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) * (hsNormSq (comm X R)).toReal ^ (1 / 2 : ℝ) := by sorry

/-- `‖K₁‖₂², ‖K₂‖₂² ≤ 8 N_f²` for `8 ∣ L`, with `N_f` depending only on `f`
(uses `‖[A_L,V]‖₂² ≤ ‖[U,V]‖₂² = 8` and `comm_cfc_hs`). -/
lemma K_bounds : ∃ Nf : ℝ, ∀ L : ℕ, ∀ [NeZero L], 8 ∣ L →
    hsNormSq (K1 φ L) ≤ ENNReal.ofReal (8 * Nf ^ 2) ∧ hsNormSq (K2 φ L) ≤ ENNReal.ofReal (8 * Nf ^ 2) := by
  sorry

/-- Step 3: for `L ≥ L₀(f)`, `(F F*)_{(p,q),(p,q)} ≥ g₀²/4`, with `g = |f|²`. -/
lemma diag_FFstar : ∃ (g0 : ℝ) (L0 : ℕ), 0 < g0 ∧ ∀ L : ℕ, ∀ [NeZero L], L0 ≤ L → ∀ a : Torus L,
    g0 ^ 2 / 4 ≤ ‖(ContinuousLinearMap.adjoint (Fop φ L)) (EuclideanSpace.single a 1)‖ ^ 2 := by sorry

/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ (c C0 : ℝ), 0 < c ∧ ∀ L : ℕ, ∀ [NeZero L], 8 ∣ L →
    c * Real.log L - C0 ≤ frameError (AL L) (BL L) := by sorry
end Growth

/-! ## 6. The compact example: Theorem 1.1(b) -/

section PartB
/-- the sequence of blocks, `λ_j = 2^{-j}`, `L_j = 8 · 2^{8^j}`; `N_j := L_j ²` -/
def lam (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))
def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by unfold Lj; positivity⟩

/-- Hilbert space `⨁_j ℓ²((ℤ/L_j)²)` -/
abbrev Hbig := lp (fun j : ℕ => HL (Lj (j+1))) 2

/-- The operator `T = ⨁ λ_j (A_{L_j} + i B_{L_j})` (`j ≥ 1`), bounded by `2 λ_j` on each block. -/
def Tbig : Hbig →L[ℂ] Hbig := sorry  -- block-diagonal operator on `lp`

lemma Tbig_isBlockDiag : Nonempty <| IsBlockDiag (Hj := fun j : ℕ => HL (Lj (j+1)))
    (fun j => (lam (j+1) : ℂ) • AL (Lj (j+1))) (fun j => (lam (j+1) : ℂ) • BL (Lj (j+1))) Tbig := sorry
lemma Tbig_compact : IsCompactOperator Tbig := sorry
lemma Tbig_almostNormal : AlmostNormal Tbig := by
  -- ‖[T*,T]‖₁ ≤ 2 ∑ λ_j² ‖[A,B]‖₁ ≤ 8 ∑ 4^{-j}   (uses (1.1), Lemma 4.1)
  sorry

lemma blocks_not_summable :
    ¬ Summable fun j : ℕ => frameError ((lam (j+1) : ℂ) • AL (Lj (j+1))) ((lam (j+1) : ℂ) • BL (Lj (j+1))) := by
  -- (1.3) + Prop 5.1: ≥ c 2^j log 2 − 4^{-j} C₀ → ∞
  sorry

/-- Theorem 1.1(b). -/
theorem theorem_1_1_b :
    ∃ T : Hbig →L[ℂ] Hbig, IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (Hbig × K) →L[ℂ] WithLp 2 (Hbig × K)),
        Commute (ContinuousLinearMap.adjoint M) M → ¬ IsHS (dsum T S - M) := by
  sorry
end PartB

end NormalDilation
