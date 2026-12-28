import Mathlib
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators
open ContinuousLinearMap

noncomputable section
universe u
namespace NormalDilation

/-! ## 0. Definitions -/

section Defs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` in `[0,∞]`, basis-free: sup over finite orthonormal families. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (_ : Orthonormal ℂ u), ∑ i, ENNReal.ofReal (‖X (u i)‖ ^ 2)

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞

/-- `‖X‖₁` in `[0,∞]` : sup of `∑ |⟪X u_i, v_i⟫|` over orthonormal families. -/
def trNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, ENNReal.ofReal ‖⟪v i, X (u i)⟫_ℂ‖

def IsTraceClass (X : E →L[ℂ] F) : Prop := trNorm X < ∞

end Defs

/-- almost normal: `[T*,T] = T*T - TT*` of trace class. -/
def AlmostNormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop :=
  IsTraceClass (adjoint T * T - T * adjoint T)

section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval frame indexed by `Fin n` (paper: `⟨u,ψ⟩` is linear in `u`; Mathlib's `⟪ψ,u⟫` is
conjugate-linear in the first slot, only the modulus matters). -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- cost of one frame with labels. -/
def frameCost [CompleteSpace H] (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error (1.2). -/
def frameError [CompleteSpace H] (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- the set in `frameError` is nonempty (orthonormal basis), so `frameError ≥ 0`. -/
theorem frameError_nonneg [FiniteDimensional ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H) :
    0 ≤ frameError A B := sorry

end Frames

/-! ## 2. Frame errors and intertwiners -/
section Sec2
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1(i) -/
theorem lemma_2_1_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- analysis map `u ↦ (⟨u,ψ_ν⟩)_ν`. -/
def analysis {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (WithLp.toLp 2 fun ν => ⟪ψ ν, u⟫_ℂ)
      map_add' := by intro u v; ext ν; simp [inner_add_right]
      map_smul' := by intro c u; ext ν; simp [inner_smul_right] }

/-- Lemma 2.1(ii) -/
theorem lemma_2_1_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    (∀ u, ‖analysis ψ u‖ = ‖u‖) ∧
    hsSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (fun ν => (x ν : ℂ))) ∘L analysis ψ - analysis ψ ∘L A) +
      hsSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (fun ν => (y ν : ℂ))) ∘L analysis ψ - analysis ψ ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := sorry
end Sec2

/-! ## 3. The summability criterion -/
section Sec3

/-- Direct sum `T ⊕ S` on `H ⊕ K = WithLp 2 (H × K)`. -/
def dsum {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L T.prodMap S ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- Compression of `T` to a (finite-dim, hence closed) subspace `W`. -/
def compress {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Submodule ℂ H) [CompleteSpace W] (T : H →L[ℂ] H) : W →L[ℂ] W :=
  adjoint W.subtypeL ∘L T ∘L W.subtypeL

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Hypotheses of Theorem 1.1(a): `H = ⨁ V j` orthogonal, finite-dim blocks, `T` reducing
(this is `T = ⨁ (A_j + i B_j)` bounded). -/
structure BlockDiag (T : H →L[ℂ] H) where
  V : ℕ → Submodule ℂ H
  fin : ∀ j, FiniteDimensional ℂ (V j)
  orth : OrthogonalFamily ℂ (fun j => V j) (fun j => (V j).subtypeₗᵢ)
  total : (⨆ j, V j).topologicalClosure = ⊤
  reducing : ∀ j, ∀ v ∈ V j, T v ∈ V j ∧ adjoint T v ∈ V j

namespace BlockDiag
variable {T : H →L[ℂ] H} (𝔅 : BlockDiag T)
instance (j) : FiniteDimensional ℂ (𝔅.V j) := 𝔅.fin j
/-- `A_j = Re T|_{V_j}`, `B_j = Im T|_{V_j}` -/
def A (j : ℕ) : 𝔅.V j →L[ℂ] 𝔅.V j :=
  compress (𝔅.V j) ((1/2 : ℂ) • (T + adjoint T))
def B (j : ℕ) : 𝔅.V j →L[ℂ] 𝔅.V j :=
  compress (𝔅.V j) ((1/(2*Complex.I)) • (T - adjoint T))
/-- `d(A_j,B_j)` -/
def d (j : ℕ) : ℝ := frameError (𝔅.A j) (𝔅.B j)
end BlockDiag

/-- The set of achievable `‖T ⊕ S − M‖₂²`: `K` ranges over Hilbert spaces (in the universe of `H`;
WLOG separable), `S` bounded, `M` bounded normal on `H ⊕ K`. -/
def distNormalSq (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K))
    (_ : adjoint M * M = M * adjoint M), hsSq (dsum T S - M)

/-! Intermediate results -/

/-- Labels may be clamped: this repairs (3.2), which is not justified in the paper. -/
theorem exists_clamped_frame {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B : W →L[ℂ] W) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → W) (x y : Fin n → ℝ), IsParseval ψ ∧
      (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) ∧
      frameCost A B ψ x y ≤ frameError A B + ε := sorry

/-- (3.4)–(3.3): compression of a normal `M₀` along an isometry `J : H → K₀`. -/
theorem compression_lemma {K₀ : Type u} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀)
    (hM₀ : adjoint M₀ * M₀ = M₀ * adjoint M₀) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      adjoint M * M = M * adjoint M ∧
      hsSq (dsum T S - M) ≤
        hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T) ∧
      (IsHS (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) →
       IsHS (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T) →
         AlmostNormal S) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-- Assembling blocks: `J = ⨁ J_j`, `C = ⨁ C_j`, `D = ⨁ D_j` with `∥C_j∥ ≤ ∥A_j∥`; gives
a bounded normal `M₀ = C + iD` on `K₀` and an isometry with
`‖C J − J A‖₂² + ‖D J − J B‖₂² ≤ ∑ d_j + δ`. -/
theorem assemble_blocks {T : H →L[ℂ] H} (𝔅 : BlockDiag T) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K₀ : Type u) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (J : H →ₗᵢ[ℂ] K₀) (C D : K₀ →L[ℂ] K₀),
      IsSelfAdjoint C ∧ IsSelfAdjoint D ∧ Commute C D ∧
      (hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L ((1/2 : ℂ) • (T + adjoint T))) +
       hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L ((1/(2*Complex.I)) • (T - adjoint T)))
         ≤ ∑' j, ENNReal.ofReal (𝔅.d j) + ENNReal.ofReal δ) ∧
      (IsCompactOperator T → IsCompactOperator (C + Complex.I • D)) := sorry

/-- **Theorem 1.1(a)**. -/
theorem theorem_1_1_a {T : H →L[ℂ] H} (𝔅 : BlockDiag T) :
    (∑' j, ENNReal.ofReal (𝔅.d j)) ≤ distNormalSq T ∧
    distNormalSq T ≤ 2 * ∑' j, ENNReal.ofReal (𝔅.d j) := sorry

/-- The "in particular / additional properties" clauses of (a). -/
theorem theorem_1_1_a_add {T : H →L[ℂ] H} (𝔅 : BlockDiag T)
    (h : (∑' j, ENNReal.ofReal (𝔅.d j)) < ∞) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      adjoint M * M = M * adjoint M ∧ IsHS (dsum T S - M) ∧ AlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

end Sec3

/-! ## 4. Signed shifts on a torus -/
section Sec4
variable (L : ℕ) [NeZero L]

abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2`. -/
def sgn (pq : Tor L) : ℝ := if pq.1 = 0 ∧ 1 ≤ pq.2.val ∧ pq.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a matrix. -/
def Umat : Matrix (Tor L) (Tor L) ℂ := fun a b =>
  if a = (b.1 + 1, b.2) then (sgn L b : ℂ) else 0
/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vmat : Matrix (Tor L) (Tor L) ℂ := fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Vmat L)
def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (U L + adjoint (U L))
def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (V L + adjoint (V L))

theorem U_unitary : (U L) ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_unitary : (V L) ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- **Lemma 4.1** (for `L ≥ 3`, so that torus edges are distinct). -/
theorem lemma_4_1 (hL : 8 ∣ L) :
    hsSq (U L * V L - V L * U L) = 8 ∧
    trNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- the loop `γ_r`: image in the torus of the boundary of `[-r, r+1]²`. -/
def loop (r : ℕ) : Finset (Tor L) :=
  ((Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1) ×ˢ Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)).filter
    fun ab => ab.1 = -(r : ℤ) ∨ ab.1 = (r : ℤ) + 1 ∨ ab.2 = -(r : ℤ) ∨ ab.2 = (r : ℤ) + 1).image
    fun ab => ((ab.1 : ZMod L), (ab.2 : ZMod L))

def ell (r : ℕ) : ℕ := 4 * (2 * r + 1)

theorem loop_card (hL : 8 ∣ L) (r : ℕ) (hr : r < L / 8) : (loop L r).card = ell r := sorry
theorem loop_disjoint (hL : 8 ∣ L) {r r' : ℕ} (hr : r < L / 8) (hr' : r' < L / 8) (h : r ≠ r') :
    Disjoint (loop L r) (loop L r') := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r^{-2} P_r`, diagonal. -/
def WL : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun v =>
    ∑ r ∈ Finset.range (L / 8), if v ∈ loop L r then ((4 : ℂ) / (ell r : ℂ) ^ 2) else 0)

theorem WL_nonneg : 0 ≤ WL L := sorry   -- (4.2) positivity, in the Loewner order
/-- (4.3) as a statement about `Tr W_L = ∑ diagonal`. -/
theorem trace_WL (hL : 8 ∣ L) :
    (1/2 : ℝ) * Real.log (L / 4) ≤ ∑ r ∈ Finset.range (L / 8), (1 : ℝ) / (2 * r + 1) ∧
    (∑ v : Tor L, (WL L (EuclideanSpace.single v 1)) v).re =
      ∑ r ∈ Finset.range (L / 8), (1 : ℝ) / (2 * r + 1) := sorry

/-- **Lemma 4.2** -/
theorem lemma_4_2 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (⟪WL L u, u⟫_ℂ).re ≤ ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := sorry
end Sec4

/-! ## 5. Logarithmic growth -/
section Sec5
variable (L : ℕ) [NeZero L]

/-- Step 1: test operators give lower bounds for the frame error. -/
theorem frameError_ge_trace {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B Y : W →L[ℂ] W) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : W) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤ ‖A u - (x:ℂ) • u‖ ^ 2 + ‖B u - (y:ℂ) • u‖ ^ 2) :
    (Matrix.trace (LinearMap.toMatrix (stdOrthonormalBasis ℂ W).toBasis
      (stdOrthonormalBasis ℂ W).toBasis Y.toLinearMap)).re ≤ frameError A B := sorry
-- (trace of a CLM on a finite-dim space: `LinearMap.trace ℂ W Y` is the cleaner statement.)

/-- Auxiliary function on the circle: smooth, `0 ≤ f ≤ 1`, vanishing unless `Im z ≥ 1/2`. -/
structure TestFn where
  f : ℂ → ℂ
  smooth : ContDiff ℝ ⊤ f
  range : ∀ z, ‖z‖ = 1 → 0 ≤ (f z).re ∧ (f z).re ≤ 1 ∧ (f z).im = 0
  supp : ∀ z, ‖z‖ = 1 → f z ≠ 0 → 1/2 ≤ z.im
  nonzero : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0

/-- exists (standard bump function) -/
theorem TestFn.exists : Nonempty TestFn := sorry

/-- Fourier coefficient `c_k = (1/2π) ∫₀^{2π} f(e^{iθ}) e^{-ikθ} dθ`. -/
def TestFn.coeff (φ : TestFn) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ t in (0 : ℝ)..2 * Real.pi,
    φ.f (Complex.exp (Complex.I * t)) * Complex.exp (-(Complex.I * k * t))

/-- `N_f = ∑ |k| |c_k|`. -/
def TestFn.N (φ : TestFn) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖φ.coeff k‖

/-- Standard fact (not in Mathlib in this form): Fourier coefficients of a `C^∞` function on the
circle are `O(k⁻²)`, so `∑ |k||c_k| < ∞`; likewise for `g = |f|²` and `∑|c_k| < ∞`. -/
axiom TestFn.summable (φ : TestFn) : Summable fun k : ℤ => |(k : ℝ)| * ‖φ.coeff k‖

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for unitary `R`. -/
theorem hs_comm_fn {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (φ : TestFn) (X R : W →L[ℂ] W)
    (hR : R ∈ unitary (W →L[ℂ] W)) :
    hsSq (X * cfc φ.f R - cfc φ.f R * X) ≤ ENNReal.ofReal φ.N ^ 2 * hsSq (X * R - R * X) := sorry
-- (the `cfc` is over `ℂ`, `IsStarNormal R` from unitarity; the sq-convention: hsSq is ‖·‖₂².)
-- Precisely, `sqrt (hsSq ..) ≤ N * sqrt (hsSq ..)`; the squared form above is equivalent.

/-- `g₀ = (1/2π)∫|f(e^{iθ})|² dθ > 0`. -/
def TestFn.g0 (φ : TestFn) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..2 * Real.pi, ‖φ.f (Complex.exp (Complex.I * t))‖ ^ 2
theorem TestFn.g0_pos (φ : TestFn) : 0 < φ.g0 := sorry

/-- Step 3: `F = f(U) f(V)` has `‖F* e_v‖² ≥ g₀²/4` for all basis vectors once `L ≥ L₀(f)`. -/
theorem diag_FFstar (φ : TestFn) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L → ∀ v : Tor L,
      φ.g0 ^ 2 / 4 ≤ ‖adjoint (cfc φ.f (U L) * cfc φ.f (V L)) (EuclideanSpace.single v 1)‖ ^ 2 :=
  sorry

/-- **Proposition 5.1** -/
theorem proposition_5_1 :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ (L : ℕ) (_ : NeZero L), 8 ∣ L →
      c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
end Sec5

/-! ## 6. The compact example -/
section Sec6

/-- `L_j = 8 * 2^(8^j)` -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- The example: `T = ⨁_j 2^{-j}(A_{L_j} + i B_{L_j})` on `ℓ²-⨁ H_{L_j}`. -/
abbrev Hex := lp (fun j : ℕ => HL (Lseq (j+1))) 2

/-- block-diagonal operator of a uniformly bounded family (to be built via `lp`) -/
def blockOp (T : ∀ j : ℕ, HL (Lseq (j+1)) →L[ℂ] HL (Lseq (j+1))) (hT : ∃ C, ∀ j, ‖T j‖ ≤ C) :
    Hex →L[ℂ] Hex := sorry

def Tex : Hex →L[ℂ] Hex :=
  blockOp (fun j => ((1/2 : ℝ) ^ (j+1) : ℂ) • (AL (Lseq (j+1)) + Complex.I • BL (Lseq (j+1))))
    sorry

theorem Tex_compact : IsCompactOperator Tex := sorry
theorem Tex_almost_normal : AlmostNormal Tex := sorry

/-- **Theorem 1.1(b)**: for every `S`, `M` normal, `T ⊕ S - M` is not Hilbert–Schmidt. -/
theorem theorem_1_1_b :
    ∃ T : Hex →L[ℂ] Hex, IsCompactOperator T ∧ AlmostNormal T ∧ distNormalSq T = ⊤ := sorry

/-! Example 6.1 -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (𝕜 := ℂ) σx) (Matrix.toEuclideanCLM (𝕜 := ℂ) σz) = 2 := sorry
end Sec6
end NormalDilation
