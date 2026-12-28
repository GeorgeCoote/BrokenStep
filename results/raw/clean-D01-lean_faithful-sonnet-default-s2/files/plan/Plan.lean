import Mathlib

open scoped ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ## 0. Schatten norms (not in Mathlib): basis-free definitions -/

section Schatten
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `‖X‖₂²` for `X : H → K`: sup over finite orthonormal families of `∑ ‖X e_i‖²` (`∞` if not HS). -/
def hsNormSq (X : H →L[ℂ] K) : ENNReal :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ ((↑) : s → H)), ENNReal.ofReal (∑ v ∈ s, ‖X v‖ ^ 2)

/-- `‖X‖₁`: sup over finite orthonormal families of `∑ Re ⟨X u_i, v_i⟩`. -/
def traceNorm (X : H →L[ℂ] H) : ENNReal :=
  ⨆ (n : ℕ) (u : Fin n → H) (v : Fin n → H) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ENNReal.ofReal (∑ i, (⟪v i, X (u i)⟫_ℂ).re)

def IsHS (X : H →L[ℂ] K) : Prop := hsNormSq X < ⊤
def IsTraceClass (X : H →L[ℂ] H) : Prop := traceNorm X < ⊤

/-! Standard facts on `S₁`, `S₂` (literature, not in Mathlib) -/
axiom hsNormSq_adjoint [CompleteSpace H] [CompleteSpace K] (X : H →L[ℂ] K) :
  hsNormSq (ContinuousLinearMap.adjoint X) = hsNormSq X
axiom hsNormSq_comp_le_left {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (X : K →L[ℂ] L) (Y : H →L[ℂ] K) : hsNormSq (X ∘L Y) ≤ ‖X‖₊ ^ 2 * hsNormSq Y
axiom hsNormSq_comp_le_right {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (X : K →L[ℂ] L) (Y : H →L[ℂ] K) : hsNormSq (X ∘L Y) ≤ hsNormSq X * ‖Y‖₊ ^ 2
/-- `S₂` is a vector space / parallelogram identity: `‖X+Y‖₂²+‖X−Y‖₂² = 2‖X‖₂²+2‖Y‖₂²`. -/
axiom hsNormSq_parallelogram (X Y : H →L[ℂ] K) :
  hsNormSq (X + Y) + hsNormSq (X - Y) = 2 * hsNormSq X + 2 * hsNormSq Y
axiom hsNormSq_add_le (X Y : H →L[ℂ] K) :
  hsNormSq (X + Y) ≤ 2 * hsNormSq X + 2 * hsNormSq Y
axiom traceNorm_add_le (X Y : H →L[ℂ] H) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y
axiom traceNorm_comp_le (X Y : H →L[ℂ] H) : traceNorm (X ∘L Y) ≤ traceNorm X * ‖Y‖₊
axiom traceNorm_smul (c : ℂ) (X : H →L[ℂ] H) : traceNorm (c • X) = ‖c‖₊ * traceNorm X
end Schatten

/-! ## 1. Real/imaginary parts, frame error -/

section Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def reOp [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (1/2 : ℂ) • (T + ContinuousLinearMap.adjoint T)
def imOp [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (1/(2 * Complex.I)) • (T - ContinuousLinearMap.adjoint T)

/-- Finite Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → E) : Prop := ∀ u : E, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- (1.2) The frame error `d(A,B)`. -/
def frameError (A B : E →L[ℂ] E) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2)}

theorem frameError_nonneg (A B : E →L[ℂ] E) : 0 ≤ frameError A B := by
  sorry -- `Real.sInf_nonneg`

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry
  -- l = 0: both sides 0 (labels 0). l ≠ 0: rescale labels `x ↦ x / l`.

/-! ## 2. Lemma 2.1 -/

/-- analysis operator `J u = (⟨u, ψ_ν⟩)_ν` (paper's inner product is linear in the 1st slot,
Mathlib's is conjugate-linear, hence `⟪ψ ν, u⟫` below). -/
def analysis {n : ℕ} (ψ : Fin n → E) : E →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun u := WithLp.toLp 2 fun ν => ⟪ψ ν, u⟫_ℂ
  map_add' := by intro u v; ext ν; simp [inner_add_right]
  map_smul' := by intro c u; ext ν; simp [inner_smul_right]

variable [FiniteDimensional ℂ E]

/-- Lemma 2.1 (ii) -/
theorem lemma2_1_ii {n : ℕ} (ψ : Fin n → E) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : E →L[ℂ] E) :
    let J : E →L[ℂ] EuclideanSpace ℂ (Fin n) := LinearMap.toContinuousLinearMap (analysis ψ)
    let C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal fun ν => (x ν : ℂ)))
    let D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal fun ν => (y ν : ℂ)))
    (∀ u, ‖J u‖ = ‖u‖) ∧
    (hsNormSq (C ∘L J - J ∘L A) + hsNormSq (D ∘L J - J ∘L B)
      = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2))) := sorry

/-- Standard: spectral theorem for a commuting pair of bounded self-adjoint operators
(finite Borel partitions of the joint spectrum; joint spectral measure). Not in Mathlib. -/
axiom exists_spectral_partition {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (P : Fin N → K →L[ℂ] K) (x y : Fin N → ℝ),
      (∀ k, IsSelfAdjoint (P k) ∧ P k * P k = P k) ∧
      (∀ k l, k ≠ l → P k * P l = 0) ∧ ∑ k, P k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • P k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • P k‖ ≤ δ

/-- Lemma 2.1 (i) -/
theorem lemma2_1_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry
end Frame

/-! ## 3. Block diagonal operators and Theorem 1.1(a) -/

/-- Orthogonal decomposition `𝓗 = ⨁ V j` into finite-dimensional subspaces (`j ≥ 1` ↔ `ℕ`). -/
structure BlockDecomp (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] where
  V : ℕ → Submodule ℂ 𝓗
  fd : ∀ j, FiniteDimensional ℂ (V j)
  orth : ∀ i j, i ≠ j → V i ⟂ V j
  dense : (⨆ j, V j).topologicalClosure = ⊤

attribute [instance] BlockDecomp.fd

section Blocks
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- `T = ⊕ T_j`: every `V j` reduces `T`. -/
def BlockDecomp.Reduces (D : BlockDecomp 𝓗) (T : 𝓗 →L[ℂ] 𝓗) : Prop :=
  ∀ j, (∀ v ∈ D.V j, T v ∈ D.V j) ∧ (∀ v ∈ D.V j, ContinuousLinearMap.adjoint T v ∈ D.V j)

/-- The block `T_j = P_j T|_{V j}` as an operator on `V j`. -/
def BlockDecomp.blk (D : BlockDecomp 𝓗) (j : ℕ) (X : 𝓗 →L[ℂ] 𝓗) : D.V j →L[ℂ] D.V j :=
  ContinuousLinearMap.adjoint (D.V j).subtypeL ∘L X ∘L (D.V j).subtypeL

/-- Orthogonal direct sum of operators `T ⊕ S` on `𝓗 ⊕ K`. -/
def dsum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : 𝓗 →L[ℂ] 𝓗) (S : K →L[ℂ] K) : WithLp 2 (𝓗 × K) →L[ℂ] WithLp 2 (𝓗 × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ 𝓗 K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ 𝓗 K).toContinuousLinearMap

/-- **Theorem 1.1 (a)**, part 1: lower bound. -/
theorem thm1_1a_lower (D : BlockDecomp 𝓗) (T : 𝓗 →L[ℂ] 𝓗) (hT : D.Reduces T)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (𝓗 × K) →L[ℂ] WithLp 2 (𝓗 × K)) (hM : IsStarNormal M) :
    ∑' j, ENNReal.ofReal (frameError (D.blk j (reOp T)) (D.blk j (imOp T)))
      ≤ hsNormSq (dsum T S - M) := sorry

/-- **Theorem 1.1 (a)**, part 2: upper bound (`δ`-form of `inf ≤ 2 ∑ d`). -/
theorem thm1_1a_upper (D : BlockDecomp 𝓗) (T : 𝓗 →L[ℂ] 𝓗) (hT : D.Reduces T)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Type _) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (𝓗 × K) →L[ℂ] WithLp 2 (𝓗 × K)),
      IsStarNormal M ∧
      hsNormSq (dsum T S - M) ≤
        2 * ∑' j, ENNReal.ofReal (frameError (D.blk j (reOp T)) (D.blk j (imOp T)))
          + ENNReal.ofReal (2 * δ) := sorry

/-- Complement: when the series converges, `S` almost normal, and compact if `T` compact. -/
theorem thm1_1a_extra (D : BlockDecomp 𝓗) (T : 𝓗 →L[ℂ] 𝓗) (hT : D.Reduces T)
    (hsum : ∑' j, ENNReal.ofReal (frameError (D.blk j (reOp T)) (D.blk j (imOp T))) < ⊤) :
    ∃ (K : Type _) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (𝓗 × K) →L[ℂ] WithLp 2 (𝓗 × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M) ∧
      IsTraceClass (ContinuousLinearMap.adjoint S * S - S * ContinuousLinearMap.adjoint S) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-- Corollary: existence of `S, M` iff summability. -/
theorem thm1_1a_iff (D : BlockDecomp 𝓗) (T : 𝓗 →L[ℂ] 𝓗) (hT : D.Reduces T) :
    (∃ (K : Type _) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (𝓗 × K) →L[ℂ] WithLp 2 (𝓗 × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M)) ↔
    ∑' j, ENNReal.ofReal (frameError (D.blk j (reOp T)) (D.blk j (imOp T))) < ⊤ := sorry
end Blocks

/-! Auxiliary pieces of the upper bound (Section 3), each a separate lemma:
 * `clamp_labels`: replacing labels by their projection to `[-‖A‖,‖A‖]` doesn't increase the sum;
   hence near-optimal frames with `‖C_j‖ ≤ ‖A_j‖`, `‖D_j‖ ≤ ‖B_j‖`.
 * `exists_near_optimal_frame`: ∀ ε>0, ∃ Parseval frame with sum ≤ d + ε.
 * construction `J = ⊕ J_j`, `C = ⊕ C_j`, `D = ⊕ D_j`, `M₀ = C + iD` on `K₀`,
   `Q = 1 - J J*`, `S = Q M₀|_{QK₀}`, `W (u,v) = J u + v` unitary, `M = W* M₀ W`;
 * the 2×2 block computation (3.4) and the estimate by the parallelogram law;
 * `[S*,S] = Q M₀ P M₀* Q - Q M₀* P M₀ Q ∈ S₁`;
 * compactness of `M₀` when `‖T_j‖ → 0`. -/

/-! ## 4. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- sign `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2` (residues in `0..L-1`). -/
def sgn (x : Tor L) : ℂ := if x.1.val = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, i.e. `(U u)(p,q) = s(p-1,q) u(p-1,q)`. -/
def Uop : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun x => sgn L (x.1 - 1, x.2) * u (x.1 - 1, x.2)
      map_add' := by intro u v; ext x; simp [mul_add]
      map_smul' := by intro c u; ext x; simp; ring }

/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vop : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun x => u (x.1, x.2 - 1)
      map_add' := by intro u v; ext x; simp
      map_smul' := by intro c u; ext x; simp }

theorem Uop_unitary : Uop L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vop_unitary : Vop L ∈ unitary (HL L →L[ℂ] HL L) := sorry

def AL : HL L →L[ℂ] HL L := reOp (Uop L)
def BL : HL L →L[ℂ] HL L := reOp (Vop L)

/-- Lemma 4.1 -/
theorem lemma4_1 (h8 : 8 ∣ L) :
    hsNormSq (Uop L * Vop L - Vop L * Uop L) = 8 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- The lattice boundary of `[-r, r+1]²`, projected to the torus (`γ_r`). -/
def loop (r : ℕ) : Finset (Tor L) :=
  ((Finset.Icc (-(r:ℤ)) (r+1) ×ˢ Finset.Icc (-(r:ℤ)) (r+1)).filter
    fun a : ℤ × ℤ => a.1 = -r ∨ a.1 = r+1 ∨ a.2 = -r ∨ a.2 = r+1).image
    fun a => ((a.1 : ZMod L), (a.2 : ZMod L))

theorem card_loop (m r : ℕ) (hL : L = 8 * m) (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (m r s : ℕ) (hL : L = 8 * m) (hr : r < m) (hs : s < m) (hrs : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- Diagonal operator in the standard basis. -/
def diagOp (w : Tor L → ℝ) : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun x => (w x : ℂ) * u x
      map_add' := by intro u v; ext x; simp [mul_add]
      map_smul' := by intro c u; ext x; simp; ring }

/-- (4.2) `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` with `m = L/8`. -/
def WL : HL L →L[ℂ] HL L :=
  diagOp L fun x => ∑ r ∈ Finset.range (L / 8),
    if x ∈ loop L r then 4 / ((4 * (2 * r + 1) : ℕ) : ℝ) ^ 2 else 0

/-- (4.3) -/
theorem trace_WL (h8 : 8 ∣ L) :
    (1/2 : ℝ) * Real.log (L / 4) ≤ ∑ x : Tor L, ((WL L) (EuclideanSpace.single x 1) x).re := sorry

/-- Lemma 4.2 -/
theorem lemma4_2 (h8 : 8 ∣ L) (ζ η : Circle) (u : HL L) :
    (⟪u, WL L u⟫_ℂ).re ≤ ‖(Uop L - (ζ : ℂ) • 1) u‖ ^ 2 + ‖(Vop L - (η : ℂ) • 1) u‖ ^ 2 := sorry
  -- Proof: edge-sum formula (4.4); holonomy `θ₁⋯θ_ℓ = -1` around γ_r; `R^ℓ = -1`
  -- ⇒ `2‖v‖ ≤ ℓ‖(1-R)v‖`; loops are edge-disjoint.
-- Sub-lemmas: `edge_sum_formula`, `loop_holonomy : ∏ θᵢ = -1`, `cyclic_phase_ineq`.

end Torus

/-! ## 5. Logarithmic growth -/

section Growth

/-- Fixed test function: smooth, `0 ≤ f ≤ 1` on the circle, supported in `Im z ≥ 1/2`, `f ≠ 0`. -/
structure TestFn where
  f : ℂ → ℂ
  smooth : ContDiff ℝ ⊤ f
  real01 : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (f z).re ∧ (f z).re ≤ 1 ∧ (f z).im = 0
  supp : ∀ z : ℂ, ‖z‖ = 1 → z.im < 1/2 → f z = 0
  ne : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0

/-- Existence (bump function composed with `Im`). -/
theorem exists_testFn : Nonempty TestFn := sorry

/-- Fourier coefficients of `f|_𝕋`, `Nf = ∑ |k||c_k|` (finite for smooth `f`). -/
def TestFn.coeff (φ : TestFn) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeff (fun t : AddCircle (1:ℝ) => φ.f (AddCircle.fourier 1 t)) k
def TestFn.Nf (φ : TestFn) : ℝ := ∑' k : ℤ, |(k:ℝ)| * ‖φ.coeff k‖

/-- Standard: Fourier coefficients of a smooth function are rapidly decaying, so `Nf < ∞`
and `∑ |c_k| < ∞`; also for `g = |f|²`. -/
axiom TestFn.summable_k (φ : TestFn) : Summable fun k : ℤ => |(k:ℝ)| * ‖φ.coeff k‖
axiom TestFn.summable_g (φ : TestFn) :
  Summable fun k : ℤ => ‖AddCircle.fourierCoeff (fun t : AddCircle (1:ℝ) => ((‖φ.f (AddCircle.fourier 1 t)‖ ^ 2 : ℝ) : ℂ)) k‖

variable (L : ℕ) [NeZero L]

/-- Step 1 operators (5.2). -/
def Fop (φ : TestFn) : HL L →L[ℂ] HL L :=
  cfc φ.f (Uop L) * cfc φ.f (Vop L)
def K1 (φ : TestFn) : HL L →L[ℂ] HL L := AL L * cfc φ.f (Vop L) - cfc φ.f (Vop L) * AL L
def K2 (φ : TestFn) : HL L →L[ℂ] HL L :=
  (Vop L * cfc φ.f (Uop L) - cfc φ.f (Uop L) * Vop L) * cfc φ.f (Vop L)
def YL (φ : TestFn) : HL L →L[ℂ] HL L :=
  (1/32 : ℂ) • (ContinuousLinearMap.adjoint (Fop L φ) * WL L * Fop L φ)
  - ContinuousLinearMap.adjoint (K1 L φ) * K1 L φ
  - (1/16 : ℂ) • (ContinuousLinearMap.adjoint (K2 L φ) * K2 L φ)

/-- Step 1a: Parseval frame ⇒ `d ≥ Tr Y` whenever `Y` satisfies (5.1). -/
theorem frameError_ge_trace (A B Y : HL L →L[ℂ] HL L) (hY : IsSelfAdjoint Y)
    (h51 : ∀ (u : HL L) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
      ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ (HL L) (Y : HL L →ₗ[ℂ] HL L)).re ≤ frameError A B := sorry

/-- Step 1b: (5.1) holds for `Y_L` (uses Lemma 4.2, `2z(Re z - x) = (z-ζ)(z-ζ̄)`, spectral thm). -/
theorem YL_satisfies_5_1 (h8 : 8 ∣ L) (φ : TestFn) (u : HL L) (x y : ℝ) :
    (⟪u, YL L φ u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2 := sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ Nf ‖[X,R]‖₂` for unitary `R`. -/
theorem comm_cfc_hs_le (φ : TestFn) (R X : HL L →L[ℂ] HL L)
    (hR : R ∈ unitary (HL L →L[ℂ] HL L)) :
    hsNormSq (X * cfc φ.f R - cfc φ.f R * X) ≤
      ENNReal.ofReal (φ.Nf ^ 2) * hsNormSq (X * R - R * X) := sorry

theorem K_bounds (h8 : 8 ∣ L) (φ : TestFn) :
    hsNormSq (K1 L φ) ≤ ENNReal.ofReal (8 * φ.Nf ^ 2) ∧
    hsNormSq (K2 L φ) ≤ ENNReal.ofReal (8 * φ.Nf ^ 2) := sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4` for `L ≥ L₀(f)`. -/
theorem diag_FFstar_lower (φ : TestFn) :
    ∃ (L₀ : ℕ) (g0 : ℝ), 0 < g0 ∧ ∀ L : ℕ, [NeZero L] → L₀ ≤ L → 8 ∣ L → ∀ x : Tor L,
      g0 ^ 2 / 4 ≤ ‖(ContinuousLinearMap.adjoint (Fop L φ)) (EuclideanSpace.single x 1)‖ ^ 2 := sorry

/-- **Proposition 5.1** -/
theorem prop5_1 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
end Growth

/-! ## 6. The compact example, Theorem 1.1(b) -/

/-- `L_j = 8 · 2^(8^j)`. -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- The block `λ_j (A_{L_j} + i B_{L_j})` on `HL (Lseq j)`, `λ_j = 2^{-j}`. -/
def blockOp (j : ℕ) : HL (Lseq j) →L[ℂ] HL (Lseq j) :=
  (((2:ℝ) ^ (-(j:ℤ)) : ℝ) : ℂ) • (AL (Lseq j) + Complex.I • BL (Lseq j))

/-- (1.1): `[T*,T] = 2i[A,B]` (for `T = A + iB`, `A,B` self-adjoint). -/
theorem selfcomm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint T * T - T * ContinuousLinearMap.adjoint T =
      (2 * Complex.I) • (reOp T * imOp T - imOp T * reOp T) := sorry

/-- **Theorem 1.1 (b)**: there is a block-diagonal compact `T` (blocks unitarily equivalent to
`blockOp j`) with trace-class self-commutator and no `S, M`. -/
theorem thm1_1b :
    ∃ (𝓗 : Type) (_ : NormedAddCommGroup 𝓗) (_ : InnerProductSpace ℂ 𝓗) (_ : CompleteSpace 𝓗)
      (D : BlockDecomp 𝓗) (T : 𝓗 →L[ℂ] 𝓗),
      D.Reduces T ∧
      (∀ j, ∃ W : D.V j ≃ₗᵢ[ℂ] HL (Lseq j),
          D.blk j T = (W.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L blockOp j ∘L
            (W.toContinuousLinearEquiv : _ →L[ℂ] _)) ∧
      IsCompactOperator T ∧
      IsTraceClass (ContinuousLinearMap.adjoint T * T - T * ContinuousLinearMap.adjoint T) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (𝓗 × K) →L[ℂ] WithLp 2 (𝓗 × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry
  -- Proof: (1) Lemma 4.1 + (1.1) + `traceNorm_smul` ⇒ `‖[T*,T]‖₁ ≤ 8 ∑ 4^{-j}`;
  -- (2) (1.3)+Prop 5.1 ⇒ `d(blk_j) ≥ c 2^j log 2 - 4^{-j} C₀ → ∞`;
  -- (3) `thm1_1a_lower`; (4) blocks have norm ≤ 2·2^{-j} ⇒ T compact.

/-- Example 6.1: `d(A,B) = 2` for the Pauli matrices. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example6_1 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX)
               (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ) = 2 := sorry

end NormalDilation
