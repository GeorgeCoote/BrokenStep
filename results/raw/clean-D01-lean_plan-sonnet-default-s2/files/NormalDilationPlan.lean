import Mathlib
open scoped ENNReal InnerProductSpace ComplexConjugate
open Complex
open scoped Classical ComplexOrder

noncomputable section
namespace NormalDilation

/-! ### 0. Definitions -/

section Defs
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Squared Hilbert–Schmidt norm in `[0,∞]` (basis-free: sup over finite orthonormal families). -/
def hsSq (X : H →L[ℂ] H') : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → H) (_ : Orthonormal ℂ v), ENNReal.ofReal (∑ i, ‖X (v i)‖ ^ 2)

def IsHS (X : H →L[ℂ] H') : Prop := hsSq X < ∞

/-- Trace class := product of two Hilbert–Schmidt operators. -/
def IsTraceClass [CompleteSpace H] (X : H →L[ℂ] H) : Prop :=
  ∃ Y Z : H →L[ℂ] H, IsHS Y ∧ IsHS Z ∧ X = Y * Z

/-- `[T*, T]` -/
def selfComm [CompleteSpace H] (T : H →L[ℂ] H) : H →L[ℂ] H :=
  star T * T - T * star T

/-- normal operator (avoids heavy `Star` instance search on `WithLp` sums) -/
def IsNormalOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) : Prop := ContinuousLinearMap.adjoint M * M = M * ContinuousLinearMap.adjoint M

def AlmostNormal [CompleteSpace H] (T : H →L[ℂ] H) : Prop := IsTraceClass (selfComm T)

end Defs

section Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Parseval frame. -/
def IsParseval {n : ℕ} (ψ : Fin n → E) : Prop :=
  ∀ u : E, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The frame error `d(A,B)` of (1.2). -/
def frameError (A B : E →L[ℂ] E) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2)}

end Frame

/-- Orthogonal direct sum of the blocks, and the block diagonal operator `T = ⊕ (A j + i B j)`. -/
abbrev Hsum {ι : Type} (E : ι → Type) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] := lp E 2

/-- `T ⊕ S` on `H ⊕ K` (ℓ²-sum of two spaces). -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-! ### 1. Frame errors and intertwiners (Lemma 2.1) -/

section Lemma21
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Axiom (spectral theorem, standard; not in Mathlib in this form): commuting bounded
self-adjoint `C, D` are uniformly approximated by finite linear combinations of a common
orthogonal resolution of the identity. -/
axiom exists_simple_approx [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (P : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsSelfAdjoint (P k) ∧ P k * P k = P k) ∧
      (∀ k l, k ≠ l → P k * P l = 0) ∧ ∑ k, P k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • P k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • P k‖ ≤ δ

/-- Lemma 2.1 (ii). -/
theorem lemma21_ii {n : ℕ} (ψ : Fin n → E) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : E →L[ℂ] E) :
    ∃ J : E →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      (hsSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ)) ∘L
              J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ)) ∘L
              J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2))) := by
  sorry

/-- Lemma 2.1 (i). -/
theorem lemma21_i [CompleteSpace K] (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by
  sorry

end Lemma21

/-! ### 2. Theorem 1.1 (a) -/

section PartA
variable {ι : Type} (E : ι → Type) [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]

/-- `T` is the bounded block diagonal operator `⊕ (A j + i B j)`. -/
def IsBlockDiag (A B : ∀ j, E j →L[ℂ] E j) (T : lp E 2 →L[ℂ] lp E 2) : Prop :=
  ∀ (x : lp E 2) j, T x j = (A j + Complex.I • B j) (x j)

/-- Parallelogram/orthogonality bookkeeping used in the lower bound. -/
theorem sum_hsSq_restrict_le (X : lp E 2 →L[ℂ] lp E 2) (J : ∀ j, E j →ₗᵢ[ℂ] lp E 2)
    (hJ : ∀ j x, J j x = lp.single 2 j x) :
    ∑' j, hsSq (X ∘L (J j).toContinuousLinearMap) ≤ hsSq X := by
  sorry

theorem hsSq_re_add_im {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : H →L[ℂ] H) :
    hsSq (((1/2 : ℂ) • (X + star X))) + hsSq (((1/(2*Complex.I)) • (X - star X))) = hsSq X := by
  sorry

/-- (a), lower bound. -/
theorem lower_bound (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp E 2 →L[ℂ] lp E 2) (hT : IsBlockDiag E A B T)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)) (hM : IsNormalOp M) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (dsum T S - M) := by
  sorry

/-- Abstract dilation step of the upper bound: from an isometry `J : H → K₀` and a normal `M₀`
with `M₀ J - J T`, `M₀* J - J T*` Hilbert–Schmidt, build `S` (on `(range J)ᗮ`) and `M`. -/
theorem dilation_step {H K₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsNormalOp M₀) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsNormalOp M ∧
      hsSq (dsum T S - M) ≤
        hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) := by
  sorry

/-- Clamping labels to `[-‖A‖,‖A‖]` does not increase the frame sums (step (3.2)). -/
theorem exists_near_optimal_frame (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (j : ι) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (ψ : Fin n → E j) (x y : Fin n → ℝ), IsParseval ψ ∧
      (∀ ν, |x ν| ≤ ‖A j‖ ∧ |y ν| ≤ ‖B j‖) ∧
      ∑ ν, (‖(A j - (x ν : ℂ) • (1 : E j →L[ℂ] E j)) (ψ ν)‖ ^ 2 +
            ‖(B j - (y ν : ℂ) • (1 : E j →L[ℂ] E j)) (ψ ν)‖ ^ 2) ≤ frameError (A j) (B j) + δ := by
  sorry

/-- (a), upper bound. -/
theorem upper_bound (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp E 2 →L[ℂ] lp E 2) (hT : IsBlockDiag E A B T)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
      IsNormalOp M ∧
      hsSq (dsum T S - M) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ := by
  sorry

/-- Theorem 1.1 (a): the bounds (1.4) and the "in particular". -/
theorem theorem11a (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp E 2 →L[ℂ] lp E 2) (hT : IsBlockDiag E A B T) :
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)) (hM : IsNormalOp M),
        ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (dsum T S - M)) ∧
    (∀ δ > 0, ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (S : K →L[ℂ] K)
        (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
        IsNormalOp M ∧
        hsSq (dsum T S - M) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ) ∧
    ((∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
        IsNormalOp M ∧ IsHS (dsum T S - M)) ↔
      ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) := by
  sorry

/-- Complement of (a): `S` almost normal; compact if `T` compact. -/
theorem theorem11a_extra (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp E 2 →L[ℂ] lp E 2) (hT : IsBlockDiag E A B T)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
      IsNormalOp M ∧ IsHS (dsum T S - M) ∧ AlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := by
  sorry

end PartA

/-! ### 3. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign function `s(p,q)` -/
def sgn (z : Torus L) : ℝ :=
  if z.1.val = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def Umat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn L b : ℂ) else 0
/-- `V e_{p,q} = e_{p,q+1}` -/
def Vmat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def Uop : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Umat L)
def Vop : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Vmat L)
/-- `A_L = Re U`, `B_L = Re V`. -/
def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Uop L + star (Uop L))
def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Vop L + star (Vop L))

theorem Uop_unitary : Uop L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vop_unitary : Vop L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (HS part), for `L = 8m`. -/
theorem lemma41_hs (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (Uop L * Vop L - Vop L * Uop L) = 8 := sorry

/-- Lemma 4.1 (trace norm part): `[A_L,B_L]` is a product `Y Z` with `‖Y‖₂ ‖Z‖₂ ≤ 4`.
(For the block-diagonal sum we use the balanced factorisation `‖Y‖₂² = ‖Z‖₂² ≤ 4`.) -/
theorem lemma41_tr (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    ∃ Y Z : HL L →L[ℂ] HL L, AL L * BL L - BL L * AL L = Y * Z ∧
      hsSq Y ≤ 4 ∧ hsSq Z ≤ 4 := sorry

/-- The loop `γ_r`: boundary of the lattice square `[-r, r+1]²` in the torus. -/
def loop (r : ℕ) : Finset (Torus L) :=
  Finset.univ.filter fun z =>
    ∃ a b : ℤ, ((a : ZMod L), (b : ZMod L)) = z ∧
      (-(r : ℤ) ≤ a ∧ a ≤ r + 1 ∧ -(r : ℤ) ≤ b ∧ b ≤ r + 1) ∧
      (a = -(r : ℤ) ∨ a = r + 1 ∨ b = -(r : ℤ) ∨ b = r + 1)

theorem card_loop (m r : ℕ) (hL : L = 8 * m) (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (m r r' : ℕ) (hL : L = 8 * m) (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop L r) (loop L r') := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r`, diagonal. -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.diagonal fun z => ∑ r ∈ Finset.range m,
      if z ∈ loop L r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ)^2 else 0)

theorem trace_WL (m : ℕ) (hL : L = 8 * m) :
    (1/2 : ℝ) * Real.log (L / 4) ≤ ∑ r ∈ Finset.range m, (1 : ℝ) / (2 * r + 1) := sorry

/-- Lemma 4.2. -/
theorem lemma42 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    ⟪WL L m u, u⟫_ℂ ≤ ‖(Uop L - ζ • 1) u‖ ^ 2 + ‖(Vop L - η • 1) u‖ ^ 2 := sorry

end Torus

/-! ### 4. Logarithmic growth of the frame error (Prop. 5.1) -/

section LogGrowth
variable (L : ℕ) [NeZero L]

/-- Axiom (standard analysis): a bump `f` on the circle, `0 ≤ f ≤ 1`, supported in `Im z ≥ 1/2`,
nonzero, with `∑ |k| |c_k| < ∞` and `∑ |c_k| < ∞`, `f(z) = ∑ c_k z^k` on `𝕋`. -/
axiom exists_bump : ∃ (f : ℂ → ℂ) (c : ℤ → ℂ),
  ContinuousOn f (Metric.sphere 0 1) ∧
  (∀ z, ‖z‖ = 1 → 0 ≤ (f z).re ∧ (f z).im = 0 ∧ (f z).re ≤ 1 ∧ (z.im < 1/2 → f z = 0)) ∧
  (∃ z, ‖z‖ = 1 ∧ f z ≠ 0) ∧
  Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖) ∧ Summable (fun k : ℤ => ‖c k‖) ∧
  (∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z))

/-- Proposition 5.1. -/
theorem prop51 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (m : ℕ), 1 ≤ m →
    ∀ _ : NeZero (8 * m),
    c * Real.log (8 * m) - C₀ ≤ frameError (AL (8 * m)) (BL (8 * m)) := by
  sorry

/-- Step 1 test-operator principle: if `Y ≤ (A-x)*(A-x) + (B-y)*(B-y)` for all `x y`, then
`d(A,B) ≥ Tr Y`. -/
theorem frameError_ge_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : E) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤
      ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B := by
  sorry

end LogGrowth

/-! ### 5. Scaling and the compact example -/

theorem frameError_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := by
  sorry

/-- The indexing: `n j = 8 * 2^(8^j)`. -/
def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by unfold Lj; positivity⟩

/-- Blocks `λ_j A_{L_j}`, `λ_j B_{L_j}` with `λ_j = 2^{-j}` (j ≥ 1). -/
def blockE (j : ℕ) : Type := HL (Lj (j+1))

/-- Theorem 1.1 (b), in block language (the compact operator `T = ⊕ λ_j (A_{L_j} + i B_{L_j})`). -/
theorem theorem11b :
    ∃ (E : ℕ → Type) (_ : ∀ j, NormedAddCommGroup (E j)) (_ : ∀ j, InnerProductSpace ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j))
      (A B : ∀ j, E j →L[ℂ] E j) (T : lp E 2 →L[ℂ] lp E 2),
      (∀ j, IsSelfAdjoint (A j) ∧ IsSelfAdjoint (B j)) ∧ IsBlockDiag E A B T ∧
      IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)) (hM : IsNormalOp M),
        ¬ IsHS (dsum T S - M) := by
  sorry

/-- Example 6.1. -/
def Aex : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def Bex : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example61 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Aex)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Bex) = 2 := by
  sorry

end NormalDilation
