import Mathlib

open scoped ComplexConjugate InnerProductSpace ENNReal NNReal
open Complex

noncomputable section
namespace NormalDilation

/-! ## 0. Hilbert–Schmidt and trace class (not in Mathlib) -/
section Schatten
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Squared Hilbert–Schmidt norm in `[0,∞]`, basis-free: the sup of `∑ ‖X e‖²`
over finite orthonormal families `e` in the domain. -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ x ∈ s, ENNReal.ofReal (‖X x‖ ^ 2)

def IsHilbertSchmidt (X : E →L[ℂ] F) : Prop := hsNormSq X < ∞

/-- Trace class, defined as `S₂ · S₂` (a standard characterisation; Mathlib has no `S₁`). -/
def IsTraceClass (X : E →L[ℂ] E) : Prop :=
  ∃ P Q : E →L[ℂ] E, IsHilbertSchmidt P ∧ IsHilbertSchmidt Q ∧ X = P * Q

/-- Almost normal: `[T*, T] ∈ S₁`. -/
def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop :=
  IsTraceClass (star T * T - T * star T)

/-- Basis-dependent formula, for a Hilbert basis (Mathlib: `HilbertBasis`). -/
theorem hsNormSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsNormSq X = ∑' i, ENNReal.ofReal (‖X (b i)‖ ^ 2) := sorry

theorem hsNormSq_eq_sum_fin {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsNormSq X = ∑ i, ENNReal.ofReal (‖X (b i)‖ ^ 2) := sorry

theorem hsNormSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsNormSq (ContinuousLinearMap.adjoint X) = hsNormSq X := sorry

theorem hsNormSq_comp_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsNormSq (X ∘L Y) ≤ ENNReal.ofReal (‖X‖ ^ 2) * hsNormSq Y := sorry

theorem hsNormSq_add_add_sub (X Y : E →L[ℂ] F) :
    hsNormSq (X + Y) + hsNormSq (X - Y) = 2 * hsNormSq X + 2 * hsNormSq Y := sorry

theorem IsHilbertSchmidt.isCompactOperator [CompleteSpace E] {X : E →L[ℂ] F}
    (h : IsHilbertSchmidt X) : IsCompactOperator X := sorry

theorem IsTraceClass.sub {X Y : E →L[ℂ] E} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (X - Y) := sorry
end Schatten

/-! ## 1. Frame error -/
section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval frame `(ψ ν)_{ν<n}`. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The quantity inside the infimum (1.2). -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- The frame error `d(A,B)` (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
    IsParseval ψ ∧ r = frameCost A B ψ x y}

variable [FiniteDimensional ℂ H]

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
/-- nonempty set: any orthonormal basis, labels 0. -/
theorem frameCost_set_nonempty (A B : H →L[ℂ] H) :
    {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
      IsParseval ψ ∧ r = frameCost A B ψ x y}.Nonempty := sorry
/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError (l • A) (l • B) = l ^ 2 * frameError A B := sorry

/-- `∑ ν ⟨X ψν, ψν⟩ = Tr X` for a Parseval frame. -/
theorem IsParseval.sum_inner {n : ℕ} {ψ : Fin n → H} (hψ : IsParseval ψ) (X : H →L[ℂ] H) :
    ∑ ν, ⟪X (ψ ν), ψ ν⟫_ℂ = LinearMap.trace ℂ H (X : H →ₗ[ℂ] H) := sorry

/-- Step 1 of Prop 5.1: a "test operator" lower-bounds the frame error. -/
theorem frameError_ge_trace (A B Y : H →L[ℂ] H)
    (h : ∀ (u : H) (x y : ℝ),
      (⟪Y u, u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := sorry
end Frames

/-! ## Direct sums -/
section DirectSums
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `T ⊕ S` on `H ⊕ K = WithLp 2 (H × K)`. -/
def dsum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

end DirectSums

/-- `inf_{K,S,M} ‖T ⊕ S - M‖₂²`, `M` ranging over bounded normal operators on `H ⊕ K`. -/
def dilationCost {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hsNormSq (dsum T S - M)


/-! ## 2. Frame errors and intertwiners (Lemma 2.1) -/
section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
open ComplexStarModule

/-- The map `u ↦ (⟨u, ψ ν⟩)_ν` of a Parseval frame (paper's inner product is linear in the
first slot, i.e. Mathlib's `⟪ψ ν, u⟫_ℂ`). -/
def frameMap {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun u := WithLp.toLp 2 fun ν => ⟪ψ ν, u⟫_ℂ
  map_add' := sorry
  map_smul' := sorry
  norm_map' := sorry

/-- `diag(x)` on `ℂⁿ`. -/
def diagOp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal fun ν => (x ν : ℂ)))

/-- Lemma 2.1(ii). -/
theorem lemma21_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    hsNormSq (diagOp x ∘L (frameMap ψ hψ).toContinuousLinearMap
        - (frameMap ψ hψ).toContinuousLinearMap ∘L A)
      + hsNormSq (diagOp y ∘L (frameMap ψ hψ).toContinuousLinearMap
        - (frameMap ψ hψ).toContinuousLinearMap ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := sorry

/-- A continuous partition of unity of mesh `δ` on a disc (replaces spectral projections). -/
theorem exists_partition (δ R : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (χ : Fin N → ℂ → ℝ) (z : Fin N → ℂ),
      (∀ k, Continuous (χ k)) ∧ (∀ k w, 0 ≤ χ k w) ∧
      (∀ w, ‖w‖ ≤ R → ∑ k, χ k w = 1) ∧ (∀ k w, χ k w ≠ 0 → ‖w - z k‖ ≤ δ) := sorry

/-- Lemma 2.1(i), for `M = C + iD` normal (`C = ℜ M`, `D = ℑ M` commuting self-adjoint).
Proof plan (no spectral measures, only `cfc`): take `χ_k, z_k = x_k + i y_k` from
`exists_partition` (`δ`, `R ≥ ‖M‖`), `R_k = cfc √χ_k M` (self-adjoint, `∑ R_k² = 1`),
`G_k = R_k J` (`∑ G_k*G_k = 1`), `(w_{k,l})_l` an orthonormal basis of the finite-dim
`range G_k` and `ψ_{k,l} = G_k* w_{k,l}`.  Then `(ψ_{k,l})` is Parseval, and with `F = CJ - JA`:
`∑_l ‖(A-x_k)ψ_{k,l}‖² ≤ ‖G_k (A-x_k)‖₂²` and
`G_k(A-x_k) = (C-x_k)R_k J - R_k F`, where `‖(C-x_k)R_k J‖₂² ≤ δ² ‖G_k‖₂²` by `cfc_nonneg`
applied to `δ²χ_k - (Re w - x_k)²χ_k`. Summing over `k` (`∑‖R_kF‖₂² = ‖F‖₂²`,
`∑‖G_k‖₂² = dim H`) and using `‖a-b‖² ≤ (1+η)‖b‖² + (1+1/η)‖a‖²` gives
`d(A,B) ≤ (1+η)(‖F‖₂²+‖G‖₂²) + (1+1/η)·2δ² dim H`; let `δ → 0`, `η → 0`. -/
theorem lemma21_i (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (M : K →L[ℂ] K) [IsStarNormal M] :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq ((ℜ M : K →L[ℂ] K) ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq ((ℑ M : K →L[ℂ] K) ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) :=
  sorry
end Lemma21

/-! ## 3. Block diagonal operators and Theorem 1.1(a) -/
section BlockDiag
variable {ι : Type} [DecidableEq ι] (E F : ι → Type)
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)] [∀ j, CompleteSpace (F j)]

/-- Inclusion `J_j` of the `j`-th block into `ℓ²(E)`. -/
def incl (j : ι) : E j →ₗᵢ[ℂ] lp E 2 where
  toFun := lp.single 2 j
  map_add' := lp.single_add 2 j
  map_smul' := sorry
  norm_map' := sorry

/-- `Φ : ℓ²(E) → ℓ²(F)` acts blockwise as `Φ j`. -/
def IsBlockMap (Φ : lp E 2 →L[ℂ] lp F 2) (Φj : ∀ j, E j →L[ℂ] F j) : Prop :=
  ∀ j (u : E j), Φ (lp.single 2 j u) = lp.single 2 j (Φj j u)

theorem exists_blockMap (Φj : ∀ j, E j →L[ℂ] F j) (C : ℝ) (hC : ∀ j, ‖Φj j‖ ≤ C) :
    ∃ Φ : lp E 2 →L[ℂ] lp F 2, IsBlockMap E F Φ Φj ∧ ‖Φ‖ ≤ C := sorry
theorem IsBlockMap.unique {Φ Φ' : lp E 2 →L[ℂ] lp F 2} {Φj} (h : IsBlockMap E F Φ Φj)
    (h' : IsBlockMap E F Φ' Φj) : Φ = Φ' := sorry
theorem IsBlockMap.isometry {Φ : lp E 2 →L[ℂ] lp F 2} {Φj} (h : IsBlockMap E F Φ Φj)
    (hΦ : ∀ j, Isometry (Φj j)) : Isometry Φ := sorry
theorem IsBlockMap.star_normal {Φ : lp E 2 →L[ℂ] lp E 2} {Φj} (h : IsBlockMap E E Φ Φj)
    (hn : ∀ j, Φj j * star (Φj j) = star (Φj j) * Φj j) : Φ * star Φ = star Φ * Φ := sorry
theorem IsBlockMap.isCompactOperator {Φ : lp E 2 →L[ℂ] lp F 2} {Φj}
    (h : IsBlockMap E F Φ Φj) (hΦ : Filter.Tendsto (fun j => ‖Φj j‖) Filter.cofinite (nhds 0))
    [∀ j, FiniteDimensional ℂ (E j)] : IsCompactOperator Φ := sorry
/-- (Hilbert–Schmidt norm of a block-diagonal operator is the sum over blocks.) -/
theorem IsBlockMap.hsNormSq_eq {Φ : lp E 2 →L[ℂ] lp F 2} {Φj} (h : IsBlockMap E F Φ Φj) :
    hsNormSq Φ = ∑' j, hsNormSq (Φj j) := sorry
/-- Orthogonal isometries `J_j : E j → G` (pairwise orthogonal ranges): `∑_j ‖X J_j‖₂² ≤ ‖X‖₂²`.
Used in the lower bound with `G = H ⊕ K` and `J_j` = inclusion of the `j`-th block. -/
theorem tsum_hsNormSq_comp_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (J : ∀ j, E j →ₗᵢ[ℂ] G) (hJ : ∀ j j', j ≠ j' → ∀ u v, ⟪J j u, J j' v⟫_ℂ = 0)
    (X : G →L[ℂ] H') :
    ∑' j, hsNormSq (X ∘L (J j).toContinuousLinearMap) ≤ hsNormSq X := sorry

open ComplexStarModule in
/-- `‖ℜE‖₂² + ‖ℑE‖₂² ≤ ‖E‖₂²` (in fact equality). -/
theorem hsNormSq_re_add_im_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (X : G →L[ℂ] G) :
    hsNormSq (ℜ X : G →L[ℂ] G) + hsNormSq (ℑ X : G →L[ℂ] G) ≤ hsNormSq X := sorry

variable [∀ j, FiniteDimensional ℂ (E j)]

/-- Lower bound in (1.4). -/
theorem lowerBound (A B : ∀ j, E j →L[ℂ] E j) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockMap E E T fun j => A j + Complex.I • B j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationCost T := sorry

/-- Abstract form of the upper bound: an isometry `J : H → K₀` and a normal `M₀` on `K₀`
give a dilation of `T` with cost `‖M₀J − JT‖₂² + ‖M₀*J − JT*‖₂²`; moreover `S` is almost
normal, and `S`, `M` are compact if `M₀` is. -/
theorem exists_dilation_of_isometry {H K₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) [IsStarNormal M₀]
    (hF : IsHilbertSchmidt (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T))
    (hG : IsHilbertSchmidt (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
      hsNormSq (dsum T S - M) ≤
          hsNormSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
          hsNormSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
        IsAlmostNormal S ∧ (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) :=
  sorry

/-- Upper bound in (1.4). -/
theorem upperBound (A B : ∀ j, E j →L[ℂ] E j) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockMap E E T fun j => A j + Complex.I • B j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) :
    dilationCost T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry

/-- **Theorem 1.1 (a)**, estimate (1.4). -/
theorem theorem_1_1a (A B : ∀ j, E j →L[ℂ] E j) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockMap E E T fun j => A j + Complex.I • B j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationCost T ∧
    dilationCost T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) :=
  ⟨lowerBound E A B T hT hA hB, upperBound E A B T hT hA hB⟩

/-- Theorem 1.1 (a), "in particular", with the additional properties. -/
theorem theorem_1_1a_iff (A B : ∀ j, E j →L[ℂ] E j) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockMap E E T fun j => A j + Complex.I • B j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
        (_ : IsStarNormal M), IsHilbertSchmidt (dsum T S - M)) ↔
      Summable (fun j => frameError (A j) (B j)) := sorry

/-- ... in that case `S` can be taken almost normal, and compact if `T` is compact. -/
theorem theorem_1_1a_extra (A B : ∀ j, E j →L[ℂ] E j) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockMap E E T fun j => A j + Complex.I • B j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hs : Summable (fun j => frameError (A j) (B j))) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
        (_ : IsStarNormal M), IsHilbertSchmidt (dsum T S - M) ∧ IsAlmostNormal S ∧
          (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
end BlockDiag


/-! ## 4. Signed shifts on a torus -/
section Torus
variable (m : ℕ) [NeZero m]

/-- Vertices of the torus `(ℤ/Lℤ)²`, `L = 8m`. -/
abbrev TorusIdx := ZMod (8 * m) × ZMod (8 * m)
/-- `H_L = ℓ²((ℤ/Lℤ)²)`. -/
abbrev TorusSpace := EuclideanSpace ℂ (TorusIdx m)

/-- `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2`. -/
def sgn (p q : ZMod (8 * m)) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ 4 * m then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def shiftU : TorusSpace m →L[ℂ] TorusSpace m :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.basisFun (TorusIdx m) ℂ).toBasis.constr ℂ fun b =>
      sgn m b.1 b.2 • EuclideanSpace.single (b.1 + 1, b.2) (1 : ℂ))
/-- `V e_{p,q} = e_{p,q+1}`. -/
def shiftV : TorusSpace m →L[ℂ] TorusSpace m :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.basisFun (TorusIdx m) ℂ).toBasis.constr ℂ fun b =>
      EuclideanSpace.single (b.1, b.2 + 1) (1 : ℂ))

theorem shiftU_single (b : TorusIdx m) :
    shiftU m (EuclideanSpace.single b 1) =
      sgn m b.1 b.2 • EuclideanSpace.single (b.1 + 1, b.2) (1 : ℂ) := sorry
theorem shiftV_single (b : TorusIdx m) :
    shiftV m (EuclideanSpace.single b 1) = EuclideanSpace.single (b.1, b.2 + 1) (1 : ℂ) := sorry
theorem shiftU_mem_unitary : shiftU m ∈ unitary (TorusSpace m →L[ℂ] TorusSpace m) := sorry
theorem shiftV_mem_unitary : shiftV m ∈ unitary (TorusSpace m →L[ℂ] TorusSpace m) := sorry

open ComplexStarModule in
/-- `A_L = Re U`, `B_L = Re V`. -/
def opA : TorusSpace m →L[ℂ] TorusSpace m := (ℜ (shiftU m) : _)
open ComplexStarModule in
def opB : TorusSpace m →L[ℂ] TorusSpace m := (ℜ (shiftV m) : _)

/-- Trace norm of an operator on a finite-dimensional space: `Tr |X|`. -/
def traceNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (X : E →L[ℂ] E) : ℝ :=
  (LinearMap.trace ℂ E ((CFC.sqrt (star X * X) : E →L[ℂ] E) : E →ₗ[ℂ] E)).re

/-- Lemma 4.1. `‖[U,V]‖₂² = 8`, `‖[A_L,B_L]‖₁ ≤ 4`.
(Fallback avoiding the triangle inequality for `‖·‖₁`: `[A_L,B_L]` has rank ≤ 8 and
`‖·‖₂ ≤ √8`, so `‖·‖₁ ≤ √rank ‖·‖₂ ≤ 8`; any uniform constant suffices below.) -/
theorem commutator_UV_hs : hsNormSq (shiftU m * shiftV m - shiftV m * shiftU m) = 8 := sorry
theorem commutator_AB_traceNorm_le : traceNorm (opA m * opB m - opB m * opA m) ≤ 4 := sorry

/-! ### Loops -/

/-- `i`-th vertex (`i ∈ ℕ`, period `ℓ_r = 4(2r+1)`) of the lattice boundary of `[-r, r+1]²`,
traversed counter-clockwise from `(-r,-r)`. -/
def loopPt (r i : ℕ) : ℤ × ℤ :=
  let s : ℕ := 2 * r + 1
  let j := i % (4 * s)
  if j < s then (-(r : ℤ) + j, -(r : ℤ))
  else if j < 2 * s then ((r : ℤ) + 1, -(r : ℤ) + (j - s : ℕ))
  else if j < 3 * s then ((r : ℤ) + 1 - (j - 2 * s : ℕ), (r : ℤ) + 1)
  else (-(r : ℤ), (r : ℤ) + 1 - (j - 3 * s : ℕ))

/-- Image of `γ_r` in the torus (a function of `i : ZMod ℓ_r`, or of `i : ℕ`). -/
def loop (r i : ℕ) : TorusIdx m := ((loopPt r i).1, (loopPt r i).2)  -- via `Int.cast`

def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

theorem loop_periodic (r i : ℕ) : loop m r (i + loopLen r) = loop m r i := sorry
/-- consecutive vertices differ by a unit step -/
theorem loop_step (r i : ℕ) :
    loop m r (i + 1) - loop m r i ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (TorusIdx m)) := sorry
/-- boundary of `[-r,r+1]²` lies in `[-m+1, m]²` for `r < m`, which embeds in the torus
⇒ loops for different `r < m` are vertex-disjoint and each is injective on a period. -/
theorem loop_injOn (r : ℕ) (hr : r < m) :
    Set.InjOn (loop m r) (Set.Iio (loopLen r)) := sorry
theorem loop_disjoint {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') (i i' : ℕ) :
    loop m r i ≠ loop m r' i' := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r^{-2} P_r`, diagonal. -/
def opW : TorusSpace m →L[ℂ] TorusSpace m :=
  diagOp fun b => ∑ r ∈ Finset.range m,
    if ∃ i < loopLen r, loop m r i = b then (4 : ℝ) / (loopLen r : ℝ) ^ 2 else 0

theorem opW_nonneg : 0 ≤ opW m := sorry
/-- (4.3): `Tr W_L = ∑_{r<m} 1/(2r+1) ≥ ½ log(2m+1)`. -/
theorem trace_opW :
    (1 / 2 : ℝ) * Real.log (2 * (m : ℝ) + 1) ≤ (LinearMap.trace ℂ _ (opW m : TorusSpace m →ₗ[ℂ] TorusSpace m)).re :=
  sorry

/-- Generic cycle lemma (the `R^ℓ = -1` argument): for unimodular phases with product `-1`,
`(4/ℓ²) ∑|v i|² ≤ ∑ |v i - θ i · v (i-1)|²`. -/
theorem cycle_gap (ℓ : ℕ) [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) (v : ZMod ℓ → ℂ) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v i - θ i * v (i - 1)‖ ^ 2 := sorry

/-- phase of the directed unit step `a → b` in (4.4). -/
def stepPhase (ζ η : ℂ) (a b : TorusIdx m) : ℂ :=
  if b = (a.1 + 1, a.2) then conj ζ * sgn m a.1 a.2
  else if a = (b.1 + 1, b.2) then (conj ζ * sgn m b.1 b.2)⁻¹
  else if b = (a.1, a.2 + 1) then conj η
  else (conj η)⁻¹

/-- Holonomy of the loop `γ_r` is `-1` (needs `r < m`). -/
theorem holonomy (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (r : ℕ) (hr : r < m) :
    ∏ i ∈ Finset.range (loopLen r), stepPhase m ζ η (loop m r i) (loop m r (i + 1)) = -1 := sorry

/-- Identity (4.4). -/
theorem norm_sq_shift_sub (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : TorusSpace m) :
    ‖shiftU m u - ζ • u‖ ^ 2 + ‖shiftV m u - η • u‖ ^ 2 =
      ∑ b : TorusIdx m, (‖u (b.1 + 1, b.2) - conj ζ * sgn m b.1 b.2 * u b‖ ^ 2 +
                         ‖u (b.1, b.2 + 1) - conj η * u b‖ ^ 2) := sorry

/-- **Lemma 4.2.** -/
theorem lemma42 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : TorusSpace m) :
    (⟪opW m u, u⟫_ℂ).re ≤ ‖shiftU m u - ζ • u‖ ^ 2 + ‖shiftV m u - η • u‖ ^ 2 := sorry
end Torus

/-! ## 5. Logarithmic growth of the frame error (Proposition 5.1) -/
section Growth
open ComplexStarModule

/-- Standard fact, not in Mathlib: a `C^∞` function on the circle has
`∑ |k| |c_k| < ∞` (Cauchy–Schwarz + Parseval for `f''`). -/
def circleCoeff (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ θ in (0 : ℝ)..2 * Real.pi,
    f (Complex.exp (θ * Complex.I)) * Complex.exp (-(k : ℂ) * θ * Complex.I)
axiom summable_circleCoeff (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) :
    Summable fun k : ℤ => (|(k : ℝ)|) * ‖circleCoeff f k‖

/-- The fixed cut-off: smooth, `0 ≤ f ≤ 1`, `f z = 0` unless `Im z ≥ 1/2`, `f(i) = 1`. -/
def cut (z : ℂ) : ℂ := (Real.smoothTransition (2 * z.im - 1) : ℂ)
theorem cut_smooth : ContDiff ℝ ⊤ cut := sorry
theorem cut_eq_zero {z : ℂ} (h : z.im < 1 / 2) : cut z = 0 := sorry

variable (m : ℕ) [NeZero m]

/-- `F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)`, and the test operator `Y_L`
of (5.2). -/
def opF : TorusSpace m →L[ℂ] TorusSpace m := cfc cut (shiftU m) * cfc cut (shiftV m)
def opK1 : TorusSpace m →L[ℂ] TorusSpace m := opA m * cfc cut (shiftV m) - cfc cut (shiftV m) * opA m
def opK2 : TorusSpace m →L[ℂ] TorusSpace m :=
  (shiftV m * cfc cut (shiftU m) - cfc cut (shiftU m) * shiftV m) * cfc cut (shiftV m)
def opY : TorusSpace m →L[ℂ] TorusSpace m :=
  (1 / 32 : ℝ) • (star (opF m) * opW m * opF m) - star (opK1 m) * opK1 m
    - (1 / 16 : ℝ) • (star (opK2 m) * opK2 m)

/-- Pointwise inequality `|(z-ζ) f(z)| ≤ 4 |Re z - x|` on the circle. -/
theorem cut_pointwise {z ζ : ℂ} (x : ℝ) (hz : ‖z‖ = 1) (hζ : ‖ζ‖ = 1) (hx : ζ.re = x)
    (hζim : 0 ≤ ζ.im) : ‖(z - ζ) * cut z‖ ≤ 4 * |z.re - x| := sorry

/-- (5.1) for `Y_L`: the operator inequality which makes `Tr Y_L` a lower bound. -/
theorem opY_test (u : TorusSpace m) (x y : ℝ) :
    (⟪opY m u, u⟫_ℂ).re ≤ ‖opA m u - (x : ℂ) • u‖ ^ 2 + ‖opB m u - (y : ℂ) • u‖ ^ 2 := sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for unitary `R`, with
`N_f = ∑ |k||c_k|`; consequences `‖K₁‖₂², ‖K₂‖₂² ≤ 8 N_f²`. -/
theorem hs_commutator_cfc_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (X R : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) :
    ∃ N : ℝ, N = ∑' k : ℤ, |(k : ℝ)| * ‖circleCoeff cut k‖ ∧
    hsNormSq (X * cfc cut R - cfc cut R * X) ≤ ENNReal.ofReal (N ^ 2) * hsNormSq (X * R - R * X) :=
  sorry
theorem hsNormSq_K1_le : ∃ N : ℝ, ∀ (m : ℕ) [NeZero m], hsNormSq (opK1 m) ≤ ENNReal.ofReal (8 * N ^ 2) := sorry
theorem hsNormSq_K2_le : ∃ N : ℝ, ∀ (m : ℕ) [NeZero m], hsNormSq (opK2 m) ≤ ENNReal.ofReal (8 * N ^ 2) := sorry

/-- Step 3: for large `m`, all diagonal entries of `F F*` are `≥ g₀²/4`, where
`g₀ = ∫|f|²/(2π) > 0`. (Uses `U^L e = σ_q e` and the Fourier series of `g = |f|²`.) -/
theorem diag_FFstar_ge : ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧ ∀ (m : ℕ) [NeZero m], m₀ ≤ m →
    ∀ b : TorusIdx m, c ≤ ‖(star (opF m)) (EuclideanSpace.single b (1 : ℂ))‖ ^ 2 := sorry

/-- **Proposition 5.1.** -/
theorem prop_5_1 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * (m : ℝ)) - C₀ ≤ frameError (opA m) (opB m) := sorry
end Growth

/-! ## 6. The compact example (Theorem 1.1 (b)) -/
section Compact

def mseq (j : ℕ) : ℕ := 2 ^ (8 ^ (j + 1))      -- L_j = 8 * 2^(8^j), index shifted
instance (j : ℕ) : NeZero (mseq j) := ⟨by unfold mseq; positivity⟩

abbrev Blk (j : ℕ) := TorusSpace (mseq j)

/-- `λ_j = 2^{-j}`. -/
def lam (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

/-- trace-class criterion for block diagonal operators with summable finite trace norms. -/
theorem isTraceClass_blockMap {ι : Type} [DecidableEq ι] (E : ι → Type)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    [∀ j, FiniteDimensional ℂ (E j)] (X : lp E 2 →L[ℂ] lp E 2) (Xj : ∀ j, E j →L[ℂ] E j)
    (hX : IsBlockMap E E X Xj) (hs : Summable fun j => traceNorm (Xj j)) : IsTraceClass X := sorry

/-- (1.1): `[T*,T] = 2i[A,B]` for `T = A + iB`. -/
theorem commutator_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    star (A + Complex.I • B) * (A + Complex.I • B) - (A + Complex.I • B) * star (A + Complex.I • B)
      = (2 * Complex.I) • (A * B - B * A) := sorry

/-- **Theorem 1.1 (b).** -/
theorem theorem_1_1b :
    ∃ T : lp (fun j => Blk j) 2 →L[ℂ] lp (fun j => Blk j) 2,
      IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp (fun j => Blk j) 2 × K) →L[ℂ] WithLp 2 (lp (fun j => Blk j) 2 × K))
        (_ : IsStarNormal M), ¬ IsHilbertSchmidt (dsum T S - M) := sorry

/-- Example 6.1. -/
theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0])
               (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := sorry
end Compact

end NormalDilation
