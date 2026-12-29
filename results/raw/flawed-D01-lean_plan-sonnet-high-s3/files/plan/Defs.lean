import Mathlib

open scoped ComplexConjugate ENNReal InnerProductSpace ComplexStarModule
open Complex

noncomputable section
namespace NormalDilation

universe u

/-! ## 0. Hilbert–Schmidt and trace norms (not in Mathlib) -/

section Norms
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` in `[0,∞]`: sup over finite orthonormal families of `∑ ‖X e‖²`. Basis-free. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ (fun x : s => (x : E))), ∑ x ∈ s, ENNReal.ofReal (‖X x‖ ^ 2)

/-- `‖X‖₁` in `[0,∞]`, by duality: sup over finite orthonormal systems of `|∑ ⟨X eᵢ, fᵢ⟩|`. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal ‖∑ i, ⟪f i, X (e i)⟫_ℂ‖

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞

/-- Hilbert–Schmidt norm via a Hilbert basis (basis independence is part of the API). -/
theorem hsSq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ENNReal.ofReal (‖X (b i)‖ ^ 2) := sorry

theorem hsSq_add_add_sub (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := sorry   -- parallelogram

theorem hsSq_comp_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : E →L[ℂ] F) (Y : F →L[ℂ] G) : hsSq (Y ∘L X) ≤ ‖Y‖₊ ^ 2 * hsSq X := sorry
theorem hsSq_comp_le' {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : E →L[ℂ] F) (Y : G →L[ℂ] E) : hsSq (X ∘L Y) ≤ ‖Y‖₊ ^ 2 * hsSq X := sorry

theorem hsSq_comp_isometry_equiv {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : E →L[ℂ] F) (W : G ≃ₗᵢ[ℂ] E) : hsSq (X ∘L (W : G →L[ℂ] E)) = hsSq X := sorry

theorem hsSq_adjoint [CompleteSpace E] [CompleteSpace F] (X : E →L[ℂ] F) :
    hsSq (ContinuousLinearMap.adjoint X) = hsSq X := sorry

/-- `‖X J_j‖₂²` summed over isometries with mutually orthogonal ranges is `≤ ‖X‖₂²`
(equality if the ranges span). -/
theorem tsum_hsSq_comp_le {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] (J : ∀ i, G i →ₗᵢ[ℂ] E)
    (hJ : ∀ i k, i ≠ k → ∀ x y, ⟪J i x, J k y⟫_ℂ = 0) (X : E →L[ℂ] F) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X := sorry

/-- `‖X‖₂² = ‖ℜX‖₂² + ‖ℑX‖₂²` (uses `‖X*‖₂ = ‖X‖₂` and the parallelogram law). -/
theorem hsSq_realPart_add_imaginaryPart [CompleteSpace E] (X : E →L[ℂ] E) :
    hsSq (ℜ X : E →L[ℂ] E) + hsSq (ℑ X : E →L[ℂ] E) = hsSq X := sorry

/-- Finite-dimensional bridge: HS norm is the Frobenius norm `Tr X*X`. -/
theorem hsSq_eq_trace [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (X : E →L[ℂ] F) :
    hsSq X = ENNReal.ofReal
      ((LinearMap.trace ℂ E ((ContinuousLinearMap.adjoint X ∘L X : E →L[ℂ] E) : E →ₗ[ℂ] E)).re) :=
  sorry

/-- Trace norm API (duality definition makes these easy). -/
theorem traceNorm_add_le (X Y : E →L[ℂ] F) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := sorry
theorem traceNorm_comp_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : E →L[ℂ] F) (Y : F →L[ℂ] G) : traceNorm (Y ∘L X) ≤ ‖Y‖₊ * traceNorm X := sorry
theorem traceNorm_comp_le' {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : E →L[ℂ] F) (Y : G →L[ℂ] E) : traceNorm (X ∘L Y) ≤ traceNorm X * ‖Y‖₊ := sorry
theorem traceNorm_smul (c : ℂ) (X : E →L[ℂ] F) : traceNorm (c • X) = ‖c‖₊ * traceNorm X := sorry
/-- rank-one operators `x ↦ ⟨x,u⟩ v` have trace norm `‖u‖‖v‖`. -/
theorem traceNorm_rankOne (u : E) (v : F) :
    traceNorm ((InnerProductSpace.rankOne ℂ v u : E →L[ℂ] F)) = ENNReal.ofReal (‖u‖ * ‖v‖) := sorry
end Norms

/-! ## 1. Direct sums -/

section DirectSums

/-- `X ⊕ Y` on the Hilbert direct sum `H ⊕ K` (as `WithLp 2 (H × K)`). -/
def dirSum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm : H × K →L[ℂ] WithLp 2 (H × K)) ∘L
    (T.prodMap S) ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H K : WithLp 2 (H × K) →L[ℂ] H × K))

variable {H : ℕ → Type u} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]

/-- `T = ⊕ Tⱼ` on `ℓ²-⊕ Hⱼ`: `T` acts as `Tⱼ` on the `j`-th summand. -/
def IsBlockDiag (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) : Prop :=
  ∀ j (x : H j), T (lp.single 2 j x) = lp.single 2 j (Tj j x)

theorem exists_isBlockDiag [∀ j, CompleteSpace (H j)] (Tj : ∀ j, H j →L[ℂ] H j)
    (h : ∃ C, ∀ j, ‖Tj j‖ ≤ C) : ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockDiag T Tj := sorry

theorem IsBlockDiag.unique {T T' : lp H 2 →L[ℂ] lp H 2} {Tj : ∀ j, H j →L[ℂ] H j}
    (h : IsBlockDiag T Tj) (h' : IsBlockDiag T' Tj) : T = T' := sorry
theorem IsBlockDiag.norm_le {T : lp H 2 →L[ℂ] lp H 2} {Tj : ∀ j, H j →L[ℂ] H j} {C : ℝ}
    (h : IsBlockDiag T Tj) (hC : ∀ j, ‖Tj j‖ ≤ C) : ‖T‖ ≤ C := sorry
theorem IsBlockDiag.adjoint [∀ j, CompleteSpace (H j)] {T : lp H 2 →L[ℂ] lp H 2}
    {Tj : ∀ j, H j →L[ℂ] H j} (h : IsBlockDiag T Tj) :
    IsBlockDiag (ContinuousLinearMap.adjoint T) (fun j => ContinuousLinearMap.adjoint (Tj j)) :=
  sorry
theorem IsBlockDiag.mul {T T' : lp H 2 →L[ℂ] lp H 2} {Tj Tj' : ∀ j, H j →L[ℂ] H j}
    (h : IsBlockDiag T Tj) (h' : IsBlockDiag T' Tj') : IsBlockDiag (T * T') (fun j => Tj j * Tj' j) :=
  sorry
theorem IsBlockDiag.isCompactOperator [∀ j, FiniteDimensional ℂ (H j)] {T : lp H 2 →L[ℂ] lp H 2}
    {Tj : ∀ j, H j →L[ℂ] H j} (h : IsBlockDiag T Tj)
    (hlim : Filter.Tendsto (fun j => ‖Tj j‖) Filter.atTop (nhds 0)) : IsCompactOperator T := sorry
/-- block-diagonal with summable block trace norms is trace class -/
theorem IsBlockDiag.isTraceClass {T : lp H 2 →L[ℂ] lp H 2} {Tj : ∀ j, H j →L[ℂ] H j}
    (h : IsBlockDiag T Tj) (hs : ∑' j, traceNorm (Tj j) < ∞) : IsTraceClass T := sorry

end DirectSums

/-! ## 2. Frame error -/

section FrameError
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `(ψ_ν)` is a Parseval frame. -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the frame error `d(A,B)` of (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
    r = ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)}

variable [FiniteDimensional ℂ H]

theorem exists_isParsevalFrame : ∃ (n : ℕ) (ψ : Fin n → H), IsParsevalFrame ψ := sorry
theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry          -- (1.3)

/-- near-optimal frames -/
theorem exists_frame_near (A B : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
      ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)
        ≤ frameError A B + δ := sorry

/-- **Lemma 2.1(ii)**: frame ↦ isometry into `ℂⁿ` with diagonal `C, D`. -/
theorem frame_isometry {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      hsSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
              ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
              ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
      = ENNReal.ofReal (∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)) :=
  sorry

/-- **Lemma 2.1(i)**: intertwining a commuting pair bounds the frame error. -/
theorem frameError_le_of_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry
/- Proof plan: (1) special case `C = ∑ xₖ Eₖ`, `D = ∑ yₖ Eₖ` with finitely many orthogonal
projections: build `ψ_{k,l} = J* v_{k,l}`.  (2) general case: either axiomatise the joint spectral
measure of `(C,D)` (the only non-Mathlib input), or avoid it: put `M = C + iD`, take a finite
continuous partition of unity `φₖ` on `spec M ⊂ ℂ` subordinate to a δ-cover, `χₖ = √φₖ`, and use
`J' u = (χₖ(M) J u)ₖ : H → ⊕ₖ K` (an isometry as `∑χₖ² = 1`) with scalar `C' = diag xₖ`,
`D' = diag yₖ`, which reduces to the special case via `cfc`. -/

end FrameError

/-! ## 3. Theorem 1.1(a) -/

section PartA

/-- `inf_{S,M} ‖T ⊕ S − M‖₂²` over separable Hilbert spaces `K` (universe `u`), bounded `S`,
and bounded normal `M` on `H ⊕ K`. -/
def dilationDist {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
    (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
    IsStarNormal M ∧ r = hsSq (dirSum T S - M)}

/-- **Abstract dilation lemma** (upper bound, last paragraph of the proof).  Let `J : E → K₀` be an
isometry, `M₀` normal on `K₀`, with `M₀ J − J T = F + iG` and `M₀* J − J T* = F − iG` Hilbert–Schmidt.
With `K = (ran J)^⊥` and `S = Q M₀|_K` we get a normal `M` on `E ⊕ K` with
`‖T ⊕ S − M‖₂² ≤ ‖F+iG‖₂² + ‖F−iG‖₂²`; `S` is almost normal, and compact if `M₀` is. -/
theorem exists_dilation_of_isometry {E K₀ : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [TopologicalSpace.SeparableSpace K₀]
    (T : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) [IsStarNormal M₀]
    (h₁ : IsHS (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T))
    (h₂ : IsHS (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)),
      IsStarNormal M ∧
      hsSq (dirSum T S - M) ≤
        hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) ∧
      IsTraceClass (star S * S - S * star S) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M) := sorry

variable {H : ℕ → Type u} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, FiniteDimensional ℂ (H j)]

/-- Lower bound of (1.4): given `T ⊕ S − M ∈ S₂`, `∑ⱼ d(Aⱼ,Bⱼ) ≤ ‖T⊕S−M‖₂²`. -/
theorem sum_frameError_le_hsSq (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) [IsStarNormal M] :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (dirSum T S - M) := sorry

/-- Upper bound of (1.4), with the extra properties (`S` almost normal, compact if `T` is). -/
theorem exists_dilation_le (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    (hsum : Summable fun j => frameError (A j) (B j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧
      hsSq (dirSum T S - M) ≤ ENNReal.ofReal (2 * ∑' j, frameError (A j) (B j) + 2 * δ) ∧
      IsTraceClass (star S * S - S * star S) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-- **Theorem 1.1(a)**, inequality (1.4). -/
theorem theorem_1_1_a (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j)) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationDist T ∧
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry

/-- Consequence: existence of `S, M` iff summability. -/
theorem theorem_1_1_a_iff (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j)) :
    (∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ IsHS (dirSum T S - M)) ↔
    Summable fun j => frameError (A j) (B j) := sorry

end PartA

/-! ## 4. Signed shifts on a torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- the sign `s(p,q)` -/
def sgn (p q : ZMod L) : ℝ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def U : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun x : Torus L => (sgn L (x.1 - 1) x.2 : ℂ) * f (x.1 - 1, x.2)
      map_add' := by intro f g; ext x; simp [mul_add]
      map_smul' := by intro c f; ext x; simp [mul_left_comm] }

/-- `V e_{p,q} = e_{p,q+1}` -/
def V : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun x : Torus L => f (x.1, x.2 - 1)
      map_add' := by intro f g; ext x; simp
      map_smul' := by intro c f; ext x; simp }

theorem U_single (p q : ZMod L) :
    U L (EuclideanSpace.single (p, q) 1) = (sgn L p q : ℂ) • EuclideanSpace.single (p + 1, q) 1 := sorry
theorem V_single (p q : ZMod L) :
    V L (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry
theorem U_mem_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_mem_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry
instance : IsStarNormal (U L) :=
  ⟨by rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem (U_mem_unitary L),
    Unitary.mul_star_self_of_mem (U_mem_unitary L)]⟩
instance : IsStarNormal (V L) :=
  ⟨by rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem (V_mem_unitary L),
    Unitary.mul_star_self_of_mem (V_mem_unitary L)]⟩

/-- `A_L = Re U`, `B_L = Re V` (self-adjoint contractions). -/
def AL : HL L →L[ℂ] HL L := (ℜ (U L) : HL L →L[ℂ] HL L)
def BL : HL L →L[ℂ] HL L := (ℜ (V L) : HL L →L[ℂ] HL L)

variable {L}
/-- **Lemma 4.1.** -/
theorem hsSq_commutator_UV (h8 : 8 ∣ L) : hsSq ⁅U L, V L⁆ = 8 := sorry
theorem traceNorm_commutator_ALBL (h8 : 8 ∣ L) : traceNorm ⁅AL L, BL L⁆ ≤ 4 := sorry
-- ingredients: `⁅U,V⁆ e_{p,q} = (s(p,q+1) − s(p,q)) e_{p+1,q+1}`; identities
-- `⁅U,V*⁆ = −V*⁅U,V⁆V*`, `⁅U*,V⁆ = −U*⁅U,V⁆U*`, `⁅U*,V*⁆ = −⁅U,V⁆*`; `traceNorm_rankOne`.

/-! ### Loops and the weight `W_L` -/

variable (L)
/-- vertices of the lattice boundary of `[−r, r+1]²`, mapped to the torus. -/
def loop (r : ℕ) : Finset (Torus L) :=
  (((Finset.Icc (-(r : ℤ)) (r + 1)) ×ˢ (Finset.Icc (-(r : ℤ)) (r + 1))).filter
    fun x : ℤ × ℤ => x.1 = -(r : ℤ) ∨ x.1 = r + 1 ∨ x.2 = -(r : ℤ) ∨ x.2 = r + 1).image
    fun x => ((x.1 : ZMod L), (x.2 : ZMod L))

/-- `ℓ_r = 4(2r+1)` -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)
instance (r : ℕ) : NeZero (loopLen r) := ⟨by unfold loopLen; omega⟩

theorem card_loop (hm : 0 < m) (h8 : L = 8 * m) {r : ℕ} (hr : r < m) : (loop L r).card = loopLen r := sorry
theorem loop_disjoint (h8 : L = 8 * m) {r s : ℕ} (hr : r < m) (hs : s < m) (hrs : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` as a diagonal operator. -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) <| Matrix.diagonal fun x =>
    ∑ r ∈ Finset.range m, if x ∈ loop L r then ((4 / (loopLen r : ℝ) ^ 2 : ℝ) : ℂ) else 0

variable {L}
theorem WL_isSelfAdjoint (m : ℕ) : IsSelfAdjoint (WL L m) := sorry
theorem WL_nonneg (m : ℕ) : 0 ≤ WL L m := sorry
/-- (4.3): `Tr W_L = ∑_{r<m} (2r+1)⁻¹ ≥ ½ log(2m+1)`. -/
theorem trace_WL (h8 : L = 8 * m) :
    LinearMap.trace ℂ (HL L) (WL L m : HL L →ₗ[ℂ] HL L) = ∑ r ∈ Finset.range m, (1 / (2 * r + 1 : ℂ)) := sorry
theorem trace_WL_ge (h8 : L = 8 * m) :
    (1 / 2) * Real.log (L / 4) ≤ (LinearMap.trace ℂ (HL L) (WL L m : HL L →ₗ[ℂ] HL L)).re := sorry

/-- phase attached to the oriented edge `a → b` of the torus -/
def edgePhase (ζ η : ℂ) (a b : Torus L) : ℂ :=
  if b = (a.1 + 1, a.2) then conj ζ * (sgn L a.1 a.2 : ℂ)
  else if a = (b.1 + 1, b.2) then ζ * (sgn L b.1 b.2 : ℂ)        -- inverse phase
  else if b = (a.1, a.2 + 1) then conj η
  else if a = (b.1, b.2 + 1) then η else 0

/-- **Cycle inequality** (core of Lemma 4.2): holonomy `−1` forces `‖(I−R)v‖ ≥ (2/ℓ)‖v‖`. -/
theorem cycle_inequality {ℓ : ℕ} [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) (v : ZMod ℓ → ℂ) :
    (4 / (ℓ : ℝ) ^ 2) * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ (i + 1) * v i‖ ^ 2 := sorry

/-- The loop `γ_r` as a cyclic sequence of adjacent vertices, with holonomy `−1`. -/
theorem exists_loop_param (h8 : L = 8 * m) {r : ℕ} (hr : r < m) {ζ η : ℂ} (hζ : ‖ζ‖ = 1)
    (hη : ‖η‖ = 1) :
    ∃ γ : ZMod (loopLen r) → Torus L, Function.Injective γ ∧ Set.range γ = ↑(loop L r) ∧
      (∀ i, edgePhase ζ η (γ i) (γ (i + 1)) ≠ 0) ∧
      ∏ i, edgePhase ζ η (γ i) (γ (i + 1)) = -1 := sorry
-- (`NeZero (loopLen r)` is an instance by `positivity`)

/-- **Lemma 4.2.** -/
theorem lemma_4_2 (h8 : L = 8 * m) {ζ η : ℂ} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (inner ℂ u (WL L m u)).re ≤ ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := sorry
-- proof: `(4.4)` = sum over torus edges of `|u b − θ u a|²`; restrict to edges of the (edge-disjoint)
-- loops, apply `cycle_inequality` to each `γ_r`, `∑ ‖u|_{γ_r}‖² 4ℓ_r⁻² = ⟨W u,u⟩`.

end Torus

/-! ## 5. Logarithmic growth of the frame error -/

section LogGrowth

/-- Step 1 (test operator). -/
theorem frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (inner ℂ u (Y u)).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := sorry

/-- Reduction of the labels `x, y` to `[-1,1]` for self-adjoint contractions. -/
theorem clamp_labels {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) (x : ℝ) (u : H) :
    ‖A u - ((max (-1) (min 1 x) : ℝ) : ℂ) • u‖ ≤ ‖A u - (x : ℂ) • u‖ := sorry

/-- A fixed smooth bump on the circle with absolutely summable `∑ |k| |c_k|` (standard; if
needed this may be axiomatised, or produced from a 3-fold convolution of arc indicators). -/
structure Bump where
  f : ℂ → ℂ
  c : ℤ → ℂ
  cont : Continuous f
  real : ∀ z, ‖z‖ = 1 → ∃ t : ℝ, f z = t ∧ 0 ≤ t ∧ t ≤ 1
  supp : ∀ z, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im
  nonzero : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0
  fourier : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)
  summable : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖

theorem exists_bump : Nonempty Bump := sorry

variable (β : Bump) {L : ℕ} [NeZero L]

/-- `F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)`,
`Y_L = F* W F/32 − K₁*K₁ − K₂*K₂/16`. -/
def Fop : HL L →L[ℂ] HL L := cfc β.f (U L) * cfc β.f (V L)
def K1 : HL L →L[ℂ] HL L := ⁅AL L, cfc β.f (V L)⁆
def K2 : HL L →L[ℂ] HL L := ⁅V L, cfc β.f (U L)⁆ * cfc β.f (V L)
def YL (m : ℕ) : HL L →L[ℂ] HL L :=
  (1 / 32 : ℝ) • (star (Fop β) * WL L m * Fop β) - star (K1 β) * K1 β - (1 / 16 : ℝ) • (star (K2 β) * K2 β)

/-- spectral estimate: `‖(U−ζ) f(U) v‖ ≤ 4 ‖(A_L − x) v‖`, via `cfc_mono`/`cfc_mul`. -/
theorem cfc_estimate (ζ : ℂ) (x : ℝ) (hζ : ‖ζ‖ = 1) (hx : ζ.re = x) (him : 0 ≤ ζ.im) (v : HL L) :
    ‖(U L - ζ • (1 : HL L →L[ℂ] HL L)) (cfc β.f (U L) v)‖ ≤ 4 * ‖AL L v - (x : ℂ) • v‖ := sorry
theorem cfc_estimate' (η : ℂ) (y : ℝ) (hη : ‖η‖ = 1) (hy : η.re = y) (him : 0 ≤ η.im) (v : HL L) :
    ‖(V L - η • (1 : HL L →L[ℂ] HL L)) (cfc β.f (V L) v)‖ ≤ 4 * ‖BL L v - (y : ℂ) • v‖ := sorry

/-- (5.1) holds for `Y_L`. -/
theorem YL_test (h8 : L = 8 * m) (u : HL L) (x y : ℝ) :
    (inner ℂ u (YL β m u)).re ≤ ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2 := sorry

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for unitary `R`, `N_f = ∑ |k||c_k|`. -/
theorem hsSq_commutator_cfc_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) :
    hsSq ⁅X, cfc β.f R⁆ ≤ ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖β.c k‖) ^ 2 * hsSq ⁅X, R⁆ := sorry
theorem hsSq_K1_le (h8 : 8 ∣ L) :
    hsSq (K1 β : HL L →L[ℂ] HL L) ≤ 8 * ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖β.c k‖) ^ 2 := sorry
theorem hsSq_K2_le (h8 : 8 ∣ L) :
    hsSq (K2 β : HL L →L[ℂ] HL L) ≤ 8 * ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖β.c k‖) ^ 2 := sorry

/-- `g₀ = ∑ₖ |cₖ|²`, the zeroth Fourier coefficient of `g = |f|²` (Parseval). -/
def g0 : ℝ := ∑' k : ℤ, ‖β.c k‖ ^ 2
theorem g0_pos : 0 < g0 β := sorry

/-- Step 3: `‖F* e_{p,q}‖² ≥ g₀²/4` for `L ≥ L₀(f)`.  Uses `U^L e_{p,q} = σ_q e_{p,q}`,
`‖f(U)* e‖² = ∑ᵢ g_{iL} σ_q^i`, and orthogonality of row/column supports. -/
theorem exists_L0 : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 ∣ L → ∀ x : Torus L,
    g0 β ^ 2 / 4 ≤ ‖star (Fop β : HL L →L[ℂ] HL L) (EuclideanSpace.single x 1)‖ ^ 2 := sorry

theorem trace_FWF_ge {L₀ : ℕ} (hL₀ : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 ∣ L → ∀ x : Torus L,
    g0 β ^ 2 / 4 ≤ ‖star (Fop β : HL L →L[ℂ] HL L) (EuclideanSpace.single x 1)‖ ^ 2)
    (h8 : L = 8 * m) (hL : L₀ ≤ L) :
    g0 β ^ 2 / 4 * (LinearMap.trace ℂ (HL L) (WL L m : HL L →ₗ[ℂ] HL L)).re ≤
      (LinearMap.trace ℂ (HL L) (star (Fop β) * WL L m * Fop β : HL L →L[ℂ] HL L)).re := sorry
-- `Tr(F* W F) = Tr(W F F*) = ∑ₓ w(x) ‖F* eₓ‖²` since `W` is diagonal and `≥ 0`.

/-- **Proposition 5.1**: `d(A_L,B_L) ≥ c log L − C₀` for `L ∈ 8ℕ`. -/
theorem prop_5_1 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry

end LogGrowth

/-! ## 6. Theorem 1.1(b) -/

section PartB

def lam (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩
theorem eight_dvd_Lseq (j : ℕ) : 8 ∣ Lseq j := ⟨_, rfl⟩

/-- the blocks `λⱼ (A_{Lⱼ} + i B_{Lⱼ})` -/
def Hb (j : ℕ) : Type := HL (Lseq j)
instance (j : ℕ) : NormedAddCommGroup (Hb j) := inferInstanceAs (NormedAddCommGroup (HL (Lseq j)))
instance (j : ℕ) : InnerProductSpace ℂ (Hb j) := inferInstanceAs (InnerProductSpace ℂ (HL (Lseq j)))
instance (j : ℕ) : FiniteDimensional ℂ (Hb j) := inferInstanceAs (FiniteDimensional ℂ (HL (Lseq j)))
instance (j : ℕ) : CompleteSpace (Hb j) := inferInstanceAs (CompleteSpace (HL (Lseq j)))

def Ab (j : ℕ) : Hb j →L[ℂ] Hb j := (lam j : ℂ) • AL (Lseq j)
def Bb (j : ℕ) : Hb j →L[ℂ] Hb j := (lam j : ℂ) • BL (Lseq j)

theorem exists_T : ∃ T : lp Hb 2 →L[ℂ] lp Hb 2, IsBlockDiag T (fun j => Ab j + Complex.I • Bb j) := sorry

/-- (frame errors of the blocks are not summable) `d(λA, λB) ≥ 4⁻ʲ(c log L_j − C₀) → ∞`. -/
theorem not_summable_frameError : ¬ Summable fun j => frameError (Ab j) (Bb j) := sorry
-- uses `frameError_smul`, `prop_5_1`, `Real.log (Lseq j) ≥ 8^j log 2`, so the term is `≥ c 2^j log 2 − C₀ 4^{-j}`.

/-- `‖[T*,T]‖₁ ≤ 8 ∑ 4⁻ʲ < ∞`: `[T*,T] = 2i ⊕ λⱼ² [A,B]` and `traceNorm_commutator_ALBL`. -/
theorem isTraceClass_commutator {T : lp Hb 2 →L[ℂ] lp Hb 2}
    (hT : IsBlockDiag T (fun j => Ab j + Complex.I • Bb j)) : IsTraceClass (star T * T - T * star T) := sorry

theorem isCompactOperator_T {T : lp Hb 2 →L[ℂ] lp Hb 2}
    (hT : IsBlockDiag T (fun j => Ab j + Complex.I • Bb j)) : IsCompactOperator T := sorry

/-- **Theorem 1.1(b).** -/
theorem theorem_1_1_b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → ¬ IsHS (dirSum T S - M) := sorry

/-- Example 6.1 (optional): `d(σₓ, σ_z) = 2`. -/
theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0])
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := sorry

end PartB

end NormalDilation
