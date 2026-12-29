import Mathlib

open scoped ENNReal InnerProductSpace ComplexConjugate
open Complex

noncomputable section
namespace NormalDilation

/-! # 0. Schatten norms (not in Mathlib) -/
section Schatten
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `‖X‖₂² ∈ [0,∞]`, as a supremum over finite orthonormal families. -/
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ENNReal.ofReal (‖X (e i)‖ ^ 2)

/-- `‖X‖₁ ∈ [0,∞]`. -/
def traceNorm (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal (∑ i, ‖⟪f i, X (e i)⟫_ℂ‖)

def IsHS (X : H →L[ℂ] K) : Prop := hsSq X < ∞
def IsTraceClass (X : H →L[ℂ] K) : Prop := traceNorm X < ∞

/-- Almost normal: `[T*,T] = T*T - TT*` is trace class. -/
def IsAlmostNormal [CompleteSpace H] (T : H →L[ℂ] H) : Prop := IsTraceClass (star T * T - T * star T)

/- Basic API that will be needed (each is routine): `hsSq_adjoint`, `hsSq_comp_le`
(`‖XY‖₂ ≤ ‖X‖‖Y‖₂`), `hsSq_add_le`, parallelogram `hsSq (X+Y)+hsSq (X-Y) = 2 hsSq X + 2 hsSq Y`,
`hsSq_eq_trace` in finite dimension, `traceNorm_comp_le`, `IsHS.isCompactOperator`,
`IsHS.mul_isTraceClass`, orthogonal-column decomposition of `hsSq`. -/

lemma hsSq_adjoint [CompleteSpace H] [CompleteSpace K] (X : H →L[ℂ] K) :
    hsSq (ContinuousLinearMap.adjoint X) = hsSq X := sorry

lemma hsSq_parallelogram (X Y : H →L[ℂ] K) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := sorry

lemma hsSq_comp_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (X : K →L[ℂ] G) (Y : H →L[ℂ] K) : hsSq (X ∘L Y) ≤ ENNReal.ofReal (‖X‖ ^ 2) * hsSq Y := sorry

/-- finite-dimensional case: `‖X‖₂² = Re Tr (X* X)`. -/
lemma hsSq_eq_trace [FiniteDimensional ℂ H] [CompleteSpace H] (X : H →L[ℂ] H) :
    hsSq X = ENNReal.ofReal ((LinearMap.trace ℂ H (ContinuousLinearMap.adjoint X * X).toLinearMap).re) := sorry

lemma traceNorm_mul_le [CompleteSpace H] (X Y : H →L[ℂ] H) :
    traceNorm (X * Y) ≤ ENNReal.ofReal ‖X‖ * traceNorm Y := sorry

end Schatten

/-! # 1. Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- `(ψ ν)` is a Parseval frame. (Mathlib's inner product is conjugate-linear in the first slot, so
`⟨u,ψ⟩` of the paper is `⟪ψ, u⟫` here.) -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the sum in (1.2) -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- The frame error `d(A,B)` of (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
    IsParsevalFrame ψ ∧ r = frameCost A B ψ x y}

/-- (1.3) -/
lemma frameError_smul (A B : H →L[ℂ] H) (lam : ℝ) :
    frameError ((lam : ℂ) • A) ((lam : ℂ) • B) = lam ^ 2 * frameError A B := sorry

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

/-- the analysis operator `J u = (⟨u,ψ_ν⟩)_ν` of Lemma 2.1(ii) -/
def analysis {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun ν => ⟪ψ ν, u⟫_ℂ)
      map_add' := fun u v => by ext; simp [inner_add_right]
      map_smul' := fun c u => by ext; simp [inner_smul_right] }

/-- diagonal operator on `ℂⁿ`-like spaces -/
def diagOp {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun i => w i * u i)
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun c u => by ext; simp [mul_left_comm] }

end Frame

/-! # 2. Frame errors and intertwiners -/
section Section2
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Spectral theorem input (standard, not proved in the paper): two commuting bounded self-adjoint
operators are norm-approximated by finite "simple" operators `∑ x_k E_k`, `∑ y_k E_k` with
a common finite orthogonal resolution `E_k` of the identity.  (Borel functional calculus /
joint spectral measure.) -/
axiom spectral_approx {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (E : Fin N → K →L[ℂ] K) (x y : Fin N → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧ (∑ k, E k = 1) ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Lemma 2.1 (i). -/
theorem lemma_2_1_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Lemma 2.1 (ii). -/
theorem lemma_2_1_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    (∀ u, ‖analysis ψ u‖ = ‖u‖) ∧
    (hsSq (diagOp (fun ν => (x ν : ℂ)) ∘L analysis ψ - analysis ψ ∘L A) +
     hsSq (diagOp (fun ν => (y ν : ℂ)) ∘L analysis ψ - analysis ψ ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y)) := sorry

end Section2

/-! # 3. The summability criterion -/
section Section3

/-- `T` is the block-diagonal operator `⊕ₘ Tⱼ` on `ℓ²-⊕ Hⱼ`. -/
def IsBlockSum {Hj : ℕ → Type*} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] (T : lp Hj 2 →L[ℂ] lp Hj 2)
    (Tj : ∀ j, Hj j →L[ℂ] Hj j) : Prop :=
  ∀ j (v : Hj j), T (lp.single 2 j v) = lp.single 2 j (Tj j v)

/-- `T ⊕ S` on `H ⊕ K` (as `WithLp 2 (H × K)`). -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L (T.prodMap S) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- `inf_{S,M} ‖T ⊕ S − M‖₂²` of (1.4): over all Hilbert spaces `K`, bounded `S` on `K`, bounded
normal `M` on `H ⊕ K`. -/
def dilationDist {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hsSq (dsum T S - M)

variable {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, FiniteDimensional ℂ (Hj j)]

/-- **Theorem 1.1(a)**, inequality (1.4). -/
theorem theorem_1_1_a_bounds
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp Hj 2 →L[ℂ] lp Hj 2) (hT : IsBlockSum T (fun j => A j + Complex.I • B j)) :
    (∑' j, ENNReal.ofReal (frameError (A j) (B j))) ≤ dilationDist T ∧
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry

/-- Theorem 1.1(a), "in particular". -/
theorem theorem_1_1_a_iff
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp Hj 2 →L[ℂ] lp Hj 2) (hT : IsBlockSum T (fun j => A j + Complex.I • B j)) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K)), IsStarNormal M ∧
        IsHS (dsum T S - M)) ↔
    Summable (fun j => frameError (A j) (B j)) := sorry

/-- Theorem 1.1(a), additional properties: if the sum is finite, `S` may be taken almost normal,
and compact if `T` is compact. -/
theorem theorem_1_1_a_extra
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp Hj 2 →L[ℂ] lp Hj 2) (hT : IsBlockSum T (fun j => A j + Complex.I • B j))
    (hsum : Summable (fun j => frameError (A j) (B j))) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M) ∧ IsAlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-! ### Steps of the proof of (a) -/

/-- Lower bound `∑ d(Aⱼ,Bⱼ) ≤ ‖E‖₂²`: needs `∑ⱼ ‖X Jⱼ‖₂² ≤ ‖X‖₂²` for orthogonal ranges
(`hsSq_comp_orthogonal_ranges`) and `‖Re E‖₂²+‖Im E‖₂² = ‖E‖₂²`. -/
lemma hsSq_sum_orthogonal_blocks {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type} (Hj : ι → Type) [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
    (J : ∀ j, Hj j →ₗᵢ[ℂ] E)
    (hJ : ∀ i j, i ≠ j → ∀ u v, ⟪J i u, J j v⟫_ℂ = 0) (X : E →L[ℂ] E) :
    ∑' j, hsSq (X ∘L (J j).toContinuousLinearMap) ≤ hsSq X := sorry

lemma hsSq_re_im (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) :
    hsSq (realPart X : E →L[ℂ] E) + hsSq (imaginaryPart X : E →L[ℂ] E) = hsSq X := sorry

/-- Data of the upper-bound construction: for `δ > 0`, block frames giving an isometry
`J : H → K₀ = ⊕ ℂ^{nⱼ}` and commuting self-adjoint `C, D` with
`‖CJ - JA‖₂² + ‖DJ - JB‖₂² ≤ ∑ d + δ`. -/
theorem upper_bound_construction
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp Hj 2 →L[ℂ] lp Hj 2) (hT : IsBlockSum T (fun j => A j + Complex.I • B j))
    (hsum : Summable (fun j => frameError (A j) (B j))) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (J : lp Hj 2 →ₗᵢ[ℂ] K₀) (C D : K₀ →L[ℂ] K₀),
      IsSelfAdjoint C ∧ IsSelfAdjoint D ∧ Commute C D ∧
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L (realPart T : _)) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L (imaginaryPart T : _))
        ≤ ENNReal.ofReal (∑' j, frameError (A j) (B j) + δ) := sorry

/-- Algebraic step (3.4): given isometry `J : H → K₀` and normal `M₀` on `K₀`, put `Q = 1 - JJ*`,
`K = Q K₀`, `S = Q M₀|_K`; then `T ⊕ S - M` (with `M = W* M₀ W`) is controlled by
`‖F+iG‖₂² + ‖F-iG‖₂²`, `F + iG = M₀J - JT`. -/
theorem compression_step {H K₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀)
    (hFG : IsHS (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
      IsStarNormal M ∧ IsAlmostNormal S ∧
      hsSq (dsum T S - M) ≤
        hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) +
        hsSq (star M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L star T) := sorry

end Section3

/-! # 4. Signed shifts on a torus -/
section Torus
variable (L : ℕ) [NeZero L]

abbrev HL := EuclideanSpace ℂ (ZMod L × ZMod L)

/-- sign function `s(p,q)` (residues represented in `0,…,L-1`). -/
def sgn (p q : ZMod L) : ℂ := if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, i.e. `(U u)(p,q) = s(p-1,q) u(p-1,q)`. -/
def Uop : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun x => sgn L (x.1 - 1) x.2 * u (x.1 - 1, x.2))
      map_add' := fun u v => by ext; simp [mul_add]
      map_smul' := fun c u => by ext; simp [mul_left_comm] }

/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vop : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun x => u (x.1, x.2 - 1))
      map_add' := fun u v => by ext; simp
      map_smul' := fun c u => by ext; simp }

def AL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (Uop L + star (Uop L))
def BL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (Vop L + star (Vop L))

lemma Uop_mem_unitary : Uop L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma Vop_mem_unitary : Vop L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 -/
lemma lemma_4_1 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (Uop L * Vop L - Vop L * Uop L) = 8 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- the loop `γ_r`: lattice boundary of `[-r, r+1]²` mapped to the torus -/
def loop (r : ℕ) : Finset (ZMod L × ZMod L) :=
  (((Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)) ×ˢ (Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1))).filter
    (fun x => x.1 = -(r : ℤ) ∨ x.1 = (r : ℤ) + 1 ∨ x.2 = -(r : ℤ) ∨ x.2 = (r : ℤ) + 1)).image
    (fun x => ((Int.cast x.1 : ZMod L), (Int.cast x.2 : ZMod L)))

/-- `ℓ_r = 4(2r+1)` -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

lemma loop_card (m : ℕ) (hL : L = 8 * m) (r : ℕ) (hr : r < m) : (loop L r).card = loopLen r := sorry
lemma loops_disjoint (m : ℕ) (hL : L = 8 * m) (r s : ℕ) (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r`, a diagonal operator. -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  diagOp (fun x => ((∑ r ∈ Finset.range m, if x ∈ loop L r then 4 / (loopLen r : ℝ) ^ 2 else 0 : ℝ) : ℂ))

lemma WL_nonneg (m : ℕ) : 0 ≤ WL L m := sorry

/-- (4.3) -/
lemma trace_WL (m : ℕ) (hL : L = 8 * m) :
    ((LinearMap.trace ℂ (HL L) (WL L m).toLinearMap).re) = ∑ r ∈ Finset.range m, 1 / (2 * (r : ℝ) + 1) ∧
    ((LinearMap.trace ℂ (HL L) (WL L m).toLinearMap).re) ≥ (1 / 2) * Real.log (L / 4) := sorry

/-- Lemma 4.2 -/
lemma lemma_4_2 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    ‖Uop L u - ζ • u‖ ^ 2 + ‖Vop L u - η • u‖ ^ 2 ≥ (⟪u, WL L m u⟫_ℂ).re := sorry

/-- Cyclic-operator inequality used in 4.2: if `R` is unitary with `R^ℓ = -1` on a finite-dim space
then `2‖v‖ ≤ ℓ ‖(1 - R) v‖`. -/
lemma cyclic_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) (ℓ : ℕ) (hℓ : R ^ ℓ = -1) (v : E) :
    2 * ‖v‖ ≤ ℓ * ‖v - R v‖ := sorry

end Torus

/-! # 5. Logarithmic growth of the frame error -/
section Section5

/-- Step 1 of Prop 5.1: a test operator `Y` with (5.1) gives `d ≥ Tr Y`. -/
lemma frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ),
      (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := sorry

/-- The cutoff `f`: smooth on the circle, `0 ≤ f ≤ 1`, supported in `Im z ≥ 1/2`, not identically 0.
We record its Fourier data (a standard fact: smooth ⇒ `∑ |k||c_k| < ∞`). -/
structure TestFunction where
  f : ℂ → ℝ
  smooth : ContDiff ℝ ⊤ f
  range : ∀ z, 0 ≤ f z ∧ f z ≤ 1
  supp : ∀ z, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im
  nonzero : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0
  c : ℤ → ℂ      -- Fourier coefficients of f
  g : ℤ → ℂ      -- Fourier coefficients of g = |f|²
  summable_c : Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖)
  summable_g : Summable (fun k : ℤ => ‖g k‖)
  fourier_f : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)
  fourier_g : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => g k * z ^ k) ((f z) ^ 2)
  g0_pos : 0 < (g 0).re

/-- Standard fact (Fourier analysis, axiom): such `f` exists (a bump function on the arc). -/
axiom exists_testFunction : Nonempty TestFunction

variable (φ : TestFunction)

def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖φ.c k‖

/-- Step 2: for unitary `R` and any `X` (finite-dim), `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`. -/
lemma commutator_fourier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (R X : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsSq (X * cfc (fun z : ℂ => (φ.f z : ℂ)) R - cfc (fun z : ℂ => (φ.f z : ℂ)) R * X) ≤
      ENNReal.ofReal (Nf φ ^ 2) * hsSq (X * R - R * X) := sorry

/-- Operator inequalities (the pointwise estimate `|(z-ζ) f(z)| ≤ 4|Re z - x|`, via functional calculus):
for `x ∈ [-1,1]` and `ζ ∈ 𝕋`, `Im ζ ≥ 0`, `Re ζ = x`: `‖(U-ζ) f(U) v‖ ≤ 4 ‖(Re U - x) v‖`. -/
lemma cfc_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H))
    (x : ℝ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hx : ζ.re = x) (him : 0 ≤ ζ.im) (v : H) :
    ‖(R - ζ • (1 : H →L[ℂ] H)) (cfc (fun z : ℂ => (φ.f z : ℂ)) R v)‖ ≤
      4 * ‖((1 / 2 : ℂ) • (R + star R) - (x : ℂ) • (1 : H →L[ℂ] H)) v‖ := sorry

variable (L : ℕ) [NeZero L]

/-- `F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)`, and `Y_L` of (5.2). -/
def Fop : HL L →L[ℂ] HL L :=
  cfc (fun z : ℂ => (φ.f z : ℂ)) (Uop L) * cfc (fun z : ℂ => (φ.f z : ℂ)) (Vop L)
def K1 : HL L →L[ℂ] HL L :=
  AL L * cfc (fun z : ℂ => (φ.f z : ℂ)) (Vop L) - cfc (fun z : ℂ => (φ.f z : ℂ)) (Vop L) * AL L
def K2 : HL L →L[ℂ] HL L :=
  (Vop L * cfc (fun z : ℂ => (φ.f z : ℂ)) (Uop L) - cfc (fun z : ℂ => (φ.f z : ℂ)) (Uop L) * Vop L)
    * cfc (fun z : ℂ => (φ.f z : ℂ)) (Vop L)
def YL (m : ℕ) : HL L →L[ℂ] HL L :=
  (1 / 32 : ℂ) • (star (Fop φ L) * WL L m * Fop φ L) - star (K1 φ L) * K1 φ L
    - (1 / 16 : ℂ) • (star (K2 φ L) * K2 φ L)

/-- Step 1 (claim): `Y_L` satisfies (5.1) (uses Lemma 4.2, `cfc_estimate`). -/
lemma YL_satisfies (m : ℕ) (hL : L = 8 * m) (u : HL L) (x y : ℝ) :
    (⟪u, YL φ L m u⟫_ℂ).re ≤ ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2 := sorry

/-- Step 2 consequence: `‖K₁‖₂² ≤ 8 N_f²`, `‖K₂‖₂² ≤ 8 N_f²`. -/
lemma K_bounds (m : ℕ) (hL : L = 8 * m) :
    hsSq (K1 φ L) ≤ ENNReal.ofReal (8 * Nf φ ^ 2) ∧ hsSq (K2 φ L) ≤ ENNReal.ofReal (8 * Nf φ ^ 2) := sorry

/-- Step 3: diagonal of `F F*` is at least `g₀²/4` for `L ≥ L₀`. -/
lemma FFstar_diag (φ : TestFunction) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ m, L = 8 * m →
    ∀ x : ZMod L × ZMod L,
      (φ.g 0).re ^ 2 / 4 ≤ ‖(star (Fop φ L)) (EuclideanSpace.single x (1 : ℂ))‖ ^ 2 := sorry

/-- **Proposition 5.1**. -/
theorem proposition_5_1 :
    ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L → c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry

end Section5

/-! # 6. The compact example -/
section Section6

/-- block sizes `L_j = 8 · 2^(8^j)` -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

abbrev Blocks (j : ℕ) := HL (Lseq j)

/-- weights `λ_j = 2^{-j}` -/
def lamSeq (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

/-- **Theorem 1.1(b)** -/
theorem theorem_1_1_b :
    ∃ T : lp Blocks 2 →L[ℂ] lp Blocks 2,
      IsBlockSum T (fun j => (lamSeq j : ℂ) • (AL (Lseq j) + Complex.I • BL (Lseq j))) ∧
      IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp Blocks 2 × K) →L[ℂ] WithLp 2 (lp Blocks 2 × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry

/-- Example 6.1 -/
def pA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0]
def pB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]

theorem example_6_1 : frameError pA pB = 2 := sorry

theorem example_6_1_corollary (lam : ℕ → ℝ) (hlam : ∃ C, ∀ j, |lam j| ≤ C)
    (T : lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2 →L[ℂ] lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2)
    (hT : IsBlockSum T (fun j => (lam j : ℂ) • (pA + Complex.I • pB))) :
    (Summable (fun j => lam j ^ 2) ↔ IsAlmostNormal T) ∧
    (Summable (fun j => lam j ^ 2) ↔ ∃ (K : Type) (_ : NormedAddCommGroup K)
      (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (S : K →L[ℂ] K)
      (M : WithLp 2 (lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2 × K) →L[ℂ]
        WithLp 2 (lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2 × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M)) := sorry

end Section6
end NormalDilation
