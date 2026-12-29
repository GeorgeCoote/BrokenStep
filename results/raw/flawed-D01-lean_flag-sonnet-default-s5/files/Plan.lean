import Mathlib
open scoped ComplexConjugate InnerProductSpace ENNReal
open Module

noncomputable section
namespace NormalDilation

/-! ### Hilbert–Schmidt / trace class (not in Mathlib) -/
section Schatten
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `‖T‖₂²` ∈ [0,∞], basis free: sup over finite orthonormal families. -/
def hsNormSq (T : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ ((↑) : s → H)), ∑ v ∈ s, (‖T v‖₊ : ℝ≥0∞) ^ 2

def IsHS (T : H →L[ℂ] K) : Prop := hsNormSq T < ∞

/-- trace norm `‖T‖₁ = sup |∑ ⟪T e_i, f_i⟫|` over finite orthonormal families (e_i),(f_i)
  of the same cardinality; here via a Finset index. -/
def traceNorm (T : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e) (f : Fin n → K) (_ : Orthonormal ℂ f),
    ENNReal.ofReal ‖∑ i, ⟪f i, T (e i)⟫_ℂ‖

def IsTraceClass (T : H →L[ℂ] K) : Prop := traceNorm T < ∞

/-- almost normal -/
def IsAlmostNormal (T : H →L[ℂ] H) : Prop :=
  IsTraceClass (star T * T - T * star T)

/-- normal -/
def IsNormal' (M : H →L[ℂ] H) : Prop := star M * M = M * star M

/-- `T ⊕ S` on `H ⊕₂ K`. -/
def dsum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

end Schatten

/-! ### Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the quantity minimised in (1.2) -/
def frameCost (A B : H →ₗ[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error `d(A,B)` (1.2) -/
def frameError (A B : H →ₗ[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
    IsParsevalFrame ψ ∧ r = frameCost A B ψ x y}

lemma frameError_nonneg (A B : H →ₗ[ℂ] H) : 0 ≤ frameError A B := by
  sorry

/-- (1.3) -/
lemma frameError_smul (A B : H →ₗ[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := by
  sorry

/-- Clamping labels does not increase the cost (used to repair (3.2)). -/
lemma frameCost_clamp (A B : H →ₗ[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) (a b : ℝ) (ha : ∀ v, ‖A v‖ ≤ a * ‖v‖)
    (hb : ∀ v, ‖B v‖ ≤ b * ‖v‖) :
    frameCost A B ψ (fun ν => max (-a) (min a (x ν))) (fun ν => max (-b) (min b (y ν)))
      ≤ frameCost A B ψ x y := by
  sorry

/-! ### Lemma 2.1 -/
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1(i).  `C D` commuting self-adjoint, `J` isometry. HS norm² as `ℝ≥0∞`. -/
lemma lemma21_i (A B : H →ₗ[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L
          (LinearMap.toContinuousLinearMap A)) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L
          (LinearMap.toContinuousLinearMap B)) := by
  sorry

/-- Lemma 2.1(ii): `J u = (⟪u,ψ_ν⟫)_ν` is an isometry and the costs agree
(`C = diag x`, `D = diag y`). -/
lemma lemma21_ii (A B : H →ₗ[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n), (∀ u ν, J u ν = ⟪u, ψ ν⟫_ℂ) ∧
      ENNReal.ofReal (frameCost A B ψ x y) =
      hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
          ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap A) +
      hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
          ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap B) := by
  sorry

end Frame

/-! ### Theorem 1.1(a) -/
section PartA
variable {ι : Type} [DecidableEq ι] (Hj : ι → Type) [∀ j, NormedAddCommGroup (Hj j)]
  [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, FiniteDimensional ℂ (Hj j)]

/-- `T` is the block diagonal operator `⊕ (A j + i B j)` on `ℓ²(Hj)`. -/
def IsBlockDiag (T : lp Hj 2 →L[ℂ] lp Hj 2) (A B : ∀ j, Hj j →ₗ[ℂ] Hj j) : Prop :=
  ∀ j (u : Hj j), T (lp.single 2 j u) = lp.single 2 j (A j u + Complex.I • B j u)

/-- the set of `‖T ⊕ S - M‖₂²` -/
def dilationDist (T : lp Hj 2 →L[ℂ] lp Hj 2) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : TopologicalSpace.SeparableSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K))
    (_ : IsNormal' M), hsNormSq (dsum T S - M)

theorem theoremA_bounds (A B : ∀ j, Hj j →ₗ[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp Hj 2 →L[ℂ] lp Hj 2) (hT : IsBlockDiag Hj T A B) :
    ENNReal.ofReal (∑' j, frameError (A j) (B j)) ≤ dilationDist Hj T ∧
    dilationDist Hj T ≤ 2 * ENNReal.ofReal (∑' j, frameError (A j) (B j)) := by
  sorry

theorem theoremA_extra (A B : ∀ j, Hj j →ₗ[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp Hj 2 →L[ℂ] lp Hj 2) (hT : IsBlockDiag Hj T A B)
    (hsum : Summable fun j => frameError (A j) (B j)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K)),
      IsNormal' M ∧ IsHS (dsum T S - M) ∧ IsAlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := by
  sorry

end PartA

/-! ### Signed shifts on the torus -/
section Torus
abbrev L (m : ℕ) : ℕ := 8 * m
instance (m : ℕ) [NeZero m] : NeZero (L m) := ⟨by simp [L, NeZero.ne m]⟩
variable (m : ℕ) [NeZero m]
abbrev Tor (m : ℕ) [NeZero m] := ZMod (L m) × ZMod (L m)
abbrev HL (m : ℕ) [NeZero m] := EuclideanSpace ℂ (Tor m)

/-- the sign `s(p,q)`; residues represented in `0..L-1` -/
def sgn (m : ℕ) [NeZero m] (p q : ZMod (L m)) : ℝ :=
  if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L m / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a linear map, defined on coordinates. -/
def Umat (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m := sorry   -- (U u)(p+1,q) = s(p,q) u(p,q)
def Vmat (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m := sorry   -- (V u)(p,q+1) = u(p,q)

def AL (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Umat m + star (Umat m))
def BL (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Vmat m + star (Vmat m))

lemma U_unitary (m : ℕ) [NeZero m] (hm : 1 ≤ m) : Umat m ∈ unitary (HL m →L[ℂ] HL m) := sorry

/-- Lemma 4.1 -/
lemma lemma41 (m : ℕ) [NeZero m] (hm : 1 ≤ m) :
    hsNormSq ((Umat m * Vmat m - Vmat m * Umat m)) = 8 ∧
    traceNorm ((AL m * BL m - BL m * AL m)) ≤ 4 := sorry

/-- the boundary loop γ_r (as a Finset of the torus), `0 ≤ r < m`: image of the lattice
boundary of `[-r, r+1]²` -/
def loop (m r : ℕ) [NeZero m] : Finset (Tor m) :=
  ((Finset.Icc (-(r:ℤ)) (r+1) ×ˢ Finset.Icc (-(r:ℤ)) (r+1)).filter
    (fun pq : ℤ × ℤ => pq.1 = -(r:ℤ) ∨ pq.1 = r+1 ∨ pq.2 = -(r:ℤ) ∨ pq.2 = r+1)).image
    (fun pq : ℤ × ℤ => (((pq.1 : ℤ) : ZMod (L m)), ((pq.2 : ℤ) : ZMod (L m))))

lemma loop_card (m r : ℕ) [NeZero m] (hr : r < m) : (loop m r).card = 4 * (2 * r + 1) := sorry
lemma loop_disjoint (m r s : ℕ) [NeZero m] (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop m r) (loop m s) := sorry

/-- `W_L = ∑ 4 ℓ_r⁻² P_r` as a diagonal operator -/
def WL (m : ℕ) [NeZero m] : HL m →L[ℂ] HL m :=
  ∑ r ∈ Finset.range m, ((4 : ℂ) / ((4 * (2 * r + 1)) ^ 2 : ℕ)) •
    (Submodule.span ℂ (Set.range fun v : loop m r => EuclideanSpace.single (v : Tor m) (1 : ℂ))).starProjection

/-- `Tr W_L = ∑ 1/(2r+1) ≥ ½ log(L/4)` -/
lemma trace_WL (m : ℕ) [NeZero m] (hm : 1 ≤ m) :
    Real.log (L m / 4) / 2 ≤ ∑ r ∈ Finset.range m, (1 : ℝ) / (2 * r + 1) := sorry

/-- Lemma 4.2 -/
lemma lemma42 (m : ℕ) [NeZero m] (hm : 1 ≤ m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    RCLike.re ⟪WL m u, u⟫_ℂ ≤
      ‖Umat m u - ζ • u‖ ^ 2 + ‖Vmat m u - η • u‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop51 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (L m) - C₀ ≤ frameError (AL m).toLinearMap (BL m).toLinearMap := sorry

end Torus

/-! ### Theorem 1.1(b) -/
theorem theoremB :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsNormal' M → ¬ IsHS (dsum T S - M) := sorry

end NormalDilation
