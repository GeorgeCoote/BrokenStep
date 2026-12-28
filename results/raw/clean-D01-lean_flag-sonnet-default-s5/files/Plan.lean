import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace lp
open ContinuousLinearMap TopologicalSpace
open scoped ComplexStarModule

noncomputable section
namespace NormalDilation

/-! ## 0. Schatten norms (not in Mathlib), defined basis-free via finite orthonormal families -/

section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` in `[0,∞]`; equals `∞` iff `X ∉ S₂`. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ (fun x : s => (x : E))),
    ENNReal.ofReal (∑ x ∈ s, ‖X x‖ ^ 2)

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞

/-- trace norm `‖X‖₁ ∈ [0,∞]` : sup of `∑ |⟪X uᵢ, vᵢ⟫|` over finite orthonormal families. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ENNReal.ofReal (∑ i, ‖⟪v i, X (u i)⟫_ℂ‖)

def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞
end Schatten

/-- almost normal: `[T*,T] ∈ S₁`. -/
def IsAlmostNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : Prop :=
  IsTraceClass (star T * T - T * star T)

/-- (1.1) -/
theorem commutator_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    star (A + Complex.I • B) * (A + Complex.I • B) - (A + Complex.I • B) * star (A + Complex.I • B)
      = (2 * Complex.I) • (A * B - B * A) := by sorry

/-! ## 1. Frame error (1.2) -/

section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval frame (finite family). -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the sums in (1.2) -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)

/-- frame error `d(A,B)` (1.2). Indexing frames by `Fin n` loses nothing. -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {c | ∃ (n : ℕ) (ψ : Fin n → H) (_ : IsParseval ψ) (x y : Fin n → ℝ), c = frameCost A B ψ x y}

variable [FiniteDimensional ℂ H]

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := by sorry
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := by sorry   -- (1.3)

/-! ## 2. Intertwiners -/

/-- the isometry `J u = (⟨u, ψ_ν⟩)_ν` of Lemma 2.1 (ii) -/
def frameIso {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun u := WithLp.toLp 2 (fun ν => ⟪ψ ν, u⟫_ℂ)
  map_add' := by sorry
  map_smul' := by sorry
  norm_map' := by sorry

/-- Lemma 2.1 (ii) -/
theorem lemma2_1_ii {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ) :
    let J := (frameIso ψ hψ).toContinuousLinearMap
    let C : EuclideanSpace ℂ (Fin n) →L[ℂ] _ := (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.diagonal (fun ν => (x ν : ℂ)))
    let D : EuclideanSpace ℂ (Fin n) →L[ℂ] _ := (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.diagonal (fun ν => (y ν : ℂ)))
    hsSq (C.comp J - J.comp A) + hsSq (D.comp J - J.comp B) = ENNReal.ofReal (frameCost A B ψ x y) := by sorry

/-- Lemma 2.1 (i) -/
theorem lemma2_1_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp A) +
      hsSq (D.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp B) := by sorry
end Frame

/-! ## 3. Block diagonal operators and the summability criterion -/

section Blocks
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

/-- bounded direct sum of operators on `H = ⨁ Hⱼ = lp H 2`. -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) {K : ℝ} (hK : 0 ≤ K) (hT : ∀ j, ‖T j‖ ≤ K) :
    lp H 2 →L[ℂ] lp H 2 := lp.mapCLM 2 T hK hT

/-- direct sum `T ⊕ S` on the Hilbert space `E ⊕ F = WithLp 2 (E × F)`. -/
def dsum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] E) (S : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

variable (A B : ∀ j, H j →L[ℂ] H j) {K : ℝ} (hK : 0 ≤ K) (hAB : ∀ j, ‖A j + Complex.I • B j‖ ≤ K)

/-- `T = ⨁ (Aⱼ + i Bⱼ)` -/
def T := blockDiag (fun j => A j + Complex.I • B j) hK hAB

/-- **Theorem 1.1(a), lower bound.** -/
theorem thm1_1a_lower (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [SeparableSpace F] (S : F →L[ℂ] F)
    (M : WithLp 2 (lp H 2 × F) →L[ℂ] WithLp 2 (lp H 2 × F)) [IsStarNormal M] :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (dsum (T A B hK hAB) S - M) := by sorry

/-- **Theorem 1.1(a), upper bound** (`2 ∑ d + δ`, any `δ>0`), with the additional properties. -/
theorem thm1_1a_upper (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (_ : SeparableSpace F) (S : F →L[ℂ] F)
      (M : WithLp 2 (lp H 2 × F) →L[ℂ] WithLp 2 (lp H 2 × F)) (_ : IsStarNormal M),
      hsSq (dsum (T A B hK hAB) S - M) ≤
          2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ
      ∧ (∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞ →
          IsAlmostNormal S ∧
          (IsCompactOperator (T A B hK hAB) → IsCompactOperator S ∧ IsCompactOperator M)) := by sorry

/-- the dichotomy in Theorem 1.1(a) -/
theorem thm1_1a_iff (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) :
    (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (_ : SeparableSpace F) (S : F →L[ℂ] F)
      (M : WithLp 2 (lp H 2 × F) →L[ℂ] WithLp 2 (lp H 2 × F)) (_ : IsStarNormal M),
        IsHS (dsum (T A B hK hAB) S - M)) ↔ Summable (fun j => frameError (A j) (B j)) := by sorry
end Blocks

/-- Key construction (3.4): from an isometry `J` and a normal `M₀` get `S`, `M`. -/
theorem dilation_from_intertwiner {E K0 : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [CompleteSpace K0]
    [SeparableSpace K0] (T : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] K0) (M₀ : K0 →L[ℂ] K0) [IsStarNormal M₀] :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (_ : SeparableSpace F) (S : F →L[ℂ] F)
      (M : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) (_ : IsStarNormal M),
      hsSq (dsum T S - M) ≤
        hsSq (M₀.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp T) +
        hsSq ((star M₀).comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp (star T)) := by sorry

/-! ## 4. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign function `s(p,q)` -/
def sgn (a : Torus L) : ℝ := if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L / 2 then -1 else 1

def Umat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn L b : ℂ) else 0
def Vmat : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Vmat L)
def AL : HL L →L[ℂ] HL L := ℜ (U L)
def BL : HL L →L[ℂ] HL L := ℜ (V L)

theorem U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := by sorry
theorem V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := by sorry

/-- Lemma 4.1 -/
theorem lemma4_1 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (U L * V L - V L * U L) = 8 ∧ traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := by sorry

/-- the loop `γ_r`: image in the torus of the boundary of `[-r, r+1]²`. -/
def loop (r : ℕ) : Finset (Torus L) :=
  ((Finset.Icc (-(r : ℤ)) (r + 1) ×ˢ Finset.Icc (-(r : ℤ)) (r + 1)).filter
    (fun a : ℤ × ℤ => a.1 = -r ∨ a.1 = r + 1 ∨ a.2 = -r ∨ a.2 = r + 1)).image
    (fun a => ((a.1 : ZMod L), (a.2 : ZMod L)))

def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

theorem card_loop (m : ℕ) (hL : L = 8 * m) (r : ℕ) (hr : r < m) : (loop L r).card = loopLen r := by sorry
theorem loops_disjoint (m : ℕ) (hL : L = 8 * m) (r s : ℕ) (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := by sorry

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` (4.2), diagonal in the standard basis. -/
def WL : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun a : Torus L =>
    ∑ r ∈ Finset.range (L / 8), if a ∈ loop L r then (4 : ℂ) / (loopLen r : ℂ) ^ 2 else 0)

/-- (4.3) -/
theorem trace_WL (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    Real.log (L / 4) / 2 ≤ (LinearMap.trace ℂ (HL L) (WL L).toLinearMap).re := by sorry

/-- Lemma 4.2 -/
theorem lemma4_2 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    (⟪WL L u, u⟫_ℂ).re ≤ ‖(U L - ζ • 1) u‖ ^ 2 + ‖(V L - η • 1) u‖ ^ 2 := by sorry
end Torus

/-! ## 5. Logarithmic growth -/

/-- Fourier coefficients of a function on the circle given as `f : ℂ → ℂ`. -/
def fcoef (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ θ in (0 : ℝ)..2 * Real.pi,
    f (Complex.exp (θ * Complex.I)) * Complex.exp (-(k * θ * Complex.I))

def Nf (f : ℂ → ℂ) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖fcoef f k‖

/-- the bump `f` of the proof. -/
structure Bump (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ⊤ f
  real : ∀ z, (f z).im = 0
  range : ∀ z, ‖z‖ = 1 → 0 ≤ (f z).re ∧ (f z).re ≤ 1
  supp : ∀ z, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0
  nonzero : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0

theorem exists_bump : ∃ f, Bump f := by sorry

/-- Standard facts not in Mathlib: smooth functions on the circle have `∑ |k||c_k| < ∞`
and `f(R) = ∑ c_k R^k` for unitary `R`. -/
axiom Nf_summable (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) :
    Summable (fun k : ℤ => |(k : ℝ)| * ‖fcoef f k‖) ∧ Summable (fun k : ℤ => ‖fcoef f k‖)

axiom cfc_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) (R : unitary (E →L[ℂ] E)) :
    HasSum (fun k : ℤ => fcoef f k • ((R ^ k : unitary (E →L[ℂ] E)) : E →L[ℂ] E))
      (cfc f (R : E →L[ℂ] E))

section Log
variable (L : ℕ) [NeZero L] (f : ℂ → ℂ)

/-- Step 1: a test operator `Y` gives a lower bound `d ≥ Tr Y`. -/
theorem frameError_ge_trace (Y : HL L →L[ℂ] HL L)
    (h : ∀ (u : HL L) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤
      ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ (HL L) Y.toLinearMap).re ≤ frameError (AL L) (BL L) := by sorry

def Fop : HL L →L[ℂ] HL L := cfc f (U L) * cfc f (V L)
def K1 : HL L →L[ℂ] HL L := AL L * cfc f (V L) - cfc f (V L) * AL L
def K2 : HL L →L[ℂ] HL L := (V L * cfc f (U L) - cfc f (U L) * V L) * cfc f (V L)
def YL : HL L →L[ℂ] HL L :=
  (1 / 32 : ℂ) • (star (Fop L f) * WL L * Fop L f) - star (K1 L f) * K1 L f
    - (1 / 16 : ℂ) • (star (K2 L f) * K2 L f)

theorem YL_test (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) (hf : Bump f) (u : HL L) (x y : ℝ) :
    (⟪YL L f u, u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2 := by sorry

/-- Step 2 -/
theorem commutator_cfc_le (hf : ContDiff ℝ ⊤ f) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (X R : E →L[ℂ] E)
    (hR : R ∈ unitary (E →L[ℂ] E)) :
    hsSq (X * cfc f R - cfc f R * X) ≤ ENNReal.ofReal (Nf f) ^ 2 * hsSq (X * R - R * X) := by sorry

theorem K_bounds (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) (hf : Bump f) :
    hsSq (K1 L f) ≤ ENNReal.ofReal (8 * Nf f ^ 2) ∧ hsSq (K2 L f) ≤ ENNReal.ofReal (8 * Nf f ^ 2) := by
  sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4` for large `L`; `g₀ = ĝ(0)`, `g = |f|²`. -/
theorem diag_FFstar (hf : Bump f) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ a : Torus L,
      (fcoef (fun z => ‖f z‖ ^ 2) 0).re ^ 2 / 4 ≤
        ‖(star (Fop L f)) (EuclideanSpace.single a (1 : ℂ))‖ ^ 2 := by sorry

/-- **Proposition 5.1** -/
theorem prop5_1 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := by sorry
end Log

/-! ## 6. The compact example -/

def lam (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))
def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by simp [Lj]⟩

/-- block `j` of the example is the block with parameter `j+1` (blocks indexed from `j ≥ 1`) -/
def Hj (j : ℕ) : Type := HL (Lj (j + 1))
instance : ∀ j, NormedAddCommGroup (Hj j) := fun j => inferInstanceAs (NormedAddCommGroup (HL _))
instance : ∀ j, InnerProductSpace ℂ (Hj j) := fun j => inferInstanceAs (InnerProductSpace ℂ (HL _))
instance : ∀ j, FiniteDimensional ℂ (Hj j) := fun j => inferInstanceAs (FiniteDimensional ℂ (HL _))

def A₀ (j : ℕ) : Hj j →L[ℂ] Hj j := (lam (j + 1) : ℂ) • AL (Lj (j + 1))
def B₀ (j : ℕ) : Hj j →L[ℂ] Hj j := (lam (j + 1) : ℂ) • BL (Lj (j + 1))

/-- **Theorem 1.1(b)** for `T = ⨁ λ_j (A_{L_j} + i B_{L_j})`. -/
theorem thm1_1b :
    ∃ (K : ℝ) (hK : 0 ≤ K) (hAB : ∀ j, ‖A₀ j + Complex.I • B₀ j‖ ≤ K),
      IsCompactOperator (T A₀ B₀ hK hAB) ∧ IsAlmostNormal (T A₀ B₀ hK hAB) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (S : F →L[ℂ] F) (M : WithLp 2 (lp Hj 2 × F) →L[ℂ] WithLp 2 (lp Hj 2 × F)) [IsStarNormal M],
        ¬ IsHS (dsum (T A₀ B₀ hK hAB) S - M) := by sorry

/-- Example 6.1 -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example6_1 :
    frameError (Matrix.toEuclideanCLM (𝕜 := ℂ) σx)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) σz) = 2 := by sorry

end NormalDilation
