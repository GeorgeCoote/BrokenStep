import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ## 0. Hilbert–Schmidt / trace class (not in Mathlib) -/
section Schatten
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `‖X‖₂²` as an extended real: sup over finite orthonormal families. -/
def hsNormSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ (fun x : s => (x : H))), ∑ x ∈ s, (‖X x‖₊ ^ 2 : ℝ≥0∞)

def IsHS (X : H →L[ℂ] K) : Prop := hsNormSq X < ∞

/-- trace norm `‖X‖₁ = inf ‖Y‖₂‖Z‖₂` over factorisations `X = Y Z` (standard characterisation). -/
def traceNorm (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (Y : H →L[ℂ] H) (Z : H →L[ℂ] H) (_ : X = Y * Z), (hsNormSq Y * hsNormSq Z) ^ (1 / 2 : ℝ)

def IsTraceClass (X : H →L[ℂ] H) : Prop := traceNorm X < ∞

-- standard facts (Mathlib lacks them) to be proved or axiomatised as "standard":
axiom hsNormSq_adjoint (X : H →L[ℂ] K) : hsNormSq X.adjoint = hsNormSq X  -- needs CompleteSpace
end Schatten

/-! ## 1. Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the cost of one frame with labels (1.2) -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error `d(A,B)` (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
/-- (1.3) -/
lemma frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- Lemma 2.1 (i) : intertwiner bound. -/
lemma frameError_le_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) (A_sa : IsSelfAdjoint A) (B_sa : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Lemma 2.1 (ii) : frame ↦ isometry into `ℂⁿ` with diagonal `C, D`. -/
lemma frame_to_isometry (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪u, ψ ν⟫_ℂ) ∧
      hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
          ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
          ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y) := sorry
end Frame

/-! ## 2. Block diagonal operators and Theorem 1.1(a) -/
section PartA
variable {ι : Type} (E : ι → Type) [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]

/-- `T` acts as the direct sum of the `Tj` on `ℓ²-⨁ Eⱼ`. -/
def IsBlockDiag (T : lp E 2 →L[ℂ] lp E 2) (Tj : ∀ j, E j →L[ℂ] E j) : Prop :=
  ∀ (x : lp E 2) j, (T x) j = Tj j (x j)

/-- `T ⊕ S` on `H ⊕ K` (L²-sum). -/
def dirSum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- Theorem 1.1(a), lower bound `∑ d ≤ ‖T⊕S−M‖₂²`, for all `K,S,M`. -/
theorem partA_lower
    (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp E 2 →L[ℂ] lp E 2) (hT : IsBlockDiag E T fun j => A j + Complex.I • B j)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
    (hM : IsStarNormal M) :
    (∑' j, ENNReal.ofReal (frameError (A j) (B j))) ≤ hsNormSq (dirSum T S - M) := sorry

/-- Theorem 1.1(a), upper bound with factor 2 (the `δ` form of the inf). Also gives the extras. -/
theorem partA_upper
    (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp E 2 →L[ℂ] lp E 2) (hT : IsBlockDiag E T fun j => A j + Complex.I • B j)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
      IsStarNormal M ∧
      hsNormSq (dirSum T S - M) ≤ 2 * (∑' j, ENNReal.ofReal (frameError (A j) (B j))) + ENNReal.ofReal δ
      ∧ IsTraceClass (⁅S.adjoint, S⁆)
      ∧ (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
-- The ∃-form (T⊕S−M ∈ S₂ ↔ ∑ d < ∞) follows from these two.
end PartA

/-! ## 3. Signed shifts -/
section Torus
attribute [local instance] Classical.propDecidable
variable (L : ℕ) [NeZero L]
abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

/-- sign `s(p,q)` -/
def sgn (p q : ZMod L) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

def Umat : Matrix (Tor L) (Tor L) ℂ := fun a b => if a = (b.1 + 1, b.2) then sgn L b.1 b.2 else 0
def Vmat : Matrix (Tor L) (Tor L) ℂ := fun a b => if a = (b.1, b.2 + 1) then 1 else 0
def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Vmat L)
/-- `A_L = Re U`, `B_L = Re V`. -/
def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (U L + (U L).adjoint)
def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (V L + (V L).adjoint)

lemma U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (for `L = 8m`). -/
lemma lemma41 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsNormSq (U L * V L - V L * U L) = 8 ∧ traceNorm (⁅AL L, BL L⁆) ≤ 4 := sorry

/-- loop `γ_r` : boundary of the lattice square `[-r, r+1]²`. -/
def loop (r : ℕ) : Finset (Tor L) :=
  Finset.univ.filter fun a => ∃ p q : ℤ, a = ((p : ZMod L), (q : ZMod L)) ∧
    -(r : ℤ) ≤ p ∧ p ≤ r + 1 ∧ -(r : ℤ) ≤ q ∧ q ≤ r + 1 ∧
    (p = -(r : ℤ) ∨ p = r + 1 ∨ q = -(r : ℤ) ∨ q = r + 1)

lemma loop_card (m : ℕ) (hL : L = 8 * m) (r : ℕ) (hr : r < m) : (loop L r).card = 4 * (2 * r + 1) := sorry
lemma loop_disjoint (m : ℕ) (hL : L = 8 * m) {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- `W_L = ∑ 4 ℓ_r⁻² P_r` as a diagonal operator -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) <| Matrix.diagonal fun a =>
    ∑ r ∈ Finset.range m, if a ∈ loop L r then (4 : ℂ) / (4 * (2 * r + 1)) ^ 2 else 0

lemma trace_WL (m : ℕ) (hL : L = 8 * m) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * Real.log (L / 4) ≤ (LinearMap.trace ℂ _ (WL L m : HL L →ₗ[ℂ] HL L)).re := sorry

/-- Lemma 4.2 (key: holonomy `-1` of every loop). -/
lemma lemma42 (m : ℕ) (hL : L = 8 * m) (hm : 1 ≤ m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    (⟪WL L m u, u⟫_ℂ).re ≤ ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := sorry

/-! ## 4. Logarithmic growth -/

/-- test function `f` of Step 1 -/
lemma exists_test_function : ∃ f : ℂ → ℂ, ContDiff ℝ ⊤ f ∧
    (∀ z, (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1) ∧
    (∀ z, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im) ∧ ∃ z, ‖z‖ = 1 ∧ f z ≠ 0 := sorry

/-- Step 1: `Y_L = (1/32)F*W F − K₁*K₁ − (1/16)K₂*K₂` satisfies (5.1). -/
def Fop (f : ℂ → ℂ) : HL L →L[ℂ] HL L := cfc f (U L) * cfc f (V L)
def K1 (f : ℂ → ℂ) : HL L →L[ℂ] HL L := ⁅AL L, cfc f (V L)⁆
def K2 (f : ℂ → ℂ) : HL L →L[ℂ] HL L := ⁅V L, cfc f (U L)⁆ * cfc f (V L)
def YL (f : ℂ → ℂ) (m : ℕ) : HL L →L[ℂ] HL L :=
  (1/32 : ℂ) • ((Fop L f).adjoint * WL L m * Fop L f) - (K1 L f).adjoint * K1 L f
    - (1/16 : ℂ) • ((K2 L f).adjoint * K2 L f)

lemma step1 (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) (hf0 : ∀ z, (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1)
    (hf1 : ∀ z, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im) (m : ℕ) (hL : L = 8 * m) (hm : 1 ≤ m)
    (x y : ℝ) (u : HL L) :
    (⟪YL L f m u, u⟫_ℂ).re ≤ ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2 := sorry

/-- Step 1 (end): a self-adjoint `Y` with (5.1) is a lower bound by its trace. -/
lemma frameError_ge_trace (Y : HL L →L[ℂ] HL L)
    (hY : ∀ (u : HL L) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤ ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ _ (Y : HL L →ₗ[ℂ] HL L)).re ≤ frameError (AL L) (BL L) := sorry

/-- Step 2: `‖[X,f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`, `N_f = ∑ |k||c_k|`, `f = ∑ c_k z^k`. -/
lemma step2 {n : Type} [Fintype n] [DecidableEq n] (c : ℤ → ℂ)
    (hc : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    (R : unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (X : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    let fR := ∑' k : ℤ, c k • (((R ^ k : unitary _)) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    hsNormSq (X * fR - fR * X) ≤
      ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2 * hsNormSq (X * ((R : unitary _) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - ((R : unitary _) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) * X) := sorry

/-- Step 3: `‖F* e_a‖² ≥ g₀²/4` for `L ≥ L₀`. -/
lemma step3 (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) :
    ∃ g0 : ℝ, 0 < g0 ∧ ∃ L0 : ℕ, ∀ L : ℕ, [NeZero L] → L0 ≤ L → ∀ a : Tor L,
      g0 ^ 2 / 4 ≤ ‖(Fop L f).adjoint (EuclideanSpace.single a 1)‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop51 : ∃ c > (0 : ℝ), ∃ C0 : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C0 ≤ frameError (AL L) (BL L) := sorry

/-! ## 5. Theorem 1.1(b) -/
theorem partB :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsTraceClass (⁅T.adjoint, T⁆) ∧
      ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)), IsStarNormal M →
        ¬ IsHS (dirSum T S - M) := sorry
end Torus
end NormalDilation
