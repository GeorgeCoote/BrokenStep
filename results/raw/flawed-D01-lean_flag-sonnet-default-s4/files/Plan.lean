import Mathlib
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators
open Complex
open scoped Classical

namespace Voiculescu

/-! ## 0. Schatten classes (not in Mathlib) -/

section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- squared Hilbert–Schmidt norm, as sup over finite orthonormal families (basis free). -/
noncomputable def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ e ∈ s.attach, ENNReal.ofReal (‖X e‖ ^ 2)

/-- trace norm as sup of |∑⟨X eᵢ, fᵢ⟩| over finite orthonormal systems (eᵢ),(fᵢ). -/
noncomputable def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal ‖∑ i, ⟪f i, X (e i)⟫_ℂ‖

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞
end Schatten

/-! ## 1. Frame error -/

section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame (inner product is conjugate-linear in the FIRST slot in Mathlib, so
`⟪ψ ν, u⟫` is the paper's `⟨u, ψ_ν⟩` up to conjugation). -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- the sum in (1.2) -/
noncomputable def frameCost {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error d(A,B), (1.2) -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
lemma frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry   -- (1.3)
end Frames

/-! ## 2. Lemma 2.1 -/

/-- STANDARD (spectral theorem; not in Mathlib for general normal operators):
a normal operator is a norm limit of finite-spectrum normal operators `∑ z_k E_k`. -/
axiom normal_approx_finite_spectrum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : K →L[ℂ] K) (hM : IsStarNormal M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (E : Fin n → (K →L[ℂ] K)) (z : Fin n → ℂ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧ (∀ k l, k ≠ l → E k * E l = 0) ∧
      (∑ k, E k = 1) ∧ ‖M - ∑ k, z k • E k‖ ≤ δ

section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1 (i) -/
theorem lemma21_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry
end Lemma21

/-! ## 3. Theorem 1.1(a) -/

section PartA
variable {ι : Type} [DecidableEq ι]
  (H : ι → Type) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

/-- `T` on `ℓ²(⊕ H j)` is the block diagonal operator `⊕ T j`. -/
def IsBlockDiag (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) : Prop :=
  ∀ j (u : H j), T (lp.single 2 j u) = lp.single 2 j (Tj j u)

/-- existence of the block diagonal operator for uniformly bounded blocks -/
theorem exists_blockDiag (Tj : ∀ j, H j →L[ℂ] H j) (h : ∃ c, ∀ j, ‖Tj j‖ ≤ c) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockDiag H T Tj := sorry

/-- `T ⊕ S` on `H ⊕ K = WithLp 2 (H × K)` -/
noncomputable def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- the quantity `‖T ⊕ S − M‖₂²` -/
noncomputable def dist2 {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) : ℝ≥0∞ :=
  hsSq (dsum T S - M)

/-- **Theorem 1.1(a)**, quantitative form (1.4). `K` ranges over (universe-0) Hilbert spaces;
a separability hypothesis may be added, it changes nothing. -/
theorem theorem11a_lower (Aj Bj : ∀ j, H j →L[ℂ] H j)
    (hA : ∀ j, IsSelfAdjoint (Aj j)) (hB : ∀ j, IsSelfAdjoint (Bj j))
    (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag H T (fun j => (Aj j) + Complex.I • (Bj j)))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K))
    (hM : IsStarNormal M) :
    ∑' j, ENNReal.ofReal (frameError (Aj j) (Bj j)) ≤ dist2 T S M := sorry   -- ℝ≥0∞ tsum: no summability needed

theorem theorem11a_upper (Aj Bj : ∀ j, H j →L[ℂ] H j)
    (hA : ∀ j, IsSelfAdjoint (Aj j)) (hB : ∀ j, IsSelfAdjoint (Bj j))
    (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag H T (fun j => (Aj j) + Complex.I • (Bj j)))
    (hsum : Summable fun j => frameError (Aj j) (Bj j)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ dist2 T S M ≤ ENNReal.ofReal (2 * ∑' j, frameError (Aj j) (Bj j))
      ∧ IsTraceClass (star S * S - S * star S)            -- S almost normal
      ∧ (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
end PartA

/-! ## 4. Signed shifts on the torus -/

section Torus
variable (m : ℕ) [NeZero m]
abbrev L := 8 * m
abbrev Tor := ZMod (8 * m) × ZMod (8 * m)
abbrev HL := EuclideanSpace ℂ (Tor m)

/-- sign function s(p,q) -/
noncomputable def sgn (a : Tor m) : ℤ := if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ 4 * m then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a matrix, then as an operator. -/
noncomputable def Umat : Matrix (Tor m) (Tor m) ℂ :=
  Matrix.of fun a b => if a = b + (1, 0) then (sgn m b : ℂ) else 0
noncomputable def Vmat : Matrix (Tor m) (Tor m) ℂ :=
  Matrix.of fun a b => if a = b + (0, 1) then 1 else 0
noncomputable def U : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat m)
noncomputable def V : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (𝕜 := ℂ) (Vmat m)
/-- A_L = Re U, B_L = Re V -/
noncomputable def AL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (U m + star (U m))
noncomputable def BL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (V m + star (V m))

lemma U_unitary : U m ∈ unitary (HL m →L[ℂ] HL m) := sorry
lemma V_unitary : V m ∈ unitary (HL m →L[ℂ] HL m) := sorry
lemma AL_selfAdjoint : IsSelfAdjoint (AL m) := sorry
lemma BL_selfAdjoint : IsSelfAdjoint (BL m) := sorry

/-- Lemma 4.1 -/
lemma lemma41_hs : hsSq (U m * V m - V m * U m) = 8 := sorry
lemma lemma41_tr : traceNorm (AL m * BL m - BL m * AL m) ≤ 4 := sorry

/-- lattice boundary of the square `[-r, r+1]²`, mapped to the torus -/
noncomputable def gamma (r : ℕ) : Finset (Tor m) :=
  Finset.univ.filter fun a => ∃ i j : ℤ, ((i : ZMod (8*m)), (j : ZMod (8*m))) = a ∧
    -(r:ℤ) ≤ i ∧ i ≤ r + 1 ∧ -(r:ℤ) ≤ j ∧ j ≤ r + 1 ∧
    (i = -(r:ℤ) ∨ i = r + 1 ∨ j = -(r:ℤ) ∨ j = r + 1)

lemma gamma_card (r : ℕ) (hr : r < m) : (gamma m r).card = 4 * (2 * r + 1) := sorry
lemma gamma_disjoint {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (gamma m r) (gamma m r') := sorry

/-- diagonal weights of `W_L` (4.2) -/
noncomputable def wt (a : Tor m) : ℝ :=
  ∑ r ∈ Finset.range m, if a ∈ gamma m r then 4 / ((4 * (2 * r + 1) : ℕ) : ℝ) ^ 2 else 0
noncomputable def WL : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun a => (wt m a : ℂ))

lemma trace_WL : (1/2) * Real.log (2 * m + 1) ≤ ∑ a, wt m a := sorry   -- (4.3)

/-- Lemma 4.2 (key geometric estimate: a loop enclosing one "defect" has holonomy −1) -/
lemma lemma42 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (⟪WL m u, u⟫_ℂ).re ≤ ‖U m u - ζ • u‖ ^ 2 + ‖V m u - η • u‖ ^ 2 := sorry

/-! ## 5. Logarithmic growth -/

/-- Proposition 5.1 -/
theorem prop51 : ∃ c > (0:ℝ), ∃ C₀ : ℝ, ∀ m : ℕ, ∀ _ : NeZero m,
    c * Real.log (8 * m) - C₀ ≤ frameError (AL m) (BL m) := sorry

/-- Step 1: test operator criterion -/
lemma test_operator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤ ‖A u - (x:ℂ) • u‖ ^ 2 + ‖B u - (y:ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H Y).re ≤ frameError A B := sorry

/-- Step 2: commutator with a smooth function of a unitary (Nf = ∑ |k||c_k|) -/
lemma comm_cfc_hs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (X R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) (f : ℂ → ℂ) (c : ℤ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) (hc : Summable fun k : ℤ => |(k:ℝ)| * ‖c k‖) :
    hsSq (X * cfc f R - cfc f R * X) ≤
      ENNReal.ofReal ((∑' k : ℤ, |(k:ℝ)| * ‖c k‖) ^ 2) * hsSq (X * R - R * X) := sorry

/-! ## 6. Theorem 1.1(b) -/

theorem theorem11b : ∃ (H : ℕ → Type) (_ : ∀ j, NormedAddCommGroup (H j))
    (_ : ∀ j, InnerProductSpace ℂ (H j)) (_ : ∀ j, FiniteDimensional ℂ (H j))
    (T : lp H 2 →L[ℂ] lp H 2), IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
    ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry

end Torus
end Voiculescu
