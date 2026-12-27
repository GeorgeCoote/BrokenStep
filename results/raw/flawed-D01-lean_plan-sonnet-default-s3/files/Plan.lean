import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ### 1. Basic definitions -/

section Defs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Squared Hilbert–Schmidt norm in `[0,∞]` of `T : E → F`, basis-free: sup over finite
orthonormal families in `E`. (Mathlib has no Hilbert–Schmidt class.) -/
def hsSq (T : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, (‖T v‖₊ : ℝ≥0∞) ^ 2

/-- Trace norm in `[0,∞]`: sup of `Re ∑ ⟨T e_i, f_i⟩` over finite orthonormal families. -/
def traceNorm (T : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e) (f : Fin n → E) (_ : Orthonormal ℂ f),
    ENNReal.ofReal (∑ i, (⟪f i, T (e i)⟫_ℂ).re)

def IsTraceClass (T : E →L[ℂ] E) : Prop := traceNorm T < ∞

/-- Normal operator. -/
abbrev IsNormalOp [CompleteSpace E] (M : E →L[ℂ] E) : Prop := IsStarNormal M

end Defs

/-- Parseval frame `(ψ ν)_{ν<n}` in a finite-dimensional `H`. -/
def IsParseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The set of values of the sum in (1.2). -/
def frameValues {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : Set ℝ :=
  {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)}

/-- Frame error `d(A,B)` (1.2). -/
def frameError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : ℝ := sInf (frameValues A B)

/-- `Re T`, `Im T` as operators. -/
def reOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : H →L[ℂ] H := (1/2 : ℂ) • (T + ContinuousLinearMap.adjoint T)
def imOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : H →L[ℂ] H := (1/(2*I) : ℂ) • (T - ContinuousLinearMap.adjoint T)

/-! ### 2. Block diagonal operators and direct sums -/

section Blocks
variable {ι : Type} (H : ι → Type) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]

/-- `⊕ Hⱼ` as the Hilbert direct sum. -/
abbrev HSum := lp H 2

/-- The block diagonal operator `⊕ Tⱼ` (needs a uniform bound). -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (hT : ∃ C, ∀ j, ‖T j‖ ≤ C) : HSum H →L[ℂ] HSum H :=
  sorry -- `LinearMap.mkContinuous`, using `lp` API (`lp.single`, `Memℓp` for 2).

/-- Inclusion of block j (isometry). -/
def blockIncl (j : ι) : H j →ₗᵢ[ℂ] HSum H := sorry -- or via `lp.single`

end Blocks

/-- `T ⊕ S` on `E ⊕ K` (L² sum). -/
def dirSum {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : E →L[ℂ] E) (S : K →L[ℂ] K) : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K) :=
  sorry -- conjugate `ContinuousLinearMap.prodMap T S` by `WithLp.prodContinuousLinearEquiv`.

/-- The infimum in (1.4). -/
def dilationDist {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)] (T : HSum H →L[ℂ] HSum H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K) (M : WithLp 2 (HSum H × K) →L[ℂ] WithLp 2 (HSum H × K))
    (_ : IsNormalOp M), hsSq (dirSum T S - M)

/-! ### 3. Section 2: frame errors and intertwiners -/

section Lemma21
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Analysis map `J u = (⟨u,ψ_ν⟩)_ν` of a frame (an isometry iff Parseval). -/
def analysis {n : ℕ} (ψ : Fin n → H) : H →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun u := WithLp.toLp 2 fun ν => ⟪ψ ν, u⟫_ℂ
  map_add' := sorry
  map_smul' := sorry

/-- Lemma 2.1(ii). -/
theorem lemma21_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) (C D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hC : ∀ v ν, C v ν = x ν * v ν) (hD : ∀ v ν, D v ν = y ν * v ν) :
    (∀ u, ‖analysis ψ u‖ = ‖u‖) ∧
    hsSq (C ∘L (LinearMap.toContinuousLinearMap (analysis ψ)) -
          (LinearMap.toContinuousLinearMap (analysis ψ)) ∘L A) +
    hsSq (D ∘L (LinearMap.toContinuousLinearMap (analysis ψ)) -
          (LinearMap.toContinuousLinearMap (analysis ψ)) ∘L B) =
      ENNReal.ofReal (∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)) := by
  sorry

/-- Lemma 2.1(i). -/
theorem lemma21_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤ hsSq (C ∘L J - J ∘L A) + hsSq (D ∘L J - J ∘L B) := by
  sorry
-- Plan: (1) C,D finite-valued (orthogonal projections E_k): ψ_{k,l} = J* v_{k,l}.
-- (2) general case. Mathlib has no joint spectral measure; use `IsStarNormal (C + iD)` with the
--     continuous functional calculus and a continuous partition of unity φ_k on the spectrum
--     (diam supp ≤ δ), frame vectors √φ_k(M) J e_i; or approximate by finite-spectrum commuting pairs.
end Lemma21

/-! ### 4. Theorem 1.1(a) -/

section PartA
variable {ι : Type} {H : ι → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, FiniteDimensional ℂ (H j)]

/-- Lower bound: `∑ d(Aⱼ,Bⱼ) ≤ ‖T ⊕ S − M‖₂²` for every `S` and normal `M`. -/
theorem partA_lower (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hb : ∃ C, ∀ j, ‖A j + Complex.I • B j‖ ≤ C)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (HSum H × K) →L[ℂ] WithLp 2 (HSum H × K)) (hM : IsNormalOp M) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤
      hsSq (dirSum (blockDiag H (fun j => A j + Complex.I • B j) hb) S - M) := by
  sorry
-- Proof: M = C + iD, block inclusions J_j, `lemma21_i`, then ∑_j ‖E J_j‖₂² ≤ ‖E‖₂²
-- (orthogonal ranges), ‖Re E‖₂²+‖Im E‖₂² = ‖E‖₂² (via ‖E‖² = ‖Re E‖²+‖Im E‖² only if ≤; paper uses ≤).

/-- Upper bound with factor 2. -/
theorem partA_upper (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hb : ∃ C, ∀ j, ‖A j + Complex.I • B j‖ ≤ C) :
    dilationDist (blockDiag H (fun j => A j + Complex.I • B j) hb) ≤
      2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := by
  sorry
-- Proof: δ2^{-j}-optimal frames, `lemma21_ii` ⇒ Jⱼ,Cⱼ,Dⱼ; (3.2) bounds ⇒ M₀ = ⊕(Cⱼ+iDⱼ) bounded normal;
-- J = ⊕Jⱼ isometry, Q = 1 − JJ*, S = QM₀|_{QK₀}, W(u,v) = Ju+v unitary, M = W*M₀W;
-- block matrix (3.4); ‖T⊕S−M‖₂² ≤ ‖F+iG‖₂²+‖F−iG‖₂² = 2‖F‖₂²+2‖G‖₂².

theorem thm11a_extra (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (hb : ∃ C, ∀ j, ‖A j + Complex.I • B j‖ ≤ C)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (HSum H × K) →L[ℂ] WithLp 2 (HSum H × K)),
      IsNormalOp M ∧ hsSq (dirSum (blockDiag H _ hb) S - M) < ∞ ∧
      IsTraceClass (star S * S - S * star S) ∧
      (IsCompactOperator (blockDiag H _ hb) → IsCompactOperator S ∧ IsCompactOperator M) := by
  sorry

end PartA

/-! ### 5. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Tor := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Tor L)

def sgn (p q : ZMod L) : ℝ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

def Umat : Matrix (Tor L) (Tor L) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn L b.1 b.2 : ℂ) else 0
def Vmat : Matrix (Tor L) (Tor L) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ) (Vmat L)
def AL : HL L →L[ℂ] HL L := reOp (U L)
def BL : HL L →L[ℂ] HL L := reOp (V L)

theorem U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1. -/
theorem lemma41 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (U L * V L - V L * U L) = 8 ∧ traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := by
  sorry

open Classical in
/-- Loop `γ_r`: lattice boundary of `[-r, r+1]²` in the torus. -/
def loop (r : ℕ) : Finset (Tor L) :=
  Finset.univ.filter fun a : Tor L =>
    ∃ p q : ℤ, (p : ZMod L) = a.1 ∧ (q : ZMod L) = a.2 ∧
      -(r : ℤ) ≤ p ∧ p ≤ r + 1 ∧ -(r : ℤ) ≤ q ∧ q ≤ r + 1 ∧
      (p = -(r : ℤ) ∨ p = r + 1 ∨ q = -(r : ℤ) ∨ q = r + 1)

theorem loop_card (m r : ℕ) (hL : L = 8 * m) (hr : r < m) :
    (loop L r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (m r r' : ℕ) (hL : L = 8 * m) (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop L r) (loop L r') := sorry

/-- `W_L = ∑_r 4 ℓ_r⁻² P_r`. -/
def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Tor L) (𝕜 := ℂ)
    (Matrix.diagonal fun a => ((∑ r ∈ Finset.range m,
      if a ∈ loop L r then 4 / ((4 * (2 * (r : ℝ) + 1)) ^ 2) else 0 : ℝ) : ℂ))

/-- (4.3). -/
theorem trace_WL (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    (1 / 2) * Real.log (L / 4) ≤ (LinearMap.trace ℂ _ (WL L m).toLinearMap).re := sorry

/-- Lemma 4.2. -/
theorem lemma42 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (⟪WL L m u, u⟫_ℂ).re ≤ ‖U L u - ζ • u‖ ^ 2 + ‖V L u - η • u‖ ^ 2 := sorry
-- Proof: edge-sum identity (4.4); holonomy −1 on each loop ⇒ R^ℓ = −1 ⇒ 2‖v‖ ≤ ℓ‖(1−R)v‖.

end Torus

/-! ### 6. Logarithmic growth -/

/-- Proposition 5.1. -/
theorem prop51 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := by
  sorry
-- Steps: (1) test operator Y ⇒ d ≥ Tr Y (sum over frame, Parseval); (2) cfc-defined f(U), f(V) for a
-- fixed smooth bump f; F = f(U)f(V), Y_L as in (5.2), pointwise |(z−ζ)f(z)| ≤ 4|Re z − x|;
-- (3) ‖[X,f(R)]‖₂ ≤ N_f‖[X,R]‖₂ via Fourier series (Mathlib `fourierCoeff`, absolutely summable for smooth f);
-- (4) diag(FF*) ≥ g₀²/4 for L ≥ L₀.

/-! ### 7. Theorem 1.1(b) -/

def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

def Tex : HSum (fun j : ℕ => HL (Lseq (j+1))) →L[ℂ] HSum (fun j : ℕ => HL (Lseq (j+1))) :=
  blockDiag _ (fun j => ((1 / 2 : ℂ) ^ (j+1)) • (AL (Lseq (j+1)) + Complex.I • BL (Lseq (j+1))))
    ⟨2, sorry⟩

theorem Tex_compact : IsCompactOperator Tex := sorry
theorem Tex_almost_normal : IsTraceClass (star Tex * Tex - Tex * star Tex) := sorry

/-- Homogeneity (1.3). -/
theorem frameError_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B := sorry

/-- Theorem 1.1(b). -/
theorem thm11b : ∃ (T : HSum (fun j : ℕ => HL (Lseq (j+1))) →L[ℂ] HSum (fun j : ℕ => HL (Lseq (j+1)))),
    IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (HSum (fun j : ℕ => HL (Lseq (j+1))) × K) →L[ℂ]
        WithLp 2 (HSum (fun j : ℕ => HL (Lseq (j+1))) × K)),
      IsNormalOp M → hsSq (dirSum T S - M) = ⊤ := by
  sorry

end NormalDilation
