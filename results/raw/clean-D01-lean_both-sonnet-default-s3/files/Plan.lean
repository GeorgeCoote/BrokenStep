import Mathlib
open scoped ComplexConjugate InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Voiculescu

/-! ## §0  Hilbert–Schmidt / trace class (absent from Mathlib) -/
section Ideals
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- `‖X‖₂²` in `[0,∞]`, basis-free: sup over finite orthonormal families. -/
noncomputable def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ (Subtype.val : s → H)),
    ∑ x ∈ s, ENNReal.ofReal (‖X x‖ ^ 2)

/-- `‖X‖₁ ∈ [0,∞]`: sup of `∑ |⟨X eᵢ, fᵢ⟩|` over finite orthonormal families. -/
noncomputable def traceNorm (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal (∑ i, ‖⟪f i, X (e i)⟫_ℂ‖)

def IsHS (X : H →L[ℂ] K) : Prop := hsSq X < ∞
def IsTraceClass (X : H →L[ℂ] K) : Prop := traceNorm X < ∞

/-- finite Parseval frame -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- frame error `d(A,B)` (1.2). -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)}

/-! Standard facts on S₂, S₁ (not in Mathlib); axioms (textbook). -/
axiom hsSq_add_le (X Y : H →L[ℂ] K) :
  hsSq (X + Y) ≤ (1 + ENNReal.ofReal 1) * (hsSq X + hsSq Y)   -- crude form; (a+b)²≤2a²+2b²
axiom hsSq_adjoint [CompleteSpace H] [CompleteSpace K] (X : H →L[ℂ] K) :
  hsSq (adjoint X) = hsSq X
axiom hsSq_comp_le {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (X : H →L[ℂ] K) (Y : K →L[ℂ] L) : hsSq (Y.comp X) ≤ ENNReal.ofReal (‖Y‖ ^ 2) * hsSq X
axiom isTraceClass_comp {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (X : H →L[ℂ] K) (Y : K →L[ℂ] L) (hX : IsHS X) (hY : IsHS Y) : IsTraceClass (Y.comp X)
/-- orthogonal ranges: `∑ ‖X Jᵢ‖₂² ≤ ‖X‖₂²` -/
axiom hsSq_tsum_orth_le {ι : Type*} (X : H →L[ℂ] K) {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  (J : ∀ i, E i →L[ℂ] H) (hJ : ∀ i, Isometry (J i))
  (horth : ∀ i j, i ≠ j → ∀ u v, ⟪J i u, J j v⟫_ℂ = 0) :
  ∑' i, hsSq (X.comp (J i)) ≤ hsSq X
/-- Pythagoras for a projection -/
axiom hsSq_split [CompleteSpace K] (P : K →L[ℂ] K) (hP : IsStarProjection P) (X : H →L[ℂ] K) :
  hsSq X = hsSq (P.comp X) + hsSq ((1 - P).comp X)
end Ideals

/-! ## Block sums and direct sums, characterised by their action -/
def IsBlockDiag {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (T : lp E 2 →L[ℂ] lp E 2) (Tj : ∀ i, E i →L[ℂ] E i) : Prop :=
  ∀ i (x : E i), T (lp.single 2 i x) = lp.single 2 i (Tj i x)

def IsDSum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (X : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (T : H →L[ℂ] H) (S : K →L[ℂ] K) : Prop :=
  ∀ h k, X (WithLp.toLp 2 (h, k)) = WithLp.toLp 2 (T h, S k)

/-- `inf_{S,M} ‖T ⊕ S - M‖₂²` -/
noncomputable def dilDist {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (X : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K))
    (_ : IsDSum X T S) (_ : IsStarNormal M), hsSq (X - M)

/-! ## §2  Lemma 2.1 -/
section Sec2
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem frameError_le_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp A) +
      hsSq (D.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp B) := sorry

noncomputable def diagCLM {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))

theorem frame_operator_identity {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      hsSq ((diagCLM x).comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp A) +
      hsSq ((diagCLM y).comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp B)
      = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)) := sorry
end Sec2

/-- Joint spectral theorem, in the form used for the general case of Lemma 2.1(i). -/
axiom commuting_selfadjoint_approx {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsStarProjection (E k)) ∧ (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-! ## §3  Theorem 1.1(a) -/
section Sec3
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
  [∀ j, FiniteDimensional ℂ (E j)]

theorem lower_bound (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockDiag T fun j => A j + Complex.I • B j) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilDist T := sorry

theorem upper_bound (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockDiag T fun j => A j + Complex.I • B j)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (X M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K)),
      IsDSum X T S ∧ IsStarNormal M ∧
      hsSq (X - M) ≤ 2 * (∑' j, ENNReal.ofReal (frameError (A j) (B j))) + 2 * ENNReal.ofReal δ ∧
      IsTraceClass (⁅star S, S⁆) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

theorem theorem_1_1_a (A B : ∀ j, E j →L[ℂ] E j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp E 2 →L[ℂ] lp E 2)
    (hT : IsBlockDiag T fun j => A j + Complex.I • B j) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilDist T ∧
    dilDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry
end Sec3

/-! ## §4  Signed shifts on a torus -/
section Torus
abbrev L (m : ℕ) : ℕ := 8 * m
abbrev Torus (m : ℕ) := ZMod (L m) × ZMod (L m)
abbrev HL (m : ℕ) := EuclideanSpace ℂ (Torus m)

variable (m : ℕ) [NeZero m]

instance : NeZero (L m) := ⟨by have := NeZero.ne m; unfold L; omega⟩

def sgn (p q : ZMod (L m)) : ℝ := if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L m / 2 then -1 else 1

noncomputable def Umat : Matrix (Torus m) (Torus m) ℂ :=
  Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn m b.1 b.2 : ℂ) else 0
noncomputable def Vmat : Matrix (Torus m) (Torus m) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0

noncomputable def U : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Umat m)
noncomputable def V : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Vmat m)
noncomputable def AL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (U m + star (U m))
noncomputable def BL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (V m + star (V m))

theorem U_unitary : U m ∈ unitary (HL m →L[ℂ] HL m) := sorry
theorem V_unitary : V m ∈ unitary (HL m →L[ℂ] HL m) := sorry

theorem lemma_4_1 :
    hsSq (U m * V m - V m * U m) = 8 ∧ traceNorm (AL m * BL m - BL m * AL m) ≤ 4 := sorry

/-- vertices of the loop `γ_r` -/
noncomputable def loop (r : ℕ) : Finset (Torus m) :=
  haveI := Classical.decPred (fun v : Torus m => ∃ a b : ℤ, (a : ZMod (L m)) = v.1 ∧
      (b : ZMod (L m)) = v.2 ∧ -(r : ℤ) ≤ a ∧ a ≤ r + 1 ∧ -(r : ℤ) ≤ b ∧ b ≤ r + 1 ∧
      (a = -(r : ℤ) ∨ a = r + 1 ∨ b = -(r : ℤ) ∨ b = r + 1))
  Finset.univ.filter fun v => ∃ a b : ℤ, (a : ZMod (L m)) = v.1 ∧ (b : ZMod (L m)) = v.2 ∧
      -(r : ℤ) ≤ a ∧ a ≤ r + 1 ∧ -(r : ℤ) ≤ b ∧ b ≤ r + 1 ∧
      (a = -(r : ℤ) ∨ a = r + 1 ∨ b = -(r : ℤ) ∨ b = r + 1)

theorem loop_card (r : ℕ) (hr : r < m) : (loop m r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint (r s : ℕ) (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop m r) (loop m s) := sorry

noncomputable def WL : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ)
    (Matrix.diagonal fun v => ∑ r ∈ Finset.range m,
      haveI := Classical.dec (v ∈ loop m r)
      if v ∈ loop m r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2 else 0)

theorem trace_WL :
    (1/2 : ℝ) * Real.log (L m / 4) ≤ (LinearMap.trace ℂ _ (WL m).toLinearMap).re := sorry

theorem lemma_4_2 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (⟪WL m u, u⟫_ℂ).re ≤ ‖(U m - ζ • 1) u‖ ^ 2 + ‖(V m - η • 1) u‖ ^ 2 := sorry

end Torus

/-! ## §5 -/
theorem prop_5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ m : ℕ, ∀ _ : NeZero m,
    c * Real.log (L m) - C₀ ≤ frameError (AL m) (BL m) := sorry

theorem test_operator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤
      ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := sorry

theorem comm_cfc_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (R X : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) (f : ℂ → ℂ)
    (c : ℤ → ℂ) (hc : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    (hf : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) :
    (hsSq (X * cfc f R - cfc f R * X)).toReal.sqrt ≤
      (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) * (hsSq (X * R - R * X)).toReal.sqrt := sorry

/-! ## §6 -/
def mj (j : ℕ) : ℕ := 2 ^ 8 ^ j
instance (j : ℕ) : NeZero (mj j) := ⟨by unfold mj; positivity⟩

theorem theorem_1_1_b :
    ∃ (T : lp (fun j : ℕ => HL (mj j)) 2 →L[ℂ] lp (fun j : ℕ => HL (mj j)) 2),
      IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
      IsBlockDiag T (fun j => (2 : ℂ)⁻¹ ^ j • (AL (mj j) + Complex.I • BL (mj j))) ∧
      dilDist T = ⊤ := sorry

end Voiculescu
