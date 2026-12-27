import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

namespace Voiculescu

section Basic
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- squared Hilbert–Schmidt norm, in `[0,∞]`; sup over finite orthonormal families, so no
choice of basis is needed. -/
noncomputable def hs2 (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ (fun x : s => (x : H))), ∑ x ∈ s, (‖X x‖₊ : ℝ≥0∞) ^ 2

/-- basis independence (to be used for all computations) -/
theorem hs2_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] K) :
    hs2 X = ∑' i, (‖X (b i)‖₊ : ℝ≥0∞) ^ 2 := sorry
theorem hs2_adjoint [CompleteSpace H] [CompleteSpace K] (X : H →L[ℂ] K) :
    hs2 (ContinuousLinearMap.adjoint X) = hs2 X := sorry
theorem hs2_comp_le_left [CompleteSpace H] {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (X : H →L[ℂ] K) (Y : K →L[ℂ] L) : hs2 (Y.comp X) ≤ (‖Y‖₊ : ℝ≥0∞) ^ 2 * hs2 X := sorry
theorem hs2_parallelogram [CompleteSpace K] (X Y : H →L[ℂ] K) :
    hs2 (X + Y) + hs2 (X - Y) = 2 * hs2 X + 2 * hs2 Y := sorry
/-- orthogonal ranges / orthogonal columns add: `hs2 X = hs2 (P X) + hs2 ((1-P) X)` -/
theorem hs2_orthogonalProjection_add [CompleteSpace K] (P : K →L[ℂ] K) (hP : IsStarProjection P)
    (X : H →L[ℂ] K) : hs2 X = hs2 (P.comp X) + hs2 ((1 - P).comp X) := sorry
/-- `Σ_j ‖X J_j‖₂² ≤ ‖X‖₂²` for isometries with mutually orthogonal ranges. -/
theorem hs2_sum_orthogonal_le {ι : Type*} {Hj : ι → Type*} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] (J : ∀ j, Hj j →L[ℂ] H)
    (hJ : ∀ j, Isometry (J j)) (horth : ∀ i j, i ≠ j → ∀ u v, ⟪J i u, J j v⟫_ℂ = 0)
    (X : H →L[ℂ] K) : ∑' j, hs2 (X.comp (J j)) ≤ hs2 X := sorry
end Basic

/-! ## Frame error -/
section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame: finite family with `Σ |⟪u,ψ_ν⟫|² = ‖u‖²`. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- cost of a framed labelling, see (1.2) -/
noncomputable def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- frame error `d(A,B)` of (1.2). -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry
/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

/-- Lemma 2.1(ii): the Parseval frame gives an isometry into `Fin n → ℂ`. -/
theorem lemma21_ii {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) (A B : H →L[ℂ] H) (x y : Fin n → ℝ) :
    ∃ (J : H →L[ℂ] EuclideanSpace ℂ (Fin n)), (∀ u, ‖J u‖ = ‖u‖) ∧
      hs2 (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ)) ∘L J - J ∘L A)
      + hs2 (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ)) ∘L J - J ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := sorry

/-- Lemma 2.1(i). -/
theorem lemma21_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤ hs2 (C ∘L J - J ∘L A) + hs2 (D ∘L J - J ∘L B) := sorry
end Frame

/-! ## Theorem 1.1 (a) -/
section PartA
variable {ι : Type} {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, FiniteDimensional ℂ (Hj j)]

/-- `ℓ²`-direct sum `⨁ Hj` -/
abbrev DSum (Hj : ι → Type) [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)] :=
  lp Hj 2

/-- bounded block-diagonal operator `⨁ T j` (axiom-free construction via `LinearMap.mkContinuous`). -/
noncomputable def blockDiag (T : ∀ j, Hj j →L[ℂ] Hj j) (C : ℝ) (hC : ∀ j, ‖T j‖ ≤ C) :
    DSum Hj →L[ℂ] DSum Hj := sorry
theorem blockDiag_apply (T : ∀ j, Hj j →L[ℂ] Hj j) (C : ℝ) (hC : ∀ j, ‖T j‖ ≤ C) (u : DSum Hj) (j : ι) :
    blockDiag T C hC u j = T j (u j) := sorry

/-- `T ⊕ S` on `H ⊕ K` (orthogonal sum, `WithLp 2 (H × K)`). -/
noncomputable def dirSum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) := sorry

/-- The set of squared HS distances `‖T ⊕ S - M‖₂²` over all separable `K`, bounded `S`, normal `M`. -/
def dilationCosts {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Set ℝ≥0∞ :=
  {r | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M ∧ r = hs2 (dirSum T S - M)}

/-- Normal ⇒ real and imaginary parts are commuting self-adjoint (Mathlib `realPart`/`imaginaryPart`). -/
theorem normal_parts_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) [IsStarNormal M] : Commute (realPart M : E →L[ℂ] E) (imaginaryPart M) := sorry

/-- Theorem 1.1(a), the two inequalities (1.4) -/
theorem thm1a_lower [∀ j, CompleteSpace (Hj j)] (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ)
    (hC : ∀ j, ‖A j + Complex.I • B j‖ ≤ C) :
    ENNReal.ofReal (∑' j, frameError (A j) (B j)) ≤
      sInf (dilationCosts (blockDiag (fun j => A j + Complex.I • B j) C hC)) := sorry

theorem thm1a_upper [∀ j, CompleteSpace (Hj j)] (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ)
    (hC : ∀ j, ‖A j + Complex.I • B j‖ ≤ C) :
    sInf (dilationCosts (blockDiag (fun j => A j + Complex.I • B j) C hC)) ≤
      2 * ENNReal.ofReal (∑' j, frameError (A j) (B j)) := sorry
-- (`ι` countable is needed for separability of `DSum`; add `[Countable ι]`.)

/-- Key construction in the upper bound, supplying also "S almost normal" and "compact". -/
theorem thm1a_extras [Countable ι] [∀ j, CompleteSpace (Hj j)] (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ)
    (hC : ∀ j, ‖A j + Complex.I • B j‖ ≤ C) (hsum : Summable fun j => frameError (A j) (B j)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
      (M : WithLp 2 (DSum Hj × K) →L[ℂ] WithLp 2 (DSum Hj × K)),
      IsStarNormal M ∧ hs2 (dirSum (blockDiag (fun j => A j + Complex.I • B j) C hC) S - M) < ⊤ ∧
      -- S almost normal: [S*,S] trace class (expressed via hs2 of a factorisation, or `Summable` of
      -- singular values; a `TraceClass` predicate has to be defined too)
      (IsCompactOperator (blockDiag (fun j => A j + Complex.I • B j) C hC) →
        IsCompactOperator S ∧ IsCompactOperator M) := sorry
end PartA

/-! ## Part (b): signed shifts -/
section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign `s(p,q)` -/
def sgn (p q : ZMod L) : ℤ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
noncomputable def Umat : Matrix (Torus L) (Torus L) ℂ :=
  fun a b => if a = (b.1 + 1, b.2) then (sgn L b.1 b.2 : ℂ) else 0
/-- `V e_{p,q} = e_{p,q+1}` -/
noncomputable def Vmat : Matrix (Torus L) (Torus L) ℂ :=
  fun a b => if a = (b.1, b.2 + 1) then 1 else 0
noncomputable def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Umat L)
noncomputable def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Vmat L)
noncomputable def AL : HL L →L[ℂ] HL L := realPart (U L)
noncomputable def BL : HL L →L[ℂ] HL L := realPart (V L)

theorem U_unitary : U L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem V_unitary : V L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- trace norm of a finite-dimensional operator: `Σ` singular values = `Tr |X|` -/
noncomputable def traceNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (X : E →L[ℂ] E) : ℝ :=
  (LinearMap.trace ℂ E (CFC.sqrt (ContinuousLinearMap.adjoint X * X) : E →L[ℂ] E)).re

/-- Lemma 4.1 (for `L = 8m`) -/
theorem lemma41 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hs2 (U L * V L - V L * U L) = 8 ∧ traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- Loop `γ_r`: lattice boundary of `[-r, r+1]²`, as a cyclically ordered list of torus vertices, `4(2r+1)` of them. -/
def loop (r : ℕ) : List (Torus L) := sorry
theorem loop_length (r : ℕ) : (loop L r).length = 4 * (2 * r + 1) := sorry
theorem loop_nodup (m r : ℕ) (hL : L = 8 * m) (hr : r < m) : (loop L r).Nodup := sorry
theorem loops_disjoint (m : ℕ) (hL : L = 8 * m) {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop L r).toFinset (loop L r').toFinset := sorry

/-- projection onto `γ_r` and the weight `W_L = Σ 4 ℓ_r⁻² P_r` (4.2); diagonal, so a function on the torus -/
noncomputable def WL (m : ℕ) : Torus L → ℝ := fun a =>
  ∑ r ∈ Finset.range m, if a ∈ (loop L r).toFinset then 4 / ((4 * (2 * r + 1) : ℕ) : ℝ) ^ 2 else 0
noncomputable def WLop (m : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Matrix.diagonal fun a => (WL L m a : ℂ))

theorem trace_WL (m : ℕ) (hL : L = 8 * m) :
    ∑ a, WL L m a = ∑ r ∈ Finset.range m, 1 / ((2 * r + 1 : ℕ) : ℝ) := sorry   -- (4.3) first equality
theorem trace_WL_ge (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    (1 / 2) * Real.log (L / 4) ≤ ∑ a, WL L m a := sorry                         -- (4.3)

/-- Lemma 4.2. The key step is the holonomy `θ₁⋯θ_ℓ = -1` around each loop; sub-lemma below. -/
theorem lemma42 (m : ℕ) (hL : L = 8 * m) (ζ η : Circle) (u : HL L) :
    ‖(U L - (ζ : ℂ) • 1) u‖ ^ 2 + ‖(V L - (η : ℂ) • 1) u‖ ^ 2 ≥ (inner ℂ (WLop L m u) u).re := sorry

/-- sub-lemma: the unitary `R` on `ℓ²(γ_r)` with `R^ℓ = -1` satisfies `2‖v‖ ≤ ℓ ‖(1-R)v‖`.
 General form: any unitary `R` with `R^ℓ = -1` on an inner product space. -/
theorem unitary_pow_eq_neg_one_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : E →L[ℂ] E) (ℓ : ℕ) (hℓ : 0 < ℓ) (hR : R ^ ℓ = -1) (v : E) :
    2 * ‖v‖ ≤ ℓ * ‖v - R v‖ := sorry

/-! Prop 5.1 -/

/-- test-operator criterion (Step 1, first paragraph): `Y` self-adjoint with (5.1) ⇒ `Tr Y ≤ d`. -/
theorem frameError_ge_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A B Y : E →L[ℂ] E) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : E) (x y : ℝ), (inner ℂ (Y u) u).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ E Y).re ≤ frameError A B := sorry

/-- smooth bump `f` on the circle, supported in `Im z ≥ 1/2`, `0 ≤ f ≤ 1`, `f ≢ 0`; extended to `ℂ`. -/
theorem exists_bump : ∃ f : ℂ → ℂ, ContDiff ℝ ⊤ f ∧ (∀ z, (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0) ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0 := sorry

/-- STANDARD (not in Mathlib; axiom): Fourier coefficients of a smooth function on the circle satisfy
`Σ |k| |c_k| < ∞`, and the Fourier series converges absolutely/uniformly to `f`. -/
axiom smooth_fourier_summable (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) :
    ∃ c : ℤ → ℂ, Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖) ∧ ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for unitary `R`, from the Fourier expansion. -/
theorem hs2_comm_fourier_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) (f : ℂ → ℂ) (c : ℤ → ℂ)
    (hc : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖) (hfc : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) :
    (hs2 (X * cfc f R - cfc f R * X)).toReal ^ (1/2 : ℝ) ≤ (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) * (hs2 (X * R - R * X)).toReal ^ (1/2 : ℝ) := sorry

/-- Step 3: for `L ≥ L₀(f)`, diagonal entries of `F F*` are `≥ g₀²/4`, where `F = f(U) f(V)`. -/
theorem diag_FFstar (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) (hf0 : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0) :
    ∃ (L₀ : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ L [NeZero L], L₀ ≤ L → ∀ a : Torus L,
      g₀ ^ 2 / 4 ≤ ‖(ContinuousLinearMap.adjoint (cfc f (U L) * cfc f (V L))) (EuclideanSpace.single a 1)‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop51 : ∃ (c C₀ : ℝ), 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (AL (8 * m)) (BL (8 * m)) := sorry
-- (`AL (8*m)` needs `NeZero (8*m)`: provide as `instance` or use `m+1`.)

end Torus

/-! ## Theorem 1.1(b) -/
/-- trace-class predicate for bounded operators on a Hilbert space (e.g. summable singular values /
`∑' i, ‖X (b i)‖`-type definition: `|X|^{1/2} ∈ S₂`). -/
def IsTraceClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) : Prop := hs2 (CFC.sqrt (CFC.sqrt (ContinuousLinearMap.adjoint X * X))) < ⊤  -- |X|^{1/2} ∈ S₂ ⇔ X ∈ S₁

/-- block sizes `L_j = 8 · 2^(8^j)` of the example -/
def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by unfold Lj; positivity⟩
abbrev ExSpace := DSum (fun j : ℕ => HL (Lj (j + 1)))

/-- `T = ⨁ λ_j (A_{L_j} + i B_{L_j})`, `λ_j = 2^{-j}`; blocks have norm ≤ 2λ_j ≤ 2 -/
noncomputable def Tex : ExSpace →L[ℂ] ExSpace :=
  blockDiag (fun j : ℕ => ((2 : ℂ) ^ (-(j + 1 : ℤ))) • (AL (Lj (j + 1)) + Complex.I • BL (Lj (j + 1)))) 2 sorry

theorem thm1b :
    IsCompactOperator Tex ∧ IsTraceClass (star Tex * Tex - Tex * star Tex) ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (ExSpace × K) →L[ℂ] WithLp 2 (ExSpace × K)),
      IsStarNormal M → hs2 (dirSum Tex S - M) = ⊤ := sorry

end Voiculescu
