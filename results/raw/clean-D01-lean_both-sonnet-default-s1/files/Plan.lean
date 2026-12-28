import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ## 0. Basic definitions -/

section Defs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` ∈ [0,∞], basis-free: sup of `∑ ‖X v‖²` over finite orthonormal families. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, (‖X v‖₊ : ℝ≥0∞) ^ 2

/-- `X ∈ S₂`. -/
def IsHS (X : E →L[ℂ] F) : Prop := hsSq X ≠ ⊤

/-- `‖X‖₁ ∈ [0,∞]` : sup of `∑ |⟨X uᵢ, vᵢ⟩|` over finite orthonormal families. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, (‖⟪v i, X (u i)⟫_ℂ‖₊ : ℝ≥0∞)

def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X ≠ ⊤

end Defs

/-- almost normal: `[T*,T] ∈ S₁`. -/
def AlmostNormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop := IsTraceClass (star T * T - T * star T)

section Frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame `(ψ ν)_{ν<n}`. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- cost of a frame with labels, the summand in (1.2). -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)

/-- the frame error `d(A,B)` of (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  ⨅ (c : Σ n : ℕ, {ψ : Fin n → H // IsParseval ψ} × (Fin n → ℝ) × (Fin n → ℝ)),
    frameCost A B c.2.1.1 c.2.2.1 c.2.2.2

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

end Frame

/-! ## Direct sums, dilation distance -/

/-- `T ⊕ S` on `H ⊕ K` (ℓ²-sum). -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- `inf_{S,M} ‖T ⊕ S - M‖₂²` (K ranges over `Type`; separable spaces suffice). -/
def dilationDist {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
    hsSq (dsum T S - M)

/-- Block diagonal data on `H = ℓ²-⨁ Hⱼ`. -/
structure IsBlockDiag {ι : Type} {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] (T : lp Hj 2 →L[ℂ] lp Hj 2)
    (Tj : ∀ j, Hj j →L[ℂ] Hj j) : Prop where
  apply : ∀ (x : lp Hj 2) (j : ι), (T x) j = Tj j (x j)


/-- real and imaginary parts `Re X = (X+X*)/2`, `Im X = (X-X*)/(2i)`. -/
def reP {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (X : K →L[ℂ] K) : K →L[ℂ] K := (1 / 2 : ℂ) • (X + star X)
def imP {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (X : K →L[ℂ] K) : K →L[ℂ] K := (1 / (2 * Complex.I)) • (X - star X)

/-! ## 2. Frame errors and intertwiners -/

section Sec2
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- analysis operator `J u = (⟨u,ψν⟩)ν`. -/
def analysis {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun ν => ⟪ψ ν, u⟫_ℂ   -- ⟨u,ψν⟩ = conj ⟪ψν,u⟫ ; see note
      map_add' := by intro u v; ext; simp [inner_add_right]
      map_smul' := by intro c u; ext; simp [inner_smul_right] }

/-- diagonal operator `diag(x)` on `ℂⁿ` with real entries. -/
def diagOp {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun ν => (x ν : ℂ) * v ν
      map_add' := by intro u v; ext; simp [mul_add]
      map_smul' := by intro c u; ext; simp; ring }

/-- Lemma 2.1 (ii): `J` is an isometry and `‖CJ-JA‖₂²+‖DJ-JB‖₂²` equals the frame cost. -/
theorem lemma2_1_ii (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    (∀ u, ‖analysis ψ u‖ = ‖u‖) ∧
    hsSq (diagOp x ∘L analysis ψ - analysis ψ ∘L A) + hsSq (diagOp y ∘L analysis ψ - analysis ψ ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := sorry

/-- Lemma 2.1 (i).  `M = C + iD` normal, i.e. `C, D` commuting self-adjoint. -/
theorem lemma2_1_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖) (M : K →L[ℂ] K) [IsStarNormal M] :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (reP M ∘L J - J ∘L A) + hsSq (imP M ∘L J - J ∘L B) := sorry

/-- STANDARD (spectral theorem), not in Mathlib: normal operators are norm-limits of
finite combinations of orthogonal projections `∑ zₖ Eₖ` with `∑ Eₖ = 1`. -/
axiom spectral_approx {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : K →L[ℂ] K) [IsStarNormal M] (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (E : Fin N → K →L[ℂ] K) (z : Fin N → ℂ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧ ‖M - ∑ k, z k • E k‖ ≤ δ

end Sec2

/-! ## 3. Summability criterion -/

section Sec3
variable {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, FiniteDimensional ℂ (Hj j)]

/-- Theorem 1.1(a), lower bound. -/
theorem thm1_1a_lower (T : lp Hj 2 →L[ℂ] lp Hj 2) (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j)) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationDist T := sorry

/-- Theorem 1.1(a), upper bound: for every `δ > 0` the explicit construction
(Parseval frames, `J`, `M₀ = C + iD`, `K = (1 - JJ*)K₀`, `S = QM₀|_K`) gives
`‖T ⊕ S - M‖₂² ≤ 2 ∑ d + 2δ`.  Stated as the final inequality. -/
theorem thm1_1a_upper (T : lp Hj 2 →L[ℂ] lp Hj 2) (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    (hsum : Summable (fun j => frameError (A j) (B j))) :
    dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := sorry

/-- Extra properties: if the sum is finite, `S` can be taken almost normal,
and compact when `T` is compact. -/
theorem thm1_1a_extra (T : lp Hj 2 →L[ℂ] lp Hj 2) (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j))
    (hsum : Summable (fun j => frameError (A j) (B j))) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K)) (_ : IsStarNormal M),
      IsHS (dsum T S - M) ∧ AlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

/-- **Theorem 1.1(a)** -/
theorem thm1_1a (T : lp Hj 2 →L[ℂ] lp Hj 2) (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hT : IsBlockDiag T (fun j => A j + Complex.I • B j)) :
    (∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilationDist T ∧
      dilationDist T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j))) := sorry

end Sec3

/-! ## 4. Signed shifts on the torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- sign `s(p,q)`. -/
def sgn (x : Torus L) : ℂ := if x.1.val = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, i.e. `(U u)(p,q) = s(p-1,q) u(p-1,q)`. -/
def Ush : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun x => sgn L (x.1 - 1, x.2) * u (x.1 - 1, x.2)
      map_add' := by intro u v; ext; simp [mul_add]
      map_smul' := by intro c u; ext; simp; ring }

/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vsh : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun x => u (x.1, x.2 - 1)
      map_add' := by intro u v; ext; simp
      map_smul' := by intro c u; ext; simp }

/-- `A_L = Re U`, `B_L = Re V`. -/
def AL : HL L →L[ℂ] HL L := reP (Ush L)
def BL : HL L →L[ℂ] HL L := reP (Vsh L)

theorem Ush_unitary : Ush L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vsh_unitary : Vsh L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- Lemma 4.1 (for `L = 8m`). -/
theorem lemma4_1 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (Ush L * Vsh L - Vsh L * Ush L) = 8 ∧ traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- vertices of the loop `γ_r` (boundary of the lattice square `[-r, r+1]²`), in the torus. -/
def loopVertices (r : ℕ) : Finset (Torus L) :=
  ((Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1) ×ˢ Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)).filter
    (fun x => x.1 = -(r : ℤ) ∨ x.1 = (r : ℤ) + 1 ∨ x.2 = -(r : ℤ) ∨ x.2 = (r : ℤ) + 1)).image
    (fun x => ((x.1 : ZMod L), (x.2 : ZMod L)))

/-- `ℓ_r = 4(2r+1)`. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- diagonal weight `w = ∑_r 4 ℓ_r⁻² 1_{γ_r}`; `W_L` is the corresponding diagonal operator. -/
def wt (m : ℕ) (x : Torus L) : ℝ :=
  ∑ r ∈ Finset.range m, if x ∈ loopVertices L r then 4 / (loopLen r : ℝ) ^ 2 else 0

def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun x => (wt L m x : ℂ) * u x
      map_add' := by intro u v; ext; simp [mul_add]
      map_smul' := by intro c u; ext; simp; ring }

/-- (4.3): `Tr W_L ≥ ½ log(L/4)`. -/
theorem trace_WL (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    (1 / 2) * Real.log (L / 4) ≤ ∑ x, wt L m x := sorry

/-- The loops are pairwise vertex disjoint. -/
theorem loops_disjoint (m : ℕ) (hL : L = 8 * m) :
    ∀ r ∈ Finset.range m, ∀ r' ∈ Finset.range m, r ≠ r' →
      Disjoint (loopVertices L r) (loopVertices L r') := sorry

theorem loopVertices_card (m : ℕ) (hL : L = 8 * m) (r : ℕ) (hr : r < m) :
    (loopVertices L r).card = loopLen r := sorry

/-- Lemma 4.2. -/
theorem lemma4_2 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    (inner ℂ (WL L m u) u).re ≤
      ‖(Ush L - ζ • 1) u‖ ^ 2 + ‖(Vsh L - η • 1) u‖ ^ 2 := sorry

end Torus

/-! ## 5. Logarithmic growth -/

section Sec5
variable (L : ℕ) [NeZero L]

/-- STANDARD (smooth functions on the circle have rapidly decaying Fourier coefficients) :
existence of the cut-off `f` of Step 1, with absolutely summable `∑|k||c_k|` and
`∑|ĝ_k|` for `g = |f|²`. -/
axiom exists_cutoff :
  ∃ (f : ℂ → ℝ) (c : ℤ → ℂ), Continuous f ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z ∧ f z ≤ 1) ∧ (∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0) ∧
    (∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0) ∧ Summable (fun k : ℤ => (|(k : ℝ)|) * ‖c k‖) ∧
    (∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) ∧
    ∃ g : ℤ → ℂ, Summable (fun k => ‖g k‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => g k * z ^ k) ((f z) ^ 2 : ℝ)

/-- Step 1 (test operator): if `Y` satisfies (5.1) then `d ≥ Tr Y`. -/
theorem frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H)
    (h : ∀ (u : H) (x y : ℝ), (inner ℂ (Y u) u).re ≤
      ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ H Y).re ≤ frameError A B := sorry

variable (f : ℂ → ℝ)
/-- `F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)` (continuous functional calculus). -/
def fU : HL L →L[ℂ] HL L := cfc (fun z : ℂ => (f z : ℂ)) (Ush L)
def fV : HL L →L[ℂ] HL L := cfc (fun z : ℂ => (f z : ℂ)) (Vsh L)
def Fop : HL L →L[ℂ] HL L := fU L f * fV L f
def K1 : HL L →L[ℂ] HL L := AL L * fV L f - fV L f * AL L
def K2 : HL L →L[ℂ] HL L := (Vsh L * fU L f - fU L f * Vsh L) * fV L f

/-- `Y_L = (1/32) F* W F - K₁*K₁ - (1/16) K₂*K₂`  (5.2) -/
def YL (m : ℕ) : HL L →L[ℂ] HL L :=
  (1 / 32 : ℂ) • (star (Fop L f) * WL L m * Fop L f) - star (K1 L f) * K1 L f
    - (1 / 16 : ℂ) • (star (K2 L f) * K2 L f)

/-- Step 1: `Y_L` satisfies (5.1) (uses Lemma 4.2 and the spectral estimates). -/
theorem YL_test (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m)
    (hf : Continuous f) (h01 : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z ∧ f z ≤ 1)
    (hsupp : ∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0) (u : HL L) (x y : ℝ) :
    (inner ℂ (YL L f m u) u).re ≤
      ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2 := sorry

/-- Step 2: commutator bounds; `Nf = ∑ |k||c_k|`. -/
theorem commutator_bounds (c : ℤ → ℂ) (hc : Summable (fun k : ℤ => (|(k : ℝ)|) * ‖c k‖))
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)) (m : ℕ) (hm : 1 ≤ m)
    (hL : L = 8 * m) :
    (hsSq (K1 L f)).toReal ≤ 8 * (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2 ∧
    (hsSq (K2 L f)).toReal ≤ 8 * (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2 := sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4` for `L ≥ L₀`, where `g₀ = ĝ(0) > 0`. -/
theorem diag_FFstar (g : ℤ → ℂ) (hg : Summable (fun k => ‖g k‖))
    (hgf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => g k * z ^ k) ((f z) ^ 2 : ℝ)) :
    ∃ L₀ : ℕ, ∀ (m : ℕ), 1 ≤ m → 8 * m ≥ L₀ → ∀ (hL : L = 8 * m) (x : Torus L),
      ‖(g 0)‖ ^ 2 / 4 ≤ ‖star (Fop L f) (EuclideanSpace.single x (1 : ℂ))‖ ^ 2 := sorry

/-- **Proposition 5.1** -/
theorem prop5_1 :
    ∃ (c : ℝ) (C₀ : ℝ), 0 < c ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (L : ℕ) [NeZero L], L = 8 * m →
      c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry

end Sec5

/-! ## 6. The compact example -/

/-- the blocks `λ_j (A_{L_j} + i B_{L_j})`, `λ_j = 2^{-j}`, `L_j = 8 · 2^{8^j}`. -/
def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by unfold Lj; positivity⟩
def lam (j : ℕ) : ℝ := (1 / 2) ^ j
abbrev Hblk (j : ℕ) := HL (Lj j)
def Ablk (j : ℕ) : Hblk j →L[ℂ] Hblk j := (lam j : ℂ) • AL (Lj j)
def Bblk (j : ℕ) : Hblk j →L[ℂ] Hblk j := (lam j : ℂ) • BL (Lj j)

/-- `T = ⊕ λ_j (A_{L_j} + i B_{L_j})` exists as a bounded operator on `ℓ²-⨁ Hblk j`
(blocks have norm ≤ 2 λ_j). -/
axiom Tex : ∃ T : lp Hblk 2 →L[ℂ] lp Hblk 2, IsBlockDiag T (fun j => Ablk j + Complex.I • Bblk j)
-- (this one is provable: `lp` of uniformly bounded block maps; kept as a construction lemma)

/-- **Theorem 1.1(b)** -/
theorem thm1_1b :
    ∃ T : lp Hblk 2 →L[ℂ] lp Hblk 2, IsCompactOperator T ∧ AlmostNormal T ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp Hblk 2 × K) →L[ℂ] WithLp 2 (lp Hblk 2 × K))
        [IsStarNormal M], ¬ IsHS (dsum T S - M) := sorry

/-- Example 6.1 -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example6_1 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) σx)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) σz) = 2 := sorry

end NormalDilation
