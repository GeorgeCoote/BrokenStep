import Mathlib

/-!
# Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class

Formalisation *plan* for Theorem 1.1 of `paper.pdf` (Lean 4 + Mathlib v4.37.1).

Status of this file:
* Definitions are complete (they must typecheck; they are the official encoding).
* Every intermediate result is stated with its hypotheses and conclusion, proof `sorry`.
  The proof sketch for each is in `PLAN.md`.
* `axiom` is used only for standard results that are not in Mathlib (see §A).
  Nothing proved in the paper is assumed as an axiom.

Conventions: inner products are linear in the first variable (as in the paper).
`hsSq X` is ‖X‖₂² ∈ [0,∞]; `traceNorm X` is ‖X‖₁ ∈ [0,∞].
-/

open scoped ENNReal ComplexOrder InnerProductSpace ContDiff
open ContinuousLinearMap Real

noncomputable section

namespace NormalDilation

/-! ## 0. Basic definitions -/

section Norms

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A finite set of vectors which is orthonormal. -/
def IsOrthonormalFinset (s : Finset E) : Prop :=
  (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ⟪x, y⟫_ℂ = 0

/-- ‖X‖₂² ∈ [0,∞]: supremum over finite orthonormal sets in the domain.
This equals ∑ ‖X eᵢ‖² for any orthonormal basis (eᵢ), and is ∞ iff X ∉ S₂. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : IsOrthonormalFinset s), ∑ x ∈ s, ENNReal.ofReal (‖X x‖ ^ 2)

/-- ‖X‖₁ = Tr|X| ∈ [0,∞], via the variational formula
‖X‖₁ = sup over finite orthonormal families (eᵢ), (fᵢ) of ∑ |⟨X eᵢ, fᵢ⟩|. -/
def traceNorm (X : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → E) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ENNReal.ofReal ‖⟪f i, X (e i)⟫_ℂ‖

/-- X ∈ S₂. -/
def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ⊤

/-- X ∈ S₁. -/
def IsTraceClass (X : E →L[ℂ] E) : Prop := traceNorm X < ⊤

/-- Trace of a bounded operator on a space (meaningful for finite-dimensional E). -/
def trC (X : E →L[ℂ] E) : ℂ := LinearMap.trace ℂ E (X : E →ₗ[ℂ] E)

end Norms

section Frames

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite Parseval frame: ∑_ν |⟨u,ψ_ν⟩|² = ‖u‖² for all u. -/
structure ParsevalFrame (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  size : ℕ
  vec : Fin size → H
  parseval : ∀ u : H, ∑ ν, ‖⟪u, vec ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error d(A,B) of (1.2): infimum over finite Parseval frames and real labels. -/
def frameError (A B : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (φ : ParsevalFrame H) (x : Fin φ.size → ℝ) (y : Fin φ.size → ℝ),
    ∑ ν, ENNReal.ofReal (‖(A - (x ν : ℂ) • 1) (φ.vec ν)‖ ^ 2
                        + ‖(B - (y ν : ℂ) • 1) (φ.vec ν)‖ ^ 2)

/-- Real part and imaginary part of a bounded operator. -/
def reOp [CompleteSpace H] (X : H →L[ℂ] H) : H →L[ℂ] H := (2 : ℂ)⁻¹ • (X + star X)
def imOp [CompleteSpace H] (X : H →L[ℂ] H) : H →L[ℂ] H := (2 * Complex.I)⁻¹ • (X - star X)

/-- Commutator [X,Y] = XY − YX. -/
def comm' (X Y : H →L[ℂ] H) : H →L[ℂ] H := X * Y - Y * X

/-- The Hilbert space K in the infimum, bundled so that it can be quantified over. -/
structure HSpace where
  carrier : Type
  [toNACG : NormedAddCommGroup carrier]
  [toIPS : InnerProductSpace ℂ carrier]
  [toCS : CompleteSpace carrier]

attribute [instance] HSpace.toNACG HSpace.toIPS HSpace.toCS

/-- The Hilbert space H ⊕ K (as an ℓ² sum). -/
abbrev Amb (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : HSpace) :=
  WithLp 2 (H × K.carrier)

/-- P is the operator T ⊕ S on H ⊕ K. -/
def IsDirectSum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : HSpace}
    (T : H →L[ℂ] H) (S : K.carrier →L[ℂ] K.carrier) (P : Amb H K →L[ℂ] Amb H K) : Prop :=
  ∀ (x : H) (y : K.carrier), P (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (T x, S y)

end Frames

section Blocks

/-- Block diagonal: the operator T on ⊕_j H_j has diagonal blocks Tj. -/
def IsBlockDiagonal {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
    [∀ j, CompleteSpace (H j)]
    (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) : Prop :=
  ∀ (x : lp H 2) (j : ℕ), (T x) j = Tj j (x j)

/-- The dilation cost  inf_{K,S,M} ‖T ⊕ S − M‖₂²  (M bounded normal on H ⊕ K). -/
def dilationCost {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
    [∀ j, CompleteSpace (H j)]
    (T : lp H 2 →L[ℂ] lp H 2) : ℝ≥0∞ :=
  ⨅ (K : HSpace) (S : K.carrier →L[ℂ] K.carrier) (P : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K)
    (_ : IsDirectSum T S P) (M : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K) (_ : IsStarNormal M),
    hsSq (P - M)

end Blocks

/-! ## A. Standard results from the literature not in Mathlib (axioms) -/

section Axioms

/-- **Spectral theorem for commuting bounded self-adjoint operators.**
Using the joint spectral measure and a finite Borel partition of a bounded rectangle
into sets of diameter ≤ δ, we get simultaneous finite spectral approximations.
(Used in the proof of Lemma 2.1(i), general case.) -/
axiom joint_spectral_approx {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (E : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧
      ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧
      ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- **Fourier series of smooth periodic functions.** The Fourier coefficients of a
C^∞ 2π-periodic function decay rapidly, so the series converges absolutely (and to the
function). This is standard; Mathlib has Fourier series on AddCircle but not the decay. -/
axiom fourier_abs_summable_of_smooth (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hper : Function.Periodic g (2 * π)) :
    ∃ c : ℤ → ℂ, Summable (fun k : ℤ => ‖(k : ℝ)‖ * ‖c k‖) ∧
      ∀ θ : ℝ, HasSum (fun k : ℤ => c k * Complex.exp (k * θ * Complex.I)) (g θ)

end Axioms

/-! ## B. Frame errors, Hilbert–Schmidt calculus (Section 2 and §3 prerequisites) -/

section HSCalculus

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Routine: ‖XY‖₂ ≤ ‖X‖ ‖Y‖₂. -/
lemma hsSq_comp_le (X : F →L[ℂ] G) (Y : E →L[ℂ] F) :
    hsSq (X.comp Y) ≤ ENNReal.ofReal (‖X‖ ^ 2) * hsSq Y := by
  sorry

/-- Routine: multiplication by a unitary on the left preserves ‖·‖₂ (unitary case). -/
lemma hsSq_unitary_mul (R : G →L[ℂ] G) (hR : star R * R = 1 ∧ R * star R = 1)
    (X : E →L[ℂ] G) : hsSq (R.comp X) = hsSq X := by
  sorry

/-- Routine: ‖X*‖₂ = ‖X‖₂. -/
lemma hsSq_star (X : E →L[ℂ] F) : hsSq (adjoint X) = hsSq X := by
  sorry

/-- Routine: parallelogram law in S₂ (paper, proof of Thm 1.1(a), upper bound). -/
lemma hsSq_parallelogram (X Y : E →L[ℂ] F) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := by
  sorry

/-- Routine: ‖Re X‖₂² + ‖Im X‖₂² = ‖X‖₂² (paper, lower bound of Thm 1.1(a)). -/
lemma hsSq_re_im (X : E →L[ℂ] E) :
    hsSq (reOp X) + hsSq (imOp X) = hsSq X := by
  sorry

/-- Routine: for isometries J_j with mutually orthogonal ranges, ∑_j ‖X J_j‖₂² ≤ ‖X‖₂². -/
lemma hsSq_orthogonal_sum {ι : Type} (J : ι → E →L[ℂ] F) (hJ : ∀ i u, ‖J i u‖ = ‖u‖)
    (horth : ∀ i k, i ≠ k → ∀ u v, ⟪J i u, J k v⟫_ℂ = 0) (X : F →L[ℂ] G) :
    ∑' i, hsSq (X.comp (J i)) ≤ hsSq X := by
  sorry

/-- Routine: if X ∈ S₂ then X X* ∈ S₁. Used for almost normality of S (§3). -/
lemma isTraceClass_mul_star (X : E →L[ℂ] F) (hX : IsHS X) :
    IsTraceClass (X.comp (adjoint X)) := by
  sorry

/-- Routine: ‖F+iG‖₂² + ‖F−iG‖₂² = 2‖F‖₂² + 2‖G‖₂² (parallelogram, as in §3). -/
lemma hsSq_F_iG (F' G' : E →L[ℂ] E) :
    hsSq (F' + Complex.I • G') + hsSq (F' - Complex.I • G') = 2 * hsSq F' + 2 * hsSq G' := by
  sorry

end HSCalculus

/-- Routine: for normal M, C = Re M and D = Im M are commuting self-adjoint, M = C + iD
(used in the lower bound of Thm 1.1(a)). -/
lemma normal_reOp_imOp_commute {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : E →L[ℂ] E) [IsStarNormal M] :
    IsSelfAdjoint (reOp M) ∧ IsSelfAdjoint (imOp M) ∧ Commute (reOp M) (imOp M) ∧
      M = reOp M + Complex.I • imOp M := by
  sorry

/-! ## C. Section 2: frame errors and intertwiners -/

section Section2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Ju = (⟨u, ψ_ν⟩)_ν in the paper's convention (linear in u). Mathlib's ⟪·,·⟫ is
conjugate-linear in the first slot, so we write the paper's ⟨u,ψ⟩ as `⟪φ.vec ν, u⟫_ℂ`.
An isometry by Parseval (Lemma 2.1(ii)). -/
def frameJ [FiniteDimensional ℂ H] (φ : ParsevalFrame H) :
    H →L[ℂ] EuclideanSpace ℂ (Fin φ.size) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun ν => ⟪φ.vec ν, u⟫_ℂ)
      map_add' := by
        intro u v; ext ν; simp [inner_add_right]
      map_smul' := by
        intro c u; ext ν; simp [inner_smul_right] }

/-- Diagonal operator diag(x_ν) on ℂⁿ. -/
def diagOp {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))

/-- **Lemma 2.1(ii)** (exact identity for a finite Parseval frame). -/
lemma lemma_2_1_ii [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (φ : ParsevalFrame H)
    (x y : Fin φ.size → ℝ) :
    hsSq ((diagOp x).comp (frameJ φ) - (frameJ φ).comp A)
      + hsSq ((diagOp y).comp (frameJ φ) - (frameJ φ).comp B)
      = ∑ ν, ENNReal.ofReal (‖(A - (x ν : ℂ) • 1) (φ.vec ν)‖ ^ 2
                            + ‖(B - (y ν : ℂ) • 1) (φ.vec ν)‖ ^ 2) := by
  sorry

/-- **Lemma 2.1(i), special case**: C = ∑ x_k E_k, D = ∑ y_k E_k for an orthogonal
resolution of the identity. -/
lemma lemma_2_1_i_simple {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : H →L[ℂ] H) [FiniteDimensional ℂ H]
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (n : ℕ) (E : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ)
    (hE : (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧ (∀ k l, k ≠ l → E k * E l = 0)
          ∧ ∑ k, E k = 1) :
    frameError A B ≤ hsSq ((∑ k, (x k : ℂ) • E k).comp J - J.comp A)
                    + hsSq ((∑ k, (y k : ℂ) • E k).comp J - J.comp B) := by
  sorry

/-- **Lemma 2.1(i)** (general commuting self-adjoint C, D on K). -/
lemma lemma_2_1_i {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ hsSq (C.comp J - J.comp A) + hsSq (D.comp J - J.comp B) := by
  sorry

/-- Trace identity for a Parseval frame: ∑_ν ⟨Y ψ_ν, ψ_ν⟩ = Tr Y. -/
lemma parseval_trace [FiniteDimensional ℂ H] (φ : ParsevalFrame H) (Y : H →L[ℂ] H) :
    ∑ ν, ⟪Y (φ.vec ν), φ.vec ν⟫_ℂ = trC Y := by
  sorry

/-- Test-operator bound (Prop 5.1, Step 1): if ⟨Yu,u⟩ ≤ ‖(A−x)u‖² + ‖(B−y)u‖² for all u,x,y
then d(A,B) ≥ Tr Y. -/
lemma frameError_ge_trace [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ),
      (⟪Y u, u⟫_ℂ).re ≤ ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    ENNReal.ofReal (trC Y).re ≤ frameError A B := by
  sorry

/-- Clamping of labels (**correction** to the paper's §3, see PLAN.md, gap G1):
for self-adjoint A, replacing x by its projection onto [−‖A‖, ‖A‖] does not increase
‖(A−x)u‖. Consequently WLOG |x_ν| ≤ ‖A‖ and ‖C_j‖ ≤ ‖A_j‖ in §3. -/
lemma clamp_label (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : ℝ) (u : H) :
    ‖(A - ((max (-‖A‖) (min ‖A‖ x) : ℝ) : ℂ) • 1) u‖ ≤ ‖(A - (x : ℂ) • 1) u‖ := by
  sorry

end Section2

/-- Abstract lower bound of Theorem 1.1(a) (paper §3, lower bound).
Let J_j: H_j → W be isometries with orthogonal ranges, P = T ⊕ S, M normal on W.
Then ∑_j d(A_j,B_j) ≤ ‖P − M‖₂². -/
lemma lower_bound_abstract {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)] [∀ j, FiniteDimensional ℂ (H j)]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (Jj : ∀ j, H j →L[ℂ] W) (hJ : ∀ j u, ‖Jj j u‖ = ‖u‖)
    (horth : ∀ j k, j ≠ k → ∀ u v, ⟪Jj j u, Jj k v⟫_ℂ = 0)
    (P M : W →L[ℂ] W) (hM : IsStarNormal M)
    (hP : ∀ j, P.comp (Jj j) = (Jj j).comp (A j + Complex.I • B j)) :
    ∑' j, frameError (A j) (B j) ≤ hsSq (P - M) := by
  sorry

/-! ## D. Section 3: upper bound construction -/

/-- **Upper-bound construction (paper §3, eqs (3.3)–(3.4)).**
Given an isometry J : H → K₀ and commuting self-adjoint C, D on K₀ with M₀ = C + iD,
there are K, S on K, and a normal M on H ⊕ K with
  ‖(T ⊕ S) − M‖₂² ≤ 2(‖CJ − JA‖₂² + ‖DJ − JB‖₂²),   T = A + iB,
where S is the compression of M₀ to the orthocomplement of range J. -/
theorem upper_construction {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K₀ : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] K₀) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (C D : K₀ →L[ℂ] K₀) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ∃ (K : HSpace) (S : K.carrier →L[ℂ] K.carrier) (P : Amb H K →L[ℂ] Amb H K)
      (M : Amb H K →L[ℂ] Amb H K),
      IsDirectSum (A + Complex.I • B) S P ∧ IsStarNormal M ∧
      hsSq (P - M) ≤ 2 * (hsSq (C.comp J - J.comp A) + hsSq (D.comp J - J.comp B)) ∧
      -- almost normality of S, once the right-hand side is finite
      (hsSq (C.comp J - J.comp A) < ⊤ → hsSq (D.comp J - J.comp B) < ⊤ →
        IsTraceClass (star S * S - S * star S)) := by
  sorry

/-- Compactness part of the construction: if C + iD is compact then S and M are compact. -/
theorem upper_construction_compact {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K₀ : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (A B : H →L[ℂ] H) (J : H →L[ℂ] K₀) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (C D : K₀ →L[ℂ] K₀) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D)
    (hcompact : IsCompactOperator ⇑(C + Complex.I • D)) :
    ∃ (K : HSpace) (S : K.carrier →L[ℂ] K.carrier) (P : Amb H K →L[ℂ] Amb H K)
      (M : Amb H K →L[ℂ] Amb H K),
      IsDirectSum (A + Complex.I • B) S P ∧ IsStarNormal M ∧ IsCompactOperator ⇑S ∧
      IsCompactOperator ⇑M := by
  sorry

/-- Block sums of uniformly-small blocks are compact (used for T compact ⇒ M₀ compact). -/
lemma blockDiag_compact {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)]
    (Tj : ∀ j, H j →L[ℂ] H j) (T : lp H 2 →L[ℂ] lp H 2) (hT : IsBlockDiagonal T Tj)
    (hnorm : Filter.Tendsto (fun j => ‖Tj j‖) Filter.atTop (nhds 0)) :
    IsCompactOperator ⇑T := by
  sorry

/-- Existence of a bounded block-diagonal operator for uniformly bounded blocks. -/
lemma exists_blockDiag {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)]
    (Tj : ∀ j, H j →L[ℂ] H j) (hb : BddAbove (Set.range fun j => ‖Tj j‖)) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockDiagonal T Tj := by
  sorry

/-- **Theorem 1.1(a)** (paper §3). -/
theorem theorem_1_1_a {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)] [∀ j, FiniteDimensional ℂ (H j)]
    (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : lp H 2 →L[ℂ] lp H 2) (hT : IsBlockDiagonal T (fun j => A j + Complex.I • B j)) :
    -- lower and upper bounds (1.4)
    (∑' j, frameError (A j) (B j) ≤ dilationCost T) ∧
    (dilationCost T ≤ 2 * ∑' j, frameError (A j) (B j)) ∧
    -- existence of S, M with T ⊕ S − M ∈ S₂ iff the sum is finite, with S almost normal
    (∑' j, frameError (A j) (B j) < ⊤ →
      ∃ (K : HSpace) (S : K.carrier →L[ℂ] K.carrier) (P : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K)
        (M : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K),
        IsDirectSum T S P ∧ IsStarNormal M ∧ IsHS (P - M) ∧
        IsTraceClass (star S * S - S * star S)) ∧
    (∑' j, frameError (A j) (B j) < ⊤ ↔
      ∃ (K : HSpace) (S : K.carrier →L[ℂ] K.carrier) (P : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K)
        (M : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K),
        IsDirectSum T S P ∧ IsStarNormal M ∧ IsHS (P - M)) ∧
    -- compact case
    (IsCompactOperator ⇑T → ∑' j, frameError (A j) (B j) < ⊤ →
      ∃ (K : HSpace) (S : K.carrier →L[ℂ] K.carrier) (P : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K)
        (M : Amb (lp H 2) K →L[ℂ] Amb (lp H 2) K),
        IsDirectSum T S P ∧ IsStarNormal M ∧ IsHS (P - M) ∧
        IsCompactOperator ⇑S ∧ IsCompactOperator ⇑M) := by
  sorry

/-! ## E. Section 4: signed shifts on the torus (Z/LZ)² -/

section Torus

/-- The torus (Z/LZ)² with its standard orthonormal basis e_{p,q}. -/
abbrev Torus (L : ℕ) [NeZero L] : Type := EuclideanSpace ℂ (ZMod L × ZMod L)

/-- Sign s(p,q) = −1 iff p = 0 and 1 ≤ q ≤ L/2, else +1. -/
def sgnS (L : ℕ) (p q : ZMod L) : ℝ :=
  if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- Matrix of U e_{p,q} = s(p,q) e_{p+1,q}; V e_{p,q} = e_{p,q+1}. -/
def Umat (L : ℕ) [NeZero L] : Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℂ :=
  fun x y => if x = (y.1 + 1, y.2) then ((sgnS L y.1 y.2 : ℝ) : ℂ) else 0

def Vmat (L : ℕ) [NeZero L] : Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℂ :=
  fun x y => if x = (y.1, y.2 + 1) then 1 else 0

def Ut (L : ℕ) [NeZero L] : Torus L →L[ℂ] Torus L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat L)
def Vt (L : ℕ) [NeZero L] : Torus L →L[ℂ] Torus L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Vmat L)

/-- Orthogonal projection onto span{e_x : x ∈ S}. -/
def Pt (L : ℕ) [NeZero L] (S : Finset (ZMod L × ZMod L)) : Torus L →L[ℂ] Torus L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x => if x ∈ S then (1 : ℂ) else 0)

/-- Integer points of the lattice boundary of [−r, r+1]². -/
def boundaryZ (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)) ×ˢ (Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1))).filter
    (fun z => z.1 = -(r : ℤ) ∨ z.1 = (r : ℤ) + 1 ∨ z.2 = -(r : ℤ) ∨ z.2 = (r : ℤ) + 1)

/-- The loop γ_r in the torus. -/
def loopPts (L : ℕ) [NeZero L] (r : ℕ) : Finset (ZMod L × ZMod L) :=
  (boundaryZ r).image fun z => ((z.1 : ZMod L), (z.2 : ZMod L))

/-- ℓ_r = 4(2r+1), the number of edges (and vertices) of γ_r. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- Routine: for L = 8m and r < m, γ_r has ℓ_r distinct vertices. -/
lemma card_loopPts (L m : ℕ) [NeZero L] (hL : L = 8 * m) (r : ℕ) (hr : r < m) :
    (loopPts L r).card = loopLen r := by
  sorry

/-- Routine: the loops γ_r (r < m) are pairwise vertex-disjoint (paper §4). -/
lemma loopPts_disjoint (L m : ℕ) [NeZero L] (hL : L = 8 * m) {r s : ℕ} (hr : r < m)
    (hs : s < m) (hrs : r ≠ s) : Disjoint (loopPts L r) (loopPts L s) := by
  sorry

/-- W_L = ∑_{r<m} 4 ℓ_r⁻² P_r  (4.2). -/
def Wt (L : ℕ) [NeZero L] (m : ℕ) : Torus L →L[ℂ] Torus L :=
  ∑ r ∈ Finset.range m, ((4 / (loopLen r : ℝ) ^ 2 : ℝ) : ℂ) • Pt L (loopPts L r)

/-- **Lemma 4.1.** ‖[U,V]‖₂² = 8 and ‖[A_L,B_L]‖₁ ≤ 4, with A_L = Re U, B_L = Re V. -/
lemma lemma_4_1_hs (L : ℕ) [NeZero L] : hsSq (comm' (Ut L) (Vt L)) = ENNReal.ofReal 8 := by
  sorry

lemma lemma_4_1_tr (L : ℕ) [NeZero L] :
    traceNorm (comm' (reOp (Ut L)) (reOp (Vt L))) ≤ ENNReal.ofReal 4 := by
  sorry

/-- **Lemma 4.2.** For ζ, η ∈ 𝕋 and u ∈ H_L:  ‖(U−ζ)u‖² + ‖(V−η)u‖² ≥ ⟨W_L u, u⟩. -/
lemma lemma_4_2 (L m : ℕ) [NeZero L] (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1)
    (hη : ‖η‖ = 1) (u : Torus L) :
    (⟪Wt L m u, u⟫_ℂ).re ≤ ‖(Ut L - ζ • 1) u‖ ^ 2 + ‖(Vt L - η • 1) u‖ ^ 2 := by
  sorry

/-- **(4.3)** Tr W_L ≥ ½ log(L/4). -/
lemma lemma_4_3 (L m : ℕ) [NeZero L] (hL : L = 8 * m) (hm : 1 ≤ m) :
    (Real.log ((L : ℝ) / 4)) / 2 ≤ (trC (Wt L m)).re := by
  sorry

end Torus

/-! ## F. Section 5: logarithmic growth -/

section Growth

/-- Test function f in Section 5: smooth on 𝕋, 0 ≤ f ≤ 1, f(z) = 0 unless Im z ≥ 1/2,
f not identically zero on 𝕋. -/
def IsTestFunction (f : ℂ → ℂ) : Prop :=
  (ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => f (Complex.exp (θ * Complex.I)))) ∧
  (∀ z : ℂ, ‖z‖ = 1 → (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1) ∧
  (∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0) ∧
  (∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0)

/-- Existence of a test function (routine: periodised smooth bump). -/
lemma exists_test_function : ∃ f : ℂ → ℂ, IsTestFunction f := by
  sorry

/-- Unitary powers R^k for k ∈ ℤ. -/
def upow {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (k : ℤ) : E →L[ℂ] E :=
  if 0 ≤ k then R ^ k.toNat else (star R) ^ (-k).toNat

/-- Functional calculus of a unitary via an absolutely convergent Fourier series:
f(R) = ∑_k c_k R^k. (Derived from Mathlib's `cfc` plus uniform convergence.) -/
lemma cfc_eq_fourier {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : ℂ → ℂ) (c : ℤ → ℂ) (hc : Summable fun k : ℤ => ‖(k : ℝ)‖ * ‖c k‖)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → f z = ∑' k : ℤ, c k * z ^ k)
    (R : E →L[ℂ] E) (hR : IsStarNormal R) (hRu : star R * R = 1) :
    cfc f R = ∑' k : ℤ, c k • upow R k := by
  sorry

/-- **Step 2 of Prop 5.1**: ‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂ for unitary R, with
N_f = ∑_k |k| |c_k|. -/
lemma commutator_fourier_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (c : ℤ → ℂ) (hc : Summable fun k : ℤ => ‖(k : ℝ)‖ * ‖c k‖)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → f z = ∑' k : ℤ, c k * z ^ k)
    (R : E →L[ℂ] E) (hRu : star R * R = 1 ∧ R * star R = 1) (X : E →L[ℂ] E) :
    hsSq (comm' X (cfc f R)) ≤
      ENNReal.ofReal ((∑' k : ℤ, ‖(k : ℝ)‖ * ‖c k‖) ^ 2) * hsSq (comm' X R) := by
  sorry

/-- Pointwise bound on 𝕋 (Prop 5.1, Step 1): for ζ with Re ζ = x ∈ [−1,1], Im ζ ≥ 0,
|(z−ζ) f(z)| ≤ 4 |Re z − x| for z ∈ 𝕋. -/
lemma pointwise_bound (f : ℂ → ℂ) (hf : IsTestFunction f) (x : ℝ) (hx : |x| ≤ 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hre : ζ.re = x) (him : 0 ≤ ζ.im) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(z - ζ) * f z‖ ≤ 4 * |z.re - x| := by
  sorry

/-- Functional-calculus consequence of `pointwise_bound`:
‖(U−ζ) f(U) v‖ ≤ 4 ‖(Re U − x) v‖ for unitary U. -/
lemma functional_calculus_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (hf : IsTestFunction f) (U : E →L[ℂ] E)
    (hU : star U * U = 1 ∧ U * star U = 1) (x : ℝ) (hx : |x| ≤ 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hre : ζ.re = x) (him : 0 ≤ ζ.im) (v : E) :
    ‖((U - ζ • 1) * cfc f U) v‖ ≤ 4 * ‖(reOp U - (x : ℂ) • 1) v‖ := by
  sorry

/-- Step 3 (main term): for L ≥ L₀ and every standard basis vector e,
‖F* e‖² ≥ g₀²/4, where F = f(U) f(V) and g₀ = ∑_k |c_k|² > 0. -/
lemma main_term_lower_bound (f : ℂ → ℂ) (hf : IsTestFunction f) (c : ℤ → ℂ)
    (hc : Summable fun k : ℤ => ‖(k : ℝ)‖ * ‖c k‖)
    (hfc : ∀ z : ℂ, ‖z‖ = 1 → f z = ∑' k : ℤ, c k * z ^ k) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L →
      ∀ (p q : ZMod L), (1 / 4 : ℝ) * (∑' k : ℤ, ‖c k‖ ^ 2) ^ 2 ≤
        ‖star (cfc f (Ut L) * cfc f (Vt L)) (EuclideanSpace.single (p, q) (1 : ℂ))‖ ^ 2 := by
  sorry

/-- **Proposition 5.1.** d(A_L, B_L) ≥ c log L − C₀ for all L ∈ 8ℕ. -/
theorem prop_5_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
      ENNReal.ofReal (c * Real.log (L : ℝ) - C0) ≤ frameError (reOp (Ut L)) (reOp (Vt L)) := by
  sorry

end Growth

/-! ## G. Section 6: the compact example, Theorem 1.1(b) -/

/-- L_j = 8·2^{8^{j+1}} (paper: L_j = 8·2^{8^j} for j ≥ 1; we index j from 0). -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))

instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- λ_j = 2^{−(j+1)} (paper: λ_j = 2^{−j} for j ≥ 1). -/
def lam (j : ℕ) : ℝ := 1 / 2 ^ (j + 1)

/-- **Theorem 1.1(b)**: a compact T with [T*,T] ∈ S₁ such that T ⊕ S − M ∉ S₂ for all
bounded S and bounded normal M. The operator is the block sum ⊕ λ_j (A_{L_j} + i B_{L_j}). -/
theorem theorem_1_1_b :
    ∃ T : lp (fun j => Torus (Lseq j)) 2 →L[ℂ] lp (fun j => Torus (Lseq j)) 2,
      IsBlockDiagonal T (fun j => ((lam j : ℝ) : ℂ) •
          (reOp (Ut (Lseq j)) + Complex.I • reOp (Vt (Lseq j)))) ∧
      IsCompactOperator ⇑T ∧
      IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : HSpace) (S : K.carrier →L[ℂ] K.carrier)
        (P : Amb (lp (fun j => Torus (Lseq j)) 2) K →L[ℂ] Amb (lp (fun j => Torus (Lseq j)) 2) K)
        (M : Amb (lp (fun j => Torus (Lseq j)) 2) K →L[ℂ] Amb (lp (fun j => Torus (Lseq j)) 2) K),
        IsDirectSum T S P → IsStarNormal M → ¬ IsHS (P - M) := by
  sorry

end NormalDilation
