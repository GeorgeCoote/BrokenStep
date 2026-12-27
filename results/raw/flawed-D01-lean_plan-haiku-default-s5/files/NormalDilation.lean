import Mathlib

/-!
# Lean skeleton: normal dilations of block-diagonal operators modulo Hilbert–Schmidt

Formal statements for the proof of Theorem 1.1 in `paper.pdf`.  See `PLAN.md` for the
architecture and the proof strategy.

Conventions in this file
* `theorem … := sorry`  : a result of the paper (or a helper lemma) still to be proved.
* `axiom`               : a standard result from the literature that is not in Mathlib.
* `def … := sorry`      : a construction still to be written (its specification is given
                          by the lemma that follows it).
* Inner products: Mathlib's `inner ℂ x y` is conjugate-linear in `x`.  The paper's `⟨u, ψ⟩`
  (linear in `u`) is `inner ℂ ψ u` here.  Only moduli of inner products occur in the frame
  error, so this only matters for the trace identity `parseval_trace`.
* Operator norms are `‖·‖` on `→L[ℂ]`; the Hilbert–Schmidt and trace-class norms are defined
  below, since Mathlib has neither.
-/

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace NormalDilation

/-! ## 0. Schatten classes -/

section Schatten

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Squared Hilbert–Schmidt norm `‖X‖₂²`, as a supremum over finite orthonormal families.
Equals `∞` iff `X` is not Hilbert–Schmidt. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ENNReal.ofReal (‖X (e i)‖ ^ 2)

/-- Hilbert–Schmidt norm `‖X‖₂` (real-valued; meaningful only when `IsHS X`). -/
def hsNorm (X : E →L[ℂ] F) : ℝ := Real.sqrt (hsSq X).toReal

/-- `X ∈ S₂`. -/
def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ⊤

/-- Trace norm `‖X‖₁ = Tr |X|`, as a supremum over finite orthonormal pairs
`(eᵢ)`, `(fᵢ)` of `∑ᵢ |⟨X eᵢ, fᵢ⟩|` (a standard equivalent description). -/
def traceNorm (X : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → E) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ENNReal.ofReal ‖inner ℂ (X (e i)) (f i)‖

/-- `X ∈ S₁`. -/
def IsTraceClass (X : E →L[ℂ] E) : Prop := traceNorm X < ⊤

/-- `T` is almost normal: `[T*, T] = T*T − TT*` is trace class. -/
def IsAlmostNormal (T : E →L[ℂ] E) : Prop := IsTraceClass (star T * T - T * star T)

/-- Matrix acting on Euclidean space (`Matrix.toEuclideanCLM` with the field fixed to `ℂ`). -/
def matCLM {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) M

/-- Real part `Re T = (T + T*)/2`. -/
def reOp (T : E →L[ℂ] E) : E →L[ℂ] E := (2 : ℂ)⁻¹ • (T + star T)

/-- Imaginary part `Im T = (T − T*)/(2i)`, so `T = Re T + i Im T`. -/
def imOp (T : E →L[ℂ] E) : E →L[ℂ] E := (2 * Complex.I)⁻¹ • (T - star T)

/-! Standard facts about Schatten classes (not in Mathlib; textbook material). -/

/-- `‖X*‖₂ = ‖X‖₂`. -/
axiom axiom_hsSq_adjoint (X : E →L[ℂ] F) : hsSq (ContinuousLinearMap.adjoint X) = hsSq X

/-- `‖X‖₂² = ‖Re X‖₂² + ‖Im X‖₂²` (Tr[Re X, Im X] = 0 for Hilbert–Schmidt operators). -/
axiom axiom_hsSq_re_im (X : E →L[ℂ] E) : hsSq X = hsSq (reOp X) + hsSq (imOp X)

/-- Product of two Hilbert–Schmidt operators is trace class, with `‖XY‖₁ ≤ ‖X‖₂ ‖Y‖₂`. -/
axiom axiom_hs_mul_hs_trace (X Y : E →L[ℂ] E) (hX : IsHS X) (hY : IsHS Y) :
    IsTraceClass (X * Y)

/-- Bounded times Hilbert–Schmidt is Hilbert–Schmidt, with `‖XY‖₂ ≤ ‖X‖ ‖Y‖₂`. -/
axiom axiom_hsSq_comp_le (X : F →L[ℂ] F) (Y : E →L[ℂ] F) :
    hsSq (X.comp Y) ≤ ENNReal.ofReal (‖X‖ ^ 2) * hsSq Y

/-- Projection splitting: for an orthogonal projection `P`, `‖PY‖₂² + ‖(1−P)Y‖₂² = ‖Y‖₂²`. -/
axiom axiom_hsSq_split (P : F →L[ℂ] F) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (Y : E →L[ℂ] F) : hsSq (P.comp Y) + hsSq ((1 - P).comp Y) = hsSq Y

/-- Trace of a finite-dimensional operator is the sum over any Parseval frame:
`∑ ν ⟨X ψ_ν, ψ_ν⟩ = Tr X`.  (Provable by polarisation; listed here as a target lemma.) -/
theorem parseval_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {n : ℕ} (ψ : Fin n → H) (hψ : ∀ u : H, ∑ ν, ‖inner ℂ (ψ ν) u‖ ^ 2 = ‖u‖ ^ 2)
    (X : H →L[ℂ] H) :
    ∑ ν, inner ℂ (ψ ν) (X (ψ ν)) = LinearMap.trace ℂ H (X : H →ₗ[ℂ] H) := by
  sorry

end Schatten

/-! ## 1. Frame error -/

section FrameError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval frame: `∑ ν |⟨u, ψ_ν⟩|² = ‖u‖²` for all `u` (paper's convention). -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖inner ℂ (ψ ν) u‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error `d(A, B)` of (1.2): infimum over finite Parseval frames and real labels. -/
def frameError (A B : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → H) (_ : IsParseval ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ∑ ν, (ENNReal.ofReal (‖(A - ((x ν : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2) +
          ENNReal.ofReal (‖(B - ((y ν : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2))

/-- (1.3): `d(λA, λB) = λ² d(A, B)` for real `λ`. -/
theorem frameError_smul (A B : H →L[ℂ] H) (r : ℝ) :
    frameError (((r : ℝ) : ℂ) • A) (((r : ℝ) : ℂ) • B) = ENNReal.ofReal (r ^ 2) * frameError A B := by
  sorry

end FrameError

/-! ## 2. Frame errors and intertwiners (Section 2) -/

section Intertwiners

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Standard fact (joint spectral theorem, not in Mathlib): commuting bounded self-adjoint `C`, `D`
can be simultaneously approximated in norm by operators of the form `∑ₖ xₖ Eₖ`, `∑ₖ yₖ Eₖ`
for one finite partition of unity `Eₖ` by orthogonal projections. -/
axiom axiom_joint_spectral_approx (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧
      ‖C - ∑ k, ((x k : ℝ) : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, ((y k : ℝ) : ℂ) • E k‖ ≤ δ

/-- Lemma 2.1(i), finite-spectrum case (the paper's first paragraph of the proof). -/
theorem lemma_2_1_i_finite (A B : H →L[ℂ] H) (J : H →L[ℂ] K) (hJ : Isometry J)
    (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ)
    (hE : ∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) (hEo : ∀ k l, k ≠ l → E k * E l = 0)
    (hEs : ∑ k, E k = 1) :
    frameError A B ≤
      hsSq ((∑ k, ((x k : ℝ) : ℂ) • E k).comp J - J.comp A) +
      hsSq ((∑ k, ((y k : ℝ) : ℂ) • E k).comp J - J.comp B) := by
  sorry

/-- Lemma 2.1(i): general case, `d(A,B) ≤ ‖CJ − JA‖₂² + ‖DJ − JB‖₂²`.
Uses `axiom_joint_spectral_approx` and a limit δ → 0. -/
theorem lemma_2_1_i (A B : H →L[ℂ] H) (J : H →L[ℂ] K) (hJ : Isometry J)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ hsSq (C.comp J - J.comp A) + hsSq (D.comp J - J.comp B) := by
  sorry

/-- Lemma 2.1(ii): a Parseval frame with labels gives an isometry `J : H → ℂⁿ` and diagonal
`C = diag(x)`, `D = diag(y)` whose intertwining error is exactly the frame sum. -/
theorem lemma_2_1_ii (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) :
    ∃ J : H →L[ℂ] EuclideanSpace ℂ (Fin n),
      Isometry J ∧
      hsSq ((matCLM (Matrix.diagonal fun ν => ((x ν : ℝ) : ℂ))).comp J - J.comp A) +
      hsSq ((matCLM (Matrix.diagonal fun ν => ((y ν : ℝ) : ℂ))).comp J - J.comp B) =
        ∑ ν, (ENNReal.ofReal (‖(A - ((x ν : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2) +
              ENNReal.ofReal (‖(B - ((y ν : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)) := by
  sorry

end Intertwiners

/-! ## 3. Direct sums and Theorem 1.1(a) -/

section DirectSums

/-- Operator `T ⊕ S` on the Hilbert direct sum `H ⊕ K = WithLp 2 (H × K)`:
`(u, v) ↦ (T u, S v)`. Construction to be written (e.g. via `WithLp.linearEquiv`). -/
def dsumOp {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) := by
  sorry

/-- Block-diagonal operator on a Hilbert sum `⊕ⱼ Hⱼ = lp Hⱼ 2`, from a bounded family of blocks.
Construction to be written; specification given by `blockOp_apply`. -/
def blockOp {ι : Type} {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] (Tj : ∀ j, Hj j →L[ℂ] Hj j) (hb : ∃ C, ∀ j, ‖Tj j‖ ≤ C) :
    lp Hj 2 →L[ℂ] lp Hj 2 := by
  sorry

theorem blockOp_apply {ι : Type} {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] (Tj : ∀ j, Hj j →L[ℂ] Hj j) (hb : ∃ C, ∀ j, ‖Tj j‖ ≤ C)
    (x : lp Hj 2) (j : ι) : (blockOp Tj hb x) j = Tj j (x j) := by
  sorry

end DirectSums

section Theorem11a

variable {ι : Type} {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)]
  [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, FiniteDimensional ℂ (Hj j)]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Block data: the summands `Hⱼ` of `H = ⊕ⱼ Hⱼ` (Hilbert sum, paper's `H = ⊕ Hⱼ`) and
the self-adjoint pairs `(Aⱼ, Bⱼ)`, with `T` acting blockwise as `Aⱼ + i Bⱼ`. -/
def BlockData (V : ∀ j, Hj j →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ Hj V)
    (T : H →L[ℂ] H) (Aj Bj : ∀ j, Hj j →L[ℂ] Hj j) : Prop :=
  (∀ j, IsSelfAdjoint (Aj j)) ∧ (∀ j, IsSelfAdjoint (Bj j)) ∧
  (∀ j (v : Hj j), T (V j v) = V j (Aj j v + Complex.I • Bj j v))

/-- **Theorem 1.1(a), lower bound** (Section 3, first half).
`∑ⱼ d(Aⱼ, Bⱼ) ≤ ‖T ⊕ S − M‖₂²` for every admissible `(K, S, M)`. -/
theorem thm_1_1_a_lower (V : ∀ j, Hj j →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ Hj V)
    (T : H →L[ℂ] H) (Aj Bj : ∀ j, Hj j →L[ℂ] Hj j) (hblk : BlockData V hV T Aj Bj) :
    ∑' j, frameError (Aj j) (Bj j) ≤
      ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
        hsSq (dsumOp T S - M) := by
  sorry

/-- **Theorem 1.1(a), upper bound** (Section 3, second half).
There are `(K, S, M)` with `‖T ⊕ S − M‖₂² ≤ 2 ∑ⱼ d(Aⱼ, Bⱼ) + ε` for every `ε > 0`. -/
theorem thm_1_1_a_upper (V : ∀ j, Hj j →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ Hj V)
    (T : H →L[ℂ] H) (Aj Bj : ∀ j, Hj j →L[ℂ] Hj j) (hblk : BlockData V hV T Aj Bj) :
    ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
        hsSq (dsumOp T S - M) ≤ 2 * ∑' j, frameError (Aj j) (Bj j) := by
  sorry

/-- **Theorem 1.1(a), "in particular"**: an HS perturbation of a normal operator exists iff the
summability condition holds. -/
theorem thm_1_1_a_iff (V : ∀ j, Hj j →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ Hj V)
    (T : H →L[ℂ] H) (Aj Bj : ∀ j, Hj j →L[ℂ] Hj j) (hblk : BlockData V hV T Aj Bj) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
        IsHS (dsumOp T S - M)) ↔
      ∑' j, frameError (Aj j) (Bj j) < ⊤ := by
  sorry

/-- **Theorem 1.1(a), extra properties**: `S` can be taken almost normal, and if `T` is compact,
then `S` and `M` can be taken compact. -/
theorem thm_1_1_a_extra (V : ∀ j, Hj j →ₗᵢ[ℂ] H) (hV : IsHilbertSum ℂ Hj V)
    (T : H →L[ℂ] H) (Aj Bj : ∀ j, Hj j →L[ℂ] Hj j) (hblk : BlockData V hV T Aj Bj)
    (hfin : ∑' j, frameError (Aj j) (Bj j) < ⊤) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
        IsHS (dsumOp T S - M) ∧ IsAlmostNormal S) ∧
    (IsCompactOperator (⇑T) →
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (_ : IsStarNormal M),
        IsHS (dsumOp T S - M) ∧ IsCompactOperator (⇑S) ∧ IsCompactOperator (⇑M)) := by
  sorry

/-- Proof-internal step (Section 3, upper bound): the labels can be clamped to `[−‖A‖, ‖A‖]`
without increasing the frame error, so that `‖C_j‖ ≤ ‖A_j‖`.  (The paper's inequality
`‖C_j‖ ≤ ‖J_j A_j‖ + ‖C_j J_j − J_j A_j‖` in (3.2) is not justified as written; see PLAN.md.) -/
theorem clamp_labels_do_not_increase {n : ℕ} (A : H →L[ℂ] H) (ψ : Fin n → H) (x : Fin n → ℝ)
    (hA : IsSelfAdjoint A) :
    ∑ ν, ENNReal.ofReal (‖(A - ((x ν : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2) ≥
      ∑ ν, ENNReal.ofReal (‖(A - ((max (-‖A‖) (min (x ν) ‖A‖) : ℝ) : ℂ) •
        (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2) := by
  sorry

end Theorem11a

/-! ## 4. Signed shifts on the torus (Section 4) -/

section SignedShifts

/-- The torus `(ℤ/Lℤ)²`, with `L` a positive multiple of 8 in applications. -/
abbrev Torus (L : ℕ) [NeZero L] := ZMod L × ZMod L

/-- `ℓ²((ℤ/Lℤ)²)` as a finite-dimensional Hilbert space. -/
abbrev HL (L : ℕ) [NeZero L] := EuclideanSpace ℂ (Torus L)

/-- The sign `s(p,q) = −1` if `p = 0` and `1 ≤ q ≤ L/2`, and `1` otherwise. -/
def sgn (L : ℕ) [NeZero L] (p q : ZMod L) : ℂ :=
  if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- Matrix of `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def Umat (L : ℕ) [NeZero L] : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun b a => if b = (a.1 + 1, a.2) then sgn L a.1 a.2 else 0

/-- Matrix of `V e_{p,q} = e_{p,q+1}`. -/
def Vmat (L : ℕ) [NeZero L] : Matrix (Torus L) (Torus L) ℂ :=
  Matrix.of fun b a => if b = (a.1, a.2 + 1) then 1 else 0

/-- The unitaries `U`, `V` on `ℓ²((ℤ/Lℤ)²)`. -/
def Uop (L : ℕ) [NeZero L] : HL L →L[ℂ] HL L := matCLM (Umat L)
def Vop (L : ℕ) [NeZero L] : HL L →L[ℂ] HL L := matCLM (Vmat L)

/-- `A_L = Re U`, `B_L = Re V`. -/
def AL (L : ℕ) [NeZero L] : HL L →L[ℂ] HL L := reOp (Uop L)
def BL (L : ℕ) [NeZero L] : HL L →L[ℂ] HL L := reOp (Vop L)

/-- Unitarity of `U` and `V` (signed permutations). -/
theorem Uop_unitary (L : ℕ) [NeZero L] : star (Uop L) * Uop L = 1 ∧ Uop L * star (Uop L) = 1 := by
  sorry

theorem Vop_unitary (L : ℕ) [NeZero L] : star (Vop L) * Vop L = 1 ∧ Vop L * star (Vop L) = 1 := by
  sorry

/-- Lemma 4.1(a): `‖[U, V]‖₂² = 8`. -/
theorem lemma_4_1_a (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    hsSq (Uop L * Vop L - Vop L * Uop L) = 8 := by
  sorry

/-- Lemma 4.1(b): `‖[A_L, B_L]‖₁ ≤ 4`. -/
theorem lemma_4_1_b (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := by
  sorry

/-- The lattice boundary `γ_r` of `[−r, r+1]²` in the torus, as a vertex set
(`|γ_r| = ℓ_r = 4(2r+1)` vertices and edges). -/
def ringSet (L : ℕ) [NeZero L] (r : ℕ) : Finset (Torus L) := by
  sorry

/-- Orthogonal projection `P_r` onto the span of `e_{p,q}`, `(p,q) ∈ γ_r`. -/
def Pr (L : ℕ) [NeZero L] (r : ℕ) : HL L →L[ℂ] HL L :=
  matCLM (Matrix.of fun b a => if a ∈ ringSet L r ∧ b = a then 1 else 0)

/-- `W_L = ∑_{r<m} 4 ℓ_r⁻² P_r` for `L = 8m`, with `ℓ_r = 4(2r+1)`. -/
def WL (L : ℕ) [NeZero L] : HL L →L[ℂ] HL L :=
  ∑ r ∈ Finset.range (L / 8), ((4 / ((4 * (2 * (r : ℝ) + 1)) ^ 2) : ℝ) : ℂ) • Pr L r

/-- Lemma 4.2 (the phase/loop argument): for unit complex `ζ, η` and all `u`,
`‖(U − ζ)u‖² + ‖(V − η)u‖² ≥ ⟨W_L u, u⟩`. -/
theorem lemma_4_2 (L : ℕ) [NeZero L] (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    ‖(Uop L - ζ • (1 : HL L →L[ℂ] HL L)) u‖ ^ 2 + ‖(Vop L - η • (1 : HL L →L[ℂ] HL L)) u‖ ^ 2 ≥
      (inner ℂ (WL L u) u).re := by
  sorry

/-- The trace identity (4.3): `Tr W_L = ∑_{r<m} (2r+1)⁻¹ ≥ ½ log(L/4)`. -/
theorem lemma_4_3_trace (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    (LinearMap.trace ℂ (HL L) (WL L : HL L →ₗ[ℂ] HL L)).re ≥ (1 / 2 : ℝ) * Real.log ((L : ℝ) / 4) := by
  sorry

end SignedShifts

/-! ## 5. Logarithmic growth of the frame error (Section 5) -/

section LogGrowth

/-- Test-function hypotheses: `f` smooth on `ℂ` (only its restriction to `𝕋` matters), values in
`[0,1]` on `𝕋`, vanishing on `𝕋` unless `Im z ≥ 1/2`, and not identically zero on `𝕋`. -/
structure TestFun (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ⊤ f
  real_unit_interval : ∀ z : ℂ, ‖z‖ = 1 → f z = (((f z).re : ℝ) : ℂ) ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1
  support_upper : ∀ z : ℂ, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im
  not_zero : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0

/-- Fourier coefficients `cₖ` of `z ↦ f(z)` on the circle `z = e^{iθ}`. -/
def fourierCoeff (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    f (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)

/-- `N_f = ∑ₖ |k| |cₖ|`. -/
def Nf (f : ℂ → ℂ) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖fourierCoeff f k‖

/-- Standard fact: Fourier coefficients of a smooth function decay rapidly, so `N_f < ∞`. -/
axiom axiom_fourier_decay (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) :
    Summable fun k : ℤ => |(k : ℝ)| * ‖fourierCoeff f k‖

/-- Integer power of a unitary `R` (`Rᵏ` for `k ≥ 0`, `(R*)^{−k}` for `k < 0`). -/
def uzpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (k : ℤ) : E →L[ℂ] E :=
  if 0 ≤ k then R ^ k.toNat else (star R) ^ (-k).toNat

/-- Functional calculus on a unitary `R` agrees with the absolutely convergent Fourier series:
`f(R) = ∑ₖ cₖ Rᵏ` (for `f` with `N_f < ∞`).  Provable from `cfc` and uniform convergence. -/
theorem cfc_unitary_eq_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f)
    (R : E →L[ℂ] E) (hR : star R * R = 1 ∧ R * star R = 1) :
    cfc f R = ∑' k : ℤ, fourierCoeff f k • uzpow R k := by
  sorry

/-- Lemma 5.2 / Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂` for unitary `R`. -/
theorem step2_commutator_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f)
    (R X : E →L[ℂ] E) (hR : star R * R = 1 ∧ R * star R = 1) :
    hsNorm (X * cfc f R - cfc f R * X) ≤ Nf f * hsNorm (X * R - R * X) := by
  sorry

/-- Test operator (Step 1): if `Y` satisfies (5.1) then `d(A,B) ≥ Tr Y`. -/
theorem step1_frameError_ge_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E) (hY : IsSelfAdjoint Y)
    (h51 : ∀ (u : E) (x y : ℝ),
      (inner ℂ u (Y u)).re ≤
        ‖(A - ((x : ℝ) : ℂ) • (1 : E →L[ℂ] E)) u‖ ^ 2 + ‖(B - ((y : ℝ) : ℂ) • (1 : E →L[ℂ] E)) u‖ ^ 2) :
    frameError A B ≥ ENNReal.ofReal (LinearMap.trace ℂ E (Y : E →ₗ[ℂ] E)).re := by
  sorry

/-- Step 1 (construction of `Y_L`): `Y_L = (1/32) F*W_L F − K₁*K₁ − (1/16) K₂*K₂` with
`F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)`, satisfies (5.1). -/
theorem step1_YL_satisfies_51 (f : ℂ → ℂ) (hf : TestFun f) (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    let F := cfc f (Uop L) * cfc f (Vop L)
    let K1 := AL L * cfc f (Vop L) - cfc f (Vop L) * AL L
    let K2 := (Vop L * cfc f (Uop L) - cfc f (Uop L) * Vop L) * cfc f (Vop L)
    let YL := (1 / 32 : ℂ) • (star F * WL L * F) - star K1 * K1 - (1 / 16 : ℂ) • (star K2 * K2)
    ∀ (u : HL L) (x y : ℝ),
      (inner ℂ u (YL u)).re ≤
        ‖(AL L - ((x : ℝ) : ℂ) • (1 : HL L →L[ℂ] HL L)) u‖ ^ 2 +
        ‖(BL L - ((y : ℝ) : ℂ) • (1 : HL L →L[ℂ] HL L)) u‖ ^ 2 := by
  sorry

/-- Step 3, diagonal bound: for `L ≥ L₀(f)` and every standard basis vector `e_{p,q}`,
`‖F* e_{p,q}‖² ≥ g₀²/4`, where `g = |f|²` and `g₀ = ĝ(0)`. -/
theorem step3_diagonal_bound (f : ℂ → ℂ) (hf : TestFun f) :
    ∃ L0 : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L0 ≤ L → ∀ p q : ZMod L,
      ‖star (cfc f (Uop L) * cfc f (Vop L)) (EuclideanSpace.single (p, q) (1 : ℂ))‖ ^ 2 ≥
        (fourierCoeff (fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ)) 0).re ^ 2 / 4 := by
  sorry

/-- **Proposition 5.1**: `d(A_L, B_L) ≥ c log L − C₀` for all `L ∈ 8ℕ`. -/
theorem prop_5_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
      ENNReal.ofReal (c * Real.log (L : ℝ) - C0) ≤ frameError (AL L) (BL L) := by
  sorry

end LogGrowth

/-! ## 6. The compact example and Example 6.1 -/

section CompactExample

/-- Block sizes `L_j = 8 · 2^{8^j}` (for block index `j ≥ 1`, here written with `j+1`). -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))

instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- Weights `λ_j = 2^{−j}` (here `λ_j = 2^{−(j+1)}` for block index `j`). -/
def lamseq (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

/-- The Hilbert sum `⊕_j ℓ²((ℤ/L_jℤ)²)` on which the compact example lives. -/
abbrev Hbig := lp (fun j : ℕ => HL (Lseq j)) 2

/-- The blocks `λ_j (A_{L_j} + i B_{L_j})`. -/
def Tblock (j : ℕ) : HL (Lseq j) →L[ℂ] HL (Lseq j) :=
  ((lamseq j : ℝ) : ℂ) • (AL (Lseq j) + Complex.I • BL (Lseq j))

/-- Uniform bound on the blocks (`‖A_L‖, ‖B_L‖ ≤ 1`, so `‖Tblock j‖ ≤ 2 λ_j ≤ 1`). -/
theorem Tblock_bounded : ∃ C, ∀ j, ‖Tblock j‖ ≤ C := by
  sorry

/-- The compact operator `T = ⊕_j λ_j (A_{L_j} + i B_{L_j})` of Theorem 1.1(b). -/
def Tcompact : Hbig →L[ℂ] Hbig := blockOp Tblock Tblock_bounded

/-- Standard fact: the `ℓ²`-sum of Hilbert spaces is a Hilbert sum of its summands
(block inclusions). -/
axiom axiom_lp_isHilbertSum :
    ∃ V : ∀ j : ℕ, HL (Lseq j) →ₗᵢ[ℂ] Hbig, IsHilbertSum ℂ (fun j : ℕ => HL (Lseq j)) V

/-- Compactness of the block operator: norm limit of finite-rank truncations (since `λ_j → 0`). -/
theorem Tcompact_compact : IsCompactOperator (⇑Tcompact) := by
  sorry

/-- `[T*, T] = ⊕_j 2i λ_j² [A_{L_j}, B_{L_j}]` and `∑ⱼ 2 λ_j² ‖[A,B]‖₁ ≤ 8 < ∞`. -/
theorem Tcompact_almost_normal : IsAlmostNormal Tcompact := by
  sorry

/-- **Theorem 1.1(b)**: a compact almost normal `T` with no bounded `S`, `M` such that
`T ⊕ S − M ∈ S₂`. -/
theorem thm_1_1_b :
    IsCompactOperator (⇑Tcompact) ∧ IsAlmostNormal Tcompact ∧
    ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (Hbig × K) →L[ℂ] WithLp 2 (Hbig × K)) (_ : IsStarNormal M),
      ¬ IsHS (dsumOp Tcompact S - M) := by
  sorry

/-- Example 6.1 data: `A = [[0,1],[1,0]]`, `B = [[1,0],[0,−1]]` on `ℂ²`. -/
def exA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  matCLM !![0, 1; 1, 0]
def exB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  matCLM !![1, 0; 0, -1]

/-- **Example 6.1**: `d(A, B) = 2`. -/
theorem example_6_1_frameError : frameError exA exB = 2 := by
  sorry

/-- **Example 6.1**: for real `(λⱼ)`, `T = ⊕ λⱼ (A + iB)` admits the `S, M` of Theorem 1.1
iff `∑ λⱼ² < ∞`, iff `T` is almost normal.  (Here the frame-error side is stated; the
almost-normal side is `IsAlmostNormal` of the block sum, to be added.) -/
theorem example_6_1_iff (ι : Type) (lam : ι → ℝ) :
    (∑' j, frameError (((lam j : ℝ) : ℂ) • exA) (((lam j : ℝ) : ℂ) • exB) < ⊤) ↔
      (∑' j, ENNReal.ofReal (lam j ^ 2) < ⊤) := by
  sorry

end CompactExample

end NormalDilation
