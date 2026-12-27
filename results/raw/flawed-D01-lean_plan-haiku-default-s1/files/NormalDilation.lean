import Mathlib

/-!
# Normal dilations of block-diagonal operators modulo the Hilbert–Schmidt class

Lean 4 / Mathlib skeleton for Theorem 1.1 of `paper.pdf`.

Status: **statements only**. Every `theorem` below has proof `sorry` unless marked otherwise.
The only `axiom`s are standard results from the literature that are not in Mathlib:
* `joint_spectral_partition` (joint spectral theorem for commuting bounded self-adjoint pairs,
  in the finite-resolution form used in the proof of Lemma 2.1(i));
* `fourier_abs_summable` (smooth periodic functions have absolutely summable Fourier series
  with Σ|k||c_k| < ∞).

Conventions:
* Hilbert spaces are `NormedAddCommGroup` + `InnerProductSpace ℂ`. Mathlib's `⟪x, y⟫_ℂ` is
  conjugate-linear in `x`, the paper's is linear in `x`; this only conjugates inner products and
  does not affect any quantity below.
* Hilbert–Schmidt and trace norms are defined basis-free (sup over finite orthonormal families),
  so no basis choice is needed and the values are in `ℝ≥0∞` (`⊤` when the operator is not in the class).
* Block indices are `j : ℕ` (the paper uses `j ≥ 1`; this is a harmless shift).
-/

open scoped InnerProductSpace ENNReal
open Complex (I)
open ContinuousLinearMap

noncomputable section

namespace NormalDilation

/-! ## 1. Basic definitions -/

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A finite Parseval frame: `∑_ν |⟨u, ψ_ν⟩|² = ‖u‖²` for all `u`. -/
def IsParseval {n : ℕ} (ψ : Fin n → E) : Prop :=
  ∀ u : E, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error `d(A, B)` of (1.2): infimum over finite Parseval frames and real labels. -/
def frameError (A B : E →L[ℂ] E) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2)}

/-- Squared Hilbert–Schmidt norm `‖X‖₂²`, basis-free: sup over finite orthonormal families. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ENNReal.ofReal (∑ i, ‖X (e i)‖ ^ 2)

/-- Trace norm `‖X‖₁`, basis-free: `sup ∑ |⟨X e_i, f_i⟩|` over pairs of finite orthonormal families. -/
def trNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal (∑ i, ‖⟪f i, X (e i)⟫_ℂ‖)

/-- `X ∈ S₂` (Hilbert–Schmidt). -/
def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ⊤

/-- `X ∈ S₁` (trace class). -/
def IsTC (X : E →L[ℂ] F) : Prop := trNorm X < ⊤

/-- Almost normal: `[T*, T] ∈ S₁`. -/
def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop :=
  IsTC (star T * T - T * star T)

end Basic

/-! ## 2. Block-diagonal operators and the dilation defect -/

section Blocks

variable (Hj : ℕ → Type) [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, CompleteSpace (Hj j)]

/-- `T` acts blockwise on `H = ⊕_j H_j` with blocks `Tj j`, i.e. `T = ⊕_j T_j`.
(Boundedness of `T` is then automatic since `T` is a continuous linear map, and it is equivalent
to `sup_j ‖T_j‖ < ∞`.) -/
def IsBlockDiag (Tj : ∀ j, Hj j →L[ℂ] Hj j) (T : lp Hj 2 →L[ℂ] lp Hj 2) : Prop :=
  ∀ (x : lp Hj 2) (j : ℕ), (T x) j = Tj j (x j)

/-- Direct sum `T ⊕ S` on `WithLp 2 (E × F)`, with `E = lp Hj 2`, `F = K`. -/
def dsum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun z => WithLp.toLp 2 (T (WithLp.ofLp z).1, S (WithLp.ofLp z).2)
      map_add' := by
        intro x y
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add]
        rw [← WithLp.toLp_add, Prod.mk_add_mk]
      map_smul' := by
        intro c x
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
        rw [← WithLp.toLp_smul, Prod.smul_mk] }
    (‖T‖ + ‖S‖)
    (by sorry) -- routine: ‖(Tx,Sy)‖² = ‖Tx‖² + ‖Sy‖² ≤ (‖T‖+‖S‖)²(‖x‖²+‖y‖²)

/-- The infimum in (1.4): over Hilbert spaces `K`, bounded `S` on `K`, and bounded normal `M`
on `H ⊕ K`, of `‖T ⊕ S − M‖₂²` (`⊤` if not Hilbert–Schmidt). -/
def dilDefect (T : lp Hj 2 →L[ℂ] lp Hj 2) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K)),
    IsStarNormal M ∧ x = hsSq (dsum T S - M)}

end Blocks

/-! ## 3. Standard results from the literature (axioms) -/

section Axioms

/-- Joint spectral theorem, finite-resolution form. For commuting bounded self-adjoint `C, D` on a
Hilbert space `K` and `δ > 0` there is a finite resolution of the identity by mutually orthogonal
projections `E_k` with real labels `x_k, y_k` such that `‖C − ∑ x_k E_k‖ ≤ δ` and
`‖D − ∑ y_k E_k‖ ≤ δ`. (Standard consequence of the joint spectral measure; the paper's proof of
Lemma 2.1(i) performs the same partition argument.) -/
axiom joint_spectral_partition {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : C * D = D * C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → (K →L[ℂ] K)) (x y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (P k)) ∧ (∀ k l, P k * P l = if k = l then P k else 0) ∧
      ∑ k, P k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • P k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • P k‖ ≤ δ

/-- Absolutely summable Fourier expansion of a smooth 2π-periodic function:
`F θ = ∑_k c_k e^{ikθ}` with `∑_k |k| |c_k| < ∞`. -/
axiom fourier_abs_summable (F : ℝ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    ∃ c : ℤ → ℂ, Summable (fun k : ℤ => (|(k : ℝ)|) * ‖c k‖) ∧
      ∀ θ : ℝ, F θ = ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ : ℂ) * I)

end Axioms

/-! ## 4. Theorem 1.1(a): the summability criterion -/

section PartA

variable (Hj : ℕ → Type) [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
  [∀ j, FiniteDimensional ℂ (Hj j)]

/-- Lemma 2.1(ii): a finite Parseval frame gives an isometry `J : H → ℂⁿ` with the frame-error
identity. (Finite-dimensional `H`.) -/
theorem lem_2_1_ii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (A B : H →L[ℂ] H) (x y : Fin n → ℝ) :
    -- `J u = (⟨u, ψ_ν⟩)_ν`, `C = diag(x_ν)`, `D = diag(y_ν)`
    ∃ J : H →L[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u, ‖J u‖ = ‖u‖) ∧
      hsSq ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))).comp J - J.comp A)
        + hsSq ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))).comp J - J.comp B)
      = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)) := by
  sorry

/-- Lemma 2.1(i), special case: finitely many orthogonal projections `E_k` (resolution of identity)
with labels, `C = ∑ x_k E_k`, `D = ∑ y_k E_k`. -/
theorem lem_2_1_i_simple {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    {n : ℕ} (P : Fin n → (K →L[ℂ] K)) (x y : Fin n → ℝ)
    (hP : ∀ k, IsSelfAdjoint (P k)) (hPP : ∀ k l, P k * P l = if k = l then P k else 0)
    (hsum : ∑ k, P k = 1) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq ((∑ k, (x k : ℂ) • P k).comp J - J.comp A) +
      hsSq ((∑ k, (y k : ℂ) • P k).comp J - J.comp B) := by
  sorry

/-- Lemma 2.1(i), general case (uses `joint_spectral_partition`). -/
theorem lem_2_1_i {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : C * D = D * C) :
    ENNReal.ofReal (frameError A B) ≤ hsSq (C.comp J - J.comp A) + hsSq (D.comp J - J.comp B) := by
  sorry

/-- (1.1): for `T = A + iB` with `A, B` self-adjoint, `[T*, T] = 2i[A, B]`. -/
theorem comm_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    star (A + I • B) * (A + I • B) - (A + I • B) * star (A + I • B)
      = (2 * I) • (A * B - B * A) := by
  sorry

/-- Parallelogram law for HS norms: `‖X+Y‖₂² + ‖X−Y‖₂² = 2‖X‖₂² + 2‖Y‖₂²`. -/
theorem hsSq_parallelogram {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (X Y : H →L[ℂ] K) :
    hsSq (X + Y) + hsSq (X - Y) = 2 * hsSq X + 2 * hsSq Y := by
  sorry

/-- HS norm is invariant under adjoints. -/
theorem hsSq_adjoint {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (X : H →L[ℂ] K) :
    hsSq (ContinuousLinearMap.adjoint X) = hsSq X := by
  sorry

/-- Pythagoras for HS norms along a complementary pair of orthogonal projections `P + Q = 1`. -/
theorem hsSq_split {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P Q : K →L[ℂ] K) (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (hPP : P * P = P)
    (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hsum : P + Q = 1) (X : H →L[ℂ] K) :
    hsSq X = hsSq (P.comp X) + hsSq (Q.comp X) := by
  sorry

/-- Lower bound in Theorem 1.1(a): `∑_j d(A_j,B_j) ≤ ‖T ⊕ S − M‖₂²` for every admissible `(K,S,M)`.
Proof plan: `M = C + iD` (commuting self-adjoint parts), apply `lem_2_1_i` on each block `J_j`,
use `CJ_j − J_jA_j = −(Re E)J_j`, and the orthogonality of the ranges of the `J_j`. -/
theorem thm_1_1_a_lower (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp Hj 2 →L[ℂ] lp Hj 2)
    (hT : IsBlockDiag Hj (fun j => A j + I • B j) T) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilDefect Hj T := by
  sorry

/-- Upper bound in Theorem 1.1(a): `inf ‖T ⊕ S − M‖₂² ≤ 2 ∑_j d(A_j,B_j)`.
Proof plan: choose near-optimal frames (Lemma 2.1(ii)), build `C_j, D_j`, `M₀ = ⊕(C_j + iD_j)`
(normal, bounded by (3.2)), `J = ⊕J_j`, `Q = 1 − JJ*`, `K = QK₀`, `S = QM₀|_K`,
`M = W* M₀ W` with `W(u,v) = Ju + v`, and the block identity (3.4) plus the parallelogram law. -/
theorem thm_1_1_a_upper (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp Hj 2 →L[ℂ] lp Hj 2)
    (hT : IsBlockDiag Hj (fun j => A j + I • B j) T) :
    dilDefect Hj T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) := by
  sorry

/-- Theorem 1.1(a), combined form (1.4). -/
theorem thm_1_1_a (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp Hj 2 →L[ℂ] lp Hj 2)
    (hT : IsBlockDiag Hj (fun j => A j + I • B j) T) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ dilDefect Hj T ∧
    dilDefect Hj T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) :=
  ⟨thm_1_1_a_lower Hj A B hA hB T hT, thm_1_1_a_upper Hj A B hA hB T hT⟩

/-- Theorem 1.1(a), consequences: a dilation with `T ⊕ S − M ∈ S₂` exists iff the frame errors are
summable; in that case `S` can be taken almost normal; if `T` is compact then `S`, `M` can be taken
compact. -/
theorem thm_1_1_a_iff (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp Hj 2 →L[ℂ] lp Hj 2)
    (hT : IsBlockDiag Hj (fun j => A j + I • B j) T) :
    (dilDefect Hj T < ⊤ ↔ Summable (fun j => frameError (A j) (B j))) := by
  sorry

theorem thm_1_1_a_almostNormal_compact (A B : ∀ j, Hj j →L[ℂ] Hj j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp Hj 2 →L[ℂ] lp Hj 2)
    (hT : IsBlockDiag Hj (fun j => A j + I • B j) T)
    (hsum : Summable (fun j => frameError (A j) (B j))) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Hj 2 × K) →L[ℂ] WithLp 2 (lp Hj 2 × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M) ∧ IsAlmostNormal S ∧
      (IsCompactOperator ⇑T → IsCompactOperator ⇑S ∧ IsCompactOperator ⇑M) := by
  sorry

end PartA

/-! ## 5. The torus shifts (Section 4 of the paper) -/

section Torus

/-- The torus `(ℤ/Lℤ)²` realised as `Fin L × Fin L` (avoids a `NeZero` instance). -/
abbrev Torus (L : ℕ) := EuclideanSpace ℂ (Fin L × Fin L)

/-- Sign `s(p,q) = −1` if `p = 0` and `1 ≤ q ≤ L/2`, else `1`. -/
def signs (L : ℕ) (p q : Fin L) : ℂ :=
  if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- Matrix of `U e_{p,q} = s(p,q) e_{p+1,q}` (`finRotate` is the cyclic shift on `Fin L`). -/
def matU (L : ℕ) : Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  fun x y => if x = (finRotate L y.1, y.2) then signs L y.1 y.2 else 0

/-- Matrix of `V e_{p,q} = e_{p,q+1}`. -/
def matV (L : ℕ) : Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  fun x y => if x = (y.1, finRotate L y.2) then 1 else 0

/-- The unitary `U` on `ℓ²((Z/L)²)`. -/
def opU (L : ℕ) : Torus L →L[ℂ] Torus L := Matrix.toEuclideanCLM (𝕜 := ℂ) (matU L)

/-- The unitary `V` on `ℓ²((Z/L)²)`. -/
def opV (L : ℕ) : Torus L →L[ℂ] Torus L := Matrix.toEuclideanCLM (𝕜 := ℂ) (matV L)

/-- `A_L = Re U = (U + U*)/2`. -/
def opA (L : ℕ) : Torus L →L[ℂ] Torus L := (1 / 2 : ℂ) • (opU L + star (opU L))

/-- `B_L = Re V = (V + V*)/2`. -/
def opB (L : ℕ) : Torus L →L[ℂ] Torus L := (1 / 2 : ℂ) • (opV L + star (opV L))

/-- Lattice boundary of the square `[−r, r+1]²` in `(ℤ/L)²`; `ℓ_r = 4(2r+1)` vertices. -/
def loopSet (L r : ℕ) : Set (Fin L × Fin L) :=
  {x | ∃ a b : ℤ,
    ((x.1.val : ℤ) - a) % (L : ℤ) = 0 ∧ ((x.2.val : ℤ) - b) % (L : ℤ) = 0 ∧
    (((a = -(r : ℤ) ∨ a = r + 1) ∧ -(r : ℤ) ≤ b ∧ b ≤ r + 1) ∨
     ((b = -(r : ℤ) ∨ b = r + 1) ∧ -(r : ℤ) ≤ a ∧ a ≤ r + 1))}

/-- `ℓ_r = 4(2r+1)`, the number of edges of the loop `γ_r`. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- The positive diagonal operator `W_L = ∑_{r<m} 4 ℓ_r^{-2} P_r` of (4.2), `L = 8m`. -/
def WL (L m : ℕ) : Torus L →L[ℂ] Torus L :=
  open Classical in
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x =>
    ∑ r ∈ Finset.range m, if x ∈ loopSet L r then (4 : ℂ) / (loopLen r : ℂ) ^ 2 else 0)

/-- Lemma 4.1: `‖[U,V]‖₂² = 8`. -/
theorem lem_4_1_hs (L : ℕ) : hsSq (opU L * opV L - opV L * opU L) = ENNReal.ofReal 8 := by
  sorry

/-- Lemma 4.1: `‖[A_L, B_L]‖₁ ≤ 4`. -/
theorem lem_4_1_tr (L : ℕ) : trNorm (opA L * opB L - opB L * opA L) ≤ ENNReal.ofReal 4 := by
  sorry

/-- Lemma 4.2: for unimodular `ζ, η`, `‖(U−ζ)u‖² + ‖(V−η)u‖² ≥ ⟨W_L u, u⟩`, with `L = 8m`. -/
theorem lem_4_2 (L m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : Torus L) :
    ‖(opU L - ζ • (1 : Torus L →L[ℂ] Torus L)) u‖ ^ 2 +
      ‖(opV L - η • (1 : Torus L →L[ℂ] Torus L)) u‖ ^ 2
      ≥ (⟪WL L m u, u⟫_ℂ).re := by
  sorry

/-- (4.3): `Tr W_L ≥ (1/2) log(L/4)`. -/
theorem lem_4_3_trace (L m : ℕ) (hL : L = 8 * m) (hm : 1 ≤ m) :
    (LinearMap.trace ℂ (Torus L) (WL L m : Torus L →ₗ[ℂ] Torus L)).re ≥
      (1 / 2 : ℝ) * Real.log ((L : ℝ) / 4) := by
  sorry

end Torus

/-! ## 6. Frame error versus traces; the log growth (Section 5) -/

section Growth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Step 1 of Prop 5.1: a self-adjoint `Y` dominated by the frame-error integrand gives
`d(A,B) ≥ Tr Y`. -/
theorem frameError_ge_trace (A B : H →L[ℂ] H) (Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (hdom : ∀ (u : H) (x y : ℝ),
      (⟪Y u, u⟫_ℂ).re ≤ ‖(A - (x : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2 +
        ‖(B - (y : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := by
  sorry

/-- (1.3): `d(λA, λB) = λ² d(A, B)` for real `λ`. -/
theorem frameError_smul (A B : H →L[ℂ] H) (c : ℝ) :
    frameError ((c : ℂ) • A) ((c : ℂ) • B) = c ^ 2 * frameError A B := by
  sorry

/-- Label clamping (paper §5, Step 1, reused for §3). For self-adjoint `A`, replacing `x` by its
projection onto `[−‖A‖, ‖A‖]` does not increase `‖(A − x)ψ‖`; hence the infimum in (1.2) can be
approximated by frames with `|x_ν| ≤ ‖A‖`, `|y_ν| ≤ ‖B‖`. This is what the paper's bound
`‖C_j‖ ≤ ‖A_j‖ + ε_j^{1/2}` (3.2) actually needs: `‖C_j‖` is the norm on all of `ℂ^{n_j}`, not only
on the range of `J_j`, so an unclamped near-optimal frame does not give it. -/
theorem frameError_clamp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
      (∀ ν, |x ν| ≤ ‖A‖ ∧ |y ν| ≤ ‖B‖) ∧
      ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
            ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2) ≤ frameError A B + ε := by
  sorry

/-- Laurent functional calculus for a unitary `R`: `f(R) = ∑_k c_k R^k`
(with `R^{-k} = (R*)^k`). -/
def laurentOp {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (c : ℤ → ℂ) (R : H' →L[ℂ] H') : H' →L[ℂ] H' :=
  ∑' k : ℤ, c k • (if (0 : ℤ) ≤ k then R ^ k.toNat else (star R) ^ (-k).toNat)

/-- Commutator bound of Step 2: `‖[X, f(R)]‖₂ ≤ (∑_k |k||c_k|) ‖[X, R]‖₂` for unitary `R`.
Stated squared, as `hsSq` is the squared HS norm. -/
theorem comm_fun_HS_bound {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [FiniteDimensional ℂ H'] (X R : H' →L[ℂ] H') (hR1 : star R * R = 1) (hR2 : R * star R = 1)
    (c : ℤ → ℂ) (hc : Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖)) :
    hsSq (X * laurentOp c R - laurentOp c R * X) ≤
      ENNReal.ofReal ((∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2) * hsSq (X * R - R * X) := by
  sorry

/-- Prop 5.1 (main estimate): `d(A_L, B_L) ≥ c log L − C₀` for all `L = 8m`, `m ≥ 1`. -/
theorem prop_5_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ m : ℕ, 1 ≤ m →
      frameError (opA (8 * m)) (opB (8 * m)) ≥ c * Real.log (8 * (m : ℝ)) - C0 := by
  sorry

end Growth

/-! ## 7. Theorem 1.1(b): the compact counterexample -/

section PartB

/-- Block sizes `L_j = 8 · 2^{8^j}` and scalings `λ_j = 2^{-j}` (indexed from `j = 0`). -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)

def lam (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

/-- Existence of a block-diagonal operator with prescribed uniformly bounded blocks. -/
theorem exists_blockDiag (Hj : ℕ → Type) [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] (Tj : ∀ j, Hj j →L[ℂ] Hj j) (C : ℝ)
    (hC : ∀ j, ‖Tj j‖ ≤ C) :
    ∃ T : lp Hj 2 →L[ℂ] lp Hj 2, IsBlockDiag Hj Tj T := by
  sorry

/-- The operator of part (b): `T = ⊕_j λ_j (A_{L_j} + i B_{L_j})`. -/
theorem thm_1_1_b :
    ∃ T : lp (fun j => Torus (Lseq j)) 2 →L[ℂ] lp (fun j => Torus (Lseq j)) 2,
      IsBlockDiag (fun j => Torus (Lseq j))
        (fun j => (lam j : ℂ) • opA (Lseq j) + I • ((lam j : ℂ) • opB (Lseq j))) T ∧
      IsCompactOperator ⇑T ∧
      IsAlmostNormal T ∧
      dilDefect (fun j => Torus (Lseq j)) T = ⊤ := by
  sorry

end PartB

/-! ## 8. Example 6.1: blocks of size two -/

section Example

/-- `A = [[0,1],[1,0]]` on `ℂ²`. -/
def exA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0]

/-- `B = [[1,0],[0,−1]]` on `ℂ²`. -/
def exB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]

/-- Example 6.1: `d(A,B) = 2`. -/
theorem example_6_1_frameError : frameError exA exB = 2 := by
  sorry

/-- Example 6.1 (in the block form): for `T = ⊕_j λ_j (A + iB)` on `⊕ ℂ²` with `λ` bounded,
`T` admits a dilation with `T ⊕ S − M ∈ S₂` iff `∑ λ_j² < ∞` iff `T` is almost normal. -/
theorem example_6_1_iff (lamS : ℕ → ℝ) (hbdd : ∃ C, ∀ j, |lamS j| ≤ C)
    (T : lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2 →L[ℂ] lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2)
    (hT : IsBlockDiag (fun _ : ℕ => EuclideanSpace ℂ (Fin 2))
      (fun j => (lamS j : ℂ) • exA + I • ((lamS j : ℂ) • exB)) T) :
    (dilDefect (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) T < ⊤ ↔ Summable (fun j => (lamS j) ^ 2)) ∧
    (IsAlmostNormal T ↔ Summable (fun j => (lamS j) ^ 2)) := by
  sorry

end Example

end NormalDilation
