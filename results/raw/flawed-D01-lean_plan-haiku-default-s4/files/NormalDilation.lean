import Mathlib

/-!
# Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class

Lean 4 / Mathlib skeleton for the paper in `paper.pdf` (Theorem 1.1).

Conventions
* Mathlib's inner product is conjugate-linear in the FIRST argument.  The paper's
  `⟨u, ψ⟩` (linear in `u`) is written `⟪ψ, u⟫_ℂ` here.
* Frame errors and HS / trace norms live in `ℝ≥0∞`, so infinite sums and `∞` values
  (non-HS, non-trace-class) need no side conditions.

Status
* Every `sorry` is a result of the paper (or an added lemma marked `-- ADDED`) still to be proved.
* `axiom`s are standard facts that are not in Mathlib (Hilbert–Schmidt / trace-class
  ideal calculus, functional calculus estimates, direct sums of Hilbert spaces).
* Definitions are complete; only proofs are missing.

See `PLAN.md` for the proof architecture and the list of gaps found in the paper.
-/

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace NormalDilation

/-! ## 1. Standard facts not in Mathlib (axioms) -/

section Standard

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Squared Hilbert–Schmidt norm `‖X‖₂²` (equal to `∞` if `X ∉ S₂`). -/
opaque hsSq : (E →L[ℂ] F) → ℝ≥0∞

/-- Trace norm `‖X‖₁` (equal to `∞` if `X ∉ S₁`). -/
opaque traceNorm : (E →L[ℂ] E) → ℝ≥0∞

/-- HS norm can be computed in any Hilbert basis of the domain. -/
axiom hsSq_eq_tsum {ι : Type} (b : HilbertBasis ι ℂ E) (X : E →L[ℂ] F) :
    hsSq X = ∑' i, ENNReal.ofReal ‖X (b i)‖ ^ 2

axiom hsSq_adjoint (X : E →L[ℂ] F) : hsSq (adjoint X) = hsSq X

/-- Unitary operators (two-sided inverse given by the adjoint). -/
def IsUnitary' (R : E →L[ℂ] E) : Prop := adjoint R * R = 1 ∧ R * adjoint R = 1

/-- Unitary invariance of the HS norm. -/
axiom hsSq_unitary_mul {U : E →L[ℂ] E} (hU : IsUnitary' U) (X : E →L[ℂ] E) :
    hsSq (U * X) = hsSq X
axiom hsSq_mul_unitary {U : E →L[ℂ] E} (hU : IsUnitary' U) (X : E →L[ℂ] E) :
    hsSq (X * U) = hsSq X

/-- Hölder-type fact: HS · HS is trace class. -/
axiom traceNorm_of_hsSq_mul {X Y : E →L[ℂ] E} (hX : hsSq X < ⊤) (hY : hsSq Y < ⊤) :
    traceNorm (X * Y) < ⊤

axiom traceNorm_add_le (X Y : E →L[ℂ] E) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y

axiom traceNorm_unitary_mul {U : E →L[ℂ] E} (hU : IsUnitary' U) (X : E →L[ℂ] E) :
    traceNorm (U * X) = traceNorm X
axiom traceNorm_mul_unitary {U : E →L[ℂ] E} (hU : IsUnitary' U) (X : E →L[ℂ] E) :
    traceNorm (X * U) = traceNorm X

/-- Integer power of a unitary: `R^k` for `k ≥ 0`, `(R*)^{-k}` for `k < 0`. -/
def zpowU (R : E →L[ℂ] E) (k : ℤ) : E →L[ℂ] E :=
  if 0 ≤ k then R ^ k.toNat else (adjoint R) ^ (-k).toNat

/-- Functional calculus for a unitary expressed through Fourier coefficients
(`f(R) = ∑_k c_k R^k`); this is the form in which the paper uses `f(U)`. -/
axiom cfc_eq_fourier (c : ℤ → ℂ) (hc : Summable fun k : ℤ => ‖c k‖)
    {R : E →L[ℂ] E} (hR : IsUnitary' R) (hsp : ∀ z ∈ spectrum ℂ R, ‖z‖ = 1) :
    cfc (fun z : ℂ => ∑' k : ℤ, c k * z ^ k) R = ∑' k : ℤ, c k • zpowU R k

/-- Spectral (pointwise-to-operator) monotonicity of the functional calculus for normal
operators: `‖g(R)v‖ ≤ ‖h(R)v‖` whenever `|g| ≤ |h|` on the spectrum. -/
axiom cfc_vec_norm_le {R : E →L[ℂ] E} [IsStarNormal R] (g h : ℂ → ℂ)
    (hg : ContinuousOn g (spectrum ℂ R)) (hh : ContinuousOn h (spectrum ℂ R))
    (hgh : ∀ z ∈ spectrum ℂ R, ‖g z‖ ≤ ‖h z‖) (v : E) :
    ‖cfc g R v‖ ≤ ‖cfc h R v‖

end Standard

/-! ## 2. Frame error (paper, eq. (1.2)) -/

section FrameError

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `(ψ_ν)_{ν<n}` is a Parseval frame: `∑_ν |⟨u,ψ_ν⟩|² = ‖u‖²` for all `u`.
Paper's `⟨u,ψ⟩` is `⟪ψ, u⟫_ℂ` in Mathlib's convention. -/
def IsParseval {n : ℕ} (ψ : Fin n → E) : Prop :=
  ∀ u : E, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The summand of (1.2) for a given finite frame and labels. -/
def frameSum {n : ℕ} (A B : E →L[ℂ] E) (ψ : Fin n → E) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  ∑ ν, (ENNReal.ofReal ‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2
      + ENNReal.ofReal ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)

/-- Frame error `d(A,B)` of (1.2): infimum over all finite Parseval frames and real labels. -/
def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → E) (_ : IsParseval ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    frameSum A B ψ x y

/-- Analysis map `u ↦ (⟨u,ψ_ν⟩)_ν ∈ ℂⁿ` of a frame (paper's `J` in Lemma 2.1(ii)). -/
def frameAnalysis [FiniteDimensional ℂ E] {n : ℕ} (ψ : Fin n → E) :
    E →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun ν => ⟪ψ ν, u⟫_ℂ)
      map_add' := by intro u v; ext ν; simp [inner_add_right]
      map_smul' := by intro c u; ext ν; simp [inner_smul_right] }

/-- ADDED (not in paper): frame labels can be clipped to the spectral box of `A`, `B`
without increasing the frame sum.  Needed to bound `‖C_j‖` in §3 (see PLAN.md, gap 1). -/
theorem frameSum_clip [FiniteDimensional ℂ E] (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {n : ℕ} (ψ : Fin n → E) (hψ : IsParseval ψ) (x y : Fin n → ℝ) :
    ∃ x' y' : Fin n → ℝ, (∀ ν, |x' ν| ≤ ‖A‖) ∧ (∀ ν, |y' ν| ≤ ‖B‖) ∧
      frameSum A B ψ x' y' ≤ frameSum A B ψ x y := by
  sorry

end FrameError

/-! ## 3. Intertwining lemma (paper, Lemma 2.1) -/

section Intertwining

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1(i): if `J : E → K` is an isometry and `C, D` are commuting bounded
self-adjoint operators on `K`, the frame error is bounded by the HS cost of intertwining. -/
theorem lemma21_i [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) (J : E →L[ℂ] K)
    (hJ : ∀ h : E, ‖J h‖ = ‖h‖) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ hsSq (C.comp J - J.comp A) + hsSq (D.comp J - J.comp B) := by
  sorry

/-- diagonal operator `diag(x_ν)` on `ℂⁿ` -/
def diagCLM {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))

/-- Lemma 2.1(ii): for a Parseval frame with labels, the HS cost equals the frame sum.
Here `C = diag(x)`, `D = diag(y)` act on `ℂⁿ` and `J = frameAnalysis ψ`. -/
theorem lemma21_ii [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) {n : ℕ} (ψ : Fin n → E)
    (hψ : IsParseval ψ) (x y : Fin n → ℝ) :
    hsSq ((diagCLM x).comp (frameAnalysis ψ) - (frameAnalysis ψ).comp A)
      + hsSq ((diagCLM y).comp (frameAnalysis ψ) - (frameAnalysis ψ).comp B)
      = frameSum A B ψ x y := by
  sorry

end Intertwining

/-! ## 4. Dilations and block-diagonal operators (paper, §1 and §3) -/

section Blocks

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A normal dilation of `T` modulo HS, i.e. one admissible pair `(K, S, M)` in Theorem 1.1.
Ambient space `X = H ⊕ K` is encoded as a Hilbert space `X` containing `H` through an
isometry `J`; `Q = 1 - JJ*` projects onto `K`, and `T ⊕ S` becomes `J T J* + Q S Q`. -/
structure Dilation (T : H →L[ℂ] H) where
  X : Type
  [instN : NormedAddCommGroup X]
  [instI : InnerProductSpace ℂ X]
  [instC : CompleteSpace X]
  J : H →L[ℂ] X
  J_isom : ∀ h : H, ‖J h‖ = ‖h‖
  S : X →L[ℂ] X
  M : X →L[ℂ] X
  M_normal : IsStarNormal M

attribute [instance] Dilation.instN Dilation.instI Dilation.instC

/-- `T ⊕ S` on the ambient space: `J T J* + Q S Q`, `Q = 1 - J J*`. -/
def Dilation.bigT {T : H →L[ℂ] H} (D : Dilation T) : D.X →L[ℂ] D.X :=
  D.J.comp (T.comp (adjoint D.J))
    + (1 - D.J.comp (adjoint D.J)).comp (D.S.comp (1 - D.J.comp (adjoint D.J)))

/-- The cost `‖T ⊕ S − M‖₂²` of a dilation. -/
def Dilation.err {T : H →L[ℂ] H} (D : Dilation T) : ℝ≥0∞ :=
  hsSq (D.bigT - D.M)

/-- Almost normal: `[T*,T] ∈ S₁`. -/
def IsAlmostNormal (T : H →L[ℂ] H) : Prop :=
  traceNorm (adjoint T * T - T * adjoint T) < ⊤

end Blocks

section DirectSum

/-- Block-diagonal bounded operator `⊕_j F_j` on the ℓ²-direct sum `⊕_j H_j`
(`F` bounded uniformly in `j`).  Constructed by `lp`; only its action is axiomatised. -/
opaque dsumOp {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, CompleteSpace (Hj j)]
    (F : ∀ j, Hj j →L[ℂ] Hj j) (hF : BddAbove (Set.range fun j => ‖F j‖)) :
    lp Hj 2 →L[ℂ] lp Hj 2

axiom dsumOp_apply {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, CompleteSpace (Hj j)]
    (F : ∀ j, Hj j →L[ℂ] Hj j) (hF : BddAbove (Set.range fun j => ‖F j‖))
    (x : lp Hj 2) (j : ℕ) :
    ((dsumOp F hF x : lp Hj 2) : ∀ j, Hj j) j = F j ((x : ∀ j, Hj j) j)

/-- The operator `T = ⊕_j (A_j + i B_j)` of Theorem 1.1, on `H = ⊕_j H_j`. -/
def blockT {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, CompleteSpace (Hj j)]
    (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : BddAbove (Set.range fun j => ‖A j‖)) (hB : BddAbove (Set.range fun j => ‖B j‖)) :
    lp Hj 2 →L[ℂ] lp Hj 2 :=
  dsumOp A hA + Complex.I • dsumOp B hB

/-- **Theorem 1.1(a), inequality (1.4).**  Lower bound and upper bound on the least HS cost
over all dilations, in terms of the frame errors of the blocks. -/
theorem thm11a_bounds {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, CompleteSpace (Hj j)]
    [∀ j, FiniteDimensional ℂ (Hj j)]
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (hAs : ∀ j, IsSelfAdjoint (A j))
    (hBs : ∀ j, IsSelfAdjoint (B j))
    (hA : BddAbove (Set.range fun j => ‖A j‖)) (hB : BddAbove (Set.range fun j => ‖B j‖)) :
    ∑' j, frameError (A j) (B j) ≤ ⨅ D : Dilation (blockT A B hA hB), D.err ∧
    ⨅ D : Dilation (blockT A B hA hB), D.err ≤ 2 * ∑' j, frameError (A j) (B j) := by
  sorry

/-- **Theorem 1.1(a), "in particular".**  Dilations with HS difference exist iff the
sum of frame errors is finite. -/
theorem thm11a_iff {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, CompleteSpace (Hj j)]
    [∀ j, FiniteDimensional ℂ (Hj j)]
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (hAs : ∀ j, IsSelfAdjoint (A j))
    (hBs : ∀ j, IsSelfAdjoint (B j))
    (hA : BddAbove (Set.range fun j => ‖A j‖)) (hB : BddAbove (Set.range fun j => ‖B j‖)) :
    (∃ D : Dilation (blockT A B hA hB), D.err ≠ ⊤) ↔ ∑' j, frameError (A j) (B j) ≠ ⊤ := by
  sorry

/-- **Theorem 1.1(a), additional properties.**  If `∑ d(A_j,B_j) < ∞` the dilation can be
chosen with `S` almost normal; if `T` is compact then `S` and `M` can be chosen compact. -/
theorem thm11a_extras {Hj : ℕ → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, CompleteSpace (Hj j)]
    [∀ j, FiniteDimensional ℂ (Hj j)]
    (A B : ∀ j, Hj j →L[ℂ] Hj j) (hAs : ∀ j, IsSelfAdjoint (A j))
    (hBs : ∀ j, IsSelfAdjoint (B j))
    (hA : BddAbove (Set.range fun j => ‖A j‖)) (hB : BddAbove (Set.range fun j => ‖B j‖))
    (hfin : ∑' j, frameError (A j) (B j) ≠ ⊤) :
    ∃ D : Dilation (blockT A B hA hB), D.err ≤ 2 * ∑' j, frameError (A j) (B j) ∧
      IsAlmostNormal D.S ∧
      (IsCompactOperator ⇑(blockT A B hA hB) → IsCompactOperator ⇑D.S ∧ IsCompactOperator ⇑D.M) := by
  sorry

end DirectSum

/-! ## 5. Torus shifts and the summability criterion (paper, §4) -/

section Torus

/-- The torus `(ℤ/Lℤ)²` as a finite-dimensional Hilbert space `ℓ²((ℤ/Lℤ)²)`. -/
abbrev Tor (L : ℕ) [NeZero L] : Type := EuclideanSpace ℂ (ZMod L × ZMod L)

/-- Sign `s(p,q) = -1` if `p = 0` and `1 ≤ q ≤ L/2`, else `+1`. -/
def signS (L : ℕ) [NeZero L] (p q : ZMod L) : ℂ :=
  if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- Matrix of `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def Umat (L : ℕ) [NeZero L] : Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℂ :=
  fun a b => if a = (b.1 + 1, b.2) then signS L b.1 b.2 else 0

/-- Matrix of `V e_{p,q} = e_{p,q+1}`. -/
def Vmat (L : ℕ) [NeZero L] : Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℂ :=
  fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def Ushift (L : ℕ) [NeZero L] : Tor L →L[ℂ] Tor L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat L)
def Vshift (L : ℕ) [NeZero L] : Tor L →L[ℂ] Tor L := Matrix.toEuclideanCLM (𝕜 := ℂ) (Vmat L)

/-- `A_L = Re U`, `B_L = Re V` (eq. (4.1)). -/
def AL (L : ℕ) [NeZero L] : Tor L →L[ℂ] Tor L := (2 : ℂ)⁻¹ • (Ushift L + adjoint (Ushift L))
def BL (L : ℕ) [NeZero L] : Tor L →L[ℂ] Tor L := (2 : ℂ)⁻¹ • (Vshift L + adjoint (Vshift L))

/-- **Lemma 4.1.** `‖[U,V]‖₂² = 8` and `‖[A_L,B_L]‖₁ ≤ 4`, with `L = 8m`. -/
theorem lemma41_hs (m : ℕ) [NeZero m] :
    hsSq (Ushift (8 * m) * Vshift (8 * m) - Vshift (8 * m) * Ushift (8 * m)) = 8 := by
  sorry

theorem lemma41_tn (m : ℕ) [NeZero m] :
    traceNorm (AL (8 * m) * BL (8 * m) - BL (8 * m) * AL (8 * m)) ≤ 4 := by
  sorry

/-- Lattice boundary `γ_r` of the square `[-r, r+1]²` in the torus, as a set of residues. -/
def OnLoop (L : ℕ) [NeZero L] (r : ℕ) (a : ZMod L × ZMod L) : Prop :=
  ∃ x y : ℤ, (x : ZMod L) = a.1 ∧ (y : ZMod L) = a.2 ∧
    (((x = -(r : ℤ) ∨ x = (r : ℤ) + 1) ∧ -(r : ℤ) ≤ y ∧ y ≤ (r : ℤ) + 1) ∨
     ((y = -(r : ℤ) ∨ y = (r : ℤ) + 1) ∧ -(r : ℤ) ≤ x ∧ x ≤ (r : ℤ) + 1))

/-- Number of edges `ℓ_r = 4(2r+1)` of `γ_r`. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

open scoped Classical in
/-- The diagonal weight `W_L = ∑_{r<m} 4 ℓ_r^{-2} P_r` of (4.2), `L = 8m`. -/
def Wmat (m : ℕ) [NeZero m] : Matrix (ZMod (8 * m) × ZMod (8 * m)) (ZMod (8 * m) × ZMod (8 * m)) ℂ :=
  Matrix.diagonal fun a => ∑ r ∈ Finset.range m,
    if OnLoop (8 * m) r a then ((4 / (loopLen r : ℝ) ^ 2 : ℝ) : ℂ) else 0

def Wop (m : ℕ) [NeZero m] : Tor (8 * m) →L[ℂ] Tor (8 * m) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Wmat m)

/-- **Lemma 4.2.** For `ζ, η ∈ 𝕋` and all `u`:
`‖(U-ζ)u‖² + ‖(V-η)u‖² ≥ ⟨W_L u, u⟩`. -/
theorem lemma42 (m : ℕ) [NeZero m] (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : Tor (8 * m)) :
    ‖(Ushift (8 * m) - ζ • 1) u‖ ^ 2 + ‖(Vshift (8 * m) - η • 1) u‖ ^ 2
      ≥ (⟪Wop m u, u⟫_ℂ).re := by
  sorry

/-- **Lemma 4.3.** `Tr W_L = ∑_{r<m} (2r+1)^{-1} ≥ (1/2) log(L/4)`. -/
theorem lemma43 (m : ℕ) [NeZero m] :
    Matrix.trace (Wmat m) = ((∑ r ∈ Finset.range m, (1 / (2 * (r : ℝ) + 1)) : ℝ) : ℂ) ∧
    (1 / 2) * Real.log ((8 * m : ℝ) / 4) ≤ ∑ r ∈ Finset.range m, (1 / (2 * (r : ℝ) + 1)) := by
  sorry

end Torus

/-! ## 6. The lower bound `d(A_L,B_L) ≳ log L` (paper, §5) -/

section LogGrowth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Step 1: a test operator `Y` with `⟨Yu,u⟩ ≤ ‖(A-x)u‖²+‖(B-y)u‖²` gives `d(A,B) ≥ Tr Y`. -/
theorem frameError_ge_trace [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E)
    (hY : IsSelfAdjoint Y)
    (h : ∀ (u : E) (x y : ℝ),
      (⟪u, Y u⟫_ℂ).re ≤ ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ E (Y : E →ₗ[ℂ] E)).re ≤ frameError A B := by
  sorry

/-- Fourier-calculus `f(R) = ∑_k c_k R^k` for a unitary `R`. -/
def fourierCalc (c : ℤ → ℂ) (R : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑' k : ℤ, c k • zpowU R k

/-- `N_f = ∑_k |k| |c_k|`. -/
def Nf (c : ℤ → ℂ) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖c k‖

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂` for unitary `R`. -/
theorem comm_fourier_bound [FiniteDimensional ℂ E] (c : ℤ → ℂ)
    (hc : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖)
    {R X : E →L[ℂ] E} (hR : IsUnitary' R) :
    hsSq (X * fourierCalc c R - fourierCalc c R * X)
      ≤ ENNReal.ofReal (Nf c) ^ 2 * hsSq (X * R - R * X) := by
  sorry

/-- Coefficients of `f²` for real `f`: `(f²)^_k = ∑_j c_j c_{k-j}`. -/
def sqCoeff (c : ℤ → ℂ) (k : ℤ) : ℂ := ∑' j : ℤ, c j * c (k - j)

/-- Step 3: for `L = 8m` large, every basis vector satisfies `‖F* e_{p,q}‖² ≥ g0²/4`, where
`F = f(U) f(V)` and `g0 = (f²)^_0 > 0`. -/
theorem diagonal_lower (c : ℤ → ℂ) (hc : Summable fun k : ℤ => ‖c k‖)
    (hreal : ∀ k, c (-k) = star (c k)) (hpos : 0 < (sqCoeff c 0).re) :
    ∃ m0 : ℕ, ∀ (m : ℕ) [NeZero m], m0 ≤ m → ∀ a : ZMod (8 * m) × ZMod (8 * m),
      ((sqCoeff c 0).re / 2) ^ 2 ≤
        ‖adjoint (fourierCalc c (Ushift (8 * m)) * fourierCalc c (Vshift (8 * m)))
            (EuclideanSpace.single a 1)‖ ^ 2 := by
  sorry

/-- The test operator `Y_L` of (5.2). -/
def testOp (c : ℤ → ℂ) (m : ℕ) [NeZero m] : Tor (8 * m) →L[ℂ] Tor (8 * m) :=
  let F := fourierCalc c (Ushift (8 * m)) * fourierCalc c (Vshift (8 * m))
  let K1 := AL (8 * m) * fourierCalc c (Vshift (8 * m)) - fourierCalc c (Vshift (8 * m)) * AL (8 * m)
  let K2 := (Vshift (8 * m) * fourierCalc c (Ushift (8 * m))
            - fourierCalc c (Ushift (8 * m)) * Vshift (8 * m)) * fourierCalc c (Vshift (8 * m))
  (1 / 32 : ℂ) • (adjoint F * Wop m * F) - adjoint K1 * K1 - (1 / 16 : ℂ) • (adjoint K2 * K2)

/-- Step 1 applied to `Y_L`: `d(A_L,B_L) ≥ Tr Y_L` (the inequality (5.1) for `Y_L`). -/
theorem testOp_admissible (c : ℤ → ℂ) (hc : Summable fun k : ℤ => ‖c k‖)
    (m : ℕ) [NeZero m] :
    ENNReal.ofReal (LinearMap.trace ℂ (Tor (8 * m)) ((testOp c m) : Tor (8 * m) →ₗ[ℂ] Tor (8 * m))).re
      ≤ frameError (AL (8 * m)) (BL (8 * m)) := by
  sorry

/-- **Proposition 5.1.** `d(A_L,B_L) ≥ c log L - C0` for all `L ∈ 8ℕ`. -/
theorem prop51 : ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ (m : ℕ) [NeZero m],
    ENNReal.ofReal (c * Real.log (8 * m : ℝ) - C0) ≤ frameError (AL (8 * m)) (BL (8 * m)) := by
  sorry

end LogGrowth

/-! ## 7. The compact counterexample (paper, §6) -/

section Counterexample

/-- `L_j = 8 · 2^{8^j}` and the blocks `H_j = ℓ²((ℤ/L_jℤ)²)`. -/
def torusSize (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)

instance (j : ℕ) : NeZero (torusSize j) := ⟨by unfold torusSize; positivity⟩

abbrev Hex (j : ℕ) : Type := Tor (torusSize j)

/-- `λ_j A_{L_j}` and `λ_j B_{L_j}` with `λ_j = 2^{-j}`. -/
def Aex (j : ℕ) : Hex j →L[ℂ] Hex j := ((1 / 2 : ℂ) ^ j) • AL (torusSize j)
def Bex (j : ℕ) : Hex j →L[ℂ] Hex j := ((1 / 2 : ℂ) ^ j) • BL (torusSize j)

/-- Boundedness of the block families (trivial: blocks have norm `≤ 2 λ_j`). -/
theorem Aex_bdd : BddAbove (Set.range fun j => ‖Aex j‖) := by
  sorry

theorem Bex_bdd : BddAbove (Set.range fun j => ‖Bex j‖) := by
  sorry

/-- **Theorem 1.1(b).**  There is a compact `T` with `[T*,T] ∈ S₁` such that no dilation
`T ⊕ S − M` lies in `S₂`. -/
theorem thm11b :
    IsCompactOperator ⇑(blockT Aex Bex Aex_bdd Bex_bdd) ∧
    IsAlmostNormal (blockT Aex Bex Aex_bdd Bex_bdd) ∧
    ∀ D : Dilation (blockT Aex Bex Aex_bdd Bex_bdd), D.err = ⊤ := by
  sorry

end Counterexample

/-! ## 8. Example 6.1 (blocks of size two) -/

section Example

/-- `A = [[0,1],[1,0]]` and `B = [[1,0],[0,-1]]` on `ℂ²`. -/
def exA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0]

def exB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]

/-- **Example 6.1.** `d(A,B) = 2`. -/
theorem example61_frameError : frameError exA exB = 2 := by
  sorry

/-- **Example 6.1, blocks.** For bounded real `λ_j`, `T = ⊕_j λ_j (A + iB)` is almost normal
iff `∑ λ_j² < ∞` iff `T ⊕ S - M ∈ S₂` for some dilation. -/
theorem example61_blocks (lam : ℕ → ℝ)
    (hA : BddAbove (Set.range fun j => ‖(lam j : ℂ) • exA‖))
    (hB : BddAbove (Set.range fun j => ‖(lam j : ℂ) • exB‖)) :
    IsAlmostNormal
        (blockT (Hj := fun _ : ℕ => EuclideanSpace ℂ (Fin 2))
          (fun j => (lam j : ℂ) • exA) (fun j => (lam j : ℂ) • exB) hA hB)
      ↔ Summable (fun j => lam j ^ 2) ∧
    ((∃ D : Dilation (blockT (Hj := fun _ : ℕ => EuclideanSpace ℂ (Fin 2))
          (fun j => (lam j : ℂ) • exA) (fun j => (lam j : ℂ) • exB) hA hB),
        D.err ≠ ⊤) ↔ Summable (fun j => lam j ^ 2)) := by
  sorry

end Example

end NormalDilation
