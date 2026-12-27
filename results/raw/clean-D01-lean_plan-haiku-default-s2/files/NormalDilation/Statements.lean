import Mathlib

/-!
# Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class

Lean 4 / Mathlib *statements* for Theorem 1.1 of the paper (`paper.pdf`) and the
intermediate results of its proof. Proofs are `sorry` placeholders, to be filled in
following `NormalDilation/PLAN.md`.

Conventions
* Inner products are linear in the second slot (Mathlib). The paper's ⟨u, ψ⟩ is
  written `inner ℂ ψ u` here.
* All Hilbert spaces are `Type` (universe 0). The paper's infimum over "all Hilbert
  spaces K" is taken over `K : Type`; the lower bound holds for every K, and the upper
  bound constructs one separable K, so this restriction does not change the statement.
* Schatten classes are not in Mathlib, so the Hilbert–Schmidt and trace norms are
  defined basis-free (sup over finite orthonormal families).

Standard facts not in Mathlib are stated as `axiom`s in §0. Nothing else is assumed.
-/

open scoped InnerProductSpace ENNReal ComplexOrder
open Complex

noncomputable section

namespace NormalDilation

/-! ## 0. Standard facts assumed (not in Mathlib) -/

section Standard

/-- **Joint spectral theorem, consequence.** Commuting bounded self-adjoint `C`, `D` can be
approximated in norm, within `ε`, by simultaneous diagonal operators `Σ x_k E_k`, `Σ y_k E_k`
for a finite orthogonal resolution of the identity `(E_k)`. Used in Lemma 2.1(i). -/
axiom joint_spectral_approx
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (E : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧
      ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ ε ∧
      ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ ε

/-- **Test function of Section 5.** There is a smooth real function `f` on `ℂ`, with
`0 ≤ f ≤ 1` on the circle, `f(z) = 0` unless `Im z ≥ 1/2` (for `|z| = 1`), not identically
zero on the circle, whose Fourier series `f(z) = Σ c_k z^k` on the circle has
`Σ |k| |c_k| < ∞`. (Existence: a smooth bump on the arc `{Im z ≥ 1/2}`; rapid decay of the
Fourier coefficients of a smooth periodic function.) -/
axiom exists_test_function :
    ∃ (f : ℂ → ℝ) (c : ℤ → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z ∧ f z ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 → f z ≠ 0 → 1 / 2 ≤ z.im) ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0) ∧
      Summable (fun k : ℤ => (|(k : ℝ)|) * ‖c k‖) ∧
      (∀ k : ℤ, c (-k) = star (c k)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → (f z : ℂ) = ∑' k : ℤ, c k * z ^ k)

end Standard

/-! ## 1. Definitions -/

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Squared Hilbert–Schmidt norm `‖X‖₂²` (value `∞` outside `S₂`).
Basis-free: the supremum over finite orthonormal families of `Σ ‖X v‖²`. -/
def hsNorm2 (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ (fun v : s => (v : E))), ∑ v ∈ s, ‖X v‖ₑ ^ 2

/-- Hilbert–Schmidt class `S₂`. -/
def IsHS (X : E →L[ℂ] F) : Prop := hsNorm2 X < ⊤

/-- `|X| = (X*X)^{1/2}`. -/
def absOp (X : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt (star X * X)

/-- Trace norm `‖X‖₁ = Tr |X|`, as a supremum over finite orthonormal families of
`Σ ⟨v, |X| v⟩` (equal to the trace for `|X| ≥ 0`). -/
def traceNorm (X : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ (fun v : s => (v : E))),
    ∑ v ∈ s, ENNReal.ofReal (inner ℂ v (absOp X v)).re

/-- Trace class `S₁`. -/
def IsTraceClass (X : E →L[ℂ] E) : Prop := traceNorm X < ⊤

/-- Almost normal: `[T*, T] = T*T − TT*` is trace class. -/
def IsAlmostNormal (T : E →L[ℂ] E) : Prop :=
  IsTraceClass (star T * T - T * star T)

/-- Parseval frame: `Σ_ν |⟨u, ψ_ν⟩|² = ‖u‖²` for all `u`. -/
def IsParsevalFrame {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖inner ℂ (ψ ν) u‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error (1.2): infimum over finite Parseval frames and real labels `x_ν`, `y_ν`
of `Σ_ν (‖(A − x_ν)ψ_ν‖² + ‖(B − y_ν)ψ_ν‖²)`. -/
def frameError {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → H) (_ : IsParsevalFrame ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ₑ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ₑ ^ 2)

/-- Countable direct sum `⊕_j E_j` of Hilbert spaces (ℓ²-sum). -/
abbrev DSum (Ej : ℕ → Type) [∀ j, NormedAddCommGroup (Ej j)]
    [∀ j, InnerProductSpace ℂ (Ej j)] := lp Ej 2

/-- The inclusion of the `j`-th summand. -/
def blockIncl (Ej : ℕ → Type) [∀ j, NormedAddCommGroup (Ej j)]
    [∀ j, InnerProductSpace ℂ (Ej j)] (j : ℕ) (v : Ej j) : DSum Ej :=
  lp.single 2 j v

/-- `T = ⊕_j Tj`: `T` maps the `j`-th summand into itself, acting there as `Tj j`. -/
def IsBlockDiag (Ej : ℕ → Type) [∀ j, NormedAddCommGroup (Ej j)]
    [∀ j, InnerProductSpace ℂ (Ej j)] (T : DSum Ej →L[ℂ] DSum Ej)
    (Tj : ∀ j, Ej j →L[ℂ] Ej j) : Prop :=
  ∀ (j : ℕ) (v : Ej j), T (blockIncl Ej j v) = blockIncl Ej j (Tj j v)

/-- Direct sum `T ⊕ S` of two bounded operators, acting on `H ⊕ K = WithLp 2 (H × K)`. -/
def dsum {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prodMap T S).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap)

/-- The quantity `inf_{K, S, M} ‖T ⊕ S − M‖₂²` of (1.4). The infimum is over Hilbert spaces `K`,
bounded `S` on `K`, and bounded normal `M` on `H ⊕ K`. -/
def dilationCost {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)) (_ : IsStarNormal M),
    hsNorm2 (dsum T S - M)

/-- Real and imaginary parts of an operator: `Re T = (T + T*)/2`, `Im T = (T − T*)/(2i)`. -/
def reOp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) :
    E →L[ℂ] E :=
  (2⁻¹ : ℂ) • (T + star T)

def imOp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) :
    E →L[ℂ] E :=
  (-(2⁻¹ : ℂ) * Complex.I) • (T - star T)

end Defs

/-! ## 2. Elementary identities -/

section Elementary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- (1.1): for `T = A + iB` with `A`, `B` self-adjoint, `[T*, T] = 2i [A, B]`. -/
theorem commutator_formula (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    star (A + Complex.I • B) * (A + Complex.I • B) - (A + Complex.I • B) * star (A + Complex.I • B)
      = (2 * Complex.I) • (A * B - B * A) := by
  sorry

/-- For normal `M`, `Re M` and `Im M` are self-adjoint and commute. -/
theorem normal_re_im_commute (M : E →L[ℂ] E) (hM : IsStarNormal M) :
    IsSelfAdjoint (reOp M) ∧ IsSelfAdjoint (imOp M) ∧ Commute (reOp M) (imOp M) := by
  sorry

/-- (1.3): `d(λA, λB) = λ² d(A, B)`. -/
theorem frameError_smul {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (c : ℝ) :
    frameError (c • A) (c • B) = ENNReal.ofReal (c ^ 2) * frameError A B := by
  sorry

end Elementary

/-! ## 3. Frames and intertwiners (Section 2) -/

section Frames

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The analysis map `J u = (⟨u, ψ_ν⟩)_ν` of a frame, as an operator `H → ℂⁿ`. -/
def frameMap {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun ν => inner ℂ (ψ ν) u)
      map_add' := fun u v => by ext ν; simp [inner_add_right]
      map_smul' := fun c u => by ext ν; simp [inner_smul_right] }

/-- `diag(x_ν)` on `ℂⁿ`. -/
def diagOp {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (Matrix.diagonal fun ν => (x ν : ℂ))

/-- Lemma 2.1(ii), first part: a Parseval frame gives an isometry `J`. -/
theorem frameMap_isometry {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (u : H) :
    ‖frameMap ψ u‖ = ‖u‖ := by
  sorry

/-- Lemma 2.1(ii): for a Parseval frame with labels, the intertwining error equals the frame sum. -/
theorem frame_identity {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    hsNorm2 ((diagOp x).comp (frameMap ψ) - (frameMap ψ).comp A)
      + hsNorm2 ((diagOp y).comp (frameMap ψ) - (frameMap ψ).comp B)
      = ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ₑ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ₑ ^ 2) := by
  sorry

/-- Lemma 2.1(i): for an isometry `J : H → K` and commuting bounded self-adjoint `C`, `D` on `K`,
`d(A, B) ≤ ‖CJ − JA‖₂² + ‖DJ − JB‖₂²`. -/
theorem frameError_le_of_intertwiner
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] K) (hJ : ∀ u : H, ‖J u‖ = ‖u‖)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ hsNorm2 (C.comp J - J.comp A) + hsNorm2 (D.comp J - J.comp B) := by
  sorry

/-- Clipping labels to the spectral hull does not increase any frame term (proof of (3.1)). -/
theorem clip_labels_lemma (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : ℝ) (u : H) :
    ‖A u - (((max (-‖A‖) (min ‖A‖ x)) : ℝ) : ℂ) • u‖ ≤ ‖A u - (x : ℂ) • u‖ := by
  sorry

end Frames

/-! ## 4. Theorem 1.1(a): summability criterion (Section 3) -/

section PartA

/-- Lower bound of (1.4): `Σ_j d(A_j, B_j) ≤ ‖T ⊕ S − M‖₂²` for every `K`, `S`, `M`. -/
theorem lower_bound
    {Ej : ℕ → Type} [∀ j, NormedAddCommGroup (Ej j)] [∀ j, InnerProductSpace ℂ (Ej j)]
    [∀ j, FiniteDimensional ℂ (Ej j)]
    (A B : ∀ j, Ej j →L[ℂ] Ej j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : DSum Ej →L[ℂ] DSum Ej) (hT : IsBlockDiag Ej T (fun j => A j + Complex.I • B j))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (DSum Ej × K) →L[ℂ] WithLp 2 (DSum Ej × K))
    (hM : IsStarNormal M) :
    ∑' j, frameError (A j) (B j) ≤ hsNorm2 (dsum T S - M) := by
  sorry

/-- Upper bound (3.3)–(3.4): for every `δ > 0` with `Σ_j d(A_j, B_j) < ∞` there are `K`, `S`, `M`
with `‖T ⊕ S − M‖₂² ≤ 2 Σ_j d(A_j, B_j) + δ`. -/
theorem upper_bound
    {Ej : ℕ → Type} [∀ j, NormedAddCommGroup (Ej j)] [∀ j, InnerProductSpace ℂ (Ej j)]
    [∀ j, FiniteDimensional ℂ (Ej j)]
    (A B : ∀ j, Ej j →L[ℂ] Ej j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : DSum Ej →L[ℂ] DSum Ej) (hT : IsBlockDiag Ej T (fun j => A j + Complex.I • B j))
    (hbdd : ∑' j, frameError (A j) (B j) < ⊤)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (DSum Ej × K) →L[ℂ] WithLp 2 (DSum Ej × K))
      (_ : IsStarNormal M),
      hsNorm2 (dsum T S - M) ≤ 2 * (∑' j, frameError (A j) (B j)) + δ := by
  sorry

/-- **Theorem 1.1(a)**, main statement. -/
theorem theorem_1_1_a
    {Ej : ℕ → Type} [∀ j, NormedAddCommGroup (Ej j)] [∀ j, InnerProductSpace ℂ (Ej j)]
    [∀ j, FiniteDimensional ℂ (Ej j)]
    (A B : ∀ j, Ej j →L[ℂ] Ej j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : DSum Ej →L[ℂ] DSum Ej) (hT : IsBlockDiag Ej T (fun j => A j + Complex.I • B j)) :
    (∑' j, frameError (A j) (B j) ≤ dilationCost T) ∧
    (dilationCost T ≤ 2 * ∑' j, frameError (A j) (B j)) ∧
    -- "In particular": finiteness of the sum is equivalent to the existence of S, M with
    -- T ⊕ S − M ∈ S₂.
    ((∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (S : K →L[ℂ] K)
        (M : WithLp 2 (DSum Ej × K) →L[ℂ] WithLp 2 (DSum Ej × K)) (_ : IsStarNormal M),
        IsHS (dsum T S - M)) ↔ ∑' j, frameError (A j) (B j) < ⊤) ∧
    -- "S can be chosen almost normal" and "compact T ⇒ S, M compact".
    (∑' j, frameError (A j) (B j) < ⊤ →
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (S : K →L[ℂ] K)
        (M : WithLp 2 (DSum Ej × K) →L[ℂ] WithLp 2 (DSum Ej × K)) (_ : IsStarNormal M),
        IsHS (dsum T S - M) ∧ IsAlmostNormal S ∧
        (IsCompactOperator (⇑T) → IsCompactOperator (⇑S) ∧ IsCompactOperator (⇑M))) := by
  sorry

end PartA

/-! ## 5. The torus of signed shifts (Section 4) -/

section Torus

/-- Index set `(Z/LZ)²`. -/
abbrev Idx (L : ℕ) [NeZero L] := ZMod L × ZMod L

/-- `ℓ²((Z/LZ)²)`. -/
abbrev TorusSpace (L : ℕ) [NeZero L] := EuclideanSpace ℂ (Idx L)

/-- Sign `s(p, q) = −1` if `p = 0` and `1 ≤ q ≤ L/2`, and `+1` otherwise. -/
def sgnT (L : ℕ) [NeZero L] (p q : ZMod L) : ℝ :=
  if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`. -/
def Umat (L : ℕ) [NeZero L] : Matrix (Idx L) (Idx L) ℂ :=
  fun a b => if a = (b.1 + 1, b.2) then (sgnT L b.1 b.2 : ℂ) else 0

/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vmat (L : ℕ) [NeZero L] : Matrix (Idx L) (Idx L) ℂ :=
  fun a b => if a = (b.1, b.2 + 1) then 1 else 0

def Uop (L : ℕ) [NeZero L] : TorusSpace L →L[ℂ] TorusSpace L :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Idx L)) (Umat L)
def Vop (L : ℕ) [NeZero L] : TorusSpace L →L[ℂ] TorusSpace L :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Idx L)) (Vmat L)

/-- `A_L = Re U`, `B_L = Re V`. -/
def AL (L : ℕ) [NeZero L] : TorusSpace L →L[ℂ] TorusSpace L := reOp (Uop L)
def BL (L : ℕ) [NeZero L] : TorusSpace L →L[ℂ] TorusSpace L := reOp (Vop L)

/-- `ℓ_r = 4(2r+1)`. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- Vertices of the lattice boundary `γ_r` of the square `[−r, r+1]²` in `(Z/LZ)²`. -/
def IsOnLoop (L : ℕ) [NeZero L] (r : ℕ) (x : Idx L) : Prop :=
  ∃ a b : ℤ, (a : ZMod L) = x.1 ∧ (b : ZMod L) = x.2 ∧
    -(r : ℤ) ≤ a ∧ a ≤ (r : ℤ) + 1 ∧ -(r : ℤ) ≤ b ∧ b ≤ (r : ℤ) + 1 ∧
    (a = -(r : ℤ) ∨ a = (r : ℤ) + 1 ∨ b = -(r : ℤ) ∨ b = (r : ℤ) + 1)

open Classical in
/-- Weights of `W_L = Σ_{r<m} 4 ℓ_r⁻² P_r` on the diagonal. -/
def wLweight (m : ℕ) (L : ℕ) [NeZero L] (x : Idx L) : ℝ :=
  ∑ r ∈ Finset.range m, if IsOnLoop L r x then 4 / (loopLen r : ℝ) ^ 2 else 0

/-- `W_L` (4.2), diagonal in the standard basis. -/
def WL (m : ℕ) (L : ℕ) [NeZero L] : TorusSpace L →L[ℂ] TorusSpace L :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Idx L)) (Matrix.diagonal fun x => (wLweight m L x : ℂ))

/-- **Lemma 4.1.** `‖[U, V]‖₂² = 8` and `‖[A_L, B_L]‖₁ ≤ 4`. -/
theorem lemma_4_1_hs (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    hsNorm2 (Uop L * Vop L - Vop L * Uop L) = 8 := by
  sorry

theorem lemma_4_1_trace (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := by
  sorry

/-- Trace of `W_L` (4.3): `Tr W_L ≥ (1/2) log(L/4)` for `L = 8m`, `m ≥ 1`. -/
theorem trace_WL_lower (L m : ℕ) [NeZero L] (hL : L = 8 * m) (hm : 1 ≤ m) :
    ∑ x : Idx L, wLweight m L x ≥ (1 / 2) * Real.log ((L : ℝ) / 4) := by
  sorry

/-- **Lemma 4.2.** For unimodular `ζ, η` and all `u`:
`‖(U − ζ)u‖² + ‖(V − η)u‖² ≥ ⟨W_L u, u⟩`. -/
theorem lemma_4_2 (L m : ℕ) [NeZero L] (hL : L = 8 * m) (hm : 1 ≤ m) (ζ η : ℂ)
    (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : TorusSpace L) :
    ‖(Uop L - ζ • 1) u‖ ^ 2 + ‖(Vop L - η • 1) u‖ ^ 2
      ≥ (inner ℂ u (WL m L u)).re := by
  sorry

end Torus

/-! ## 6. Logarithmic growth of the frame error (Section 5) -/

section Logarithmic

/-- **Step 1 (test operator).** A self-adjoint `Y` with `⟨Yu,u⟩ ≤ ‖(A−x)u‖²+‖(B−y)u‖²`
for all `u`, `x`, `y` gives `d(A, B) ≥ Tr Y`. -/
theorem frameError_ge_trace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ),
      (inner ℂ u (Y u)).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B := by
  sorry

/-- `f(R) = Σ_k c_k R^k` for a unitary `R` (norm-convergent when `Σ |c_k| < ∞`). -/
def fourierOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℤ → ℂ) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑' k : ℤ, c k • (if 0 ≤ k then R ^ k.toNat else (star R) ^ (-k).toNat)

/-- **Step 2 (commutator estimate).** For unitary `R` and `f(R) = Σ c_k R^k` with
`N_f = Σ |k| |c_k| < ∞`: `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂` (stated squared). -/
theorem commutator_fourier_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X R : H →L[ℂ] H) (hR : star R * R = 1 ∧ R * star R = 1)
    (c : ℤ → ℂ) (hc : Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖)) :
    hsNorm2 (X * fourierOp c R - fourierOp c R * X)
      ≤ ENNReal.ofReal (∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2 * hsNorm2 (X * R - R * X) := by
  sorry

/-- **Step 3 (diagonal bound).** Let `f` be real (`c_{-k} = conj c_k`) with Fourier coefficients
`c`, and let `F = f(U) f(V)`. Then `g₀ = Σ_k |c_k|²` satisfies `‖F* e_x‖² ≥ g₀²/4` for every basis
vector `e_x` once `L ≥ L₀` and `8 ∣ L`. -/
theorem diagonal_lower_bound (c : ℤ → ℂ) (hc : Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖))
    (hreal : ∀ k : ℤ, c (-k) = star (c k)) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 ∣ L → ∀ x : Idx L,
      (∑' k : ℤ, ‖c k‖ ^ 2) ^ 2 / 4
        ≤ ‖star (fourierOp c (Uop L) * fourierOp c (Vop L)) (EuclideanSpace.single x 1)‖ ^ 2 := by
  sorry

/-- **Proposition 5.1.** There are `c > 0` and `C₀` with `d(A_L, B_L) ≥ c log L − C₀` for all `L = 8m`. -/
theorem proposition_5_1 :
    ∃ (c C₀ : ℝ), 0 < c ∧
      ∀ (L : ℕ) [NeZero L] (m : ℕ), L = 8 * m → 1 ≤ m →
        ENNReal.ofReal (c * Real.log (L : ℝ) - C₀) ≤ frameError (AL L) (BL L) := by
  sorry

end Logarithmic

/-! ## 7. The compact example and Theorem 1.1(b) (Section 6) -/

section Compact

/-- Block sizes `L_j = 8 · 2^{8^{j+1}}` (the paper's `L_j = 8 · 2^{8^j}` for `j ≥ 1`, re-indexed
from `j = 0`). -/
def Lblk (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))

instance (j : ℕ) : NeZero (Lblk j) := ⟨by unfold Lblk; positivity⟩

/-- Weights `λ_j = 2^{-(j+1)}`, i.e. the paper's `λ_j = 2^{-j}` for `j ≥ 1`. -/
def lamBlk (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

/-- **Theorem 1.1(b).** There is a compact `T` with `[T*, T]` trace class such that
`T ⊕ S − M ∉ S₂` for every `K`, bounded `S` on `K`, and bounded normal `M` on `H ⊕ K`. -/
theorem theorem_1_1_b :
    ∃ T : DSum (fun j => TorusSpace (Lblk j)) →L[ℂ] DSum (fun j => TorusSpace (Lblk j)),
      IsBlockDiag (fun j => TorusSpace (Lblk j)) T
        (fun j => lamBlk j • (AL (Lblk j) + Complex.I • BL (Lblk j))) ∧
      IsCompactOperator (⇑T) ∧
      IsAlmostNormal T ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (DSum (fun j => TorusSpace (Lblk j)) × K) →L[ℂ]
          WithLp 2 (DSum (fun j => TorusSpace (Lblk j)) × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := by
  sorry

/-- The 2×2 matrices of Example 6.1. -/
def exA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def exB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The operators `A`, `B` of Example 6.1 on `ℂ²`. -/
def exAop : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) exA
def exBop : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) exB

/-- **Example 6.1**: `d(A, B) = 2` for the pair `A = σ_x`, `B = σ_z`. -/
theorem example_6_1 :
    frameError exAop exBop = 2 := by
  sorry

/-- Example 6.1, second part: for a bounded real sequence `λ_j`, `T = ⊕ λ_j (A + iB)` is almost
normal iff `Σ λ_j² < ∞`. -/
theorem example_6_1_almost_normal (lam : ℕ → ℝ) (hbdd : ∃ C, ∀ j, |lam j| ≤ C) :
    (∃ T : DSum (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        DSum (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)),
      IsBlockDiag (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) T
        (fun j => lam j • (exAop + Complex.I • exBop))
      ∧ IsAlmostNormal T) ↔ Summable (fun j => lam j ^ 2) := by
  sorry

end Compact

end NormalDilation
