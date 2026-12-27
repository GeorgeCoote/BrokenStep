import Mathlib

/-!
# Lean skeleton: normal dilations of block-diagonal operators modulo S₂

Formalisation plan for Theorem 1.1 of "Normal dilations of block diagonal operators
modulo the Hilbert–Schmidt class". The full proof architecture is in `PLAN.md`.

Conventions in this file:
* `def`   : definitions intended to be final.
* `axiom` : standard results from the literature that are not in Mathlib (kept to a minimum,
            see the section "Axioms").
* `theorem … := by sorry` : statements to be proved. Each is labelled with its paper number.

Mathlib has no Hilbert–Schmidt, trace-class or Schatten-class API at this version, so these
are defined here, basis-free, as suprema over finite orthonormal families.
-/

open scoped ENNReal
open ContinuousLinearMap

noncomputable section

namespace NormalDilation

/-! ## 1. Hilbert–Schmidt and trace norms -/

section Schatten

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Squared Hilbert–Schmidt norm ‖X‖₂², as an extended real (= ∞ off S₂).
Basis-free: supremum over finite orthonormal families of ∑ ‖X eᵢ‖². -/
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ENNReal.ofReal (‖X (e i)‖ ^ 2)

/-- X ∈ S₂. -/
def IsHS (X : H →L[ℂ] K) : Prop := hsSq X < ⊤

/-- Trace norm ‖X‖₁ = sup over finite orthonormal families (e, f) of ∑ |⟨X eᵢ, fᵢ⟩|. -/
def traceNorm (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ENNReal.ofReal (‖inner ℂ (f i) (X (e i))‖)

/-- X ∈ S₁. -/
def IsTC (X : H →L[ℂ] H) : Prop := traceNorm X < ⊤

end Schatten

/-! ## 2. Frames, labels, and the frame error d(A,B) (paper, eq. (1.2)) -/

section Frames

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Parseval frame: ∑ᵥ |⟨u, ψᵥ⟩|² = ‖u‖² for all u. (Only moduli appear, so the
linear-in-first-variable convention of the paper is immaterial.) -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → E) : Prop :=
  ∀ u : E, ∑ ν, ‖inner ℂ (ψ ν) u‖ ^ 2 = ‖u‖ ^ 2

/-- The cost ∑ν (‖(A − xν)ψν‖² + ‖(B − yν)ψν‖²) of one frame with labels. -/
def frameCost (A B : E →L[ℂ] E) {n : ℕ} (ψ : Fin n → E) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  ∑ ν, (ENNReal.ofReal (‖(A - (x ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2) +
        ENNReal.ofReal (‖(B - (y ν : ℂ) • (1 : E →L[ℂ] E)) (ψ ν)‖ ^ 2))

/-- Frame error d(A,B) = inf over finite Parseval frames and real labels (paper, (1.2)). -/
def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → E) (_ : IsParsevalFrame ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    frameCost A B ψ x y

/-- Re T = (T + T*)/2. -/
def reOp (T : E →L[ℂ] E) : E →L[ℂ] E := (1 / 2 : ℂ) • (T + star T)

/-- Im T = (T − T*)/(2i). -/
def imOp (T : E →L[ℂ] E) : E →L[ℂ] E := (-Complex.I / 2 : ℂ) • (T - star T)

end Frames

/-! ## 3. Block decompositions and normal dilations -/

section Blocks

/-- A Hilbert direct sum H = ⨁ⱼ E j of finite-dimensional blocks, realised by isometries
`J j : E j → H` with mutually orthogonal ranges, whose orthogonal projections sum to the
identity strongly. -/
structure BlockDecomp (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ℕ → Type) [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, CompleteSpace (E j)] where
  J : ∀ j, E j →L[ℂ] H
  isometry : ∀ j (v : E j), ‖J j v‖ = ‖v‖
  orthogonal : ∀ i j, i ≠ j → ∀ (u : E i) (v : E j), inner ℂ (J i u) (J j v) = 0
  sum_proj : ∀ u : H, HasSum (fun j => J j ((ContinuousLinearMap.adjoint (J j)) u)) u

/-- A normal dilation datum for T (paper: a bounded S on K and a bounded normal M on H ⊕ K,
with T ⊕ S = N). Here G = H ⊕ K is realised as an abstract Hilbert space containing H
isometrically via V; N = T ⊕ S exactly when N intertwines V with T and V* with T*. -/
structure Dilation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) where
  G : Type
  [instNG : NormedAddCommGroup G]
  [instIPG : InnerProductSpace ℂ G]
  [instCG : CompleteSpace G]
  V : H →L[ℂ] G
  isometry : ∀ u, ‖V u‖ = ‖u‖
  N : G →L[ℂ] G
  intertwine : N.comp V = V.comp T
  intertwine_adj : (star N).comp V = V.comp (star T)
  M : G →L[ℂ] G
  normal_M : IsStarNormal M

attribute [instance] Dilation.instNG Dilation.instIPG Dilation.instCG

/-- The infimum in Theorem 1.1(a): inf over all dilation data of ‖T ⊕ S − M‖₂². -/
def dilationCost {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ D : Dilation T, hsSq (D.N - D.M)

end Blocks

/-! ## 4. Axioms: standard results not in Mathlib

These are the only assumed facts. Everything else in the paper is to be proved. -/

section Axioms

/-- Finite-resolution form of the joint spectral theorem for commuting bounded self-adjoint
operators: any such pair is approximated within δ by a commuting-free finite orthogonal
resolution of the identity with real labels. (Standard; e.g. via Borel partitions of the
joint spectrum.) -/
axiom joint_spectral_approx {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (P k) ∧ P k * P k = P k) ∧
      (∀ k l, k ≠ l → P k * P l = 0) ∧
      ∑ k, P k = 1 ∧
      ‖(∑ k, (x k : ℂ) • P k) - C‖ ≤ δ ∧ ‖(∑ k, (y k : ℂ) • P k) - D‖ ≤ δ

/-- Fourier data of a function on the circle: c : ℤ → ℂ with ∑ |k| |cₖ| < ∞ and
f(z) = ∑ cₖ zᵏ on the unit circle. -/
def IsFourierData (f : ℂ → ℂ) (c : ℤ → ℂ) : Prop :=
  Summable (fun k : ℤ => (|(k : ℝ)|) * ‖c k‖) ∧
  ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)

/-- Smooth functions on the circle have absolutely summable weighted Fourier series
(standard: Fourier coefficients of C^∞ functions decay faster than any power). -/
axiom smooth_has_fourier_data (f : ℂ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ c : ℤ → ℂ, IsFourierData f c

/-- Hölder inequality for Schatten classes: the product of two Hilbert–Schmidt operators is
trace class (‖XY‖₁ ≤ ‖X‖₂‖Y‖₂). -/
axiom isHS_mul_isHS {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Y : H →L[ℂ] H) (hX : IsHS X) (hY : IsHS Y) : IsTC (X * Y)

end Axioms

/-! ## 5. Theorem 1.1(a): the summability criterion -/

section Section2_3

variable {E K H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Paper Lemma 2.1(i): frame error is bounded by the intertwining cost with a commuting pair
on a larger space. (Proof: finite-resolution special case + approximation via
`joint_spectral_approx`.) -/
theorem lemma_2_1_i [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) (J : E →L[ℂ] K)
    (hJ : ∀ u, ‖J u‖ = ‖u‖) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    frameError A B ≤ hsSq (C.comp J - J.comp A) + hsSq (D.comp J - J.comp B) := by
  sorry

/-- Paper Lemma 2.1(ii): a finite Parseval frame with labels gives an isometry J into ℂⁿ
whose intertwining cost equals the frame cost exactly. -/
theorem lemma_2_1_ii [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) {n : ℕ} (ψ : Fin n → E)
    (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    ∃ J : E →L[ℂ] EuclideanSpace ℂ (Fin n), (∀ u, ‖J u‖ = ‖u‖) ∧
      hsSq ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))).comp J
              - J.comp A)
        + hsSq ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))).comp J
              - J.comp B)
        = frameCost A B ψ x y := by
  sorry

/-- Label clipping (used in the upper bound of Thm 1.1(a); the paper's bound ‖Cⱼ‖ ≤ ‖Aⱼ‖ + ε^{1/2}
is not justified as written, and clipping labels to [−‖A‖, ‖A‖] repairs it). -/
theorem lemma_clip [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (x : ℝ)
    (v : E) :
    ‖(A - ((max (-‖A‖) (min ‖A‖ x) : ℝ) : ℂ) • (1 : E →L[ℂ] E)) v‖ ≤
      ‖(A - (x : ℂ) • (1 : E →L[ℂ] E)) v‖ := by
  sorry

/-- Paper Section 3, lower bound. Given a dilation of T, the block frame errors are controlled
by ‖T ⊕ S − M‖₂². -/
theorem lemma_3_lower {E' : ℕ → Type} [∀ j, NormedAddCommGroup (E' j)]
    [∀ j, InnerProductSpace ℂ (E' j)] [∀ j, CompleteSpace (E' j)]
    [∀ j, FiniteDimensional ℂ (E' j)]
    (T : H →L[ℂ] H) (dec : BlockDecomp H E') (A B : ∀ j, E' j →L[ℂ] E' j)
    (hRe : ∀ j, (reOp T).comp (dec.J j) = (dec.J j).comp (A j))
    (hIm : ∀ j, (imOp T).comp (dec.J j) = (dec.J j).comp (B j))
    (D : Dilation T) :
    ∑' j, frameError (A j) (B j) ≤ hsSq (D.N - D.M) := by
  sorry

/-- Paper Section 3, upper bound: frames with clipped labels, assembled block-wise into C, D on
K₀ = ⨁ Kⱼ, then the dilation of Lemma `lemma_3_dilation`. -/
theorem lemma_3_upper {E' : ℕ → Type} [∀ j, NormedAddCommGroup (E' j)]
    [∀ j, InnerProductSpace ℂ (E' j)] [∀ j, CompleteSpace (E' j)]
    [∀ j, FiniteDimensional ℂ (E' j)]
    (T : H →L[ℂ] H) (dec : BlockDecomp H E') (A B : ∀ j, E' j →L[ℂ] E' j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hRe : ∀ j, (reOp T).comp (dec.J j) = (dec.J j).comp (A j))
    (hIm : ∀ j, (imOp T).comp (dec.J j) = (dec.J j).comp (B j)) :
    dilationCost T ≤ 2 * ∑' j, frameError (A j) (B j) := by
  sorry

/-- Paper Section 3, the dilation built from an isometric intertwiner J : H → K₀ and commuting
self-adjoint C, D: M₀ = C + iD, Q = 1 − JJ*, S = QM₀|_{QK₀}, N = JTJ* + QM₀Q.
The HS cost is 2(‖CJ − JA‖₂² + ‖DJ − JB‖₂²) by the parallelogram law. -/
theorem lemma_3_dilation (T : H →L[ℂ] H) (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ∃ Dd : Dilation T,
      hsSq (Dd.N - Dd.M) ≤
        2 * (hsSq (C.comp J - J.comp (reOp T)) + hsSq (D.comp J - J.comp (imOp T))) := by
  sorry

/-- Paper Section 3, additional properties: if T is compact, then the dilation can be taken
with N, M compact, and with [N*, N] trace class (so S is almost normal). -/
theorem lemma_3_props {E' : ℕ → Type} [∀ j, NormedAddCommGroup (E' j)]
    [∀ j, InnerProductSpace ℂ (E' j)] [∀ j, CompleteSpace (E' j)]
    [∀ j, FiniteDimensional ℂ (E' j)]
    (T : H →L[ℂ] H) (dec : BlockDecomp H E') (A B : ∀ j, E' j →L[ℂ] E' j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hRe : ∀ j, (reOp T).comp (dec.J j) = (dec.J j).comp (A j))
    (hIm : ∀ j, (imOp T).comp (dec.J j) = (dec.J j).comp (B j))
    (hfin : ∑' j, frameError (A j) (B j) < ⊤) (hT : IsCompactOperator (⇑T)) :
    ∃ Dd : Dilation T, IsCompactOperator (⇑Dd.N) ∧ IsCompactOperator (⇑Dd.M) ∧
      IsHS (Dd.N - Dd.M) ∧ IsTC (star Dd.N * Dd.N - Dd.N * star Dd.N) := by
  sorry

/-- Theorem 1.1(a), main statement. -/
theorem thm_1_1_a {E' : ℕ → Type} [∀ j, NormedAddCommGroup (E' j)]
    [∀ j, InnerProductSpace ℂ (E' j)] [∀ j, CompleteSpace (E' j)]
    [∀ j, FiniteDimensional ℂ (E' j)]
    (T : H →L[ℂ] H) (dec : BlockDecomp H E') (A B : ∀ j, E' j →L[ℂ] E' j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hRe : ∀ j, (reOp T).comp (dec.J j) = (dec.J j).comp (A j))
    (hIm : ∀ j, (imOp T).comp (dec.J j) = (dec.J j).comp (B j)) :
    ∑' j, frameError (A j) (B j) ≤ dilationCost T ∧
      dilationCost T ≤ 2 * ∑' j, frameError (A j) (B j) := by
  sorry

/-- Theorem 1.1(a), "in particular": S₂ dilation exists iff ∑ d < ∞. -/
theorem cor_1_1_a_iff {E' : ℕ → Type} [∀ j, NormedAddCommGroup (E' j)]
    [∀ j, InnerProductSpace ℂ (E' j)] [∀ j, CompleteSpace (E' j)]
    [∀ j, FiniteDimensional ℂ (E' j)]
    (T : H →L[ℂ] H) (dec : BlockDecomp H E') (A B : ∀ j, E' j →L[ℂ] E' j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (hRe : ∀ j, (reOp T).comp (dec.J j) = (dec.J j).comp (A j))
    (hIm : ∀ j, (imOp T).comp (dec.J j) = (dec.J j).comp (B j)) :
    (∃ Dd : Dilation T, IsHS (Dd.N - Dd.M)) ↔ ∑' j, frameError (A j) (B j) < ⊤ := by
  sorry

end Section2_3

/-! ## 6. Section 4: signed shifts on the torus (ℤ/Lℤ)² -/

section Section4

/-- The discrete torus (ℤ/Lℤ)², with basis e_{p,q}. -/
abbrev Torus (L : ℕ) := ZMod L × ZMod L

/-- Sign s(p,q) = −1 iff p = 0 and 1 ≤ q ≤ L/2 (residues represented in 0,…,L−1). -/
def sgnS (L : ℕ) [NeZero L] (p q : ZMod L) : ℂ :=
  if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- Matrix of U e_{p,q} = s(p,q) e_{p+1,q}. -/
def Umat (L : ℕ) [NeZero L] : Matrix (Torus L) (Torus L) ℂ :=
  fun a b => if a = (b.1 + 1, b.2) then sgnS L b.1 b.2 else 0

/-- Matrix of V e_{p,q} = e_{p,q+1}. -/
def Vmat (L : ℕ) [NeZero L] : Matrix (Torus L) (Torus L) ℂ :=
  fun a b => if a = (b.1, b.2 + 1) then 1 else 0

/-- The unitary U on ℓ²((ℤ/Lℤ)²). -/
def Uop (L : ℕ) [NeZero L] : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat L)

/-- The unitary V on ℓ²((ℤ/Lℤ)²). -/
def Vop (L : ℕ) [NeZero L] : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Vmat L)

/-- A_L = Re U and B_L = Re V. -/
def AL (L : ℕ) [NeZero L] : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L) :=
  reOp (Uop L)

def BL (L : ℕ) [NeZero L] : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L) :=
  reOp (Vop L)

/-- Integer representative of a residue, in (−L/2, L/2]. -/
def intRep (L : ℕ) [NeZero L] (z : ZMod L) : ℤ :=
  if z.val ≤ L / 2 then (z.val : ℤ) else (z.val : ℤ) - L

/-- ℓᵣ = 4(2r+1): number of edges (and vertices) of the boundary loop γᵣ of [−r, r+1]². -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- Vertex set of γᵣ: lattice boundary of the square [−r, r+1]² in the torus. -/
def onLoop (L : ℕ) [NeZero L] (r : ℕ) (x : Torus L) : Prop :=
  let p := intRep L x.1
  let q := intRep L x.2
  ((p = -(r : ℤ) ∨ p = (r : ℤ) + 1) ∧ -(r : ℤ) ≤ q ∧ q ≤ (r : ℤ) + 1) ∨
  ((q = -(r : ℤ) ∨ q = (r : ℤ) + 1) ∧ -(r : ℤ) ≤ p ∧ p ≤ (r : ℤ) + 1)

open Classical in
/-- Diagonal weight of W_L = ∑_{r<m} 4 ℓᵣ⁻² Pᵣ (paper, (4.2)). -/
def loopWeight (L m : ℕ) [NeZero L] (x : Torus L) : ℝ :=
  ∑ r ∈ Finset.range m, if onLoop L r x then 4 / (loopLen r : ℝ) ^ 2 else 0

/-- W_L as an operator on ℓ²((ℤ/Lℤ)²). -/
def WL (L m : ℕ) [NeZero L] : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x => (loopWeight L m x : ℂ))

/-- Paper Lemma 4.1: ‖[U,V]‖₂² = 8, ‖[U,V]‖₁ = 4, and ‖[A_L,B_L]‖₁ ≤ 4. -/
theorem lemma_4_1 (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    hsSq (Uop L * Vop L - Vop L * Uop L) = 8 ∧
    traceNorm (Uop L * Vop L - Vop L * Uop L) = 4 ∧
    traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := by
  sorry

/-- Paper (4.3): Tr W_L = ∑ᵣ 4/ℓᵣ ≥ (1/2) log(L/4), for L = 8m. -/
theorem lemma_4_3 (L m : ℕ) [NeZero L] (hL : L = 8 * m) (hm : 0 < m) :
    ∑ x : Torus L, loopWeight L m x = ∑ r ∈ Finset.range m, 4 / (loopLen r : ℝ) ∧
    (1 / 2 : ℝ) * Real.log (L / 4 : ℝ) ≤ ∑ x : Torus L, loopWeight L m x := by
  sorry

/-- Paper Lemma 4.2: the key lower bound ‖(U−ζ)u‖² + ‖(V−η)u‖² ≥ ⟨W_L u, u⟩ for unimodular ζ, η.
(Proof: phase-holonomy argument on each loop, which has holonomy −1.) -/
theorem lemma_4_2 (L m : ℕ) [NeZero L] (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1)
    (hη : ‖η‖ = 1) (u : EuclideanSpace ℂ (Torus L)) :
    ‖((Uop L) - ζ • (1 : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L))) u‖ ^ 2 +
      ‖((Vop L) - η • (1 : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L))) u‖ ^ 2
      ≥ (inner ℂ (WL L m u) u).re := by
  sorry

end Section4

/-! ## 7. Section 5: logarithmic growth of the frame error -/

section Section5

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Hypotheses on the test function f of Step 1 of Proposition 5.1. -/
structure TestFun (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  real_unit : ∀ z : ℂ, ‖z‖ = 1 → (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1
  support : ∀ z : ℂ, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0
  nonzero : ∃ z : ℂ, ‖z‖ = 1 ∧ f z ≠ 0

/-- Paper Step 1 test-operator lemma: any Y with ⟨Yu,u⟩ ≤ ‖(A−x)u‖² + ‖(B−y)u‖² for all u, x, y
satisfies Tr Y ≤ d(A,B) (sum the inequality over a Parseval frame). -/
theorem lemma_5_1_test [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : E) (x y : ℝ),
      (inner ℂ u (Y u)).re ≤ ‖(A - (x : ℂ) • (1 : E →L[ℂ] E)) u‖ ^ 2 +
        ‖(B - (y : ℂ) • (1 : E →L[ℂ] E)) u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B := by
  sorry

/-- The operator Y_L of (5.2) built from a test function f (with F = f(U)f(V),
K₁ = [A_L, f(V)], K₂ = [V, f(U)]f(V)). -/
def YL (L m : ℕ) [NeZero L] (f : ℂ → ℂ) :
    EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L) :=
  let F := cfc f (Uop L) * cfc f (Vop L)
  let K1 := AL L * cfc f (Vop L) - cfc f (Vop L) * AL L
  let K2 := (Vop L * cfc f (Uop L) - cfc f (Uop L) * Vop L) * cfc f (Vop L)
  (1 / 32 : ℂ) • (star F * WL L m * F) - star K1 * K1 - (1 / 16 : ℂ) • (star K2 * K2)

/-- Paper Step 1: Y_L satisfies (5.1). Uses the pointwise bound |(z−ζ)f(z)| ≤ 4|Re z − x| on
supp f, the functional calculus, and Lemma 4.2. -/
theorem lemma_5_1_step1 (L m : ℕ) [NeZero L] (hL : L = 8 * m) (f : ℂ → ℂ) (hf : TestFun f) :
    ∀ (u : EuclideanSpace ℂ (Torus L)) (x y : ℝ),
      (inner ℂ u (YL L m f u)).re ≤
        ‖(AL L - (x : ℂ) • (1 : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L))) u‖ ^ 2 +
        ‖(BL L - (y : ℂ) • (1 : EuclideanSpace ℂ (Torus L) →L[ℂ] EuclideanSpace ℂ (Torus L))) u‖ ^ 2 := by
  sorry

/-- Paper Step 2: for a unitary R and f with Fourier data c, ‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂,
where N_f = ∑ |k| |cₖ|. -/
theorem lemma_5_2_commutator {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [CompleteSpace E'] [FiniteDimensional ℂ E'] (X R : E' →L[ℂ] E') (hR : IsStarNormal R)
    (hRu : star R * R = 1) (f : ℂ → ℂ) (c : ℤ → ℂ) (hc : IsFourierData f c) :
    hsSq (X * cfc f R - cfc f R * X) ≤
      ENNReal.ofReal ((∑' k : ℤ, (|(k : ℝ)|) * ‖c k‖) ^ 2) * hsSq (X * R - R * X) := by
  sorry

/-- Paper Step 3: for L large, the diagonal entries satisfy ‖F* e_{p,q}‖² ≥ g₀²/4, where
g₀ = ∑ |cₖ|² = ∫|f|². -/
theorem lemma_5_3_diag (f : ℂ → ℂ) (hf : TestFun f) (c : ℤ → ℂ) (hc : IsFourierData f c) :
    ∃ L0 : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L0 ≤ L → ∀ x : Torus L,
      (∑' k : ℤ, ‖c k‖ ^ 2) ^ 2 / 4 ≤
        ‖star (cfc f (Uop L) * cfc f (Vop L)) (EuclideanSpace.single x (1 : ℂ))‖ ^ 2 := by
  sorry

/-- Paper Proposition 5.1: d(A_L, B_L) ≥ c log L − C₀ for all L ∈ 8ℕ. -/
theorem prop_5_1 :
    ∃ c C0 : ℝ, 0 < c ∧
      ∀ (L : ℕ) [NeZero L], 8 ∣ L →
        ENNReal.ofReal (c * Real.log L - C0) ≤ frameError (AL L) (BL L) := by
  sorry

end Section5

/-! ## 8. Section 6: the compact counterexample, Theorem 1.1(b) -/

section Section6

/-- Block sizes L_j = 8·2^{8^j}. (Reading of the garbled exponent in the PDF; this is the
choice for which the paper's final estimate holds, since it needs log L_j ≥ 8^j log 2.) -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)

instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- Block weights λ_j = 2^{−j}. -/
def lam (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

/-- The ℓ²-direct sum of the torus blocks. -/
abbrev HH : Type := lp (fun j : ℕ => EuclideanSpace ℂ (Torus (Lseq j))) 2

/-- Theorem 1.1(b): a compact T with [T*,T] ∈ S₁ admitting no S₂-dilation.
Existence of the block-diagonal operator T on HH with the stated blocks is a construction step
(see PLAN.md) and is included in the statement. -/
theorem thm_1_1_b :
    ∃ (T : HH →L[ℂ] HH) (dec : BlockDecomp HH (fun j => EuclideanSpace ℂ (Torus (Lseq j)))),
      (∀ j, (reOp T).comp (dec.J j) =
              (dec.J j).comp ((lam j : ℂ) • AL (Lseq j))) ∧
      (∀ j, (imOp T).comp (dec.J j) =
              (dec.J j).comp ((lam j : ℂ) • BL (Lseq j))) ∧
      IsCompactOperator (⇑T) ∧
      IsTC (star T * T - T * star T) ∧
      ∀ Dd : Dilation T, ¬ IsHS (Dd.N - Dd.M) := by
  sorry

/-- Example 6.1: for A = [[0,1],[1,0]], B = diag(1,−1), d(A,B) = 2 and ‖[A,B]‖₁ = 4. -/
def exA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def exB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (𝕜 := ℂ) exA) (Matrix.toEuclideanCLM (𝕜 := ℂ) exB) = 2 ∧
    traceNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (exA * exB - exB * exA)) = 4 := by
  sorry

end Section6

end NormalDilation
