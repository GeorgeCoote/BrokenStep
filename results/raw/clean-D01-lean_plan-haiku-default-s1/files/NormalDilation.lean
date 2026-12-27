import Mathlib

/-!
# Normal dilations of block diagonal operators modulo the Hilbert–Schmidt class

Lean 4 / Mathlib skeleton for Theorem 1.1 of `paper.pdf` (see `PLAN.md`).

Conventions
* All Hilbert spaces are complex and live in `Type` (separability is never used, so it is dropped).
* Schatten norms are given by their variational formulas (suprema over finite orthonormal
  families), so no basis is chosen and the values lie in `ℝ≥0∞`.
* `axiom`s are standard results from the literature that are not in Mathlib.
* `theorem … := by sorry` are results proved in the paper; they are the formalisation targets.
  Nothing in this file proves a result of the paper by `axiom`.
-/

open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
open ContinuousLinearMap

noncomputable section

namespace NormalDilation

/-! ## 0. Schatten classes -/

section Schatten

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Squared Hilbert–Schmidt norm `‖X‖₂² = sup_e Σᵢ ‖X eᵢ‖²` over finite orthonormal families. -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- `X` is Hilbert–Schmidt, `X ∈ 𝒮₂`. -/
def IsHS (X : E →L[ℂ] F) : Prop := hsNormSq X < ⊤

/-- Trace norm `‖X‖₁ = sup Σᵢ |⟨X eᵢ, fᵢ⟩|` over pairs of finite orthonormal families.
(Equal to `Tr |X|`; the sup formula is the standard variational characterisation.) -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪X (e i), f i⟫_ℂ‖ₑ

/-- `X` is trace class, `X ∈ 𝒮₁`. -/
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ⊤

end Schatten

/-! Standard facts about Schatten ideals (Simon, *Trace ideals*). Not in Mathlib. -/
section SchattenFacts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

axiom hsNormSq_mul_le (X Y : E →L[ℂ] E) :
  hsNormSq (X ∘L Y) ≤ ‖X‖ₑ ^ 2 * hsNormSq Y
axiom hsNormSq_mul_le' (X Y : E →L[ℂ] E) :
  hsNormSq (X ∘L Y) ≤ hsNormSq X * ‖Y‖ₑ ^ 2
axiom traceNorm_mul_le (X Y : E →L[ℂ] E) :
  traceNorm (X ∘L Y) ≤ ‖X‖ₑ * traceNorm Y
axiom traceNorm_mul_le' (X Y : E →L[ℂ] E) :
  traceNorm (X ∘L Y) ≤ traceNorm X * ‖Y‖ₑ
axiom hsNormSq_star (X : E →L[ℂ] E) : hsNormSq (star X) = hsNormSq X
axiom traceNorm_star (X : E →L[ℂ] E) : traceNorm (star X) = traceNorm X

end SchattenFacts

/-! ## 1. Frame error -/

section Frames

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A finite Parseval frame `(ψ_ν)` in `E`: `Σ_ν |⟨u, ψ_ν⟩|² = ‖u‖²` for all `u`. -/
def IsParsevalFrame {n : ℕ} (ψ : Fin n → E) : Prop :=
  ∀ u : E, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- Frame error (1.2):
`d(A,B) = inf over finite Parseval frames ψ and real labels x, y of Σ_ν ‖(A-x_ν)ψ_ν‖² + ‖(B-y_ν)ψ_ν‖²`. -/
def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → E) (_ : IsParsevalFrame ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ∑ ν, (‖(A - (x ν : ℂ) • ContinuousLinearMap.id ℂ E) (ψ ν)‖ₑ ^ 2
          + ‖(B - (y ν : ℂ) • ContinuousLinearMap.id ℂ E) (ψ ν)‖ₑ ^ 2)

/-- Real and imaginary parts `A = (T + T*)/2`, `B = (T - T*)/(2i)`, so `T = A + i B`. -/
def reP {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • (T + star T)

def imP {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (2 * Complex.I : ℂ)⁻¹ • (T - star T)

end Frames

/-! ## 2. Direct sums, block decompositions, dilations -/

section Dilations

/-- An orthogonal splitting `Ω = H ⊕ K` realised inside an ambient Hilbert space `Ω`.
`iH`, `iK` are isometries with orthogonal, complementary ranges. Every such realisation is
unitarily equivalent to the canonical `H ⊕ K`, so quantifying over all of them is harmless. -/
structure OrthSplit (Ω H K : Type)
    [NormedAddCommGroup Ω] [InnerProductSpace ℂ Ω] [CompleteSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  iH : H →L[ℂ] Ω
  iK : K →L[ℂ] Ω
  adj_iH : adjoint iH ∘L iH = ContinuousLinearMap.id ℂ H
  adj_iK : adjoint iK ∘L iK = ContinuousLinearMap.id ℂ K
  orth : adjoint iH ∘L iK = 0
  complete : iH ∘L adjoint iH + iK ∘L adjoint iK = ContinuousLinearMap.id ℂ Ω

/-- The operator `T ⊕ S` on `Ω = H ⊕ K`. -/
def dsum {Ω H K : Type}
    [NormedAddCommGroup Ω] [InnerProductSpace ℂ Ω] [CompleteSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (σ : OrthSplit Ω H K) (T : H →L[ℂ] H) (S : K →L[ℂ] K) : Ω →L[ℂ] Ω :=
  σ.iH ∘L T ∘L adjoint σ.iH + σ.iK ∘L S ∘L adjoint σ.iK

/-- `H = ⊕_j H_j` (Hilbert direct sum over a countable index set), given by its
orthogonal block embeddings `J j : H_j → H` with complete, orthogonal ranges. -/
structure BlockDecomp (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : Type) (Hj : ι → Type) [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
    [∀ j, CompleteSpace (Hj j)] where
  J : ∀ j, Hj j →L[ℂ] H
  adj_J : ∀ j, adjoint (J j) ∘L J j = ContinuousLinearMap.id ℂ (Hj j)
  orth : ∀ i j, i ≠ j → adjoint (J i) ∘L J j = 0
  complete : ∀ x : H, HasSum (fun j => J j (adjoint (J j) x)) x

/-- `T` is block diagonal with blocks `Tj j`: `T J_j = J_j T_j`. -/
def IsBlockDiag {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type} {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
    [∀ j, CompleteSpace (Hj j)]
    (bd : BlockDecomp H ι Hj) (T : H →L[ℂ] H) (Tj : ∀ j, Hj j →L[ℂ] Hj j) : Prop :=
  ∀ j, T ∘L bd.J j = bd.J j ∘L Tj j

/-- `T` admits a normal Hilbert–Schmidt dilation: there are `Ω ⊇ H ⊕ K`, a bounded `S` on `K`
and a bounded normal `M` on `Ω` with `T ⊕ S - M ∈ 𝒮₂`. -/
def IsHSDilation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ (Ω K : Type) (_ : NormedAddCommGroup Ω) (_ : InnerProductSpace ℂ Ω) (_ : CompleteSpace Ω)
    (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (σ : OrthSplit Ω H K) (S : K →L[ℂ] K) (M : Ω →L[ℂ] Ω),
    IsStarNormal M ∧ IsHS (dsum σ T S - M)

end Dilations

/-! ## 3. Standard results from the literature (axioms) -/

section Literature

/-- Joint spectral approximation for commuting bounded self-adjoint operators: for every `δ > 0`
there is a finite resolution of the identity into mutually orthogonal projections `E k`, with
real labels `x k, y k`, such that `C` and `D` are within `δ` of `Σ x_k E_k`, `Σ y_k E_k`.
(Spectral theorem for commuting self-adjoint operators; used in the proof of Lemma 2.1(i).) -/
axiom joint_spectral_approx {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (E : Fin n → K →L[ℂ] K) (x : Fin n → ℝ) (y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k ∘L E k = E k) ∧
      (∀ k l, k ≠ l → E k ∘L E l = 0) ∧
      (∑ k, E k = ContinuousLinearMap.id ℂ K) ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧
      ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Fourier data of a function on the circle: `f z = Σ_k c_k z^k` for `|z| = 1`. -/
def IsFourierOf (f : ℂ → ℂ) (c : ℤ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)

/-- `N_f = Σ_k |k| |c_k|`. -/
def Nf (c : ℤ → ℂ) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖c k‖

/-- A smooth function on the circle has absolutely summable Fourier coefficients
(in fact rapidly decaying). Standard. -/
axiom smooth_fourier_summable (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (c : ℤ → ℂ)
    (hc : IsFourierOf f c) : Summable (fun k : ℤ => (1 + |(k : ℝ)|) * ‖c k‖)

/-- Functional calculus of a unitary via its Fourier series: `f(R) = Σ_k c_k R^k`, the series
converging in norm. Standard (uniform convergence of the Fourier series plus continuity of cfc). -/
axiom cfc_unitary_fourier {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (c : ℤ → ℂ) (hc : IsFourierOf f c)
    (R : E →L[ℂ] E) (hR : IsStarNormal R) (hunit : star R ∘L R = ContinuousLinearMap.id ℂ E)
    (hu : R ∘L star R = ContinuousLinearMap.id ℂ E) :
    HasSum (fun k : ℤ => c k • (if 0 ≤ k then R ^ k.toNat else (star R) ^ (-k).toNat))
      (cfc f R)

/-- Trace norm of a block-diagonal operator is the sum of the block trace norms.
Standard (direct sums of trace class operators). -/
axiom traceNorm_blockdiag {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type} {Hj : ι → Type} [∀ j, NormedAddCommGroup (Hj j)]
    [∀ j, InnerProductSpace ℂ (Hj j)] [∀ j, CompleteSpace (Hj j)]
    (bd : BlockDecomp H ι Hj) (X : H →L[ℂ] H) (Xj : ∀ j, Hj j →L[ℂ] Hj j)
    (hX : IsBlockDiag bd X Xj) :
    traceNorm X = ∑' j, traceNorm (Xj j)

end Literature

/-! ## 4. Section 2: frame errors and intertwiners -/

section Section2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Commutator `[X, Y] = XY - YX`. -/
def comm' {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (X Y : K →L[ℂ] K) : K →L[ℂ] K := X * Y - Y * X

/-- Lemma 2.2 (paper §1): `[T*, T] = 2i[A, B]` for `T = A + iB`. -/
theorem comm_star_eq {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : K →L[ℂ] K) :
    star T * T - T * star T = (2 * Complex.I : ℂ) • comm' (reP T) (imP T) := by
  sorry

/-- Lemma 2.1(i). Intertwiners give upper bounds on the frame error. -/
theorem frameError_le_of_intertwiner {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →L[ℂ] K) (hJ : adjoint J ∘L J = ContinuousLinearMap.id ℂ E)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ hsNormSq (C ∘L J - J ∘L A) + hsNormSq (D ∘L J - J ∘L B) := by
  sorry

/-- Lemma 2.1(ii). For a Parseval frame `(ψ_ν)` with labels, the analysis map
`J u = (⟨u, ψ_ν⟩)_ν : E → ℂⁿ` is an isometry, and with `C = diag(x_ν)`, `D = diag(y_ν)` the
HS quantity `‖CJ - JA‖₂² + ‖DJ - JB‖₂²` equals the frame sum. -/
theorem frame_sum_eq_hs {n : ℕ} (A B : E →L[ℂ] E) (ψ : Fin n → E) (hψ : IsParsevalFrame ψ)
    (x : Fin n → ℝ) (y : Fin n → ℝ)
    (J : E →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hJ : ∀ (u : E) (k : Fin n), J u k = ⟪u, ψ k⟫_ℂ)
    (C D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hC : ∀ (v : EuclideanSpace ℂ (Fin n)) (k : Fin n), C v k = (x k : ℂ) * v k)
    (hD : ∀ (v : EuclideanSpace ℂ (Fin n)) (k : Fin n), D v k = (y k : ℂ) * v k) :
    adjoint J ∘L J = ContinuousLinearMap.id ℂ E ∧
    hsNormSq (C ∘L J - J ∘L A) + hsNormSq (D ∘L J - J ∘L B) =
      ∑ ν, (‖(A - (x ν : ℂ) • ContinuousLinearMap.id ℂ E) (ψ ν)‖ₑ ^ 2
            + ‖(B - (y ν : ℂ) • ContinuousLinearMap.id ℂ E) (ψ ν)‖ₑ ^ 2) := by
  sorry

/-- Clipping labels to the spectral interval does not increase any term (paper §3, upper bound).
Consequence: the infimum in `frameError` may be taken over frames with `|x_ν| ≤ ‖A‖`,
`|y_ν| ≤ ‖B‖`. -/
theorem frameError_clip_labels (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    frameError A B =
      ⨅ (n : ℕ) (ψ : Fin n → E) (_ : IsParsevalFrame ψ)
        (x : Fin n → ℝ) (y : Fin n → ℝ) (_ : ∀ ν, |x ν| ≤ ‖A‖ ∧ |y ν| ≤ ‖B‖),
        ∑ ν, (‖(A - (x ν : ℂ) • ContinuousLinearMap.id ℂ E) (ψ ν)‖ₑ ^ 2
              + ‖(B - (y ν : ℂ) • ContinuousLinearMap.id ℂ E) (ψ ν)‖ₑ ^ 2) := by
  sorry

end Section2

/-! ## 5. Section 3: the summability criterion (Theorem 1.1(a)) -/

section Section3

/-- Normal part of `M = C + iD` for a normal `M`: `C, D` self-adjoint and commuting. -/
theorem normal_decomp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : K →L[ℂ] K) (hM : IsStarNormal M) :
    ∃ C D : K →L[ℂ] K, IsSelfAdjoint C ∧ IsSelfAdjoint D ∧ Commute C D ∧
      M = C + Complex.I • D := by
  sorry

/-- Step 3.4 of the paper: given intertwining data, build a realisation `(Ω, K, S, M)` with
`‖T ⊕ S - M‖₂² ≤ 2(‖F‖₂² + ‖G‖₂²)`, where `F = CJ - JA`, `G = DJ - JB`.
(This is the dilation construction; the parallelogram-law bound is (3.4).) -/
theorem dilation_from_intertwiner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H)
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [CompleteSpace K0]
    (J : H →L[ℂ] K0) (hJ : adjoint J ∘L J = ContinuousLinearMap.id ℂ H)
    (C D : K0 →L[ℂ] K0) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ∃ (Ω K : Type) (_ : NormedAddCommGroup Ω) (_ : InnerProductSpace ℂ Ω) (_ : CompleteSpace Ω)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (σ : OrthSplit Ω H K) (S : K →L[ℂ] K) (M : Ω →L[ℂ] Ω),
      IsStarNormal M ∧
      hsNormSq (dsum σ T S - M) ≤
        2 * (hsNormSq (C ∘L J - J ∘L reP T) + hsNormSq (D ∘L J - J ∘L imP T)) := by
  sorry

/-- Theorem 1.1(a): the two-sided bound (1.4) for block-diagonal `T = ⊕ (A_j + i B_j)`.
Also: if `T` is compact then the dilation can be chosen with compact `S, M`, and `S` can be
chosen almost normal. -/
theorem thm_1_1_a {ι : Type} [Countable ι] {Hj : ι → Type}
    [∀ j, NormedAddCommGroup (Hj j)] [∀ j, InnerProductSpace ℂ (Hj j)]
    [∀ j, CompleteSpace (Hj j)] [∀ j, FiniteDimensional ℂ (Hj j)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (bd : BlockDecomp H ι Hj) (A B : ∀ j, Hj j →L[ℂ] Hj j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (T : H →L[ℂ] H) (hT : IsBlockDiag bd T (fun j => A j + Complex.I • B j)) :
    -- lower bound: every realisation costs at least Σ_j d(A_j, B_j)
    (∀ (Ω K : Type) (_ : NormedAddCommGroup Ω) (_ : InnerProductSpace ℂ Ω) (_ : CompleteSpace Ω)
        (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (σ : OrthSplit Ω H K) (S : K →L[ℂ] K) (M : Ω →L[ℂ] Ω),
        IsStarNormal M →
        ∑' j, frameError (A j) (B j) ≤ hsNormSq (dsum σ T S - M)) ∧
    -- upper bound: realisations of cost at most 2Σ_j d(A_j, B_j) + ε exist
    (∀ ε : ℝ≥0∞, 0 < ε →
        ∃ (Ω K : Type) (_ : NormedAddCommGroup Ω) (_ : InnerProductSpace ℂ Ω)
          (_ : CompleteSpace Ω) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
          (_ : CompleteSpace K) (σ : OrthSplit Ω H K) (S : K →L[ℂ] K) (M : Ω →L[ℂ] Ω),
          IsStarNormal M ∧
          hsNormSq (dsum σ T S - M) ≤ 2 * ∑' j, frameError (A j) (B j) + ε) ∧
    -- the (1.4) equivalence: finiteness of the sum decides the existence of a HS dilation
    (IsHSDilation T ↔ ∑' j, frameError (A j) (B j) < ⊤) := by
  sorry

end Section3

/-! ## 6. Section 4: signed shifts on the discrete torus -/

section Section4

/-- Trace of a finite-dimensional operator. -/
def trFin {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : E →L[ℂ] E) : ℝ :=
  (LinearMap.trace ℂ E (Y : E →ₗ[ℂ] E)).re

/-- The torus Hilbert space `ℓ²((ℤ/Lℤ)²)`. -/
abbrev HL (L : ℕ) [NeZero L] : Type := EuclideanSpace ℂ (ZMod L × ZMod L)

variable (L : ℕ) [NeZero L]

/-- The sign `s(p,q) = -1` if `p = 0` and `1 ≤ q ≤ L/2`, and `+1` otherwise (residues `0..L-1`). -/
def sgn (p q : ZMod L) : ℂ :=
  if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` (4.1). -/
def opU : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b : ZMod L × ZMod L =>
    if a = (b.1 + 1, b.2) then sgn L b.1 b.2 else 0)

/-- `V e_{p,q} = e_{p,q+1}` (4.1). -/
def opV : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b : ZMod L × ZMod L =>
    if a = (b.1, b.2 + 1) then 1 else 0)

/-- Lattice boundary `γ_r` of the square `[-r, r+1]²`, as a finite set of torus vertices. -/
def loopSet (r : ℕ) : Finset (ZMod L × ZMod L) :=
  ((Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1) ×ˢ Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)).filter
      (fun x => x.1 = -(r : ℤ) ∨ x.1 = (r : ℤ) + 1 ∨ x.2 = -(r : ℤ) ∨ x.2 = (r : ℤ) + 1)).image
    (fun x => ((x.1 : ZMod L), (x.2 : ZMod L)))

/-- Projection `P_r` onto `span {e_x : x ∈ γ_r}`. -/
def loopProj (r : ℕ) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun x : ZMod L × ZMod L => if x ∈ loopSet L r then (1 : ℂ) else 0)

/-- `ℓ_r = 4(2r+1)`, the number of edges of `γ_r`. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- `W_L = Σ_{r<m} 4 ℓ_r⁻² P_r` (4.2), for `L = 8m`. -/
def weightW (m : ℕ) : HL L →L[ℂ] HL L :=
  ∑ r ∈ Finset.range m, ((4 : ℂ) / (loopLen r : ℂ) ^ 2) • loopProj L r

/-- Lemma 4.1: `‖[U,V]‖₂² = 8` and `‖[A_L, B_L]‖₁ ≤ 4`, with `A_L = Re U`, `B_L = Re V`. -/
theorem lemma_4_1_hs (hL : 8 ∣ L) : hsNormSq (comm' (opU L) (opV L)) = 8 := by
  sorry

theorem lemma_4_1_tr (hL : 8 ∣ L) :
    traceNorm (comm' (reP (opU L)) (reP (opV L))) ≤ 4 := by
  sorry

/-- `Tr W_L = Σ_{r<m} 4/ℓ_r` (first half of 4.3). -/
theorem trace_weightW (m : ℕ) (hL : L = 8 * m) :
    trFin (weightW L m) = ∑ r ∈ Finset.range m, (4 : ℝ) / (loopLen r : ℝ) := by
  sorry

/-- Trace of `W_L` is at least `(1/2) log(L/4)` (4.3, second inequality). -/
theorem lemma_4_3_trace (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    (1 / 2 : ℝ) * Real.log (L / 4 : ℝ) ≤ ∑ r ∈ Finset.range m, (4 : ℝ) / (loopLen r : ℝ) := by
  sorry

/-- Lemma 4.2 (the key lower bound for the operator `W_L`): for unimodular `ζ, η`,
`‖(U-ζ)u‖² + ‖(V-η)u‖² ≥ ⟪W_L u, u⟫_ℂ`. -/
theorem lemma_4_2 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL L) :
    ‖(opU L - ζ • ContinuousLinearMap.id ℂ (HL L)) u‖ ^ 2
      + ‖(opV L - η • ContinuousLinearMap.id ℂ (HL L)) u‖ ^ 2
      ≥ (⟪weightW L m u, u⟫_ℂ).re := by
  sorry

end Section4

/-! ## 7. Section 5: logarithmic growth of the frame error -/

section Section5

/-- Step 1 test-operator bound: a self-adjoint `Y` satisfying (5.1) gives `Tr Y ≤ d(A,B)`. -/
theorem trace_le_frameError {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hY : IsSelfAdjoint Y)
    (hineq : ∀ (u : E) (x y : ℝ),
      (⟪Y u, u⟫_ℂ).re ≤ ‖(A - (x : ℂ) • ContinuousLinearMap.id ℂ E) u‖ ^ 2
                        + ‖(B - (y : ℂ) • ContinuousLinearMap.id ℂ E) u‖ ^ 2) :
    trFin Y ≤ (frameError A B).toReal := by
  sorry

/-- The test operator `Y_L = (1/32) F* W_L F - K₁* K₁ - (1/16) K₂* K₂` (5.2), with
`F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)`. -/
def testY (L : ℕ) [NeZero L] (f : ℂ → ℂ) (m : ℕ) : HL L →L[ℂ] HL L :=
  let F := cfc f (opU L) * cfc f (opV L)
  let K1 := comm' (reP (opU L)) (cfc f (opV L))
  let K2 := comm' (opV L) (cfc f (opU L)) * cfc f (opV L)
  (1 / 32 : ℂ) • (star F * weightW L m * F) - star K1 * K1 - (1 / 16 : ℂ) • (star K2 * K2)

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂` for unitary `R`. -/
theorem commutator_fn_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (c : ℤ → ℂ)
    (hc : IsFourierOf f c) (X R : E →L[ℂ] E) (hR : IsStarNormal R)
    (hunit : star R ∘L R = ContinuousLinearMap.id ℂ E)
    (hu : R ∘L star R = ContinuousLinearMap.id ℂ E) :
    hsNormSq (comm' X (cfc f R)) ≤ ENNReal.ofReal (Nf c) ^ 2 * hsNormSq (comm' X R) := by
  sorry

/-- Step 3: the diagonal of `F F*` is large, `‖F* e_{p,q}‖² ≥ g₀²/4` for large `L`; hence
`Tr(F* W F) ≥ (g₀²/4) Tr W`. Here `g = |f|²` and `g₀ = Σ_{k} ĝ_k δ_{k0}`. -/
theorem step3_trace_lower_bound (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (g0 : ℝ) (hg0 : 0 < g0)
    (hg0_def : ∃ c : ℤ → ℂ, IsFourierOf (fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ)) c ∧ c 0 = g0) :
    ∃ L0 : ℕ, ∀ (m : ℕ) [NeZero (8 * m)], L0 ≤ 8 * m → ∀ (hm : 1 ≤ m),
      trFin (star (cfc f (opU (8 * m))) * star (cfc f (opV (8 * m))) *
              weightW (8 * m) m * (cfc f (opU (8 * m)) * cfc f (opV (8 * m))))
        ≥ (g0 ^ 2 / 4) * ∑ r ∈ Finset.range m, (4 : ℝ) / (loopLen r : ℝ) := by
  sorry

/-- Proposition 5.1: `d(A_L, B_L) ≥ c log L - C₀` for all `L ∈ 8ℕ`. -/
theorem prop_5_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
      ENNReal.ofReal (c * Real.log L - C0) ≤
        frameError (reP (opU L)) (reP (opV L)) := by
  sorry

end Section5

/-! ## 8. Section 6: the compact counterexample (Theorem 1.1(b)) -/

section Section6

/-- `L_j = 8 · 2^(8^(j+1))`. (The paper's text renders this as "8 · 28"; the exponent `8^j`
is forced by the inequality chain in §6, see PLAN.md.) -/
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))

instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- Theorem 1.1(b): there is a compact almost normal `T` with no HS normal dilation. -/
theorem thm_1_1_b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (bd : BlockDecomp H ℕ (fun j => HL (Lseq j))) (T : H →L[ℂ] H)
      (Tj : ∀ j, HL (Lseq j) →L[ℂ] HL (Lseq j)),
      IsBlockDiag bd T Tj ∧
      (∀ j, Tj j = ((2 : ℂ) ^ (j + 1))⁻¹ • (reP (opU (Lseq j)) + Complex.I • reP (opV (Lseq j)))) ∧
      IsCompactOperator (T : H → H) ∧
      IsTraceClass (star T * T - T * star T) ∧
      ¬ IsHSDilation T := by
  sorry

/-- Frame error scales quadratically: `d(λA, λB) = λ² d(A, B)` (1.3). -/
theorem frameError_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →L[ℂ] E) (s : ℝ) :
    frameError ((s : ℂ) • A) ((s : ℂ) • B) = ENNReal.ofReal (s ^ 2) * frameError A B := by
  sorry

/-- Auxiliary: the frame error of the scaled blocks grows, for `c > 0` and `C₀` as in
Proposition 5.1 and `Lseq j ∈ 8ℕ`:
`d(2^{-(j+1)} A_{L_j}, 2^{-(j+1)} B_{L_j}) ≥ c 2^{j+1} log 2 - 4^{-(j+1)} C₀`
(the second inequality in §6). -/
theorem blocks_frameError_growth (c C0 : ℝ) (hc : 0 < c)
    (hbound : ∀ (L : ℕ) [NeZero L], 8 ∣ L →
        ENNReal.ofReal (c * Real.log L - C0) ≤ frameError (reP (opU L)) (reP (opV L)))
    (j : ℕ) :
    ENNReal.ofReal (c * 2 ^ (j + 1) * Real.log 2 - 4 ^ (-(j + 1 : ℤ)) * C0) ≤
      frameError (((2 : ℂ) ^ (j + 1))⁻¹ • reP (opU (Lseq j)))
                 (((2 : ℂ) ^ (j + 1))⁻¹ • reP (opV (Lseq j))) := by
  sorry

end Section6

/-! ## 9. Example 6.1: blocks of size two -/

section Example61

/-- `A = [[0,1],[1,0]]`, `B = [[1,0],[0,-1]]` on `ℂ²`. -/
def exA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0]

def exB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]

/-- Example 6.1: `d(A, B) = 2`. -/
theorem example_6_1_frameError : frameError exA exB = 2 := by
  sorry

/-- Example 6.1: for bounded real `(λ_j)` the operator `T = ⊕ λ_j (A + iB)` admits an HS normal
dilation, and is almost normal, iff `Σ λ_j² < ∞`. -/
theorem example_6_1 (lam : ℕ → ℝ) (hlam : BddAbove (Set.range fun j => |lam j|))
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (bd : BlockDecomp H ℕ (fun _ => EuclideanSpace ℂ (Fin 2)))
    (T : H →L[ℂ] H)
    (hT : IsBlockDiag bd T (fun j => (lam j : ℂ) • (exA + Complex.I • exB))) :
    (IsHSDilation T ↔ Summable (fun j => lam j ^ 2)) ∧
    (IsTraceClass (star T * T - T * star T) ↔ Summable (fun j => lam j ^ 2)) := by
  sorry

end Example61

end NormalDilation
