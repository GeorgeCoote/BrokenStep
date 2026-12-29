import Mathlib

open scoped ComplexConjugate BigOperators ENNReal
open Complex Finset

namespace NormalDilation

/-! # 0. Basic definitions -/

section Defs

/-- Squared Hilbert–Schmidt norm in `[0,∞]`, basis independent: the sup of `∑ ‖X v‖²` over finite
orthonormal families.  `X ∈ S₂` iff this is finite. -/
noncomputable def hsSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (s : Finset H) (_ : Orthonormal ℂ (fun v : s => (v : H))), ∑ v ∈ s, (‖X v‖₊ ^ 2 : ℝ≥0∞)

/-- Trace norm `‖X‖₁ ∈ [0,∞]` as `sup |∑ᵢ ⟨X eᵢ, fᵢ⟩|` over finite orthonormal families. -/
noncomputable def traceNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (e : Fin k → H) (f : Fin k → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal ‖∑ i, inner ℂ (f i) (X (e i))‖

/-- almost normal: `[T*,T]` is trace class. `IsTraceClass` is to be developed (see PLAN). -/
def IsAlmostNormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop := traceNorm (star T * T - T * star T) < ∞

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- A finite Parseval frame, with labels. -/
structure ParsevalFrame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) where
  ψ : Fin n → H
  parseval : ∀ u : H, ∑ ν, ‖inner ℂ u (ψ ν)‖ ^ 2 = ‖u‖ ^ 2

/-- The cost of one frame with labels `x y`, i.e. the sum in (1.2). -/
noncomputable def frameCost (A B : H →L[ℂ] H) {n : ℕ} (F : ParsevalFrame H n)
    (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (F.ψ ν)‖ ^ 2 +
        ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (F.ψ ν)‖ ^ 2)

/-- Frame error (1.2). -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (F : ParsevalFrame H n) (x y : Fin n → ℝ), r = frameCost A B F x y}

/-- (1.3) -/
lemma frameError_smul (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := by
  sorry

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := by
  sorry

end Defs

/-! ## Direct sums -/

section DirectSums

/-- The block spaces `H_j = ℂ^{n j}` and their Hilbert sum. -/
abbrev Blk (n : ℕ → ℕ) (j : ℕ) := EuclideanSpace ℂ (Fin (n j))
abbrev HSum (n : ℕ → ℕ) := lp (fun j => Blk n j) 2

/-- `T` is the block diagonal operator `⨁ T_j`. -/
def IsBlockDiag {n : ℕ → ℕ} (T : HSum n →L[ℂ] HSum n) (Tj : ∀ j, Blk n j →L[ℂ] Blk n j) : Prop :=
  ∀ j (u : Blk n j), T (lp.single 2 j u) = lp.single 2 j (Tj j u)

/-- The inclusion `J_j : H_j → H` of a block. -/
noncomputable def incl (n : ℕ → ℕ) (j : ℕ) : Blk n j →L[ℂ] HSum n :=
  (lp.singleContinuousLinearMap ℂ (fun j => Blk n j) 2 j) -- name to be checked

/-- `T ⊕ S` on `H ⊕ K` (Hilbert direct sum, `WithLp 2 (H × K)`). -/
noncomputable def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

end DirectSums

/-! # 2. Frame errors and intertwiners -/

section Sec2
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Standard fact (spectral theorem for commuting self-adjoint pair; NOT in Mathlib):
a commuting pair of bounded self-adjoint operators is norm-approximable by finite
"simple" pairs `∑ x_k E_k`, `∑ y_k E_k` with a common resolution of identity. -/
axiom joint_spectral_approx {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Hilbert–Schmidt norm squared of an operator from a finite-dim `H` (via an o.n. basis). -/
noncomputable def hsSqFin {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (X : H →L[ℂ] K) : ℝ :=
  ∑ i, ‖X ((stdOrthonormalBasis ℂ H) i)‖ ^ 2

/-- Lemma 2.1 (i), correct form. -/
theorem lemma21_i' {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤
      hsSqFin (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSqFin (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := by
  -- Step 1: C = ∑ x_k E_k, D = ∑ y_k E_k simple: frame ψ_{k,l} = J* v_{k,l}, v_{k,l} o.n. basis of E_k J H.
  -- Step 2: general case via `joint_spectral_approx` and δ → 0.
  sorry

/-- Lemma 2.1 (ii). -/
theorem lemma21_ii {n : ℕ} (A B : H →L[ℂ] H) (F : ParsevalFrame H n) (x y : Fin n → ℝ) :
    ∃ J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = inner ℂ u (F.ψ ν) ) ∧
      hsSqFin (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
                ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSqFin (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
                ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
      = frameCost A B F x y := by
  sorry

end Sec2

/-! # 3. The summability criterion — Theorem 1.1 (a) -/

section Sec3
variable {n : ℕ → ℕ}

/-- `inf_{S,M} ‖T ⊕ S - M‖₂²` as an element of `[0,∞]`. -/
noncomputable def dilationDist (T : HSum n →L[ℂ] HSum n) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (HSum n × K) →L[ℂ] WithLp 2 (HSum n × K)) (_ : IsStarNormal M),
    hsSq (dsum T S - M)
-- (the universe-`0` quantification over `K` is harmless: separability, see PLAN note (N2))

/-- Lower bound of (1.4). -/
theorem thm1a_lower (Aj Bj : ∀ j, Blk n j →L[ℂ] Blk n j)
    (hA : ∀ j, IsSelfAdjoint (Aj j)) (hB : ∀ j, IsSelfAdjoint (Bj j))
    (T : HSum n →L[ℂ] HSum n)
    (hT : IsBlockDiag T fun j => Aj j + Complex.I • Bj j) :
    ENNReal.ofReal (∑' j, frameError (Aj j) (Bj j)) ≤ dilationDist T := by
  -- C+iD = M; J_j inclusion; C J_j - J_j A_j = -(Re E) J_j ; Lemma 2.1(i); ranges orthogonal.
  sorry

/-- Construction in the upper bound: given summability, produce `S, M` with the HS estimate,
plus almost normality / compactness of `S`. -/
theorem thm1a_upper (Aj Bj : ∀ j, Blk n j →L[ℂ] Blk n j)
    (hA : ∀ j, IsSelfAdjoint (Aj j)) (hB : ∀ j, IsSelfAdjoint (Bj j))
    (T : HSum n →L[ℂ] HSum n)
    (hT : IsBlockDiag T fun j => Aj j + Complex.I • Bj j)
    (hsum : Summable fun j => frameError (Aj j) (Bj j)) :
    dilationDist T ≤ ENNReal.ofReal (2 * ∑' j, frameError (Aj j) (Bj j)) := by
  -- Step 1 choose frames with cost ≤ d + δ 2^{-j}; (3.1),(3.2).
  -- Step 2 M₀ = ⨁(C_j + i D_j) normal bounded on K₀ = ⨁ ℂ^{n_j,frame}; J = ⨁ J_j isometry.
  -- Step 3 Q = 1 - JJ*, K = Q K₀, S = Q M₀|_K, W(u,v) = Ju+v unitary, M = W* M₀ W.
  -- Step 4 block matrix (3.4), parallelogram law.
  sorry

theorem thm1a_extra (Aj Bj : ∀ j, Blk n j →L[ℂ] Blk n j)
    (hA : ∀ j, IsSelfAdjoint (Aj j)) (hB : ∀ j, IsSelfAdjoint (Bj j))
    (T : HSum n →L[ℂ] HSum n) (hT : IsBlockDiag T fun j => Aj j + Complex.I • Bj j)
    (hsum : Summable fun j => frameError (Aj j) (Bj j)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (HSum n × K) →L[ℂ] WithLp 2 (HSum n × K)),
      IsStarNormal M ∧ hsSq (dsum T S - M) < ∞ ∧ IsAlmostNormal S ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := by
  -- [S*,S] = Q M₀ P M₀* Q - Q M₀* P M₀ Q from lower-right corner of M₀*M₀ = M₀M₀*;
  -- compact: ‖C_j + i D_j‖ → 0 by (3.2).
  sorry

/-- **Theorem 1.1 (a)**. -/
theorem theorem_1_1a (Aj Bj : ∀ j, Blk n j →L[ℂ] Blk n j)
    (hA : ∀ j, IsSelfAdjoint (Aj j)) (hB : ∀ j, IsSelfAdjoint (Bj j))
    (T : HSum n →L[ℂ] HSum n) (hT : IsBlockDiag T fun j => Aj j + Complex.I • Bj j) :
    ENNReal.ofReal (∑' j, frameError (Aj j) (Bj j)) ≤ dilationDist T ∧
    dilationDist T ≤ 2 * ENNReal.ofReal (∑' j, frameError (Aj j) (Bj j)) ∧
    ((dilationDist T < ∞) ↔ Summable fun j => frameError (Aj j) (Bj j)) := by
  -- caveat: `tsum` of a non-summable real family is 0, so state with `∑' : ℝ≥0∞` of `ENNReal.ofReal`
  -- in the final version (N3).
  sorry

end Sec3

/-! # 4. Signed shifts on a torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- the sign function `s(p,q)` -/
def sgn (p q : ZMod L) : ℤ := if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
noncomputable def Ushift : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn L b.1 b.2 : ℂ) else 0)

/-- `V e_{p,q} = e_{p,q+1}` -/
noncomputable def Vshift : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1, b.2 + 1) then (1 : ℂ) else 0)

/-- `A_L = Re U`, `B_L = Re V`. -/
noncomputable def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Ushift L + star (Ushift L))
noncomputable def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (Vshift L + star (Vshift L))

lemma U_unitary : Ushift L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma V_unitary : Vshift L ∈ unitary (HL L →L[ℂ] HL L) := sorry
lemma AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
lemma BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry

/-- Trace norm of a finite-dimensional operator: `Tr |X|`. -/
noncomputable def trNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (X : E →L[ℂ] E) : ℝ :=
  (LinearMap.trace ℂ E (CFC.sqrt (star X * X)).toLinearMap).re

/-- Lemma 4.1 (needs `8 ∣ L`, i.e. `L = 8m`). -/
lemma lemma41 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSqFin (Ushift L * Vshift L - Vshift L * Ushift L) = 8 ∧
    trNorm (AL L * BL L - BL L * AL L) ≤ 4 := by
  -- [U,V]e_{p,q} = (s(p,q+1)-s(p,q)) e_{p+1,q+1}; nonzero only at (0,0) and (0,L/2).
  sorry

/-- Vertices of the lattice boundary of `[-r, r+1]²`, in `ℤ²`. -/
def squareBoundary (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(r:ℤ)) (r+1)) ×ˢ (Finset.Icc (-(r:ℤ)) (r+1))).filter
    fun a => a.1 = -(r:ℤ) ∨ a.1 = r+1 ∨ a.2 = -(r:ℤ) ∨ a.2 = r+1

/-- the loop `γ_r` in the torus -/
def loop (r : ℕ) : Finset (Torus L) := (squareBoundary r).image fun a => ((a.1 : ZMod L), (a.2 : ZMod L))

lemma card_squareBoundary (r : ℕ) : (squareBoundary r).card = 4 * (2 * r + 1) := sorry

lemma loops_disjoint (m : ℕ) (hL : L = 8 * m) (r r' : ℕ) (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop L r) (loop L r') := sorry

/-- orthogonal projection onto coordinates in a finset (diagonal 0/1 matrix) -/
noncomputable def coordProj (S : Finset (Torus L)) : HL L →L[ℂ] HL L :=
  Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Matrix.diagonal fun a => if a ∈ S then (1:ℂ) else 0)

/-- `W_L = ∑_{r<m} 4 ℓ_r^{-2} P_r`, with `ℓ_r = 4(2r+1)`. -/
noncomputable def WL (m : ℕ) : HL L →L[ℂ] HL L :=
  ∑ r ∈ Finset.range m, ((4 / ((4 * (2 * r + 1) : ℝ) ^ 2) : ℝ) : ℂ) • coordProj L (loop L r)

lemma trace_WL (m : ℕ) (hL : L = 8 * m) :
    (1/2 : ℝ) * Real.log (L / 4) ≤ (LinearMap.trace ℂ (HL L) (WL L m).toLinearMap).re := by
  -- Tr W = ∑ 1/(2r+1) ≥ ∫_0^m (2t+1)^{-1} dt = ½ log(2m+1)
  sorry

/-- Lemma 4.2: holonomy `-1` around each loop forces a cost. -/
lemma lemma42 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    (inner ℂ u (WL L m u)).re ≤
      ‖(Ushift L - ζ • 1) u‖ ^ 2 + ‖(Vshift L - η • 1) u‖ ^ 2 := by
  -- edge-sum form (4.4); phases on edges; for loop r: R^ℓ = -1 ⇒ 2‖v‖ ≤ ℓ‖(1-R)v‖;
  -- loops edge-disjoint.
  sorry

end Torus

/-! # 5. Logarithmic growth -/

section Sec5

/-- Functional calculus `f(R)` for a unitary (normal) operator, `f` continuous on the circle. -/
noncomputable def fcalc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : ℂ → ℂ) (R : E →L[ℂ] E) : E →L[ℂ] E := cfc f R

/-- Standard: Fourier series of a smooth function on the circle has `∑ |k||c_k| < ∞`,
and `f(R) = ∑ c_k R^k` for unitary `R` (needs a lemma linking `cfc` and the series). -/
axiom smooth_fourier_summable (f : ℂ → ℂ) (hf : ContDiff ℝ ⊤ f) :
    ∃ c : ℤ → ℂ, Summable (fun k : ℤ => (|(k:ℝ)|) * ‖c k‖) ∧ ∀ z : ℂ, ‖z‖ = 1 → f z = ∑' k, c k * z ^ k

/-- Step 2: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` -/
lemma comm_fcalc_hs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (f : ℂ → ℂ) (c : ℤ → ℂ) (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) :
    Real.sqrt (hsSqFin (X * fcalc f R - fcalc f R * X)) ≤
      (∑' k : ℤ, |(k:ℝ)| * ‖c k‖) * Real.sqrt (hsSqFin (X * R - R * X)) := by
  sorry

variable (L : ℕ) [NeZero L]

/-- Step 1: a test operator `Y` with (5.1) gives `d ≥ Tr Y`. -/
lemma frameError_ge_trace (A B Y : HL L →L[ℂ] HL L) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : HL L) (x y : ℝ), (inner ℂ u (Y u)).re ≤
      ‖(A - (x:ℂ) • 1) u‖ ^ 2 + ‖(B - (y:ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ (HL L) Y.toLinearMap).re ≤ frameError A B := by
  sorry

/-- The test operator `Y_L = F*W_L F/32 - K₁*K₁ - K₂*K₂/16`, `F = f(U) f(V)`. -/
noncomputable def testOp (f : ℂ → ℂ) (m : ℕ) : HL L →L[ℂ] HL L :=
  let U := Ushift L; let V := Vshift L
  let F := fcalc f U * fcalc f V
  let K1 := AL L * fcalc f V - fcalc f V * AL L
  let K2 := (V * fcalc f U - fcalc f U * V) * fcalc f V
  (1/32 : ℂ) • (star F * WL L m * F) - star K1 * K1 - (1/16 : ℂ) • (star K2 * K2)

/-- fixed bump `f`: smooth, `0 ≤ f ≤ 1`, `f z = 0` unless `Im z ≥ 1/2`, not identically zero. -/
structure Bump (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ⊤ f
  range : ∀ z, ‖z‖ = 1 → 0 ≤ (f z).re ∧ (f z).re ≤ 1 ∧ (f z).im = 0
  supp : ∀ z, ‖z‖ = 1 → f z ≠ 0 → 1/2 ≤ z.im
  nonzero : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0

lemma bump_exists : ∃ f, Bump f := sorry

/-- (5.1) for `Y_L`: pointwise algebra with `2z(Re z - x) = (z-ζ)(z-ζ̄)`, Lemma 4.2, `(a+b)²≤2a²+2b²`. -/
lemma testOp_satisfies (f : ℂ → ℂ) (hf : Bump f) (m : ℕ) (hL : L = 8 * m) :
    ∀ (u : HL L) (x y : ℝ), (inner ℂ u (testOp L f m u)).re ≤
      ‖(AL L - (x:ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y:ℂ) • 1) u‖ ^ 2 := sorry

/-- Step 3: diagonal of `F F*` is at least `g₀²/4` for large `L`. -/
lemma main_term_lower (f : ℂ → ℂ) (hf : Bump f) :
    ∃ (g0 : ℝ) (L0 : ℕ), 0 < g0 ∧ ∀ m, L0 ≤ 8 * m → ∀ (hL : L = 8 * m),
      (g0 ^ 2 / 4) * (LinearMap.trace ℂ (HL L) (WL L m).toLinearMap).re ≤
      (LinearMap.trace ℂ (HL L) (star (fcalc f (Ushift L) * fcalc f (Vshift L)) * WL L m *
        (fcalc f (Ushift L) * fcalc f (Vshift L))).toLinearMap).re := sorry

/-- **Proposition 5.1**. -/
theorem prop51 : ∃ (c C0 : ℝ), 0 < c ∧ ∀ L : ℕ, ∀ _ : NeZero L, 8 ∣ L →
    c * Real.log L - C0 ≤ frameError (AL L) (BL L) := by
  -- combine frameError_ge_trace, testOp_satisfies, comm_fcalc_hs (K₁,K₂ HS ≤ 8N_f²),
  -- main_term_lower, trace_WL; constant c = g₀²/256.
  sorry

end Sec5

/-! # 6. The compact example — Theorem 1.1 (b) -/

section Sec6

/-- block sizes `L_j² = (8·2^{8^j})²` -/
def Lj (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (Lj j) := ⟨by unfold Lj; positivity⟩
def nj (j : ℕ) : ℕ := Lj j ^ 2   -- = card (ZMod (Lj j))², via an isometry `HL ≃ ℂ^{nj}` (N4)

/-- Blocks `λ_j (A_{L_j} + i B_{L_j})`, `λ_j = 2^{-j}`, transported to `Blk nj j`. -/
noncomputable def Tblock (j : ℕ) : Blk nj j →L[ℂ] Blk nj j := sorry

/-- the compact operator `T`. -/
noncomputable def Tex : HSum nj →L[ℂ] HSum nj := sorry

lemma Tex_blockDiag : IsBlockDiag Tex Tblock := sorry
lemma Tex_compact : IsCompactOperator Tex := sorry
lemma Tex_almostNormal : IsAlmostNormal Tex := by
  -- (1.1), Lemma 4.1 and (1.3): ‖[T*,T]‖₁ ≤ 8 ∑ 4^{-j}
  sorry

lemma Tex_frameError_unbounded :
    ¬ Summable fun j => frameError ((2⁻¹ ^ j : ℂ) • AL (Lj j)) ((2⁻¹ ^ j : ℂ) • BL (Lj j)) := by
  -- (1.3) + Prop 5.1: ≥ 4^{-j}(c·log L_j - C0) ≥ c 2^j log 2 - 4^{-j} C0 → ∞
  sorry

/-- **Theorem 1.1 (b)**. -/
theorem theorem_1_1b :
    ∃ T : HSum nj →L[ℂ] HSum nj, IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (HSum nj × K) →L[ℂ] WithLp 2 (HSum nj × K)),
        IsStarNormal M → hsSq (dsum T S - M) = ∞ := by
  -- from theorem_1_1a(lower bound) and Tex_frameError_unbounded
  sorry

/-- Example 6.1 -/
def exA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def exB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
lemma example61 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) exA)
               (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) exB) = 2 := by
  -- ≥: ‖(A-x)ψ‖²+‖(B-y)ψ‖² ≥ 2-a²-b² ≥ ‖ψ‖² ; frame norms sum to 2. ≤: standard basis.
  sorry

end Sec6
end NormalDilation
