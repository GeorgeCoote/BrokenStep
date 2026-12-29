import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ## 0. Infrastructure not in Mathlib: Schatten classes, direct sums, frame error -/

section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` in `[0,∞]`: sup over finite orthonormal families of `∑ ‖X v‖²`.
(Basis-free; equals `∑ ‖X e_i‖²` for any Hilbert basis.) -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ v ∈ s, ENNReal.ofReal (‖X v‖ ^ 2)

/-- `X ∈ S₂`. -/
def IsHS (X : E →L[ℂ] F) : Prop := hsNormSq X < ∞

/-- `‖X‖₁` in `[0,∞]`: sup of `∑ |⟨X u_i, v_i⟩|` over finite orthonormal families. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ∑ i, ENNReal.ofReal ‖⟪v i, X (u i)⟫_ℂ‖

def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞
end Schatten

/-- `T ⊕ S` on the Hilbert direct sum `H ⊕ K`. -/
def oplus {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- `(ψ_ν)_{ν<n}` is a Parseval frame of a finite-dimensional space. -/
def IsParseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

section FrameError
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The set of values `∑ ν ‖(A-x_ν)ψ_ν‖² + ‖(B-y_ν)ψ_ν‖²` in (1.2). -/
def frameValues (A B : H →L[ℂ] H) : Set ℝ :=
  {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)}

/-- The frame error `d(A,B)` (1.2). -/
def frameError (A B : H →L[ℂ] H) : ℝ := sInf (frameValues A B)

/-- (sanity) the infimum is over a nonempty set (use a joint-eigenbasis-free argument:
any orthonormal basis with labels 0). -/
lemma frameValues_nonempty [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) :
    (frameValues A B).Nonempty := sorry

lemma frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

/-- (1.3) -/
lemma frameError_smul (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry
end FrameError

/-! ### Standard result not in Mathlib (axiom): finite spectral approximation of normal operators -/

/-- Borel functional calculus for normal operators, in the form used in Lemma 2.1(i):
a bounded normal operator is a norm limit of finite combinations `∑ z_k E_k` of
mutually orthogonal projections `E_k` summing to `1`. -/
axiom normal_approx_by_simple {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : K →L[ℂ] K) (hM : IsStarNormal M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (z : Fin m → ℂ) (E : Fin m → (K →L[ℂ] K)),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧ ∑ k, E k = 1 ∧
      ‖M - ∑ k, z k • E k‖ ≤ δ

/-! ## 2. Frame errors and intertwiners -/

section Sec2
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1 (i). `J` isometry (`Isometry J`), `C D` commuting self-adjoint. -/
theorem frameError_le_intertwiner (A B : H →L[ℂ] H) (J : H →L[ℂ] K) (hJ : ∀ u, ‖J u‖ = ‖u‖)
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤
      (hsNormSq (C ∘L J - J ∘L A)).toReal + (hsNormSq (D ∘L J - J ∘L B)).toReal := sorry

/-- Lemma 2.1 (ii). Analysis operator `J u = (⟨u,ψ_ν⟩)_ν`, `C = diag x`, `D = diag y`. -/
theorem frame_analysis_isometry {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) :
    ∃ J : H →L[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪u, ψ ν⟫_ℂ) ∧ ∀ u, ‖J u‖ = ‖u‖ := sorry

theorem frame_analysis_identity (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ)
    (x y : Fin n → ℝ) (J : H →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hJ : ∀ u ν, J u ν = ⟪u, ψ ν⟫_ℂ) :
    let C : EuclideanSpace ℂ (Fin n) →L[ℂ] _ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
    let D : EuclideanSpace ℂ (Fin n) →L[ℂ] _ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
    (hsNormSq (C ∘L J - J ∘L A)).toReal + (hsNormSq (D ∘L J - J ∘L B)).toReal =
      ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
              ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2) := sorry
end Sec2

/-! ## 3. The summability criterion — Theorem 1.1(a) -/

section Sec3
/- Setting of Theorem 1.1(a): blocks `H j`, self-adjoint `A j, B j`, and a bounded `T` on
`ℓ²-⨁ H j` acting as `A j + i B j` on each block. -/
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)] [∀ j, CompleteSpace (H j)]

abbrev DirectSum (H : ℕ → Type) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] := lp H 2

structure BlockData (H : ℕ → Type) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)] where
  A : ∀ j, H j →L[ℂ] H j
  B : ∀ j, H j →L[ℂ] H j
  hA : ∀ j, IsSelfAdjoint (A j)
  hB : ∀ j, IsSelfAdjoint (B j)
  T : lp H 2 →L[ℂ] lp H 2
  hT : ∀ j (x : H j), T (lp.single 2 j x) = lp.single 2 j ((A j + Complex.I • B j) x)

/-- Admissible `(K,S,M)`: separable Hilbert space `K`, bounded `S`, bounded normal `M`
on `H ⊕ K`. Packaged as a predicate on the value `‖T ⊕ S - M‖₂²`. -/
def dilationValues (T : lp H 2 →L[ℂ] lp H 2) : Set ℝ≥0∞ :=
  {r | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
      (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ r = hsNormSq (oplus T S - M)}

/-- `inf_{S,M} ‖T ⊕ S - M‖₂²`. -/
def dilationDist (T : lp H 2 →L[ℂ] lp H 2) : ℝ≥0∞ := sInf (dilationValues T)

/-- Theorem 1.1(a), lower bound. -/
theorem lower_bound (D : BlockData H) :
    ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j)) ≤ dilationDist D.T := sorry

/-- Theorem 1.1(a), upper bound. -/
theorem upper_bound (D : BlockData H) :
    dilationDist D.T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (D.A j) (D.B j)) := sorry

/-- Step in upper bound: near-optimal frames, `ε_j ≤ d + δ 2^{-j}`, and the norm bounds (3.2),
so that `C = ⨁ C_j`, `D = ⨁ D_j` are bounded. -/
theorem near_optimal_frames (D : BlockData H) (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    ∃ (n : ℕ) (ψ : Fin n → H j) (x y : Fin n → ℝ), IsParseval ψ ∧
      ∑ ν, (‖(D.A j - (x ν : ℂ) • (1 : H j →L[ℂ] H j)) (ψ ν)‖ ^ 2 +
              ‖(D.B j - (y ν : ℂ) • (1 : H j →L[ℂ] H j)) (ψ ν)‖ ^ 2)
        ≤ frameError (D.A j) (D.B j) + δ * (1/2) ^ j := sorry

/-- The corner computation (3.4) abstractly: if `M₀` is bounded normal on `K₀`, `J : H → K₀`
an isometry, `F = M₀J - JT` ... then with `K = (range J)ᗮ`, `S = Q M₀|_K`, there is a
normal `M` on `H ⊕ K` with `‖T ⊕ S - M‖₂² ≤ ‖F‖₂² + ‖F*‖₂²` where `F = M₀ J - J T`,
`F* := M₀* J - J T*`. -/
theorem corner_estimate {H₀ K₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    [TopologicalSpace.SeparableSpace K₀]
    (T : H₀ →L[ℂ] H₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀)
    (J : H₀ →L[ℂ] K₀) (hJ : ∀ u, ‖J u‖ = ‖u‖) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
      (M : WithLp 2 (H₀ × K) →L[ℂ] WithLp 2 (H₀ × K)),
      IsStarNormal M ∧
      hsNormSq (oplus T S - M) ≤ hsNormSq (M₀ ∘L J - J ∘L T) +
        hsNormSq (star M₀ ∘L J - J ∘L star T) := sorry

/-- Parallelogram law for HS norms: `‖F+iG‖² + ‖F-iG‖² = 2‖F‖² + 2‖G‖²`. -/
theorem hs_parallelogram {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (X Y : E →L[ℂ] F) :
    hsNormSq (X + Complex.I • Y) + hsNormSq (X - Complex.I • Y) =
      2 * hsNormSq X + 2 * hsNormSq Y := sorry

/-- Theorem 1.1(a), "in particular". -/
theorem exists_iff_summable (D : BlockData H) :
    (∃ r ∈ dilationValues D.T, r < ∞) ↔ Summable (fun j => frameError (D.A j) (D.B j)) := sorry

/-- Theorem 1.1(a), additional properties: `S` may be taken almost normal ... -/
theorem exists_almost_normal (D : BlockData H) (h : Summable fun j => frameError (D.A j) (D.B j)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
      (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ IsHS (oplus D.T S - M) ∧ IsTraceClass (star S * S - S * star S) := sorry

/-- ... and if `T` is compact then `S`, `M` can be chosen compact. -/
theorem exists_compact (D : BlockData H) (hc : IsCompactOperator D.T)
    (h : Summable fun j => frameError (D.A j) (D.B j)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (S : K →L[ℂ] K)
      (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ IsHS (oplus D.T S - M) ∧ IsCompactOperator S ∧ IsCompactOperator M := sorry
end Sec3

/-! ## 4. Signed shifts on a torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- the sign `s(p,q) = -1` iff `p = 0` and `1 ≤ q ≤ L/2`. -/
def sgn (pq : Torus L) : ℂ := if pq.1.val = 0 ∧ 1 ≤ pq.2.val ∧ pq.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a matrix: entry `(a,b)` is nonzero iff `a = b + (1,0)`. -/
def Umat : Matrix (Torus L) (Torus L) ℂ := Matrix.of fun a b => if a = b + (1, 0) then sgn L b else 0
/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vmat : Matrix (Torus L) (Torus L) ℂ := Matrix.of fun a b => if a = b + (0, 1) then 1 else 0

def U : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Umat L)
def V : HL L →L[ℂ] HL L := Matrix.toEuclideanCLM (n := Torus L) (𝕜 := ℂ) (Vmat L)

lemma U_apply_single (p q : ZMod L) :
    U L (EuclideanSpace.single (p, q) 1) = sgn L (p, q) • EuclideanSpace.single (p + 1, q) 1 := sorry
lemma V_apply_single (p q : ZMod L) :
    V L (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry

lemma U_unitary : star (U L) * U L = 1 ∧ U L * star (U L) = 1 := sorry
lemma V_unitary : star (V L) * V L = 1 ∧ V L * star (V L) = 1 := sorry

/-- `A_L = Re U`, `B_L = Re V`. -/
def AL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (U L + star (U L))
def BL : HL L →L[ℂ] HL L := (1/2 : ℂ) • (V L + star (V L))

lemma AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
lemma BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry

/-- Lemma 4.1, for `L = 8m`. -/
theorem lemma_4_1 (m : ℕ) (hm : 1 ≤ m) [NeZero (8 * m)] :
    hsNormSq (U (8 * m) * V (8 * m) - V (8 * m) * U (8 * m)) = 8 ∧
    traceNorm (AL (8 * m) * BL (8 * m) - BL (8 * m) * AL (8 * m)) ≤ 4 := sorry
end Torus

section Loops
variable (m : ℕ)

/-- Vertices of `γ_r` : the lattice boundary of the square `[-r, r+1]²`, as a finset of the
torus `(ℤ/8mℤ)²` (image of the integer lattice boundary). -/
def loopVertices (r : ℕ) : Finset (Torus (8 * m)) :=
  sorry -- image of {(a,b) ∈ ℤ² : max(|a-1/2|,|b-1/2|) = r + 1/2} under the cast to (ZMod (8m))²

lemma card_loop (r : ℕ) (hr : r < m) : (loopVertices m r).card = 4 * (2 * r + 1) := sorry
lemma loops_disjoint (r s : ℕ) (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loopVertices m r) (loopVertices m s) := sorry

/-- `W_L = ∑_r 4 ℓ_r⁻² P_r`, diagonal with entry `4/ℓ_r²` on `γ_r`. -/
def WL [NeZero (8 * m)] : HL (8 * m) →L[ℂ] HL (8 * m) :=
  Matrix.toEuclideanCLM (n := Torus (8 * m)) (𝕜 := ℂ)
    (Matrix.diagonal fun v => ∑ r ∈ Finset.range m,
      if v ∈ loopVertices m r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2 else 0)

/-- (4.3): `Tr W_L ≥ (1/2) log (L/4)`. -/
theorem trace_WL [NeZero (8 * m)] (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * Real.log ((8 * m : ℝ) / 4) ≤ (LinearMap.trace ℂ _ (WL m : HL (8 * m) →ₗ[ℂ] HL (8 * m))).re := sorry

/-- Lemma 4.2. -/
theorem lemma_4_2 [NeZero (8 * m)] (hm : 1 ≤ m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1)
    (u : HL (8 * m)) :
    (⟪WL m u, u⟫_ℂ).re ≤ ‖(U (8 * m) - ζ • 1) u‖ ^ 2 + ‖(V (8 * m) - η • 1) u‖ ^ 2 := sorry
  -- Sub-steps: (a) rewrite as edge sum (4.4); (b) holonomy of γ_r is -1;
  -- (c) `R^ℓ = -1 ⇒ 2‖v‖ ≤ ℓ ‖(1-R)v‖`.
end Loops

/-! ## 5. Logarithmic growth of the frame error -/

section Sec5
variable (L : ℕ) [NeZero L]

/-- Step 1a: a test operator `Y` with (5.1) gives `d ≥ Tr Y`. -/
theorem frameError_ge_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : H) (x y : ℝ), (⟪Y u, u⟫_ℂ).re ≤
      ‖(A - (x : ℂ) • 1) u‖ ^ 2 + ‖(B - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B := sorry

/-- Admissible cut-off functions `f`. -/
structure Cutoff where
  f : ℂ → ℂ
  smooth : ContDiff ℝ ⊤ f
  range_Icc : ∀ z, ‖z‖ = 1 → (f z).im = 0 ∧ 0 ≤ (f z).re ∧ (f z).re ≤ 1
  supp : ∀ z, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0
  nonzero : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0

lemma Cutoff.exists : Nonempty Cutoff := sorry

/-- Fourier coefficients `c_k` of `f|_T` and `N_f = ∑ |k||c_k| < ∞` (smoothness). -/
def Cutoff.coeff (φ : Cutoff) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ t in (0 : ℝ)..2 * Real.pi,
    φ.f (Complex.exp (t * Complex.I)) * Complex.exp (-(k * t : ℝ) * Complex.I)
def Cutoff.Nf (φ : Cutoff) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖φ.coeff k‖
lemma Cutoff.summable_Nf (φ : Cutoff) : Summable fun k : ℤ => |(k : ℝ)| * ‖φ.coeff k‖ := sorry
lemma Cutoff.fourier_series (φ : Cutoff) (z : ℂ) (hz : ‖z‖ = 1) :
    HasSum (fun k : ℤ => φ.coeff k * z ^ k) (φ.f z) := sorry

/-- The test operator (5.2), with `F = f(U) f(V)`, `K₁ = [A_L, f(V)]`, `K₂ = [V, f(U)] f(V)`. -/
def Fop (φ : Cutoff) : HL L →L[ℂ] HL L := cfc φ.f (U L) * cfc φ.f (V L)
def K1 (φ : Cutoff) : HL L →L[ℂ] HL L := AL L * cfc φ.f (V L) - cfc φ.f (V L) * AL L
def K2 (φ : Cutoff) : HL L →L[ℂ] HL L :=
  (V L * cfc φ.f (U L) - cfc φ.f (U L) * V L) * cfc φ.f (V L)
def YL (φ : Cutoff) (W : HL L →L[ℂ] HL L) : HL L →L[ℂ] HL L :=
  (1 / 32 : ℂ) • (star (Fop L φ) * W * Fop L φ) - star (K1 L φ) * K1 L φ
    - (1 / 16 : ℂ) • (star (K2 L φ) * K2 L φ)

/-- Pointwise scalar inequality `|(z-ζ) f(z)| ≤ 4 |Re z - x|` on `T`. -/
lemma scalar_ineq (φ : Cutoff) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hre : ζ.re = x) (him : 0 ≤ ζ.im) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(z - ζ) * φ.f z‖ ≤ 4 * |z.re - x| := sorry

/-- Step 1b: `Y_L` satisfies (5.1) (for `L = 8m`), via Lemma 4.2 applied to `F u`. -/
theorem YL_satisfies (φ : Cutoff) (m : ℕ) [NeZero (8 * m)] (hm : 1 ≤ m) (u : HL (8 * m))
    (x y : ℝ) :
    (⟪YL (8 * m) φ (WL m) u, u⟫_ℂ).re ≤
      ‖(AL (8 * m) - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL (8 * m) - (y : ℂ) • 1) u‖ ^ 2 := sorry

/-- Step 2a: `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂` for unitary `R`. -/
theorem commutator_cfc_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (φ : Cutoff) (R X : H →L[ℂ] H) (hR : star R * R = 1 ∧ R * star R = 1) :
    (hsNormSq (X * cfc φ.f R - cfc φ.f R * X)).toReal ≤
      φ.Nf ^ 2 * (hsNormSq (X * R - R * X)).toReal := sorry

/-- Step 2b: `‖K₁‖₂² ≤ 8 N_f²`, `‖K₂‖₂² ≤ 8 N_f²`. -/
theorem K_bounds (φ : Cutoff) (m : ℕ) [NeZero (8 * m)] (hm : 1 ≤ m) :
    (hsNormSq (K1 (8 * m) φ)).toReal ≤ 8 * φ.Nf ^ 2 ∧
    (hsNormSq (K2 (8 * m) φ)).toReal ≤ 8 * φ.Nf ^ 2 := sorry

/-- Step 3: `∃ L₀`, for `L = 8m ≥ L₀`, all diagonal entries of `F F*` are `≥ g₀²/4`,
where `g₀ = (1/2π)∫|f|² > 0`. -/
theorem diag_FFstar (φ : Cutoff) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ L₀ : ℕ, ∀ m : ℕ, ∀ _ : NeZero (8 * m), L₀ ≤ 8 * m →
      ∀ pq : Torus (8 * m),
        g₀ ^ 2 / 4 ≤ ‖(star (Fop (8 * m) φ)) (EuclideanSpace.single pq 1)‖ ^ 2 := sorry

/-- Proposition 5.1. -/
theorem prop_5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ m : ℕ, ∀ _ : NeZero (8 * m),
    c * Real.log (8 * m) - C₀ ≤ frameError (AL (8 * m)) (BL (8 * m)) := sorry
end Sec5

/-! ## 6. The compact example — Theorem 1.1(b) -/

section Sec6

/-- `L_j = 8 · 2^{8^j}`. Write `L_j = 8 m_j`, `m_j = 2^{8^j}`. -/
def mseq (j : ℕ) : ℕ := 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (8 * mseq j) := ⟨by unfold mseq; positivity⟩

abbrev Block (j : ℕ) := HL (8 * mseq j)

/-- The blocks `λ_j (A_{L_j} + i B_{L_j})`, `λ_j = 2^{-j}` (index shifted by 1). -/
def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

def blockA (j : ℕ) : Block j →L[ℂ] Block j := (lam j : ℂ) • AL (8 * mseq j)
def blockB (j : ℕ) : Block j →L[ℂ] Block j := (lam j : ℂ) • BL (8 * mseq j)

/-- The operator `T = ⨁ λ_j (A_{L_j} + i B_{L_j})` on `ℓ²-⨁ Block j` (exists since blocks
are uniformly bounded; construct via `lp` / `ContinuousLinearMap` of a bounded family). -/
def Tex : lp Block 2 →L[ℂ] lp Block 2 := sorry
lemma Tex_block (j : ℕ) (x : Block j) :
    Tex (lp.single 2 j x) = lp.single 2 j ((blockA j + Complex.I • blockB j) x) := sorry

lemma Tex_compact : IsCompactOperator Tex := sorry

lemma Tex_almost_normal : IsTraceClass (star Tex * Tex - Tex * star Tex) := sorry
  -- ‖[T*,T]‖₁ ≤ 2 ∑ λ_j² ‖[A,B]‖₁ ≤ 8 ∑ 4^{-j}

lemma frameError_blocks_unbounded :
    ¬ Summable fun j => frameError (blockA j) (blockB j) := sorry
  -- uses (1.3), Prop 5.1: d ≥ 4^{-j}(c log L_j - C₀) ≥ c 2^j log 2 - 4^{-j} C₀ → ∞

/-- Theorem 1.1(b). -/
theorem theorem_1_1_b :
    ∃ (T : lp Block 2 →L[ℂ] lp Block 2), IsCompactOperator T ∧
      IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [TopologicalSpace.SeparableSpace K] (S : K →L[ℂ] K)
        (M : WithLp 2 (lp Block 2 × K) →L[ℂ] WithLp 2 (lp Block 2 × K)),
        IsStarNormal M → ¬ IsHS (oplus T S - M) := sorry

/-- Example 6.1 -/
def exA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def exB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) exA)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) exB) = 2 := sorry
end Sec6

end NormalDilation
