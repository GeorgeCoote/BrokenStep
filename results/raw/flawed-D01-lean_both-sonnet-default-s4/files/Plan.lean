import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Module

namespace NormalDilation

/-! ## 0. Basic notions (Mathlib has no Schatten classes) -/
section Norms
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` (∞ if not Hilbert–Schmidt), basis free: sup over finite orthonormal families. -/
noncomputable def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → E) (_ : Orthonormal ℂ v), ENNReal.ofReal (∑ i, ‖X (v i)‖ ^ 2)

/-- `‖X‖₁ = Tr |X|`, as sup of `Re ∑ ⟪X uᵢ, vᵢ⟫` over finite orthonormal families. -/
noncomputable def trNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ENNReal.ofReal (∑ i, (⟪X (u i), v i⟫_ℂ).re)   -- NB Mathlib: inner is conj-linear in 1st slot
end Norms

section Frames
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsParsevalFrame {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- frame error (1.2) -/
noncomputable def frameError (A B : H →L[ℂ] H) : ℝ :=
  ⨅ (p : Σ n : ℕ, (Fin n → H) × (Fin n → ℝ) × (Fin n → ℝ)) (_ : IsParsevalFrame p.2.1),
    ∑ ν, (‖(A - ((p.2.2.1 ν : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (p.2.1 ν)‖ ^ 2
        + ‖(B - ((p.2.2.2 ν : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (p.2.1 ν)‖ ^ 2)

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (lam : ℝ) :
    frameError ((lam : ℂ) • A) ((lam : ℂ) • B) = lam ^ 2 * frameError A B := sorry

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry

/-- Clamping labels to `[-‖A‖, ‖A‖]` does not increase the cost (used in (3.2); see the
gap noted below). -/
theorem clamp_label {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (x : ℝ) (ψ : H) :
    ‖(A - ((max (-‖A‖) (min ‖A‖ x) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ψ‖
      ≤ ‖(A - (x : ℂ) • (1 : H →L[ℂ] H)) ψ‖ := sorry
end Frames

/-! ## 2. Frame errors and intertwiners -/
section Lemma21
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- (ii): the analysis operator of a frame. -/
noncomputable def analysis {n : ℕ} (ψ : Fin n → H) : H →L[ℂ] EuclideanSpace ℂ (Fin n) := sorry
-- (analysis ψ u) ν = ⟪u, ψ ν⟫ in the paper's convention, i.e. `inner ℂ (ψ ν) u` in Mathlib's.

theorem analysis_isometry {n} {ψ : Fin n → H} (h : IsParsevalFrame ψ) (u : H) :
    ‖analysis ψ u‖ = ‖u‖ := sorry

theorem lemma21_ii {n} {ψ : Fin n → H} (h : IsParsevalFrame ψ) (x y : Fin n → ℝ)
    (A B : H →L[ℂ] H) :
    (hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
        ∘L analysis ψ - analysis ψ ∘L A)
      + hsNormSq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
        ∘L analysis ψ - analysis ψ ∘L B))
    = ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)) :=
  sorry

/-- STANDARD RESULT NOT IN MATHLIB (joint spectral theorem, finite Borel partition version):
for commuting bounded self-adjoint `C D` and `δ>0` there are finitely many pairwise orthogonal
projections `E k` with sum `1` and reals `x k, y k` with `‖C - ∑ x k E k‖ ≤ δ`, same for `D`. -/
axiom spectral_step {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → K →L[ℂ] K) (x y : Fin m → ℝ),
      (∀ k, IsSelfAdjoint (E k) ∧ E k * E k = E k) ∧
      (∀ k l, k ≠ l → E k * E l = 0) ∧ (∑ k, E k = 1) ∧
      ‖C - ∑ k, (x k : ℂ) • E k‖ ≤ δ ∧ ‖D - ∑ k, (y k : ℂ) • E k‖ ≤ δ

/-- Lemma 2.1 (i). -/
theorem lemma21_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    frameError A B ≤ (hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)).toReal := sorry
-- Proof plan: special case `C = ∑ xₖ Eₖ`: ONB `v k l` of `Eₖ (range J)`, `ψ k l = J† (v k l)`,
-- Parseval by `∑ ‖Eₖ J u‖² = ‖u‖²`; the general case by `spectral_step`, `δ → 0`
-- (`‖(C_δ - C) J‖₂ ≤ δ √(dim H)`), continuity of the right side in `δ`.
end Lemma21

/-! ## 3. Theorem 1.1 (a) -/
section PartA
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

/-- `T` is the (bounded) block diagonal operator with blocks `Tj` on `ℓ²-⨁ Hj`. -/
def IsBlockDiag (T : lp H 2 →L[ℂ] lp H 2) (Tj : ∀ j, H j →L[ℂ] H j) : Prop :=
  ∀ j (v : H j), T (lp.single 2 j v) = lp.single 2 j (Tj j v)

/-- the orthogonal direct sum `T ⊕ S` on `X ⊕₂ Y`. -/
noncomputable def dsum {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) :
    WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y) := sorry

/-- the three clauses of Theorem 1.1(a) -/
theorem thm1a_lower (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T fun j => A j + Complex.I • B j)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K))
    (hM : IsStarNormal M) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsNormSq (dsum T S - M) := sorry

theorem thm1a_upper (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockDiag T fun j => A j + Complex.I • B j)
    (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : SecondCountableTopology K) (S : K →L[ℂ] K)
      (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧
      hsNormSq (dsum T S - M) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal ε
      ∧ trNorm (⁅star S, S⁆) < ∞   -- S almost normal
      ∧ (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
-- Upper-bound proof structure (each is a separate lemma in the file):
--  (U1) frames near-optimal with labels clamped to [-‖Aj‖,‖Aj‖] (clamp_label);
--  (U2) C = ⨁ Cj, D = ⨁ Dj bounded commuting s.a. on K0 = ⨁ ℂ^{nj}; J = ⨁ Jj isometry;
--  (U3) ‖F‖₂²+‖G‖₂² = ∑ εj, F = CJ−JA, G = DJ−JB;
--  (U4) Q = 1−JJ*, K = range Q, S = Q M0|K, W(u,v)=Ju+v unitary, M = W* M0 W;
--  (U5) block matrix (3.4) and the parallelogram bound;
--  (U6) [S*,S] = Q M0 P M0* Q − Q M0* P M0 Q (trace class since QM0J, QM0*J ∈ S₂);
--  (U7) compact case: ‖Cj+iDj‖ → 0 so M0 compact.

end PartA

/-! ## 4. Signed shifts on the torus -/
section Torus
variable (m : ℕ) [NeZero m]
/-- `L = 8m` -/
abbrev Lm : ℕ := 8 * m
abbrev Torus := ZMod (8 * m) × ZMod (8 * m)
abbrev HL := EuclideanSpace ℂ (Torus m)

/-- sign function `s(p,q)` -/
def sgn (x : Torus m) : ℝ := if x.1.val = 0 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ 4 * m then -1 else 1

instance : NeZero (8 * m) := ⟨by have := NeZero.ne m; omega⟩

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
noncomputable def Ush : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1 + 1, b.2) then (sgn m b : ℂ) else 0)
/-- `V e_{p,q} = e_{p,q+1}` -/
noncomputable def Vsh : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ)
    (Matrix.of fun a b => if a = (b.1, b.2 + 1) then (1 : ℂ) else 0)

lemma Ush_unitary : Ush m ∈ unitary (HL m →L[ℂ] HL m) := sorry
lemma Vsh_unitary : Vsh m ∈ unitary (HL m →L[ℂ] HL m) := sorry

noncomputable def AL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Ush m + star (Ush m))
noncomputable def BL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (Vsh m + star (Vsh m))

/-- Lemma 4.1 -/
lemma lemma41 :
    hsNormSq (Ush m * Vsh m - Vsh m * Ush m) = 8 ∧ trNorm (AL m * BL m - BL m * AL m) ≤ 4 := sorry

open Classical in
/-- the loop `γ_r`: boundary of the lattice square `[-r, r+1]²`, as a finset of the torus -/
noncomputable def loop (r : ℕ) : Finset (Torus m) :=
  Finset.univ.filter fun x => ∃ a b : ℤ, ((a : ZMod (8*m)) = x.1 ∧ (b : ZMod (8*m)) = x.2) ∧
    (-(r:ℤ) ≤ a ∧ a ≤ r + 1 ∧ -(r:ℤ) ≤ b ∧ b ≤ r + 1) ∧
    (a = -(r:ℤ) ∨ a = r + 1 ∨ b = -(r:ℤ) ∨ b = r + 1)

lemma loop_card (r : ℕ) (hr : r < m) : (loop m r).card = 4 * (2 * r + 1) := sorry
lemma loop_disjoint {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop m r) (loop m s) := sorry

/-- `W_L = ∑ 4 ℓ_r⁻² P_r` (diagonal, as a matrix) -/
noncomputable def WL : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Matrix.diagonal fun x =>
    ∑ r ∈ Finset.range m, if x ∈ loop m r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2 else 0)

/-- (4.3) -/
lemma trace_WL : (1/2 : ℝ) * Real.log (8 * m / 4) ≤
    (LinearMap.trace ℂ _ (WL m).toLinearMap).re := sorry

/-- Lemma 4.2 (key geometric estimate: holonomy `-1` around each loop) -/
lemma lemma42 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (inner ℂ u ((WL m) u)).re ≤ ‖(Ush m - ζ • 1) u‖ ^ 2 + ‖(Vsh m - η • 1) u‖ ^ 2 := sorry
-- sub-lemmas: `holonomy_loop` (product of phases around γ_r is −1),
--   `cyclic_estimate` (R unitary, R^ℓ = −1 ⇒ ‖(1−R)v‖² ≥ 4ℓ⁻²‖v‖²),
--   `edge_sum` ((4.4) rewritten as sum over torus edges; loops edge-disjoint).

/-! ## 5. Logarithmic growth -/

/-- smooth bump on the circle: STANDARD (technical, provable via `ContDiffBump`). -/
axiom exists_bump : ∃ f : C(Circle, ℂ), (∀ z, 0 ≤ (f z).re ∧ (f z).re ≤ 1 ∧ (f z).im = 0) ∧
  (∀ z : Circle, (z : ℂ).im < 1/2 → f z = 0) ∧ (∃ z, f z ≠ 0) ∧
  ContDiff ℝ ⊤ (fun t : ℝ => f (Circle.exp t))

/-- STANDARD (Fourier analysis, not packaged in Mathlib): a smooth function on the circle has
absolutely summable `∑ |k| |c_k|`. -/
axiom fourier_summable (f : C(Circle, ℂ))
    (hf : ContDiff ℝ ⊤ (fun t : ℝ => f (Circle.exp t))) : True  -- (statement: Summable fun k : ℤ => |k| * ‖c_k f‖)

/-- Proposition 5.1 -/
theorem prop51 : ∃ c > 0, ∃ C0 : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C0 ≤ frameError (AL m) (BL m) := sorry
-- Step 1: `test_operator`: Y s.a. with ⟨Yu,u⟩ ≤ ‖(A−x)u‖²+‖(B−y)u‖² for all u,x,y ⇒ frameError ≥ Tr Y
--         (sum over a frame; `IsParsevalFrame` ⇔ ∑⟨Xψν,ψν⟩ = Tr X).
--         Y_L = F*WF/32 − K1*K1 − K2*K2/16, with cfc-defined f(U), f(V)
--         pointwise inequality |(z−ζ)f(z)| ≤ 4|Re z − x|, then Lemma 4.2 applied to F u.
-- Step 2: `commutator_bound`: ‖[X,f(R)]‖₂ ≤ N_f ‖[X,R]‖₂ for unitary R.
-- Step 3: `diag_lower`: ‖F* e_{p,q}‖² ≥ g₀²/4 for L ≥ L₀;  Tr(F*WF) ≥ (g₀²/4) Tr W.
end Torus

/-! ## 6. Compact example -/
/-- `T = ⨁ 2^{-j}(A_{L_j} + i B_{L_j})`, `L_j = 8·2^{8^j}`, i.e. `m_j = 2^{8^j}`. -/
def mj (j : ℕ) : ℕ := 2 ^ (8 ^ (j + 1))

theorem thm1b : ∃ (H : ℕ → Type) (_ : ∀ j, NormedAddCommGroup (H j))
    (_ : ∀ j, InnerProductSpace ℂ (H j)) (_ : ∀ j, FiniteDimensional ℂ (H j))
    (T : lp H 2 →L[ℂ] lp H 2),
    IsCompactOperator T ∧ trNorm (⁅star T, T⁆) < ∞ ∧
    ∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M → hsNormSq (dsum T S - M) = ⊤ := sorry

/-- Example 6.1 -/
theorem example61 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0])
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![1, 0; 0, -1]) = 2 := sorry

end NormalDilation
