import Mathlib
open scoped ENNReal ComplexConjugate BigOperators
open Complex

noncomputable section
open Classical
namespace NormalDilation

/-! ## 0. Schatten norms (not in Mathlib): basis-free definitions -/

section Schatten
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂² ∈ [0,∞]`, as the sup over finite orthonormal families of `∑ ‖X u‖²`. -/
def hs2 (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ ((↑) : s → E)), ∑ u ∈ s, (‖X u‖₊ : ℝ≥0∞) ^ 2

/-- `‖X‖₁ ∈ [0,∞]`, as sup of `|∑ ⟨X uᵢ, vᵢ⟩|` over finite orthonormal families. -/
def tr1 (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → E) (v : Fin n → F) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ‖∑ i, inner ℂ (v i) (X (u i))‖ₑ

def IsHS (X : E →L[ℂ] F) : Prop := hs2 X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := tr1 X < ∞
end Schatten

/-! ## 1. Frame error `d(A,B)` -/

section FrameError
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Parseval frame: `∑ |⟪u,ψν⟫|² = ‖u‖²`. -/
def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖inner ℂ u (ψ ν)‖ ^ 2 = ‖u‖ ^ 2

/-- the quantity inside the infimum (1.2) -/
def frameCost {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖(A - (x ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2 +
        ‖(B - (y ν : ℂ) • (1 : H →L[ℂ] H)) (ψ ν)‖ ^ 2)

/-- frame error (1.2) -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
    IsParseval ψ ∧ r = frameCost A B ψ x y}

/-- (1.3) -/
theorem frameError_smul (A B : H →L[ℂ] H) (lam : ℝ) :
    frameError ((lam : ℂ) • A) ((lam : ℂ) • B) = lam ^ 2 * frameError A B := sorry

theorem frameError_nonneg (A B : H →L[ℂ] H) : 0 ≤ frameError A B :=
  Real.sInf_nonneg (by rintro r ⟨n, ψ, x, y, -, rfl⟩; unfold frameCost; positivity)

/-- the set is nonempty (orthonormal basis) – needed for `sInf` to be the true infimum. -/
theorem frameCost_set_nonempty (A B : H →L[ℂ] H) :
    {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ),
      IsParseval ψ ∧ r = frameCost A B ψ x y}.Nonempty := sorry

/-! ## 2. Lemma 2.1 -/

/-- Lemma 2.1(i) -/
theorem lemma21_i {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hs2 (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hs2 (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry

/-- Lemma 2.1(ii): for the analysis operator `Ju = (⟪u,ψν⟫)ν` of a Parseval frame. -/
theorem lemma21_ii {n : ℕ} (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ)
    (J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (hJ : ∀ u ν, J u ν = inner ℂ u (ψ ν)) :
    let C := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.diagonal fun ν => (x ν : ℂ))
    let D := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.diagonal fun ν => (y ν : ℂ))
    hs2 (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hs2 (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
      = ENNReal.ofReal (frameCost A B ψ x y) := sorry

end FrameError

/-! ## 3. Block-diagonal operators and Theorem 1.1(a) -/

section PartA
variable {ι : Type*} [DecidableEq ι] (H : ι → Type*) [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℂ (H j)] [∀ j, FiniteDimensional ℂ (H j)]

/-- `T` is the (bounded) direct sum of the blocks `Tj j` on `ℓ²-⊕ H j`.
(Characterises `T` uniquely, by density of finitely supported vectors.) -/
def IsBlockSum (Tj : ∀ j, H j →L[ℂ] H j) (T : lp H 2 →L[ℂ] lp H 2) : Prop :=
  ∀ j (v : H j), T (lp.single 2 j v) = lp.single 2 j (Tj j v)

/-- Existence of bounded direct sum iff `sup ‖Tj‖ < ∞` (Mathlib has no such constructor yet). -/
theorem exists_blockSum (Tj : ∀ j, H j →L[ℂ] H j) (h : ∃ C, ∀ j, ‖Tj j‖ ≤ C) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockSum H Tj T := sorry

/-- Re / Im of a bounded operator. -/
def reOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : E →L[ℂ] E := (1/2 : ℂ) • (T + star T)
def imOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : E →L[ℂ] E := (1/(2*Complex.I)) • (T - star T)

/-- `T ⊕ S` on `H ⊕ K`, `H ⊕ K` realised as `WithLp 2 (X × Y)`. -/
abbrev dsum {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) : WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.prodMap T S) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).toContinuousLinearMap

variable (Aj Bj : ∀ j, H j →L[ℂ] H j) (hAj : ∀ j, IsSelfAdjoint (Aj j)) (hBj : ∀ j, IsSelfAdjoint (Bj j))

/-- the set of achievable squared HS distances `‖T ⊕ S − M‖₂²` in (1.4). -/
def dilationCost (T : lp H 2 →L[ℂ] lp H 2) : ℝ≥0∞ :=
  ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K))
    (_ : IsStarNormal M), hs2 (dsum T S - M)

/-- **Theorem 1.1(a)**, inequality (1.4). -/
theorem theorem11a_bounds (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockSum H (fun j => Aj j + Complex.I • Bj j) T) :
    (∑' j, ENNReal.ofReal (frameError (Aj j) (Bj j))) ≤ dilationCost H T ∧
    dilationCost H T ≤ 2 * ∑' j, ENNReal.ofReal (frameError (Aj j) (Bj j)) := sorry

/-- Extra properties in (a). -/
theorem theorem11a_extra (T : lp H 2 →L[ℂ] lp H 2)
    (hT : IsBlockSum H (fun j => Aj j + Complex.I • Bj j) T)
    (hsum : ∑' j, ENNReal.ofReal (frameError (Aj j) (Bj j)) < ∞) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ IsHS (dsum T S - M) ∧
      IsTraceClass (star S * S - S * star S) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry

end PartA

/-! ## 4. Signed shifts on the torus -/

section Torus
variable (m : ℕ) [NeZero m]

abbrev L (m : ℕ) : ℕ := 8 * m
abbrev Torus (m : ℕ) := ZMod (L m) × ZMod (L m)
abbrev HL (m : ℕ) := EuclideanSpace ℂ (Torus m)

instance : NeZero (L m) := ⟨by have := NeZero.ne m; simp [L]; omega⟩

/-- sign `s(p,q)`; residues are represented by `0,…,L-1` via `ZMod.val`. -/
def sgn (p q : ZMod (L m)) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L m / 2 then -1 else 1

open Matrix in
/-- `U e_{p,q} = s(p,q) e_{p+1,q}` as a matrix (column `(p,q)` has entry `s p q` in row `(p+1,q)`). -/
def Umat : Matrix (Torus m) (Torus m) ℂ := fun a b =>
  if a = (b.1 + 1, b.2) then sgn m b.1 b.2 else 0
def Vmat : Matrix (Torus m) (Torus m) ℂ := fun a b =>
  if a = (b.1, b.2 + 1) then 1 else 0

def U : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Umat m)
def V : HL m →L[ℂ] HL m := Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) (Vmat m)
def AL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (U m + star (U m))   -- Re U
def BL : HL m →L[ℂ] HL m := (1/2 : ℂ) • (V m + star (V m))   -- Re V

theorem U_unitary : U m ∈ unitary (HL m →L[ℂ] HL m) := sorry
theorem V_unitary : V m ∈ unitary (HL m →L[ℂ] HL m) := sorry

/-- Lemma 4.1 -/
theorem lemma41_hs : hs2 (U m * V m - V m * U m) = 8 := sorry
theorem lemma41_tr : tr1 (AL m * BL m - BL m * AL m) ≤ 4 := sorry
-- helper identities used in the paper's proof:
theorem comm_U_Vstar : U m * star (V m) - star (V m) * U m
    = -(star (V m) * (U m * V m - V m * U m) * star (V m)) := sorry

/-- loop `γ_r` : lattice boundary of `[-r, r+1]²` in the torus, as a finset of vertices. -/
def loop (r : ℕ) : Finset (Torus m) :=
  Finset.univ.filter fun a =>
    ∃ x y : ℤ, ((x : ZMod (L m)), (y : ZMod (L m))) = a ∧ -(r : ℤ) ≤ x ∧ x ≤ r + 1 ∧
      -(r : ℤ) ≤ y ∧ y ≤ r + 1 ∧ (x = -(r : ℤ) ∨ x = r + 1 ∨ y = -(r : ℤ) ∨ y = r + 1)

theorem loop_card (r : ℕ) (hr : r < m) : (loop m r).card = 4 * (2 * r + 1) := sorry
theorem loop_disjoint {r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : r ≠ r') :
    Disjoint (loop m r) (loop m r') := sorry

/-- diagonal weight `W_L = ∑ 4 ℓ_r⁻² P_r` -/
def WL : HL m →L[ℂ] HL m :=
  Matrix.toEuclideanCLM (n := Torus m) (𝕜 := ℂ) <|
    Matrix.diagonal fun a => ∑ r ∈ Finset.range m,
      if a ∈ loop m r then (4 : ℂ) / ((4 * (2 * r + 1) : ℕ) : ℂ) ^ 2 else 0

/-- (4.3) -/
theorem trace_WL : (1 / 2 : ℝ) * Real.log (L m / 4) ≤ (LinearMap.trace ℂ _ (WL m).toLinearMap).re := sorry

/-- Lemma 4.2 (via the cycle operator `R` on each loop; `R^ℓ = -1`). -/
theorem lemma42 (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL m) :
    (inner ℂ u (WL m u)).re ≤ ‖(U m - ζ • 1) u‖ ^ 2 + ‖(V m - η • 1) u‖ ^ 2 := sorry
-- sub-lemma: holonomy of every γ_r is -1; and for a unitary R on ℓ²(Z/ℓ) with R^ℓ = -1,
-- `2‖v‖ ≤ ℓ ‖(1-R) v‖`.
theorem cycle_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (R : E →L[ℂ] E)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (hR : R ^ ℓ = -1) (hu : R ∈ unitary (E →L[ℂ] E)) (v : E) :
    2 * ‖v‖ ≤ ℓ * ‖v - R v‖ := sorry

/-! ## 5. Logarithmic growth -/

/-- Proposition 5.1 -/
theorem prop51 : ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (L m) - C0 ≤ frameError (AL m) (BL m) := sorry

/-- Step 1 (test operator): if `Y` self-adjoint satisfies (5.1) then `d ≥ Tr Y`. -/
theorem test_operator (Y : HL m →L[ℂ] HL m) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : HL m) (x y : ℝ), (inner ℂ u (Y u)).re ≤
      ‖(AL m - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL m - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ _ Y.toLinearMap).re ≤ frameError (AL m) (BL m) := sorry

/-- Step 1 (cut-off pointwise inequality): `|(z-ζ) f(z)| ≤ 4 |Re z - x|`. -/
theorem cutoff_pointwise (f : ℂ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hf : ∀ z, ‖z‖ = 1 → f z ≠ 0 → 1/2 ≤ z.im) (x : ℝ) (hx : |x| ≤ 1) (z ζ : ℂ)
    (hz : ‖z‖ = 1) (hζ : ‖ζ‖ = 1) (hζx : ζ.re = x) (hζi : 0 ≤ ζ.im) :
    ‖z - ζ‖ * f z ≤ 4 * |z.re - x| := sorry

/-- Step 2: for unitary `R`, `‖[X, f(R)]‖₂ ≤ N_f ‖[X,R]‖₂`, `N_f = ∑ |k||c_k|`
(`f(R) = ∑ c_k R^k` with `c : ℤ → ℂ` absolutely summable against `|k|`). -/
theorem comm_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E))
    (c : ℤ → ℂ) (hc : Summable fun k => ((|k| : ℤ) : ℝ) * ‖c k‖)
    (fR : E →L[ℂ] E) (hfR : HasSum (fun k : ℤ => c k • (if 0 ≤ k then R ^ k.toNat else (star R) ^ (-k).toNat)) fR) :
    hs2 (X * fR - fR * X) ≤ ENNReal.ofReal (∑' k, ((|k| : ℤ) : ℝ) * ‖c k‖) ^ 2 * hs2 (X * R - R * X) := sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4` for `L ≥ L₀`. -/
theorem diag_FFstar : True := trivial  -- statement requires `f(U)`, `f(V)` via Fourier series; see plan

end Torus

/-! ## 6. Theorem 1.1(b) -/

/-- Blocks `λ_j (A_{L_j} + i B_{L_j})`, with `L_j = 8·2^{8^j}`, i.e. `m_j = 2^{8^j}`. -/
def mj (j : ℕ) : ℕ := 2 ^ (8 ^ j)
instance (j : ℕ) : NeZero (mj j) := ⟨by simp [mj]⟩

/-- Block `j` lives on `HL (mj j)`; index set `ℕ+` shifted to `ℕ` (use `j+1`). -/
def lam (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j + 1 : ℤ))

/-- **Theorem 1.1(b)**. -/
theorem theorem11b :
    ∃ T : lp (fun j : ℕ => HL (mj j)) 2 →L[ℂ] lp (fun j : ℕ => HL (mj j)) 2,
      IsBlockSum _ (fun j => (lam j : ℂ) • (AL (mj j) + Complex.I • BL (mj j))) T ∧
      IsCompactOperator T ∧ IsTraceClass (star T * T - T * star T) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp (fun j : ℕ => HL (mj j)) 2 × K) →L[ℂ]
          WithLp 2 (lp (fun j : ℕ => HL (mj j)) 2 × K)),
        IsStarNormal M → ¬ IsHS (dsum T S - M) := sorry

/-- Example 6.1 -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example61 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) σx)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) σz) = 2 := sorry

end NormalDilation
