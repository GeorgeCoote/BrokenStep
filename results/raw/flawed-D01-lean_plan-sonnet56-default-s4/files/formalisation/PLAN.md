# Formalisation plan: Theorem 1.1

Companion file: `NormalDilation.lean`. It type-checks against the installed Mathlib.

## 0. Status, and one error in the paper

**(3.2) is false as stated.** Section 3 deduces `‖C_j‖ ≤ ‖J_j A_j‖ + ‖C_j J_j − J_j A_j‖` from `J_j` being an isometry. This only controls `C_j J_j`, not `C_j` off the range of `J_j`. For example, a zero frame vector can carry an arbitrary label at no cost. So the paper does not show that `C = ⊕ C_j` is bounded, or that it is compact.

**Repair.** Move every label into `[−‖A_j‖, ‖A_j‖]` (resp. `‖B_j‖`). For self-adjoint `A` this does not increase `‖(A − x)u‖`; the paper uses the same remark in Step 1 of Proposition 5.1. Then `‖C_j‖ ≤ ‖A_j‖` directly, which gives boundedness, and compactness when `T` is compact. **Theorem 1.1 stands**, and the bound `ε_j → 0` is no longer needed for it.

The counterexample (`eq_3_2_is_false`) and the repair (`clamp_label`) are both fully proved in Lean.

**What is proved.** `theorem_1_1a_bounds`, `theorem_1_1a_iff`, `theorem_1_1a_extra`, `theorem_1_1b` and `proposition_5_1` have complete assembly proofs *from the intermediate statements*. They still depend on `sorry` through those statements (`#print axioms` shows `sorryAx`). So the decomposition fits together, but the theorem is not yet verified. There are 35 `sorry`s.

**Numerical checks** (floating point, Python transcription of the Lean definitions): Lemma 4.2, the two norms in Lemma 4.1 and the bound (4.3) for `m = 1,2,3`; inequality (5.1) for `m = 1,2`; the cyclic inequality for lengths below 30. These used random phases and labels. Nothing else was tested numerically.

**Axioms.** None are declared. Every missing standard fact has a modest direct proof, and a mis-stated axiom would silently make the development inconsistent. If you want to start on the paper's own content first, §1 of the file (and `hasSum_cfc_unitary`) can stay as `sorry` until the end.

## 1. Design decisions

| Paper | Lean | Reason |
|---|---|---|
| `S₂`, `‖·‖₂` | `hsSq : ℝ≥0∞`, supremum over finite orthonormal families | Not in Mathlib. No basis choice; `∞` outside `S₂` matches the paper's convention |
| `S₁`, `‖·‖₁` | `traceNorm : ℝ≥0∞`, supremum of `Σ ∣⟨f_i, X e_i⟩∣` | Same |
| frame error | `sInf` over frames indexed by `Fin n` | Meaningful only in finite dimension; every use assumes it |
| `⊕ H_j` | `lp E 2` with `blockMap` (defined, no `sorry`) | Also used for `J` and `M₀` |
| `H ⊕ K` | `WithLp 2 (H × K)` with `opSum` | |
| "`S`, `M` on some `K`" | structure `Dilation`, `K : Type` separable | The lower bound is stated for any universe, without separability |
| joint spectral measure | **avoided**, see WP3 | No Borel functional calculus for commuting pairs is used |
| `f ∈ C^∞(T)` | `cutoff z = smoothTransition (2 Im z − 1)` | Explicit, so no existence step |

## 2. Key definitions

```lean
def IsParsevalFrame {ι : Type*} [Fintype ι] (ψ : ι → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost {ι : Type*} [Fintype ι] (A B : H →L[ℂ] H) (ψ : ι → H) (x y : ι → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

def frameCosts (A B : H →L[ℂ] H) : Set ℝ :=
  {c | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧ frameCost A B ψ x y = c}

/-- `d(A,B)` of (1.2).  Meaningful only for finite-dimensional `H` (else `sInf ∅ = 0`). -/
def frameError (A B : H →L[ℂ] H) : ℝ := sInf (frameCosts A B)

/-- Squared Hilbert–Schmidt norm, `∞` outside `S₂`.  Basis-free. -/
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- Trace norm, `∞` outside `S₁`.  Basis-free. -/
def traceNorm (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

def selfComm [CompleteSpace H] (T : H →L[ℂ] H) : H →L[ℂ] H := star T * T - T * star T

def IsAlmostNormal [CompleteSpace H] (T : H →L[ℂ] H) : Prop := traceNorm (selfComm T) < ⊤

/-- `T ⊕ S` on the Hilbert space direct sum. -/
def opSum (T : H →L[ℂ] H) (S : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  (e.symm : H × K →L[ℂ] WithLp 2 (H × K)) ∘L (T.prodMap S) ∘L (e : WithLp 2 (H × K) →L[ℂ] H × K)

/-- A choice of `K`, `S` and a bounded normal `M` on `H ⊕ K`. -/
structure Dilation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  K : Type
  [ng : NormedAddCommGroup K]
  [ip : InnerProductSpace ℂ K]
  [cs : CompleteSpace K]
  [sep : SeparableSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

/-- `‖T ⊕ S - M‖₂²` -/
def Dilation.cost [CompleteSpace H] (D : Dilation H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  hsSq (opSum T D.S - D.M)

-- type only; the body is in the file
def blockMap (F : ∀ i, E i →L[ℂ] G i) (C : ℝ) (hF : ∀ i, ‖F i‖ ≤ C) : lp E 2 →L[ℂ] lp G 2

/-- `s(p,q)` -/
def sgn (p q : ZMod L) : ℂ := if p = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def U : TorusSpace L →L[ℂ] TorusSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Torus L => if a = (b.1 + 1, b.2) then sgn L b.1 b.2 else 0)

/-- `V e_{p,q} = e_{p,q+1}` -/
def V : TorusSpace L →L[ℂ] TorusSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun a b : Torus L => if a = (b.1, b.2 + 1) then 1 else 0)

def AL : TorusSpace L →L[ℂ] TorusSpace L := (ℜ (U L) : TorusSpace L →L[ℂ] TorusSpace L)

def BL : TorusSpace L →L[ℂ] TorusSpace L := (ℜ (V L) : TorusSpace L →L[ℂ] TorusSpace L)

/-- Number of edges of `γ_r`. -/
abbrev loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- `γ_r`: the boundary of `[-r, r+1]²`, counterclockwise from `(-r,-r)`. -/
def loop (L r : ℕ) (k : ZMod (loopLen r)) : Torus L :=
  let n : ℤ := 2 * r + 1
  let t : ℤ := k.val
  let c : ℤ × ℤ :=
    if t < n then (-r + t, -r)
    else if t < 2 * n then (r + 1, -r + (t - n))
    else if t < 3 * n then (r + 1 - (t - 2 * n), r + 1)
    else (-r, r + 1 - (t - 3 * n))
  ((c.1 : ZMod L), (c.2 : ZMod L))

/-- The diagonal of `W_L`, `L = 8m`. -/
def weight (m : ℕ) [NeZero m] (a : Torus (8 * m)) : ℝ :=
  ∑ r ∈ Finset.range m,
    if a ∈ Set.range (loop (8 * m) r) then 4 / (loopLen r : ℝ) ^ 2 else 0

/-- A concrete smooth cutoff: on the circle `z = e^{iθ}` it is `smoothTransition (2 sin θ - 1)`,
so it lies in `[0,1]`, vanishes when `Im z ≤ 1/2`, and equals `1` at `i`. -/
def cutoff (z : ℂ) : ℝ := Real.smoothTransition (2 * z.im - 1)
```

## 3. Important intermediate results

### Section 2 of the paper
```lean
/-- Moving a label into `[-‖A‖, ‖A‖]` does not increase the error.  REPAIRS (3.2). -/
lemma clamp_label [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : ℝ) (u : H) :
    ‖A u - ((max (-‖A‖) (min x ‖A‖) : ℝ) : ℂ) • u‖ ≤ ‖A u - (x : ℂ) • u‖

/-- Lemma 2.1(ii), repaired: the labels are bounded by the operator norms. -/
theorem exists_isometry_of_frame [FiniteDimensional ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (x y : Fin n → ℝ),
      (∀ i, |x i| ≤ ‖A‖) ∧ (∀ i, |y i| ≤ ‖B‖) ∧
      hsSq (diagOp x ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsSq (diagOp y ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        ≤ ENNReal.ofReal (frameError A B + δ)

/-- Lemma 2.1(i). -/
theorem frameError_le_of_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B)
      ≤ hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
        + hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)

/-- (1.3) -/
theorem frameError_smul [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (t : ℝ) :
    frameError ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * frameError A B
```
### Section 3
```lean
-- context: A B : ∀ j, E j →L[ℂ] E j, finite-dimensional E j,
--   hC : ∀ j, ‖A j + I • B j‖ ≤ C,  hA hB : self-adjointness
/-- `T = ⊕ (A_j + i B_j)` -/
abbrev blockT : lp E 2 →L[ℂ] lp E 2 := blockMap (fun j => A j + Complex.I • B j) C hC

/-- The lower bound in (1.4); no separability needed. -/
theorem tsum_frameError_le_hsSq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : K →L[ℂ] K) (M : WithLp 2 (lp E 2 × K) →L[ℂ] WithLp 2 (lp E 2 × K))
    (hM : IsStarNormal M) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (opSum (blockT A B C hC) S - M)

/-- First half of the upper bound: the block-wise construction of `M₀` on `⊕ ℂ^{n_j}`. -/
theorem exists_block_intertwiner (hd : Summable fun j => frameError (A j) (B j))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)
      (_ : SeparableSpace K₀) (J : lp E 2 →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀),
      IsStarNormal M₀ ∧
      hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L blockT A B C hC)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap
            - J.toContinuousLinearMap ∘L adjoint (blockT A B C hC))
        ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ ∧
      (IsCompactOperator (blockT A B C hC) → IsCompactOperator M₀)

/-- Second half: compression of `M₀` to `(J H)ᗮ`.  Independent of the block structure. -/
theorem dilation_of_intertwiner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K₀ : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] [SeparableSpace K₀]
    (T : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀) (hM₀ : IsStarNormal M₀)
    (hfin : hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap
            - J.toContinuousLinearMap ∘L adjoint T) < ⊤) :
    ∃ D : Dilation H,
      D.cost T ≤ hsSq (M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T)
        + hsSq (adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T) ∧
      IsAlmostNormal D.S ∧
      (IsCompactOperator M₀ → IsCompactOperator D.S ∧ IsCompactOperator D.M)

/-- Theorem 1.1(a), inequality (1.4). -/
theorem theorem_1_1a_bounds :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j))
        ≤ (⨅ D : Dilation (lp E 2), D.cost (blockT A B C hC)) ∧
    (⨅ D : Dilation (lp E 2), D.cost (blockT A B C hC))
        ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j))

/-- Theorem 1.1(a), "in particular". -/
theorem theorem_1_1a_iff :
    (∃ D : Dilation (lp E 2), D.cost (blockT A B C hC) < ⊤)
      ↔ Summable fun j => frameError (A j) (B j)

/-- Theorem 1.1(a), additional properties. -/
theorem theorem_1_1a_extra (hd : Summable fun j => frameError (A j) (B j)) :
    ∃ D : Dilation (lp E 2), D.cost (blockT A B C hC) < ⊤ ∧ IsAlmostNormal D.S ∧
      (IsCompactOperator (blockT A B C hC) → IsCompactOperator D.S ∧ IsCompactOperator D.M)
```
### Section 4
```lean
/-- Lemma 4.1 (the paper has `L = 8m`). -/
theorem hsSq_comm_UV (h : 8 ∣ L) : hsSq (U L * V L - V L * U L) = 8

theorem traceNorm_comm_AB (h : 8 ∣ L) : traceNorm (AL L * BL L - BL L * AL L) ≤ 4

/-- The cyclic Poincaré inequality with holonomy `-1`: the core of Lemma 4.2. -/
theorem cyclic_poincare {ℓ : ℕ} [NeZero ℓ] (v θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hol : ∏ i, θ i = -1) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2

/-- (4.3) -/
theorem sum_weight_ge (m : ℕ) [NeZero m] : Real.log (2 * m) / 2 ≤ ∑ a, weight m a

/-- Lemma 4.2 -/
theorem weight_le (m : ℕ) [NeZero m] (ζ η : Circle) (u : TorusSpace (8 * m)) :
    ∑ a, weight m a * ‖u a‖ ^ 2
      ≤ ‖U (8 * m) u - (ζ : ℂ) • u‖ ^ 2 + ‖V (8 * m) u - (η : ℂ) • u‖ ^ 2
```
### Section 5
```lean
/-- `N_f = Σ |k| |c_k|` -/
def Nf : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖AddCircle.fourierCoeff cutoffC k‖

theorem summable_Nf : Summable fun k : ℤ => |(k : ℝ)| * ‖AddCircle.fourierCoeff cutoffC k‖

/-- `f(R)` -/
def fOp (R : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun z : ℂ => (cutoff z : ℂ)) R

/-- Fourier expansion of `h(R)` for unitary `R`. -/
theorem hasSum_cfc_unitary (R : unitary (H →L[ℂ] H)) (h : ℂ → ℂ) (hc : Continuous h)
    (g : C(UnitAddCircle, ℂ)) (hg : ∀ t, g t = h (AddCircle.toCircle t : ℂ))
    (hs : Summable (AddCircle.fourierCoeff g)) :
    HasSum (fun k : ℤ => AddCircle.fourierCoeff g k • ((R ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
      (cfc h (R : H →L[ℂ] H))

/-- `‖[X, f(R)]‖₂ ≤ N_f ‖[X, R]‖₂` -/
theorem hsSq_comm_fOp_le (R X : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsSq (X * fOp R - fOp R * X) ≤ ENNReal.ofReal (Nf ^ 2) * hsSq (X * R - R * X)

/-- The spectral estimate `‖(R-ζ) f(R) v‖ ≤ 4 ‖(Re R - x) v‖`. -/
theorem norm_sub_fOp_le (R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) (x : ℝ) (ζ : Circle)
    (hx : (ζ : ℂ).re = x) (hζ : 0 ≤ (ζ : ℂ).im) (v : H) :
    ‖R (fOp R v) - (ζ : ℂ) • fOp R v‖
      ≤ 4 * ‖(ℜ R : H →L[ℂ] H) v - (x : ℂ) • v‖

/-- Step 1 of Proposition 5.1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError (A B Y : H →L[ℂ] H)
    (hY : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re
      ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H (Y : H →ₗ[ℂ] H)).re ≤ frameError A B

/-- (5.2) -/
def YL : TorusSpace (8 * m) →L[ℂ] TorusSpace (8 * m) :=
  (1 / 32 : ℂ) • (star (Fop m) * WL m * Fop m) - star (K₁ m) * K₁ m
    - (1 / 16 : ℂ) • (star (K₂ m) * K₂ m)

/-- (5.1) for `YL` -/
theorem YL_le (u : TorusSpace (8 * m)) (x y : ℝ) :
    (⟪u, YL m u⟫_ℂ).re
      ≤ ‖AL (8 * m) u - (x : ℂ) • u‖ ^ 2 + ‖BL (8 * m) u - (y : ℂ) • u‖ ^ 2

/-- Steps 2 and 3. -/
theorem trace_YL_ge : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀
      ≤ (LinearMap.trace ℂ _ (YL m : TorusSpace (8 * m) →ₗ[ℂ] TorusSpace (8 * m))).re

/-- Proposition 5.1 (assembled). -/
theorem proposition_5_1 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (AL (8 * m)) (BL (8 * m))
```
### Section 6 and the main theorem
```lean
def mj (j : ℕ) : ℕ := 2 ^ 8 ^ (j + 1)

def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)

abbrev Ej (j : ℕ) := TorusSpace (8 * mj j)

def Aj (j : ℕ) : Ej j →L[ℂ] Ej j := (lam j : ℂ) • AL (8 * mj j)

def Bj (j : ℕ) : Ej j →L[ℂ] Ej j := (lam j : ℂ) • BL (8 * mj j)

/-- The counterexample operator. -/
def Tex : lp Ej 2 →L[ℂ] lp Ej 2 := blockT Aj Bj 2 norm_Tj_le_two

/-- Theorem 1.1(b). -/
theorem theorem_1_1b :
    IsCompactOperator Tex ∧ IsAlmostNormal Tex ∧
    ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (lp Ej 2 × K) →L[ℂ] WithLp 2 (lp Ej 2 × K)),
      IsStarNormal M → hsSq (opSum Tex S - M) = ⊤
```

## 4. Dependency graph

```
(a) lower:  2.1(i) ──> tsum_frameError_le_hsSq ─┐
(a) upper:  clamp_label ─> 2.1(ii) ─> exists_block_intertwiner ─┐
                                      dilation_of_intertwiner ──┴─> theorem_1_1a_*
(b):  cyclic_poincare ─> 4.2 (weight_le) ─┐
      norm_sub_fOp_le ────────────────────┴─> YL_le ──────────┐
      4.1, hsSq_comm_fOp_le, hasSum_cfc_unitary,              ├─> Prop 5.1 ─┐
      summable_Nf, sum_weight_ge ─> trace_YL_ge               │             ├─> theorem_1_1b
                                    trace_le_frameError ──────┘             │
      4.1 ─> almost normal, compact;   tsum_frameError_le_hsSq ─────────────┘
```
Part (b) uses only the **lower** bound of part (a), so (b) does not depend on WP4.

## 5. Work packages

Line counts are rough guesses, not measurements.

**WP1. Operator ideals** (§1 of the file, ~300 lines)
- `hsSq_eq_tsum`, `hsSq_adjoint`: Parseval and Bessel, swapping sums in `ℝ≥0∞`. Then `hsSq_comp_le` and `hsSq_parallelogram` follow termwise.
- `traceNorm_adjoint_comp_le`: `∣⟨X f, Y e⟩∣ ≤ (‖X f‖² + ‖Y e‖²)/2`. `traceNorm_add_le`: triangle inequality.
- `isCompactOperator_blockMap`: truncations have finite rank (`isCompactOperator_of_tendsto`); conversely, pick unit vectors in infinitely many large blocks.
- `traceNorm_selfComm_blockMap_le`: the awkward one. The block components of an orthonormal family are only a Bessel family, so first show that `traceNorm` bounds sums over Bessel families (via an eigenbasis of `X†X`).
- Also needed, not yet stated: `adjoint` and `hsSq` of a `blockMap`, `hsSq` split along an orthogonal decomposition, and separability of `lp` of separable spaces (I found no Mathlib instance).

**WP2. Frames** (~150 lines): `frameError_smul` (rescale labels; treat `t = 0` separately); `trace_le_frameError` (`Tr Y = Σ⟨ψ, Yψ⟩`); `exists_isometry_of_frame` (take a near-minimiser, apply `clamp_label`, set `Ju = (⟪ψ_ν, u⟫)`, bound `hsSq` by Bessel).

**WP3. Lemma 2.1(i)** (~200 lines, medium risk). This replaces the paper's spectral-measure argument.
1. Take hat functions `h_a` of mesh `δ` with `Σ h_a = 1` on an interval containing both spectra.
2. Put `G_ab = cfc √h_a C * cfc √h_b D`. The factors commute (`Commute.cfc_real`), and `Σ G_ab† G_ab = 1`.
3. Let `v` run over an orthonormal basis of `range (G_ab J)`, which is finite-dimensional, and set `ψ = J† G_ab† v`, with labels the grid points. This is a Parseval frame.
4. The frame cost is at most `Σ‖G_ab (J A − a J)‖₂²` (plus the `B` term). Write `J A − a J = (J A − C J) + (C − a) J` and apply Minkowski: the cost is at most `(‖C J − J A‖₂ + δ √dim)²`. Let `δ → 0`.

**WP4. Theorem 1.1(a)** (~400 lines)
- `tsum_frameError_le_hsSq`: `C = ℜ M`, `D = ℑ M` commute as `M` is normal. Apply 2.1(i) to each block inclusion, then use orthogonality of the ranges and `‖ℜE‖₂² + ‖ℑE‖₂² = ‖E‖₂²`.
- `exists_block_intertwiner`: apply 2.1(ii) with error `δ·2^-(j+2)`; `J = ⊕J_j`, `M₀ = ⊕(diag x_j + i diag y_j)`. Boundedness and compactness come from the label bounds.
- `dilation_of_intertwiner`: `K = (range J)ᗮ`, unitary from `Submodule.orthogonalDecomposition`, `S` the compression of `M₀`. Follow (3.4) and the corner identity.

**WP5. Torus** (~350 lines)
- Unitarity and action on basis vectors; Lemma 4.1 (the commutator is a sum of two rank-one operators).
- `cyclic_poincare`: with `(Rv)_{i+1} = θ_i v_i`, `R^ℓ = −1`, so `2v = Σ_{k<ℓ} R^k (1−R) v`.
- `loop_disjoint`: on `γ_r`, `max ∣2p−1∣ ∣2q−1∣ = 2r+1` for the representatives in `(−4m, 4m]`.
- `sum_weight_ge`: induction using `log((2r+3)/(2r+1)) ≤ 2/(2r+1)`.
- `weight_le`: the holonomy of each loop is `−1`; apply `cyclic_poincare` and drop the unused edges. Edge orientation and the product of phases are the fiddly part.

**WP6. Functional calculus and Proposition 5.1** (~450 lines, medium risk)
- `summable_Nf`: integrate by parts three times (`fourierCoeffOn_of_hasDerivAt`) to get `O(∣k∣⁻³)`.
- `hasSum_cfc_unitary`: uniform convergence on the circle (`hasSum_fourier_series_of_summable`) and `norm_cfc_le`.
- `hsSq_comm_fOp_le`: `‖[X,R^k]‖₂ ≤ ∣k∣ ‖[X,R]‖₂`, then sum the series.
- `norm_sub_fOp_le`: `cfc_mono` applied to `∣z−ζ∣² f² ≤ 16 (Re z − x)²` on the spectrum.
- `YL_le`: clamp `x, y` with `clamp_label`, take `ζ = x + i√(1−x²)`, then follow Step 1.
- `trace_YL_ge`: Steps 2 and 3, with `c = g₀²/256`. This is the largest single proof; split off the two diagonal estimates `‖f(U)† e‖², ‖f(V)† e‖² ≥ g₀ − τ_L`.

**WP7. Leftovers** (~50 lines): `norm_Tj_le`, `tsum_traceNorm_selfComm_lt_top`. Example 6.1 is optional.

Total: roughly 2,000 lines.

## 6. Suggested order

1. WP1 basics (`hsSq` lemmas) and WP3: the main technical risks in (a).
2. WP2, WP4. Part (a) is then complete.
3. WP5: independent of everything above, so it can run in parallel.
4. WP6, WP7. Part (b) is then complete.

Finish by checking that `#print axioms theorem_1_1b` and `theorem_1_1a_*` list only `propext`, `Classical.choice`, `Quot.sound`.

## 7. What a reviewer should read

To trust the final result, check the definitions `IsParsevalFrame`, `frameError`, `hsSq`, `traceNorm`, `opSum`, `Dilation`, `blockMap` and the statements of the main theorems. Block indices start at 0, and Lean's inner product is linear in the second variable.
