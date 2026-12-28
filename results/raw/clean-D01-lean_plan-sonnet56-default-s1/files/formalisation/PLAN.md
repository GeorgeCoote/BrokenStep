# Formalising Theorem 1.1 in Lean 4 / Mathlib

`Skeleton.lean` holds every statement below in context and typechecks on the installed
Mathlib. It declares **no axioms**. The top-level theorems are proved from intermediate
lemmas, and 41 of those lemmas are still `sorry` (plus one optional test, Example 6.1).
So Theorem 1.1 is **not yet verified**: what is verified is that the pieces fit together.

## 1. Main design decisions

| Topic | Choice | Reason |
|---|---|---|
| Hilbert–Schmidt | `hsSq X : ℝ≥0∞`, a sup over finite orthonormal families | Not in Mathlib. No basis to choose, and `∞` encodes `X ∉ S₂` |
| Trace class | `trNorm X = hsSq (sqrt (abs X))` | This is literally `Tr|X|`, using Mathlib's functional calculus |
| Direct sums | `lp H 2`, `lp.mapCLM`, `WithLp 2 (E × F)` | Already in Mathlib |
| Infimum in (1.4) | two theorems: lower bound for all `S, M`; existence within `δ` | Avoids an `iInf` over types |
| Indexing | `j : ℕ` from 0, so `λⱼ = 2^-(j+1)`, `Lⱼ = 8·2^(8^(j+1))` | |
| Axioms | none | Every missing standard fact has an elementary proof |

### Where the Lean proof departs from the paper

1. **Lemma 2.1(i).** The paper uses the joint spectral measure of `(C, D)`, which Mathlib
   lacks. Instead take tent functions `g_a` on `ℝ` and the positive operators
   `P_ab = J* g_a(C) g_b(D) J`, which sum to `1`. Diagonalising each `P_ab` gives a
   Parseval frame. Only real functional calculus is needed. This is proved in the skeleton,
   using the still-open `hsSq_eq_tsum` and `hsSq_adjoint`.
2. **Lemma 4.2.** A gauge transformation and telescoping replace the operator `R` with
   `R^ℓ = -I`. Proved (`cycle_poincare`).
3. **Trace norm.** A duality formula (`trNorm_le_iff`) replaces polar decomposition. Take
   `V = X(|X|+ε)^(-1/2)`, so that `V*V ≤ |X|` and `X = V(|X|+ε)^(1/2)`.
4. **Cut-off `f`.** The explicit choice `smoothTransition (4·Im z - 2)`, so no existence
   lemma is needed.

## 2. Key definitions

```lean
/-- `‖X‖₂²`, with value `∞` outside `S₂`.  A sup over finite orthonormal families, so no
basis has to be chosen. -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

/-- `‖X‖₁ = Tr |X| = ‖ |X|^{1/2} ‖₂²`. -/
def trNorm [CompleteSpace E] (X : E →L[ℂ] E) : ℝ≥0∞ :=
  hsSq (CFC.sqrt (CFC.abs X))

def selfComm [CompleteSpace E] (T : E →L[ℂ] E) : E →L[ℂ] E :=
  adjoint T * T - T * adjoint T

def IsAlmostNormal [CompleteSpace E] (T : E →L[ℂ] E) : Prop := trNorm (selfComm T) ≠ ∞
```

```lean
def IsParsevalFrame {ι : Type*} [Fintype ι] (ψ : ι → E) : Prop :=
  ∀ u : E, ∑ ν, ‖⟪ψ ν, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The sum in (1.2). -/
def frameCost (A B : E →L[ℂ] E) {ι : Type*} [Fintype ι] (ψ : ι → E) (x y : ι → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

def frameCosts (A B : E →L[ℂ] E) : Set ℝ :=
  {c | ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧ c = frameCost A B ψ x y}

/-- The frame error `𝔡(A,B)`.  Only meaningful when `E` is finite-dimensional
(otherwise `frameCosts` is empty and `sInf` returns the junk value `0`). -/
def frameError (A B : E →L[ℂ] E) : ℝ := sInf (frameCosts A B)
```

Note the inner product convention: the paper's `⟨u, ψ⟩` is Mathlib's `⟪ψ, u⟫_ℂ`.
`frameError` is meaningful only in finite dimensions, and `frameCosts_nonempty` guards
against the junk value of `sInf ∅`.

```lean
/-- `T ⊕ S` on the Hilbert space direct sum. -/
def dsum (T : E →L[ℂ] E) (S : F →L[ℂ] F) : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    (T.prodMap S) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

def UnifBounded (T : ∀ j, H j →L[ℂ] G j) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖T j‖ ≤ C

/-- `⊕ⱼ Tⱼ` on the ℓ² direct sum. -/
def diagOp (T : ∀ j, H j →L[ℂ] G j) (h : UnifBounded T) : lp H 2 →L[ℂ] lp G 2 :=
  lp.mapCLM 2 T h.choose_spec.1 h.choose_spec.2

/-- `T = ⊕ⱼ (Aⱼ + i Bⱼ)`. -/
def blockT (h : UnifBounded fun j => A j + Complex.I • B j) : lp H 2 →L[ℂ] lp H 2 :=
  diagOp _ h

/-- `∑ⱼ 𝔡(Aⱼ,Bⱼ) ∈ [0,∞]`. -/
def totalError : ℝ≥0∞ := ∑' j, ENNReal.ofReal (frameError (A j) (B j))
```

### The torus model

```lean
abbrev TSpace := EuclideanSpace ℂ (ZMod L × ZMod L)

def sgn (a : ZMod L × ZMod L) : ℂ :=
  if a.1 = 0 ∧ 1 ≤ a.2.val ∧ a.2.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}` -/
def Uop : TSpace L →L[ℂ] TSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b => if a = (b.1 + 1, b.2) then sgn L b else 0)

/-- `V e_{p,q} = e_{p,q+1}` -/
def Vop : TSpace L →L[ℂ] TSpace L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b => if a = (b.1, b.2 + 1) then 1 else 0)

def AL : TSpace L →L[ℂ] TSpace L := reOp (Uop L)
def BL : TSpace L →L[ℂ] TSpace L := reOp (Vop L)
```

```lean
/-- Number of edges `ℓ_r` of the loop `γ_r`. -/
def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

/-- The `k`-th vertex of the boundary of `[-r, r+1]²`, counterclockwise from `(-r,-r)`. -/
def loopPt (r k : ℕ) : ℤ × ℤ :=
  let s : ℤ := 2 * r + 1
  let k : ℤ := k
  if k < s then (-r + k, -r)
  else if k < 2 * s then (r + 1, -r + (k - s))
  else if k < 3 * s then (r + 1 - (k - 2 * s), r + 1)
  else (-r, r + 1 - (k - 3 * s))

def loopSet (r : ℕ) : Finset (ZMod L × ZMod L) :=
  (Finset.range (loopLen r)).image (loopVertex L r)

/-- The diagonal entries of `W_L`, (4.2). -/
def wt (a : ZMod L × ZMod L) : ℝ :=
  ∑ r ∈ Finset.range (L / 8), if a ∈ loopSet L r then 4 / (loopLen r : ℝ) ^ 2 else 0
```

```lean
/-- The explicit cut-off: smooth, values in `[0,1]`, zero when `Im z ≤ 1/2`, one when
`Im z ≥ 3/4`.  (The paper takes any such `f`.) -/
def cutoff (z : ℂ) : ℂ := (Real.smoothTransition (4 * z.im - 2) : ℂ)

/-- Fourier coefficients of a function on the unit circle. -/
def coeff (g : ℂ → ℂ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeff (T := (1 : ℝ)) (fun θ => g (AddCircle.toCircle θ)) k

def fourierWeight (g : ℂ → ℂ) : ℝ := ∑' k : ℤ, |(k : ℝ)| * ‖coeff g k‖
```

```lean
def Fop : TSpace L →L[ℂ] TSpace L := cfc cutoff (Uop L) * cfc cutoff (Vop L)
def K1 : TSpace L →L[ℂ] TSpace L := AL L * cfc cutoff (Vop L) - cfc cutoff (Vop L) * AL L
def K2 : TSpace L →L[ℂ] TSpace L :=
  (Vop L * cfc cutoff (Uop L) - cfc cutoff (Uop L) * Vop L) * cfc cutoff (Vop L)

/-- (5.2) -/
def YL : TSpace L →L[ℂ] TSpace L :=
  (32 : ℂ)⁻¹ • (adjoint (Fop L) * WL L * Fop L) - adjoint (K1 L) * K1 L
    - (16 : ℂ)⁻¹ • (adjoint (K2 L) * K2 L)
```

### The compact example

```lean
def lam (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ (j + 1))
instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩
abbrev Hex := lp (fun j => TSpace (Lseq j)) 2
def Aex (j : ℕ) : TSpace (Lseq j) →L[ℂ] TSpace (Lseq j) := (lam j : ℂ) • AL (Lseq j)
def Bex (j : ℕ) : TSpace (Lseq j) →L[ℂ] TSpace (Lseq j) := (lam j : ℂ) • BL (Lseq j)
def Tex : Hex →L[ℂ] Hex := blockT Aex Bex ex_bounded
```

`reOp X = (X + X*)/2`, and `WL L` is the diagonal operator with entries `wt L`. Binders
such as `E`, `H` and `L` come from `variable` lines in `Skeleton.lean`.

## 3. Main theorems

All of these have complete proof bodies that rest on the open lemmas.

```lean
theorem theorem_1_1_a_lower
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (h : UnifBounded fun j => A j + Complex.I • B j)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K))
    (hM : IsStarNormal M) :
    totalError A B ≤ hsSq (dsum (blockT A B h) S - M)

/-- One construction giving the upper bound and all the additional properties. -/
theorem theorem_1_1_a_construction
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (h : UnifBounded fun j => A j + Complex.I • B j)
    (hfin : totalError A B ≠ ∞) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧
      hsSq (dsum (blockT A B h) S - M) ≤ 2 * totalError A B + δ ∧
      IsAlmostNormal S ∧
      (IsCompactOperator (blockT A B h) → IsCompactOperator S ∧ IsCompactOperator M)

/-- The "in particular" clause. -/
theorem theorem_1_1_a_iff
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (h : UnifBounded fun j => A j + Complex.I • B j) :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧ hsSq (dsum (blockT A B h) S - M) ≠ ∞)
    ↔ totalError A B ≠ ∞
```

```lean
theorem theorem_1_1_b :
    IsCompactOperator Tex ∧ IsAlmostNormal Tex ∧
    ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (S : K →L[ℂ] K) (M : WithLp 2 (Hex × K) →L[ℂ] WithLp 2 (Hex × K)),
      IsStarNormal M → hsSq (dsum Tex S - M) = ∞
```

## 4. Intermediate results

### §2 of the paper: frames and intertwiners

```lean
/-- New intermediate (not in the paper): a finite positive operator-valued resolution of
the identity already bounds the frame error.  Diagonalise each `Gₖ`. -/
lemma frameError_le_of_povm (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ι : Type*} [Fintype ι] (P : ι → E →L[ℂ] E) (hP : ∀ k, (P k).IsPositive)
    (hsum : ∑ k, P k = 1) (x y : ι → ℝ) :
    ENNReal.ofReal (frameError A B) ≤
      ∑ k, (hsSq (CFC.sqrt (P k) ∘L (A - (x k : ℂ) • 1))
          + hsSq (CFC.sqrt (P k) ∘L (B - (y k : ℂ) • 1)))

theorem lemma_2_1_i (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)

/-- Lemma 2.1(ii), packaged with the data it produces. -/
theorem lemma_2_1_ii (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {n : ℕ} (ψ : Fin n → E) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    ∃ J : E →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      hsSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (x ν : ℂ))
              ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun ν => (y ν : ℂ))
              ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y)

/-- (3.1)+(3.2): a near-optimal frame with labels clipped to `[-‖A‖,‖A‖]`, `[-‖B‖,‖B‖]`. -/
lemma exists_good_frame (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
      (∀ ν, |x ν| ≤ ‖A‖) ∧ (∀ ν, |y ν| ≤ ‖B‖) ∧
      frameCost A B ψ x y ≤ frameError A B + ε

/-- (1.3) -/
lemma frameError_smul (r : ℝ) (A B : E →L[ℂ] E) :
    frameError ((r : ℂ) • A) ((r : ℂ) • B) = r ^ 2 * frameError A B
```

### §3: the operator-theoretic core of part (a)

This isolates formula (3.4) and the "additional properties" from the block structure.

```lean
/-- The operator-theoretic core of the upper bound: (3.4) and "additional properties".
Here `K = (range J)ᗮ` and `S` is the compression of `M₀` to `K`. -/
theorem compression_dilation (T : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] G) (M₀ : G →L[ℂ] G)
    (hM₀ : IsStarNormal M₀) :
    let K := (LinearMap.range J.toLinearMap)ᗮ
    let J' := J.toContinuousLinearMap
    ∃ (S : K →L[ℂ] K) (M : WithLp 2 (E × K) →L[ℂ] WithLp 2 (E × K)),
      IsStarNormal M ∧
      hsSq (dsum T S - M) ≤
        hsSq (M₀ ∘L J' - J' ∘L T) + hsSq (adjoint M₀ ∘L J' - J' ∘L adjoint T) ∧
      (hsSq (M₀ ∘L J' - J' ∘L T) ≠ ∞ → hsSq (adjoint M₀ ∘L J' - J' ∘L adjoint T) ≠ ∞ →
        IsAlmostNormal S) ∧
      (IsCompactOperator M₀ → IsCompactOperator S ∧ IsCompactOperator M)
```

### §4: signed shifts

```lean
theorem lemma_4_1_hs (hL : 8 ∣ L) : hsSq (Uop L * Vop L - Vop L * Uop L) = 8

theorem lemma_4_1_tr (hL : 8 ∣ L) : trNorm (AL L * BL L - BL L * AL L) ≤ 4

/-- (4.3) -/
theorem trace_WL_ge (hL : 8 ∣ L) : (1 / 2) * Real.log (L / 4) ≤ ∑ a, wt L a

/-- Abstract form of the holonomy argument in Lemma 4.2: a Poincaré inequality on a
cycle with total phase `-1`. -/
theorem cycle_poincare (n : ℕ) (v θ : ℕ → ℂ) (hθ : ∀ i < n, ‖θ i‖ = 1)
    (hprod : ∏ i ∈ Finset.range n, θ i = -1) (hv : v n = v 0) :
    4 / (n : ℝ) ^ 2 * ∑ i ∈ Finset.range n, ‖v i‖ ^ 2
      ≤ ∑ i ∈ Finset.range n, ‖v (i + 1) - θ i * v i‖ ^ 2

theorem lemma_4_2 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : TSpace L) :
    ∑ a, wt L a * ‖u a‖ ^ 2 ≤ ‖Uop L u - ζ • u‖ ^ 2 + ‖Vop L u - η • u‖ ^ 2
```

### §5: growth of the frame error

```lean
/-- Step 1. -/
lemma trace_le_frameError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B Y : E →L[ℂ] E)
    (h : ∀ (u : E) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤
      ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B

/-- (5.1) for `Y_L`. -/
lemma YL_le (hL : 8 ∣ L) (u : TSpace L) (x y : ℝ) :
    (⟪u, YL L u⟫_ℂ).re ≤ ‖AL L u - (x : ℂ) • u‖ ^ 2 + ‖BL L u - (y : ℂ) • u‖ ^ 2

/-- Step 2. -/
lemma hsSq_commutator_cfc_le (u : unitary (E →L[ℂ] E)) (X : E →L[ℂ] E) (g : ℂ → ℂ)
    (hg : Continuous g) (hs : Summable fun k : ℤ => |(k : ℝ)| * ‖coeff g k‖) :
    hsSq (X * cfc g (u : E →L[ℂ] E) - cfc g (u : E →L[ℂ] E) * X) ≤
      ENNReal.ofReal (fourierWeight g ^ 2) * hsSq (X * (u : E →L[ℂ] E) - (u : E →L[ℂ] E) * X)

/-- The spectral-theorem estimate `‖(U-ζ) f(U) v‖ ≤ 4 ‖(Re U - x) v‖`. -/
lemma norm_sub_cfc_cutoff_le (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζim : 0 ≤ ζ.im) (v : E) :
    ‖U (cfc cutoff U v) - ζ • cfc cutoff U v‖ ≤ 4 * ‖reOp U v - (ζ.re : ℂ) • v‖
```

```lean
/-- Step 3: the diagonal of `F F*` is bounded below, uniformly in large `L`. -/
lemma norm_adjoint_Fop_single_ge :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L → ∀ a : ZMod L × ZMod L,
      (coeff (fun z => cutoff z ^ 2) 0).re ^ 2 / 4
        ≤ ‖adjoint (Fop L) (EuclideanSpace.single a 1)‖ ^ 2

/-- The explicit inequality at the end of §5. -/
lemma frameError_torus_ge_of_large :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 8 ∣ L → L₀ ≤ L →
      (coeff (fun z => cutoff z ^ 2) 0).re ^ 2 / 256 * Real.log (L / 4)
        - 17 / 2 * fourierWeight cutoff ^ 2 ≤ frameError (AL L) (BL L)

theorem proposition_5_1 :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], 8 ∣ L →
      c * Real.log L - C₀ ≤ frameError (AL L) (BL L)
```

### §6: the example

```lean
lemma Tex_compact : IsCompactOperator Tex

lemma Tex_almostNormal : IsAlmostNormal Tex

lemma Tex_totalError : totalError Aex Bex = ∞
```

## 5. Work packages for the open lemmas

Line counts are rough guesses, about 1,500 lines in total.

| # | Content (open lemmas) | Approach | Lines |
|---|---|---|---|
| W1 | HS calculus: `hsSq_eq_tsum`, `_adjoint`, `_comp_left_le`, `_comp_right_le`, `_parallelogram`, `_smul`, `tsum_hsSq_comp_le` (7) | Prove `∑‖X bᵢ‖² = ∑‖X* cₖ‖²` in `ℝ≥0∞` first; extend finite families to Hilbert bases | 150 |
| W2 | Trace norm: `trNorm_le_iff`, `_add_le`, `_smul`, `_comp_adjoint` (4) | Departure 3 | 200 |
| W3 | Blocks: `hsSq_diagOp`, `trNorm_diagOp`, `adjoint_diagOp`, `isCompactOperator_diagOp_iff`, `separable_lp` (5) | Uniqueness of square roots gives `abs (⊕X) = ⊕ abs X`. Compactness: norm limit of truncations; conversely an orthogonal sequence with no convergent image | 200 |
| W4 | Frames: `frameCosts_nonempty`, `frameError_nonneg`, `_smul`, `lemma_2_1_ii`, `exists_good_frame`, `norm_diag_le`, `norm_le_of_cartesian` (7) | Orthonormal basis; rescale labels; clip labels | 150 |
| W5 | `compression_dilation` (1) | `W(u,v) = Ju+v`, block matrix (3.4), corner of `M*M = MM*` | 150 |
| W6 | Torus: `Uop_`, `Vop_mem_unitary`, `lemma_4_1_hs`, `_tr`, `loopVertex_injOn`, `loopSet_disjoint`, `trace_WL_ge`, `lemma_4_2` (8) | Matrix entries; `lemma_4_2` applies `cycle_poincare` to each loop, with edges disjoint | 300 |
| W7 | Fourier: `cutoff_summable`, `cutoff_sq_summable`, `cutoff_sq_mean_pos`, `hasSum_cfc_unitary`, `hsSq_commutator_cfc_le`, `norm_sub_cfc_cutoff_le` (6) | Integrate by parts three times (`fourierCoeffOn_of_hasDerivAt`); continuity of `cfcHom`; `cfc` monotonicity | 200 |
| W8 | `YL_le`, `norm_adjoint_Fop_single_ge`, `frameError_torus_ge_of_large` (3) | Follow Steps 1 and 3 of the paper | 200 |

**Order.**

1. W1 first, because nearly everything uses it.
2. **Milestone A** (part (a) free of `sorry`): W2, W3, W4, W5.
3. **Milestone B** (part (b)): W6, then W7, then W8. W6 and W7 are independent of
   Milestone A and can run in parallel with it.
4. Run `#print axioms` on the three `theorem_1_1_*` results. Only `propext`,
   `Classical.choice` and `Quot.sound` should remain.

**Suggested modules:** `Defs`, `HilbertSchmidt`, `TraceClass`, `BlockDiagonal`, `FrameError`,
`PartA`, `Torus`, `FourierCalculus`, `FrameGrowth`, `Main`.

## 6. Risks

- **`cutoff_summable`.** It needs `O(|k|⁻³)` decay for a smooth periodic function. I have
  not found or tried a ready-made lemma, so expect to do the three integrations by hand.
- **Functional calculus on operators.** Elaboration is slow in places.
  `theorem_1_1_a_construction` needs a raised `maxHeartbeats` and should be split up.
- **`lemma_4_2`.** The mathematics is easy but reindexing sums over torus edges is fiddly.
- **Open statements may need adjustment.** They typecheck, but an unproved statement can
  still carry a wrong hypothesis or constant.

## 7. Checks already made

- `#guard checkLoops` for `L = 8, 16, 40`: each loop has distinct vertices and unit steps,
  has an odd number of `-1` edges, and is disjoint from the others.
- A separate floating-point check (not Lean) for `L = 8, 16, 24` agreed with Lemma 4.1,
  the `Tr W_L` bound, and, at 40 random parameter choices each, Lemma 4.2 and (5.1).
- `cycle_poincare` and `exists_tent_partition` depend only on the three standard axioms.

## 8. Remarks on the paper

I found no gap that affects Theorem 1.1.

- In §3, `εⱼ → 0` is invoked for boundedness and compactness of `M₀`, but (3.2) with the
  norms of `Aⱼ, Bⱼ` already suffices.
- Proposition 5.1 is purely asymptotic. Numerically `Tr Y_L` is still negative for
  `L ≤ 24`, so small cases cannot be used to test the final inequality.
- Example 6.1 is not needed for Theorem 1.1. It is a useful test that `frameError` has the
  intended meaning.
