# Lean 4 formalisation plan: Theorem 1.1

Companion file: `NormalDilation.lean`. It type-checks against the installed Mathlib.

## 0. Status

- **Proved:** `theorem_1_1a` and `theorem_1_1a_iff` from the lower bound and the §3 construction; `theorem_1_1b` from the lower bound, Proposition 5.1 and supporting lemmas; the counterexample `paper_3_2_false`.
- **Not proved:** everything marked `sorry` (43 of them). So Theorem 1.1 is **not** yet verified.
- **Axioms:** none declared. I expect every ingredient can be proved from Mathlib.

## 1. A gap in the paper: (3.2)

§3 claims `‖C_j‖ ≤ ‖J_j A_j‖ + ‖C_j J_j − J_j A_j‖`. The right side only controls `C_j` on the range of `J_j`, not on all of `ℂ^{n_j}`. A Parseval frame may contain a zero vector with any label:

```lean
/-- A zero frame vector costs nothing, so its label is unconstrained. -/
theorem paper_3_2_false :
    ∃ (ψ : Fin 2 → ℂ) (x y : Fin 2 → ℝ), IsParsevalFrame ψ ∧
      frameCost (0 : ℂ →L[ℂ] ℂ) 0 ψ x y = 0 ∧
      ¬ ‖x‖ ≤ ‖(0 : ℂ →L[ℂ] ℂ)‖ + Real.sqrt (frameCost (0 : ℂ →L[ℂ] ℂ) 0 ψ x y)
```

Letting such labels grow with `j` makes `C = ⊕ C_j` unbounded, although the frames are still near-optimal. So the construction of `M₀` fails as written.

**Repair (the theorem survives).** Replace each label `x_ν` by its nearest point in `[−‖A_j‖, ‖A_j‖]`, and likewise for `y_ν`. Since `A_j` is self-adjoint this does not increase any term of (1.2). The paper uses this very argument in Step 1 of Proposition 5.1. Then `‖C_j‖ ≤ ‖A_j‖` holds outright, which also gives compactness of `M₀` directly.

```lean
/-- Labels may be taken in the numerical range bounds. **Not in the paper; needed to repair
(3.2)**, and also used in Step 1 of Proposition 5.1. -/
theorem exists_clipped_labels [CompleteSpace H] (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) :
    ∃ x' y' : Fin n → ℝ, (∀ ν, |x' ν| ≤ ‖A‖) ∧ (∀ ν, |y' ν| ≤ ‖B‖) ∧
      frameCost A B ψ x' y' ≤ frameCost A B ψ x y
```

```lean
/-- Repaired (3.1)–(3.2): near-optimal data **with** `‖C‖ ≤ ‖A‖`, `‖D‖ ≤ ‖B‖`.
From `exists_clipped_labels` and `exists_intertwiner_of_frame`. -/
theorem exists_near_optimal_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (C D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      IsSelfAdjoint C ∧ IsSelfAdjoint D ∧ Commute C D ∧ ‖C‖ ≤ ‖A‖ ∧ ‖D‖ ≤ ‖B‖ ∧
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
        hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        ≤ ENNReal.ofReal (frameError A B + δ)
```

I found no other error in my reading of §§2–6.

## 2. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| `‖·‖₂²`, `‖·‖₁` | `ℝ≥0∞`-valued suprema over finite orthonormal families | Not found in Mathlib; basis-free, and `∞` matches the paper's convention |
| `d(A,B)` | real `sInf`, summed via `ENNReal.ofReal` | Finite-dimensional blocks always have a frame |
| `⊕ⱼ` | `lp H 2` and `lp.mapCLM` | Already in Mathlib |
| `H ⊕ K` | `WithLp 2 (G × K)` | Hilbert space direct sum |
| `inf_{S,M}` | `⨅` over a structure `Dilation G` | Quantifies over `K : Type` |
| Joint spectral measure (Lemma 2.1) | **avoided**: partition of unity `∑ Pₖ² = 1` by continuous functional calculus of `C + iD` | No spectral measure found in Mathlib |
| Function `f` (§5) | `smoothTransition (Im z − 1/2)` | Explicit, smooth, correct support |
| Inner product | paper `⟨u,ψ⟩` = Mathlib `⟪ψ,u⟫` | Opposite linearity conventions |

## 3. Key definitions

The code blocks here and in §5 omit the surrounding `variable` lines, which the Lean file has.

```lean
/-- Squared Hilbert–Schmidt norm, `∞` if not Hilbert–Schmidt. Basis free. -/
def hsNormSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2
```

```lean
/-- Trace norm, `∞` if not trace class. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ
```

```lean
def IsParsevalFrame {ι : Type*} [Fintype ι] (ψ : ι → H) : Prop :=
  ∀ u : H, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2
```

```lean
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)
```

```lean
def frameCosts (A B : H →L[ℂ] H) : Set ℝ :=
  {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧ r = frameCost A B ψ x y}
```

```lean
/-- `d(A,B)`. Only meaningful when `H` is finite-dimensional. -/
def frameError (A B : H →L[ℂ] H) : ℝ := sInf (frameCosts A B)
```

```lean
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (C : ℝ) (hT : ∀ j, ‖T j‖ ≤ C) : lp H 2 →L[ℂ] lp H 2 :=
  lp.mapCLM 2 T (K := max C 0) (le_max_right _ _) fun j => (hT j).trans (le_max_left _ _)
```

```lean
/-- `T ⊕ S` on the Hilbert direct sum. -/
def prodOp {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : G →L[ℂ] G) (S : K →L[ℂ] K) :
    WithLp 2 (G × K) →L[ℂ] WithLp 2 (G × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ G K).symm.toContinuousLinearMap ∘L
    T.prodMap S ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ G K).toContinuousLinearMap
```

```lean
/-- `[T*, T]`. -/
def selfComm {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : G →L[ℂ] G) : G →L[ℂ] G := adjoint T ∘L T - T ∘L adjoint T
```

```lean
/-- A choice of `K`, `S`, normal `M`, packaged so that it can be quantified over. -/
structure Dilation (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] where
  K : Type
  [normed : NormedAddCommGroup K]
  [inner : InnerProductSpace ℂ K]
  [complete : CompleteSpace K]
  S : K →L[ℂ] K
  M : WithLp 2 (G × K) →L[ℂ] WithLp 2 (G × K)
  normal : IsStarNormal M
```

```lean
/-- `‖T ⊕ S - M‖₂²` -/
def Dilation.err (T : G →L[ℂ] G) (X : Dilation G) : ℝ≥0∞ := hsNormSq (prodOp T X.S - X.M)
```

```lean
/-- `inf_{S,M} ‖T ⊕ S - M‖₂²` -/
def dilationError (T : G →L[ℂ] G) : ℝ≥0∞ := ⨅ X : Dilation G, X.err T
```

```lean
def blockOp (A B : ∀ j, H j →L[ℂ] H j) (j : ℕ) : H j →L[ℂ] H j := A j + Complex.I • B j
```

```lean
def totalError (A B : ∀ j, H j →L[ℂ] H j) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (frameError (A j) (B j))
```

## 4. Dependency graph

- **Theorem 1.1(a), lower bound:** resolution lemma + partition of unity → Lemma 2.1(i) → `lower_bound`
- **Theorem 1.1(a), upper bound:** label clipping + Lemma 2.1(ii) → near-optimal data; together with `dilation_of_intertwiner` → `upper_construction`
- **Proposition 5.1:** loop geometry + cycle inequality → Lemma 4.2; this, Lemma 4.1 and Fourier decay of `f` → `prop_5_1`
- **Theorem 1.1(b):** `lower_bound` + `prop_5_1` + Lemma 4.1 + block compactness and trace norm
- Everything rests on the Hilbert–Schmidt and trace norm API (§0 of the Lean file)

## 5. Intermediate results and how to prove them

### §2, Lemma 2.1

```lean
/-- The "special case" of Lemma 2.1(i), stated for any resolution `∑ Tₖ* Tₖ = 1`. -/
theorem frameError_le_of_resolution {κ : Type*} [Fintype κ]
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (T : κ → H →L[ℂ] K) (hT : ∀ u, ∑ k, ‖T k u‖ ^ 2 = ‖u‖ ^ 2) (x y : κ → ℝ) :
    ENNReal.ofReal (frameError A B) ≤
      ∑ k, (hsNormSq (T k ∘L (A - (x k : ℂ) • 1)) + hsNormSq (T k ∘L (B - (y k : ℂ) • 1)))
```

Take `ψ_{k,l} = Tₖ* v_{k,l}`, with `v_{k,l}` an orthonormal basis of the range of `Tₖ`. This is the paper's special case, with `Tₖ = Eₖ J`.

```lean
/-- Replaces the joint spectral measure: `Pₖ = φₖ(C + iD)`, with `φₖ²` a product of tent
functions on a δ-grid. -/
theorem exists_partition_of_unity (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : Fin n → K →L[ℂ] K) (x y : Fin n → ℝ),
      (∀ k, IsSelfAdjoint (P k) ∧ Commute (P k) C ∧ Commute (P k) D) ∧
      (∑ k, P k * P k = 1) ∧
      (∀ u, ∑ k, ‖P k ((C - (x k : ℂ) • 1) u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ u, ∑ k, ‖P k ((D - (y k : ℂ) • 1) u)‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2)
```

Take `Pₖ = √(tent(C) · tent(D))` on a δ-grid covering the spectra.

```lean
/-- Lemma 2.1(i). -/
theorem frameError_le_intertwiner (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C)
    (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
```

Set `Tₖ = Pₖ J` and write `Pₖ J (A − xₖ) = Pₖ (JA − CJ) + Pₖ (C − xₖ) J`. Minkowski gives `(‖CJ−JA‖₂ + δ√(dim H))²` plus the same for `B`. Let `δ → 0`.

```lean
/-- Lemma 2.1(ii). -/
theorem exists_intertwiner_of_frame (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {n : ℕ} (ψ : Fin n → H) (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    ∃ (J : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (C D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      (∀ u ν, J u ν = ⟪ψ ν, u⟫_ℂ) ∧
      (∀ v ν, C v ν = x ν * v ν) ∧ (∀ v ν, D v ν = y ν * v ν) ∧
      hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
        hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y)
```

### §3, Theorem 1.1(a)

```lean
/-- The compression step of §3, (3.4) and "the additional properties", with no blocks. -/
theorem dilation_of_intertwiner (T : G →L[ℂ] G) {K₀ : Type} [NormedAddCommGroup K₀]
    [InnerProductSpace ℂ K₀] [CompleteSpace K₀] (J : G →ₗᵢ[ℂ] K₀) (M₀ : K₀ →L[ℂ] K₀)
    (hM : IsStarNormal M₀) :
    let F := M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T
    let F' := adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T
    ∃ X : Dilation G, X.err T ≤ hsNormSq F + hsNormSq F' ∧
      (hsNormSq F ≠ ∞ → hsNormSq F' ≠ ∞ → traceNorm (selfComm X.S) ≠ ∞) ∧
      (IsCompactOperator M₀ → IsCompactOperator X.S ∧ IsCompactOperator X.M) ∧
      (TopologicalSpace.SeparableSpace K₀ → TopologicalSpace.SeparableSpace X.K)
```

```lean
/-- Theorem 1.1(a), lower bound. -/
theorem lower_bound (X : Dilation (lp H 2)) :
    totalError A B ≤ X.err (blockDiag (blockOp A B) C hT)
```

Apply Lemma 2.1(i) with `K = H ⊕ K`, `J_j` the block inclusion, and `C = Re M`, `D = Im M`. Then use `tsum_hsNormSq_comp_le` and `hsNormSq_re_add_im`.

```lean
/-- Theorem 1.1(a), the construction of §3 (frames with clipped labels). -/
theorem upper_construction (hfin : totalError A B ≠ ∞) (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
    ∃ X : Dilation (lp H 2), TopologicalSpace.SeparableSpace X.K ∧
      X.err (blockDiag (blockOp A B) C hT) ≤ 2 * totalError A B + δ ∧
      traceNorm (selfComm X.S) ≠ ∞ ∧
      (IsCompactOperator (blockDiag (blockOp A B) C hT) →
        IsCompactOperator X.S ∧ IsCompactOperator X.M)
```

Choose data from `exists_near_optimal_intertwiner` with `δⱼ` summing to at most `δ/2`. Form `J` and `M₀` with `lp.mapCLM`, apply `hsNormSq_mapCLM`, then `dilation_of_intertwiner`. The `F ± iG` estimate uses `hsNormSq_parallelogram`.

```lean
/-- (1.4) -/
theorem theorem_1_1a :
    totalError A B ≤ dilationError (blockDiag (blockOp A B) C hT) ∧
    dilationError (blockDiag (blockOp A B) C hT) ≤ 2 * totalError A B
```

```lean
/-- "In particular ..., in that case S can be chosen almost normal, and compact if T is." -/
theorem theorem_1_1a_iff :
    ((∃ X : Dilation (lp H 2), X.err (blockDiag (blockOp A B) C hT) ≠ ∞) ↔ totalError A B ≠ ∞) ∧
    (totalError A B ≠ ∞ → ∃ X : Dilation (lp H 2),
      X.err (blockDiag (blockOp A B) C hT) ≠ ∞ ∧ traceNorm (selfComm X.S) ≠ ∞ ∧
      (IsCompactOperator (blockDiag (blockOp A B) C hT) →
        IsCompactOperator X.S ∧ IsCompactOperator X.M))
```

### §4, signed shifts

```lean
/-- the sign `s(p,q)` -/
def sgn (z : Torus m) : ℂ := if z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 4 * m then -1 else 1
```

```lean
/-- Vertices of the loop `γ_r` in cyclic order, side length `n = 2r+1`. -/
def loopVertex (r : ℕ) (k : ZMod (4 * (2 * r + 1))) : Torus m :=
  let n : ℤ := 2 * r + 1
  let t : ℤ := k.val
  let p : ℤ × ℤ :=
    if t < n then (-r + t, -r)
    else if t < 2 * n then (r + 1, -r + (t - n))
    else if t < 3 * n then (r + 1 - (t - 2 * n), r + 1)
    else (-r, r + 1 - (t - 3 * n))
  (p.1, p.2)
```

```lean
/-- Lemma 4.1 -/
theorem hsNormSq_comm_UV : hsNormSq (shiftU m * shiftV m - shiftV m * shiftU m) = 8
```

```lean
theorem traceNorm_comm_AB : traceNorm (opA m * opB m - opB m * opA m) ≤ 4
```

```lean
/-- Twisted Poincaré inequality on a cycle; the heart of Lemma 4.2, independent of the torus. -/
theorem cycle_poincare (ℓ : ℕ) [NeZero ℓ] (θ v : ZMod ℓ → ℂ) (hθ : ∀ k, ‖θ k‖ = 1)
    (hprod : ∏ k, θ k = -1) :
    4 / (ℓ : ℝ) ^ 2 * ∑ k, ‖v k‖ ^ 2 ≤ ∑ k, ‖v k - θ k * v (k - 1)‖ ^ 2
```

```lean
/-- The holonomy of each loop is `-1`. -/
theorem prod_phase_loop (r : ℕ) (hr : r < m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ∏ k, phase m ζ η (loopVertex m r (k - 1)) (loopVertex m r k) = -1
```

```lean
/-- Lemma 4.2 -/
theorem weight_le_shift_defect (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HT m) :
    ∑ z, weight m z * ‖u z‖ ^ 2 ≤
      ‖shiftU m u - ζ • u‖ ^ 2 + ‖shiftV m u - η • u‖ ^ 2
```

Lemma 4.2 is split into the abstract cycle inequality (`Rˡ = −1`, telescoping) and the torus bookkeeping: loop injectivity, holonomy `−1`, and reindexing the sum over edges. `ZMod` casts make the bookkeeping the fiddly part.

### §5, logarithmic growth

```lean
theorem summable_mul_bumpCoeff : Summable fun k : ℤ => |(k : ℝ)| * ‖bumpCoeff k‖
```

Integrate by parts three times with `fourierCoeffOn_of_hasDerivAt`, giving `‖c_k‖ = O(|k|⁻³)`.

```lean
/-- Step 1: a test operator bounds the frame error from below. -/
theorem trace_le_frameError (A B Y : H →L[ℂ] H)
    (hY : ∀ (u : H) (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x : ℂ) • u‖ ^ 2 + ‖B u - (y : ℂ) • u‖ ^ 2) :
    (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B
```

```lean
/-- Step 1: scalar inequality transported by the functional calculus. -/
theorem norm_sub_cfc_bump_le (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζim : 0 ≤ ζ.im) (v : H) :
    ‖U (cfc bump U v) - ζ • cfc bump U v‖ ≤
      4 * ‖(2 : ℂ)⁻¹ • (U + adjoint U) v - (ζ.re : ℂ) • v‖
```

```lean
/-- Step 2 -/
theorem hsNormSq_comm_bump (X R : H →L[ℂ] H) (hR : R ∈ unitary (H →L[ℂ] H)) :
    hsNormSq (X * cfc bump R - cfc bump R * X) ≤
      ENNReal.ofReal (Nf ^ 2) * hsNormSq (X * R - R * X)
```

```lean
theorem testY_le (u : HT m) (x y : ℝ) :
    (⟪u, testY m u⟫_ℂ).re ≤
      ‖opA m u - (x : ℂ) • u‖ ^ 2 + ‖opB m u - (y : ℂ) • u‖ ^ 2
```

```lean
/-- Step 3 -/
theorem diag_lower_bound : ∃ m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ z : Torus m,
    g0 ^ 2 / 4 ≤ ‖adjoint (opF m) (EuclideanSpace.single z 1)‖ ^ 2
```

```lean
/-- Proposition 5.1 -/
theorem prop_5_1 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    c * Real.log (8 * m) - C₀ ≤ frameError (opA m) (opB m)
```

Note that `Tr(F* W F) = ∑_z w(z) ‖F* e_z‖²`. Then combine with `log_le_sum_weight`.

### §6, the example (assembly already proved)

```lean
theorem isCompactOperator_blockDiag_iff (T : ∀ j, H j →L[ℂ] H j) (C : ℝ) (hT : ∀ j, ‖T j‖ ≤ C) :
    IsCompactOperator (blockDiag T C hT) ↔
      Filter.Tendsto (fun j => ‖T j‖) Filter.atTop (nhds 0)
```

```lean
theorem traceNorm_selfComm_blockDiag_le (A B : ∀ j, H j →L[ℂ] H j)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
    (C : ℝ) (hT : ∀ j, ‖blockOp A B j‖ ≤ C) :
    traceNorm (selfComm (blockDiag (blockOp A B) C hT)) ≤
      ∑' j, 2 * traceNorm (A j * B j - B j * A j)
```

```lean
/-- Theorem 1.1(b) -/
theorem theorem_1_1b :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (T : G →L[ℂ] G), IsCompactOperator T ∧ traceNorm (selfComm T) ≠ ∞ ∧
        ∀ X : Dilation G, X.err T = ∞
```

## 6. Order of work

Proposed split of the single file: `Ideals`, `Frames`, `Intertwiner`, `Dilation`, `Torus`, `Growth`, `Main`. Line counts are rough guesses.

| Stage | Content | Lines | Risk |
|---|---|---|---|
| 1 | HS and trace norm API, including the finite-dimensional SVD | 350–500 | Medium: everything depends on it |
| 2 | Frames, clipping, Lemma 2.1 | 250–350 | Medium: functional calculus of `C + iD` |
| 3 | `dilation_of_intertwiner`, both halves of (a), block lemmas | 350–500 | High: subtypes, adjoints and `lp`/`WithLp` coercions |
| 4 | Torus, Lemmas 4.1 and 4.2 | 250–350 | Medium: `ZMod` arithmetic |
| 5 | Fourier decay, Proposition 5.1 | 250–400 | Medium: matching `cfc` with the Fourier series |

Stages 4–5 are independent of 2–3 and can run in parallel. Start with stage 1. Within stage 3, do `dilation_of_intertwiner` first, as its statement is the one most likely to need adjusting.

## 7. Caveats

- The `sorry`'d statements were reviewed by hand but may still need extra hypotheses or changed forms once proved.
- The numerical check covered only the torus part: the norms in Lemma 4.1 (`m ≤ 3`), and loop disjointness, holonomy and (4.3) (`m ≤ 6`), using a Python transcription of the definitions.
- `Dilation` allows non-separable `K`. This only strengthens the lower bound, and `upper_construction` asserts a separable `K`.
- Example 6.1 is not part of Theorem 1.1 and is omitted.
