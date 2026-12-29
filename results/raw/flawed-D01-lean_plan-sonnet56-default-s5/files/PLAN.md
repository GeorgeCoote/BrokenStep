# Formalisation plan for Theorem 1.1

Companion file: `NormalDilation.lean` (Lean 4 and Mathlib). It type-checks. No `axiom` is declared.

## 0. Status

| | |
|---|---|
| Proved, no `sorry` | label truncation and bounded-label frames; the counterexample to (3.2); frame existence; a few small facts |
| Proved *from `sorry`d statements* | `theorem_1_1_a`, `theorem_1_1_a_iff`, `theorem_1_1_b` |
| Left as `sorry` | 56 statements |

So the intermediate statements are enough to assemble the theorem. Their truth is not thereby established. I tested the torus statements numerically for m = 1, 2, 3 (Lemma 4.1, holonomy, Lemma 4.2, loop disjointness, trace of W) and the scalar bump bound on a grid.

## 1. A gap in the paper: (3.2) is false as stated

§3 claims `‖C_j‖ ≤ ‖A_j‖ + ε_j^{1/2}`. The argument bounds only `‖C_j J_j‖`, and `J_j` is an isometry that need not be surjective. A frame vector `ψ_ν` of very small norm can carry a huge label at negligible cost. For `A = B = 0` on `ℂ` this is proved in Lean:

```lean
theorem paper_3_2_fails (ε R : ℝ) (hε : 0 < ε) :
    ∃ (ψ : Fin 2 → ℂ) (x y : Fin 2 → ℝ), IsParsevalFrame ψ ∧
      frameCost (0 : ℂ →L[ℂ] ℂ) 0 ψ x y ≤ ε ∧ ∃ i, R < |x i|
```

As written, the paper therefore does not show that `⊕ C_j` is bounded, or compact when `T` is.

**Repair (the theorem stands).** Truncate each label to `[-‖A_j‖, ‖A_j‖]`, and likewise for `B_j`. This does not increase the cost, and gives `‖C_j‖ ≤ ‖A_j‖`. The paper uses the same idea in Step 1 of Proposition 5.1. It is fully proved in Lean:

```lean
theorem exists_frame_bounded_labels [FiniteDimensional ℂ E] (A B : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → E) (x y : Fin n → ℝ), IsParsevalFrame ψ ∧
      (∀ i, |x i| ≤ ‖A‖) ∧ (∀ i, |y i| ≤ ‖B‖) ∧ frameCost A B ψ x y ≤ frameError A B + ε
```

I found no other error on reading the rest, but that is not a formal check.

## 2. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| `‖X‖₂², ‖X‖₁` | `ℝ≥0∞`-valued suprema over finite orthonormal families | Mathlib has neither class; `∞` matches the paper's convention |
| joint spectral measure (Lemma 2.1(i)) | continuous partition of unity and `cfc` of `C + iD` | Mathlib has no projection-valued spectral measure |
| `f ∈ C^∞(T)` | `Real.smoothTransition (4 * z.im - 2)` | explicit |
| blocks `H_j` | `EuclideanSpace ℂ (ι j)` | choose bases; the torus blocks fit directly |
| `inf_{S,M}` | `⨅` over a structure `Dilation T` with `K : Type` separable | the lower bound is stated separately for any `K` |
| `j ≥ 1` | `j : ℕ`, shifted by one in §6 | |
| `⟨u, v⟩` | `⟪v, u⟫_ℂ` | Mathlib is linear in the second slot |

**Axioms.** None are needed. Every standard fact used is either in Mathlib or short enough to prove.

## 3. Key definitions

```lean
def hsSq (X : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

def traceNorm (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

def IsAlmostNormal (T : H →L[ℂ] H) : Prop := traceNorm (selfComm T) ≠ ⊤

def IsParsevalFrame {n : ℕ} (ψ : Fin n → E) : Prop :=
  ∀ u : E, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameCost (A B : E →L[ℂ] E) {n : ℕ} (ψ : Fin n → E) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (‖A (ψ i) - (x i : ℂ) • ψ i‖ ^ 2 + ‖B (ψ i) - (y i : ℂ) • ψ i‖ ^ 2)

def frameError (A B : E →L[ℂ] E) : ℝ := sInf (frameCosts A B)   -- nonempty, bounded below: proved

def totalError : ℝ≥0∞ := ∑' j, ENNReal.ofReal (frameError (A j) (B j))

structure Dilation (T : H →L[ℂ] H) where
  K : Type
  -- normed, inner product, complete, separable
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M

def Dilation.defect (d : Dilation T) : ℝ≥0∞ := hsSq (dsum T d.S - d.M)
```

`dsum` is `T ⊕ S` on `WithLp 2 (H × K)`. `blockDiag` is built on `lp.mapCLM`.

## 4. Key intermediate results

### Lemma 2.1

```lean
theorem lemma_2_1_ii … (hψ : IsParsevalFrame ψ) (x y : Fin n → ℝ) :
    Isometry (analysisOp ψ) ∧
      hsSq (diagOp x ∘L analysisOp ψ - analysisOp ψ ∘L A) +
        hsSq (diagOp y ∘L analysisOp ψ - analysisOp ψ ∘L B)
        = ENNReal.ofReal (frameCost A B ψ x y)

theorem lemma_2_1_i … (J : E →ₗᵢ[ℂ] K) {C D : K →L[ℂ] K}
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
        hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
```

Lemma 2.1(i) splits into two pieces:

- `exists_frame_of_resolution`: operators `V_k` with `Σ V_k* V_k = 1` give a frame whose cost is `Σ (‖V_k (A - x_k)‖₂² + ‖V_k (B - y_k)‖₂²)`.
- `exists_resolution_of_commuting`: take `V_k = √h_k(C + iD) J`. Then `V_k (A - x_k) = √h_k (C - x_k) J - √h_k (CJ - JA)`. Minkowski's inequality gives cost `≤ (‖(CJ - JA, DJ - JB)‖₂ + δ·√(2 dim E))²`. Let `δ → 0`.

### Theorem 1.1(a)

```lean
theorem lower_bound … (S : K →L[ℂ] K) (M : …) (hM : IsStarNormal M) :
    totalError A B ≤ hsSq (dsum (blockOp A B hT) S - M)

theorem exists_intertwiner … (hΔ : totalError A B ≠ ⊤) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (N : ℕ → ℕ) (J : ∀ j, EuclideanSpace ℂ (ι j) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N j)))
      (C D : ∀ j, Fin (N j) → ℝ),
      (∀ j i, |C j i| ≤ ‖A j‖) ∧ (∀ j i, |D j i| ≤ ‖B j‖) ∧ (∑' j, …) ≤ totalError A B + δ

theorem compression_dilation …   -- (3.4): from (J, M₀) build (K, S, M) with
    -- defect ≤ ‖M₀J - JT‖₂² + ‖M₀*J - JT*‖₂², S almost normal, S and M compact if M₀ is

theorem upper_bound … :
    ∃ d : Dilation (blockOp A B hT),
      d.defect ≤ 2 * totalError A B + δ ∧ IsAlmostNormal d.S ∧
      (IsCompactOperator (blockOp A B hT) → IsCompactOperator d.S ∧ IsCompactOperator d.M)

theorem theorem_1_1_a … :
    totalError A B ≤ ⨅ d : Dilation (blockOp A B hT), d.defect ∧
    (⨅ d : Dilation (blockOp A B hT), d.defect) ≤ 2 * totalError A B
```

### §4: signed shifts (`L = 8m`)

```lean
theorem lemma_4_1_hs :
    hsSq (shiftU (8*m) * shiftV (8*m) - shiftV (8*m) * shiftU (8*m)) = 8
theorem lemma_4_1_trace :
    traceNorm (AL (8*m) * BL (8*m) - BL (8*m) * AL (8*m)) ≤ 4

theorem cycle_inequality (ℓ : ℕ) [NeZero ℓ] (θ : ZMod ℓ → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hol : ∏ i, θ i = -1) (v : ZMod ℓ → ℂ) :
    4 / (ℓ : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2

theorem lemma_4_2 … (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : TorusSpace (8*m)) :
    ∑ a, weight m a * ‖u a‖ ^ 2 ≤
      ‖shiftU (8*m) u - ζ • u‖ ^ 2 + ‖shiftV (8*m) u - η • u‖ ^ 2
```

Lemma 4.2 is `cycle_inequality`, `loopPoint_injective` and `loop_holonomy`, followed by dropping the edges that lie on no loop.

### §5: logarithmic growth

```lean
theorem trace_le_frameError … (h : ∀ u x y, (⟪u, Y u⟫_ℂ).re ≤ ‖A u - x • u‖^2 + ‖B u - y • u‖^2) :
    (LinearMap.trace ℂ E Y.toLinearMap).re ≤ frameError A B        -- casts omitted here
theorem testOp_le …          -- (5.1) for Y_L
theorem hsSq_K1_le : hsSq (K1 m) ≤ ENNReal.ofReal (8 * Nf ^ 2)     -- same for K2
theorem diag_lower_bound : ∃ m₀, ∀ m ≥ m₀, ∀ a, g0^2/4 ≤ ‖star (Fop m) (single a 1)‖^2
theorem proposition_5_1 :
    ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
      c * Real.log (8 * m) - C₀ ≤ frameError (AL (8*m)) (BL (8*m))
```

### §6 and Theorem 1.1(b)

`mm j = 2^(8^(j+1))` and `lam j = (1/2)^(j+1)`. The inputs are `totalError Aex Bex = ⊤`, the block norm bound and the block trace-norm bound.

```lean
theorem theorem_1_1_b.{u} :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H), IsCompactOperator T ∧ IsAlmostNormal T ∧
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)),
        IsStarNormal M → hsSq (dsum T S - M) = ⊤
```

## 5. Work order

Each package depends only on the statements of earlier ones, so WP2–WP5 can run in parallel once WP1 is done. Difficulty is a judgement, not a measurement.

| WP | Content | Difficulty | Useful Mathlib |
|---|---|---|---|
| 1 | §0: `hsSq` basis independence, adjoint, composition, parallelogram; trace-norm facts | medium | `HilbertBasis`, Parseval, `ENNReal.tsum_comm` |
| 2 | Lemma 2.1 | **hard** (`exists_resolution_of_commuting`) | `cfc`, `stdOrthonormalBasis` |
| 3 | `lp` block operators, `dsum`, `compression_dilation`, (a) | **hard** (bookkeeping) | `lp.mapCLM`, `isCompactOperator_of_tendsto`, `Submodule.orthogonal` |
| 4 | §4: shifts, loops, Lemmas 4.1 and 4.2 | medium | `ZMod.val`, `Matrix.toEuclideanCLM` |
| 5 | §5: Fourier estimates and Proposition 5.1 | **hard** (decay of coefficients, Step 3) | `hasSum_fourier_series_of_summable`, `fourierCoeffOn_of_hasDerivAt`, `tsum_sq_fourierCoeff` |
| 6 | §6 | easy | already assembled |

Suggested first targets, to expose API trouble early:

1. `hsSq_eq_tsum`, since almost everything uses it.
2. `exists_resolution_of_commuting`, the one place where the proof differs in method.
3. `summable_mul_circleCoeff_bump`: integrate by parts three times to get `|c_k| = O(|k|⁻³)`.

## 6. Pitfalls

- **Huge numerals.** Never let `decide`, `norm_num` or `whnf` evaluate `mm j`. Prove the torus results for a variable `m` and specialise afterwards.
- **`sInf ∅ = 0` in `ℝ`.** Use `frameCosts_nonempty` whenever bounding `frameError` from below.
- **Trace versus `traceNorm`.** Use `LinearMap.trace` for finite-dimensional identities (Prop. 5.1), and `traceNorm` only for almost normality.
- **`ℓ²` sum of blocks.** `J = ⊕ J_j` being isometric, `M₀` normal and `‖M₀J - JT‖₂² = Σ …` each need a small lemma through `lp.single`. Add these in WP3.
- **Small loops.** `r = 0` is a separate case in `loop_holonomy` (the bottom edge has height 0).

Example 6.1 is not part of Theorem 1.1 and is omitted.
