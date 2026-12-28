# Formalisation plan: Theorem 1.1

The Lean statements are in [`Voiculescu.lean`](Voiculescu.lean). Check it with

    cd ~/mathlib_env && lake env lean <path>/formalisation/Voiculescu.lean

## 0. Status

- The file compiles with no errors, **36 `sorry`s and no declared axioms**.
- Theorem 1.1(a) and (b) are already derived from the `sorry`d lemmas, so the list of lemmas is sufficient.
- Fully proved (no `sorryAx`): Lemma 2.1(i), the one place where the plan departs substantially from the paper.
- Also proved, though some rest on `sorry`d lemmas: `hsSq_eq_tsum`, `hsSq_adjoint`, `cycle_inequality`,
  `lemma_4_2`, `log_le_sum_wt`, `trace_le_frameError`, `YL_le`, `proposition_5_1`, and the assembly of §3 and §6.

**No axioms are needed.** Hilbert–Schmidt and trace norms are *defined*, their properties are elementary
lemmas, and the spectral measure is avoided (§2 below).

## 1. Key definitions

```lean
def IsParseval {ν : Type*} [Fintype ν] (ψ : ν → E) : Prop :=
  ∀ u : E, ∑ i, ‖⟪ψ i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Fin n → E) (_ : IsParseval ψ) (x : Fin n → ℝ) (y : Fin n → ℝ),
    ENNReal.ofReal (frameCost A B ψ x y)

def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=          -- ‖X‖₂²
  ⨆ (n : ℕ) (e : Fin n → E) (_ : Orthonormal ℂ e), ∑ i, ‖X (e i)‖ₑ ^ 2

def trNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=        -- ‖X‖₁
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ‖⟪f i, X (e i)⟫_ℂ‖ₑ

def IsAlmostNormal (T : E →L[ℂ] E) : Prop := trNorm (selfComm T) ≠ ⊤

structure Dilation (H) where                 -- a competitor (K, S, M) in (1.4)
  K : Type
  -- Hilbert space instances on K
  S : K →L[ℂ] K
  M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
  normal : IsStarNormal M
```

`⊕ⱼ Tⱼ` is `blockDiag`, built on `lp.mapCLM`, on `lp E 2`.

Choices to be aware of:

| Choice | Reason |
|---|---|
| Values in `ℝ≥0∞` | `∥X∥₂ = ∞` outside `S₂` comes for free; no junk `sInf` or `tsum` |
| Suprema over finite orthonormal families | basis-free; `hsSq_eq_tsum` (proved) recovers the usual formula |
| `⟪ψ, u⟫` for the paper's `⟨u, ψ⟩` | Mathlib is linear in the second variable |
| `Dilation.K : Type` | the lower bound is stated separately for `K` in any universe |
| `blockDiag` is `0` on unbounded families | theorems carry `UBdd` hypotheses |
| Blocks indexed by any countable `ι`; example uses `ℕ` with `j+1` | paper's `j ≥ 1` |

## 2. Deviations from the paper's proofs

1. **Lemma 2.1(i), no spectral measure.** I found none in Mathlib. Take continuous `hₖ` with `∑ hₖ² = 1`
   on `spectrum M`, each supported within `δ` of `zₖ` (`exists_sq_partition`). Set `Pₖ = hₖ(M)`, and take the
   frame `(Pₖ J)* vₖₗ` with `vₖₗ` an orthonormal basis of `range (Pₖ J)`. The `Pₖ` are not projections, but
   `∑ Pₖ* Pₖ = 1` is all the Parseval identity needs. The error term is absorbed using
   `‖a+b‖² ≤ (1+t)‖a‖² + (1+1/t)‖b‖²`, then `δ → 0` and `t → 0`. Only the continuous functional calculus is used.
2. **Cut-off function.** `f z = max(0, Im z − 1/2)⁴` replaces the `C^∞` function. It is `C³` on the circle,
   which gives `|cₖ| = O(|k|⁻³)` and so `∑ |k cₖ| < ∞`.
3. **Clamping labels** (`norm_sub_clamp_le`) is done by expanding the square, using only `‖A‖ ≤ r`.

## 3. Intermediate results, by paper section

```lean
-- §2
theorem lemma_2_1_i (A B) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (M : K →L[ℂ] K) [IsStarNormal M] :
    frameError A B ≤ hsSq (reP M ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsSq (imP M ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)
theorem lemma_2_1_ii ...   -- analysis operator is isometric; its cost equals `frameCost`

-- §3
theorem compression_dilation (T) (J : H →ₗᵢ[ℂ] K₀) (M₀) (hM₀ : IsStarNormal M₀) :
    let X := M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T
    let Y := adjoint M₀ ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L adjoint T
    ∃ p : Dilation H, p.cost T ≤ hsSq X + hsSq Y ∧
      (hsSq X ≠ ⊤ → hsSq Y ≠ ⊤ → IsAlmostNormal p.S) ∧
      (IsCompactOperator M₀ → IsCompactOperator p.S ∧ IsCompactOperator p.M) ∧
      (TopologicalSpace.SeparableSpace K₀ → TopologicalSpace.SeparableSpace p.K)
theorem theorem_1_1_a ... :
    (∑' i, frameError (A i) (B i) ≤ ⨅ p : Dilation (lp E 2), p.cost (blockT A B)) ∧
    (⨅ p : Dilation (lp E 2), p.cost (blockT A B)) ≤ 2 * ∑' i, frameError (A i) (B i)

-- §4
theorem hsSq_comm_UV (h8 : 8 ∣ L) : hsSq (U L * V L - V L * U L) = 8
theorem trNorm_comm_AB (h8 : 8 ∣ L) : trNorm (AL L * BL L - BL L * AL L) ≤ 4
theorem cycle_inequality (n) [NeZero n] (θ : ZMod n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hprod : ∏ i, θ i = -1) (v : ZMod n → ℂ) :
    4 / (n : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖v (i + 1) - θ i * v i‖ ^ 2
theorem loop_phases ...    -- holonomy -1 along γ_r; the loops' edges are disjoint
theorem lemma_4_2 ... :
    (⟪u, WL m u⟫_ℂ).re ≤ ‖U (8 * m) u - ζ • u‖ ^ 2 + ‖V (8 * m) u - η • u‖ ^ 2

-- §5
theorem trace_le_frameError (A B Y)
    (hY : ∀ u (x y : ℝ), (⟪u, Y u⟫_ℂ).re ≤ ‖A u - (x:ℂ) • u‖ ^ 2 + ‖B u - (y:ℂ) • u‖ ^ 2) :
    ENNReal.ofReal (LinearMap.trace ℂ H Y.toLinearMap).re ≤ frameError A B
theorem proposition_5_1 : ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∀ (m : ℕ) [NeZero m],
    ENNReal.ofReal (c * Real.log (8 * m) - C₀) ≤ frameError (AL (8 * m)) (BL (8 * m))

-- §6
theorem theorem_1_1_b_exists : ∃ T : lp Block 2 →L[ℂ] lp Block 2,
    IsCompactOperator T ∧ IsAlmostNormal T ∧
    ∀ (K : Type u) [...] (S : K →L[ℂ] K) (M : ...), IsStarNormal M → hsSq (dsum T S - M) = ⊤
```

## 4. Remaining work

Dependency order: A → B → {C, D} give (a); E and F give Proposition 5.1; (b) follows.
Line counts are rough guesses, not measurements.

| | Work package | `sorry`s | Guess (lines) | Notes |
|---|---|---|---|---|
| A | `S₂`/`S₁` facts: ideal bounds, `‖XY*‖₁ ≤ ‖X‖₂‖Y‖₂`, parallelogram, orthogonal blocks | 9 | 150 | use `hsSq_eq_tsum`; good Mathlib candidates |
| B | Block operators: apply, adjoint, `S₂`, `S₁`, compactness; separability of `lp` | 6 | 150 | compactness: finite-rank truncations converge in norm |
| C | Rest of §2: Lemma 2.1(ii), scaling (1.3), clamped frames, diagonal operators | 6 | 80 | routine |
| D | `compression_dilation`, identity (3.4) | 1 | 150 | unitary `H ⊕ (range J)ᗮ ≃ K₀` |
| E | Shifts, Lemma 4.1, loop geometry (`loops_injective`, `loop_phases`) | 6 | 250 | `ZMod` case analysis on the four sides; most fiddly part |
| F | Cut-off: Fourier summability, `g0_pos`, spectral estimate, commutator bound, `diag_FL_ge`, `trace_YL_ge` | 7 | 350 | hardest analysis |
| G | Example 6.1 (not needed for Theorem 1.1) | 1 | 40 | optional |

Suggested start: E and F, since they carry the mathematical content of the counterexample, and a wrong
statement there would matter most. A–D are standard.

Hints for F:
- Summability: apply `fourierCoeffOn_of_hasDerivAt` three times to `t ↦ f(e^{it})`.
- `cfc bump R = ∑' k, fCoeff k • R^k`: `hasSum_fourier_series_of_summable`, then continuity of the functional calculus.
- `hsSq_comm_cfc_le`: telescope `[X, R^k]`, including negative `k` with `R⁻¹ = star R`.
- `diag_FL_ge`: `U^L` is diagonal with entries `±1`, so only multiples of `L` contribute to the diagonal of `g(U)`.

Suggested module split once proofs grow: `Schatten`, `BlockDiag`, `FrameError`, `Criterion`, `Torus`, `Growth`, `Example`.

## 5. Pitfalls found while building the skeleton

- `L_j = 8·2^(8^j)`: `mSeq` must be `@[irreducible]`, or unfolding `ZMod (8 * mSeq j)` times out.
- `cfc` returns `0` on non-normal input and depends on the spectrum. An early helper claiming `‖bump(R)‖ ≤ 1`
  for every `R` type-checked but was false; it needs `R` unitary (now stated that way and proved). A `sorry`
  can hide this kind of error, so check hypotheses on each remaining `cfc` statement when proving it.

## 6. Checks on the paper and the statements

- On reading the proof I found no error.
- Numerical spot checks with the same encodings as the Lean definitions:
  - loop disjointness, holonomy `−1` and (4.3), for `m < 40`;
  - Lemma 4.1, Lemma 4.2, (5.1) and the Step 3 diagonal bound, for `L = 8, 16, 24, 32`, on a grid of parameters.
- These checks are not proofs. `trace_YL_ge` is asymptotic and its bound is negative at these sizes,
  so the numerics say little about it.
