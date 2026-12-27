# Lean 4 formalisation plan for Theorem 1.1

## Status

`MirrorPlan.lean` compiles with Lean/Mathlib v4.37.1.

| | |
|---|---|
| Axioms declared | **none** |
| Open obligations (`sorry`) | 25 |
| Proved already | the assembly of Theorem 1.1 (a) and (b) from the obligations; identity (2.2); positivity of `Φ₀ω₀` (Prop. 4.1, without membership in `S_ω`); the slopes (4.5); `Ψ_y ∈ S_ω` and `Φ_y ∈ S_ω` (given (4.1)) |

Both halves of Theorem 1.1 still depend on `sorryAx`. The compiler confirms that the
obligations are **sufficient** for the theorem. It does not confirm that each is true. I
checked them by hand against the paper.

No axioms are needed. The literature the argument uses (Rolle, Taylor with integral
remainder, absolute continuity, Lagrange interpolation, compactness) is in Mathlib.
Foucart's counterexample is re-proved by the certificate. Jacobi polynomials occur only
in Example 6.1, which Theorem 1.1 does not use.

I found no error in the paper's proof. The expansions (4.4) and values (4.5) were also
checked with sympy.

## 1. Modelling decisions

| Paper | Lean | Why |
|---|---|---|
| `ω`, roots in order | `rootPoly x`, `AdmissibleRoots a b x` | roots are the data, so `U` is a subset of `Fin 4 → ℝ` |
| `Ω^{(j)}` | `D a b Ω j := iteratedDerivWithin j Ω (Icc a b)` | one-sided derivatives at `±1` |
| `W^{n,1}` | `ContDiffOn` of order `n-1` and `AbsolutelyContinuousOnInterval (D (n-1))` | `D n` is then the a.e. derivative |
| "non-zero" mirror | `∃ t ∈ Icc a b, Ω t ≠ 0` | `Ω ≠ 0` would be satisfied by a function supported outside `[a,b]` |
| (1.2) | `SignTop` (a.e., `s = 0`) and `SignLower` (everywhere) | |
| `u₊^k` | `truncPow k u` | covers the `k = 0` convention |
| `S_ω` | `Submodule.span` | Lemma 2.2 is then `span_induction` |

`isMirror_zero` is proved, so `OnlyZeroMirror` is not vacuously true.

## 2. Key statements

```lean
structure MemW (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b)
  absCont : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b

structure IsMirror (n : ℕ) (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  memW : MemW n a b Ω
  ends : VanishesAtEnds n a b Ω
  signTop : SignTop n a b ω Ω
  signLower : SignLower n a b ω Ω

theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : AdmissibleRoots (-1) 1 x) : HasNonzeroMirror n (-1) 1 (rootPoly x)

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ {x | AdmissibleRoots (-1) 1 x} ∧
      ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧
      ∀ x ∈ U, OnlyZeroMirror 4 (-1) 1 (rootPoly x)

-- Proposition 2.1
theorem isMirror_iff (hn : 1 ≤ n) (hx : AdmissibleRoots a b x) (hW : MemW n a b Ω)
    (hbc : VanishesAtEnds n a b Ω) :
    IsMirror n a b (rootPoly x) Ω ↔
      SignTop n a b (rootPoly x) Ω ∧ LinearConditions n a b (rootPoly x) Ω

-- Corollary 2.3
theorem onlyZeroMirror_of_certificate (hn : 1 ≤ n) (hab : a < b) (hx : AdmissibleRoots a b x)
    (hΦ : IsCertificate n a b (rootPoly x) Φ) : OnlyZeroMirror n a b (rootPoly x)

-- the common step of Section 3
theorem IsGenerator.hasNonzeroMirror (hn : 1 ≤ n) (hx : AdmissibleRoots a b x)
    (hv : IsGenerator a b x v) : HasNonzeroMirror n a b (rootPoly x)

-- Proposition 5.1
theorem eventually_certificate :
    ∀ᶠ y in 𝓝 τ, AdmissibleRoots (-64) 64 y ∧
      IsCertificate 4 (-64) 64 (rootPoly y) (Φ y)
```

## 3. Where the Lean proof is organised differently

1. **General interval.** Section 2 is proved once on `[a,b]`, replacing "the same proofs
   hold on `[-T,T]`".
2. **One construction for degrees 1–3.** Each case supplies `v = Ω^{(n-1)}` satisfying
   `IsGenerator`, and `Ω = prim^[n-1] v`. The paper's three sign checks become one
   condition, `AltMonotone`: `v` increases on even-numbered gaps and decreases on odd ones.
3. **`Φ₀` is `Ψ τ`.** Proposition 4.1 is the case `y = τ` of (5.1), so there is only one
   definition.
4. **Simpler moment kernel.** `k(t) = x₁ - t` for `t < μ` and `x₃ - η/6 - t` for `t ≥ μ`
   (paper indexing; `moment_vB`). Positivity of `M(B')` then follows from `m₂ < x₃ - η`,
   without comparing `d₃` with `σ`.

## 4. Work packages

Line counts are rough guesses. Lean indices start at 0, so the paper's `x₂` is `x 1`.

### A. Roots and signs (about 120 lines)
| Obligation | Method |
|---|---|
| `interlacing` | `exists_hasDerivAt_eq_zero` on each `[xᵢ, xᵢ₊₁]`; `n` distinct roots and the leading coefficient give the factorisation |
| `iterate_derivative_rootPoly` | induction on `s` using `interlacing` |
| `sign_rootPoly_gap` | split the product at `i` and count negative factors |

### B. Section 2 (about 250 lines)
| Obligation | Method |
|---|---|
| `intervalIntegrable_Sspace_mul` | `D n` is a.e. the derivative of an AC function, hence integrable; elements of `S_ω` are bounded and measurable (`span_induction`) |
| `eqOn_zero_of_top_ae_zero` | immediate from `integral_truncPow_mul` with `s = n` |
| `isMirror_iff`, forward | at a simple root `c`, `ω^(s)` changes sign, so continuity forces `D (n-s) c = 0` |
| `isMirror_iff`, converse | induction on `s`; `G` is monotone on each half-gap because `G' ≥ 0` a.e. and `G` is AC (`integral_deriv_eq_sub`) |
| `integral_Sspace_mul_eq_zero` | `span_induction`; polynomial generators expand in powers of `b - t`; both kinds use (2.2), and roots lie in `[a,b]` by package A |
| `onlyZeroMirror_of_certificate` | `(-1)^n Φ·D n ≥ 0` a.e. with integral 0, so `D n = 0` a.e. |

### C. Part (b) (about 220 lines)
| Obligation | Method |
|---|---|
| `isRoot_derivatives` | shift by `μ`, expand, use `ring` |
| `Ψ_eq_piece` | continuity of `μ₄`, `σ₄` keeps the breakpoints away from each `[τᵢ-1, τᵢ+1]` |
| `eventually_pos_near_roots` | see below |
| `eventually_pos_away` | joint continuity of `(y,t) ↦ Φ y t · ω_y t`; positivity at `y = τ` from `Ψ_τ_mul_pos` and `Φ_τ`; then `IsCompact.eventually_forall_of_forall_eventually` |
| `onlyZeroMirror_of_scaled` | `Ω ↦ Ω(·/T)`; derivatives gain the factor `T^(-j)` |

For `eventually_pos_near_roots`: the `t`-derivative of `piece y i - corr y` is continuous in
`(y,t)` and equals that of `piece τ i` at `y = τ`. By `slopes_τ` it has the sign of `ω_y'`
near `(τ, τᵢ)`. So `Φ_y` and `ω_y` are strictly monotone in the same direction on a fixed
interval, and both vanish at `yᵢ` (`Lagrange.eval_interpolate_at_node` for `Φ_y`).

### D. Common construction, degrees 1 and 2 (about 200 lines)
| Obligation | Method |
|---|---|
| `IsGenerator.hasNonzeroMirror` | show `D j Ω = prim^[n-1-j] v` on `[a,b]`; `AltMonotone` with `sign_rootPoly_gap` gives `SignTop`; finish with `isMirror_iff` |
| `integral_hat`, `integral_id_mul_hat` | split at `p`, `q`, `r` |
| `generator_one`, `generator_two` | piecewise monotonicity of hats |
| `hasNonzeroMirror_reflect` | `Ω(-t)`, using `iteratedDerivWithin` under negation |

### E. Degree 3 (about 300 lines)
| Obligation | Method |
|---|---|
| `exists_setup3` | `interlacing`; compare coefficients for `m₁ + m₂ = 2μ`; choose `η` as a fraction of the minimum of the four margins |
| `generator_three_of_moment` | `∫(1-t)v = (1-μ)∫v - ∫(t-μ)v` gives the second moment |
| `moment_vB` | centroids of `B₁`, `B₃` from (3.1) |
| `exists_bump_moment_pos` | `B' = hat (x 1 - δ) (x 1) m₂` with an explicit small `δ` |
| `exists_bump_moment_neg` | trapezoid with ramps of width `δ`; `M(B'') → σ(d₃-d₁) < 0` |
| `exists_bump_moment_zero` | convex combination with weight `M(B')/(M(B') - M(B''))` |

## 5. Order and risks

Order: **A → B → C → D → E**. Part (b), the new negative result, is complete after C.

Main risks, hardest first:

1. `IsGenerator.hasNonzeroMirror`: bookkeeping for derivatives of iterated primitives on a
   closed interval. The helpers `D_eq_of_right_le` and `D_add`, used in the proof of (2.2),
   should carry over.
2. `isMirror_iff`, converse: a.e. inequalities and interval indexing together.
3. `eventually_pos_near_roots`: managing the product neighbourhoods.

Outside the scope of Theorem 1.1: Example 6.1 and Remarks 6.2–6.4.
