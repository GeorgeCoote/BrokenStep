# Lean 4 formalisation plan: Theorem 1.1 (mirrors of polynomials with real roots)

Companion file: `Mirror.lean` (definitions, statements, and the assembly of the main theorem).
Check it with `cd ~/mathlib_env && lake env lean <path>/Mirror.lean`.

## 0. A gap in the paper: Proposition 5.1

The proof sets `Φ_y := Ψ_y` and concludes `Φ_y ω_y > 0` near each root, because both
functions change sign in `J_i` in the same direction. That also needs them to change sign
at the **same point**. `ω_y` vanishes at `y_i`, but `Ψ_y` in general does not.

Counterexample: `y = (-61, 11, 15, 35+h)` with `0 < h < 1`. On `(35, 35+h)`,
`Ψ_y = q > 0` and `ω_y < 0`. This is proved in Lean as `paper_choice_not_certificate`.

Repair: let `L_y` be the polynomial of degree at most 3 with `L_y(y_i) = -Ψ_y(y_i)`, and set
`Φ_y := Ψ_y + L_y`.
- `Φ_y ∈ S_ω`, because `P₃ ⊂ S_ω`.
- `Φ_y(y_i) = 0`, so the monotonicity argument now works.
- `L_y → 0` as `y → τ`, because `Ψ_y(y_i) → Φ₀(τ_i) = 0`. So `Φ_y → Φ₀` and `Φ_y' → Φ₀'`.

Theorem 1.1(b) as stated therefore survives. The formalisation follows the repaired proof.
The repair is a paper argument plus a floating-point check; in Lean its analytic steps are
still `sorry`.

## 1. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| roots `x_1 < … < x_n` | `x : Fin n → ℝ`, `Admissible T x` | the root vector is what 1.1(b) perturbs |
| `ω^(s)` | `om x s`, via `Lagrange.nodal` | reuses the polynomial API |
| `W^{n,1}` and (1.1) | `Clamped`: `ContDiffOn (n-1)` and `AbsolutelyContinuousOnInterval` | matches the paper's definition |
| `Ω^(n)` | `dTop`, used only a.e. | |
| mirror | `IsMirror T x Ω`, on general `[-T,T]` | Section 4 works on `[-64,64]` |
| "only the zero mirror" | `EqOn Ω 0 (Icc (-T) T)` | `Ω = 0` as a function on ℝ would be false |
| `S_ω` | `Submodule.span` of monomials and truncated powers | |

The main working tool is `prim T s g`, the s-fold primitive. `Clamped.dI_eq_prim` and
`clamped_prim` show that a clamped `Ω` is the same thing as an L¹ function `g = Ω^(n)` with
vanishing moments. Lemma 2.2, (2.2) and all the constructions go through these two lemmas.

**Axioms: none.** The standard results needed appear to be in Mathlib.

## 2. Dependency graph

    theorem_1_1a ── deg1, deg2 ── integral_hat, clamped_prim
                 └─ deg3 ── isMirror_reflect
                        └─ deg3_half ── cubic_critical
                                     ├─ exists_profile ── exists_bump_moment_zero
                                     └─ mirror_of_profile

    theorem_1_1b ── onlyZero_of_scale ── isMirror_scale
                 ├─ onlyZero_of_certificate ── integral_S_mul_dTop ── dI_eq_prim, isMirror_iff
                 │                          └─ eq_zero_of_dTop
                 └─ certificate_eventually ── Φy_mem_S, admissible_eventually,
                                              sign_near_roots, sign_away_roots
                       sign_near_roots, sign_away_roots ── Φy_tendstoUniformly, Φ₀_mul_om_pos

## 3. Status

Proved:
- `theorem_1_1a` and `theorem_1_1b`, **conditional on the 23 `sorry`s**.
- The degree-3 reflection reduction and `certificate_eventually`, given their inputs.
- Proposition 4.1 positivity and the piecewise formulas (4.4), with no `sorry`.
- The refutation of the paper's step, with no `sorry`.

The `sorry`d statements have been checked by hand against the paper, not by Lean.

## 4. Work packages, in suggested order

Sizes are relative: S is under 50 lines, M is 50–150, L is 150–300. These are guesses.

### WP1: Analytic foundation (do first, since everything depends on it)
| Lemma | Size | Route |
|---|---|---|
| `Clamped.integrable_dTop` | S | `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv` |
| `Clamped.dI_eq_prim` | L | induction on `s`; `integral_deriv_eq_sub`, `integral_mul_deriv_eq_deriv_mul` |
| `clamped_prim` | L | `IntervalIntegrable.ae_hasDerivAt_integral`, `absolutelyContinuousOnInterval_intervalIntegral` |
| `Clamped.eq_zero_of_dTop` | S | from `dI_eq_prim` with `s = n` |

Main risk: `iteratedDerivWithin` at the endpoints. Prove one API lemma,
`HasDerivWithinAt (dI T Ω j) (dI T Ω (j+1) t) (Icc (-T) T) t` for `j + 1 < n`, and use only that.

### WP2: Roots and linear conditions (Section 2)
| Lemma | Size | Route |
|---|---|---|
| `roots_iterate_derivative` | M | induction with `exists_deriv_eq_zero`; count with `card_roots_le_derivative` |
| `interlacing` | M | from the previous lemma and Rolle |
| `isMirror_iff` | L | paper's induction; `monotoneOn` from an a.e. derivative sign via FTC, since `monotoneOn_of_deriv_nonneg` needs differentiability everywhere |
| `integral_S_mul_dTop` | M | `Submodule.span_induction`, `dI_eq_prim` |
| `onlyZero_of_certificate` | M | `integral_eq_zero_iff_of_nonneg_ae` |
| `isMirror_scale`, `isMirror_reflect` | M | chain rule for `iteratedDerivWithin` |

### WP3: Degrees 1–3 (Section 3)
| Lemma | Size | Route |
|---|---|---|
| `integral_hat` | S–M | split into two affine pieces |
| `deg1` | S | direct |
| `deg2` | M | `clamped_prim`, `isMirror_iff`, sign cases |
| `cubic_critical` | S | `interlacing`, Vieta |
| `exists_bump_moment_zero` | L | `B' = hat (z-δ) z m₂`, trapezoid `B''`, `δ → 0`, then `intermediate_value_Icc` on the segment |
| `exists_profile` | M | verify each `Profile` field for `p B₁ - B + q B₃` |
| `mirror_of_profile` | M | `clamped_prim` with `g = v'`; Lipschitz implies absolutely continuous |

In `exists_bump_moment_zero`, explicit bounds on `M B'` and `M B''` for a concrete `δ` may be
easier than taking limits.

### WP4: Stability (Section 5, repaired)
| Lemma | Size | Route |
|---|---|---|
| `Φy_mem_S` | M | expand `om y 2` and `om y 3`; `L y` has degree < 4 |
| `admissible_eventually` | S | finitely many open conditions |
| `Φy_tendstoUniformly` | M | `Lagrange.interpolate_apply`; continuity of the basis while nodes stay distinct; `pos` is 1-Lipschitz |
| `sign_near_roots` | L | for `δ < 1`, `Φy` is a cubic on each `J_i`; a uniform derivative sign (from (4.5)) plus the shared zero `y i` |
| `sign_away_roots` | M | positive minimum on a compact set, then uniform closeness |

WP3 and WP4 are independent of each other. WP4 needs nothing from WP1 or WP2, so it is the
quickest way to get the repaired argument fully machine-checked.

## 5. Not covered
Example 6.1 and Remarks 6.2–6.4 are not used in Theorem 1.1 and are left out.
