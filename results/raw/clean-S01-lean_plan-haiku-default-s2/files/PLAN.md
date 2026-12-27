# Lean 4 / Mathlib plan for Theorem 1.1

Companion file: `Mirror.lean` (compiles with `cd ~/mathlib_env && lake env lean <path>`;
no errors, 27 declarations, all `sorry`). The file contains the definitions and the
statements of all intermediate results. Proofs are not yet written.

## 1. Literature inputs and axioms

**No axioms are needed.** Every external input the proof uses is already in Mathlib:

| Paper input | Mathlib |
|---|---|
| Rolle's theorem, root counting for real polynomials (§2 preamble) | `exists_deriv_eq_zero`, `Polynomial.card_roots_le_derivative` |
| Taylor's formula with integral remainder (Lemma 2.2, eq. (2.2)) | `taylor_integral_remainder_of_absolutelyContinuous` |
| Absolutely continuous functions, FTC (Prop 2.1 converse) | `AbsolutelyContinuousOnInterval`, `integral_deriv_eq_sub` |
| Lagrange interpolation (§5, correction `p_y`) | `Lagrange.interpolate` |
| Monotonicity from derivative sign (§3, §5) | `strictMonoOn_of_deriv_pos` |
| IVT for the degree-3 functional (§3) | `intermediate_value_Icc` |

The cited references are not needed for Theorem 1.1. [2] (Jacobi example), [5] (Szegő),
and [3] (Foucart's counterexample) appear only in Example 6.1 or are replaced by the
paper's own certificate in §4. So the formalisation is self-contained relative to Mathlib.

## 2. Design choices made in the statements

1. **General interval `[-T, T]`.** All definitions take `T`, so Section 5's `I = [-64,64]`
   and the scaling of §1 are stated directly. Theorem 1.1 is `T = 1`.
2. **`W^{n,1}`** is `IsW`: `Ω` is `C^{n-1}` on `[-T,T]` and `Ω^{(n-1)}` is absolutely
   continuous. The `n`-th derivative is `iteratedDerivWithin n Ω (Icc (-T) T)`, which is
   defined a.e. (this is the `Ω^{(n)}` used in (1.2) and in Lemma 2.2).
3. **Mirror** (`IsMirror`) has four fields: `W^{n,1}`, `BdryZero` (1.1), the `s = 0` sign
   condition holding a.e. with respect to Lebesgue measure restricted to `[-T,T]`, and the
   `1 ≤ s ≤ n` conditions holding at every point.
4. **Truncated powers** `tpow c k x = (c-x)_+^k`, with the paper's convention
   `u^0_+ = 1` iff `u > 0` (so `tpow c 0 x = 1` iff `x < c`).
5. **`S_ω`** (`Sgen`) is the linear span of `P_{n-1}` and the `tpow c (s-1)` with `c ∈ (-T,T)`
   a zero of `ω^{(s)}`, `1 ≤ s ≤ n-1` (exactly (2.1)).
6. **Certificate** (`IsCertificate`): `Φ ∈ S_ω` and `{x ∈ [-T,T] | Φ x ω(x) ≤ 0}` is finite.
7. **Non-zero**: `∃ t ∈ [-T,T], Ω t ≠ 0`.
8. **Theorem 1.1(b)**: the set `U` is open in `ℝ^4`, non-empty, contained in the set of
   root vectors, contains `(-61/64, 11/64, 15/64, 35/64)`, and every mirror of every
   `ω` with root vector in `U` vanishes on `[-1,1]`.
9. **Derivatives.** Section 4 uses `deriv Phi0` (the function is smooth near each root);
   `ω`-derivatives are `pderiv` (polynomial derivatives).
10. **Degree-3 test functions.** `B''` is the trapezoid `plateau`, not an indicator. An
   indicator is not Lipschitz and so is not in the admissible class `admB`. (The first draft
   used an indicator and was corrected.)

## 3. Dependency graph and proof strategy

Arrows mean "is used by". Items marked **[hard]** are the expensive ones.

```
roots_pderiv (Rolle counting) ──► interlace ──► prop21 ──► orth_S ──► cor23 ──┐
taylor_moment (Mathlib Taylor) ──────────────────────────► orth_S            │
                                                                              │
hat_integral ──► thmA_deg1, thmA_deg2 ─────────────────────────────────────┐  │
mirror_reflect ──► thmA_deg3 ◄── deg3_v_exists ◄── deg3_ivt ◄── deg3_test_functions
                                  │                                          │
                                  └─ admB_convex                             │
quartic_formula ──► stab_mem ──► prop51 ◄── local_sign, corr_tendsto ◄───────┤
prop41_mem, prop41_pos, prop41_cert, prop41_derivs ───────────────────────────┘
scaling ──► thmB ;  thmA (cases n = 1,2,3) ;  thmB (from prop51 + scaling)
```

### 3.1 Section 2 (linear conditions)

- **`roots_pderiv`.** Induction on `s`. Rolle gives `n-s` zeros in `(-T,T)`, and
  `card_roots_le_derivative` gives no more. Simplicity follows from the count. Medium.
- **`interlace`.** Two zeros of `ω^{(s)}` inside `(c,c')` would produce a zero of
  `ω^{(s+1)}` between them, by Rolle. At least one exists by Rolle. Medium.
- **`prop21`** (forward): if `Ω^{(n-s)}` changes sign at a simple zero `c` of `ω^{(s)}`, then
  `Ω^{(n-s)}(c) = 0`, by continuity. Backward: induction on `s` as in the paper, with
  `G = e (-1)^{n-s-1} Ω^{(n-s-1)}`. The paper's argument checks out: the case split on
  `e = ±1` is needed, and the sign of `G'` is `-e·a` where `a = (-1)^{n-s} Ω^{(n-s)}`.
  Use monotonicity of an absolutely continuous function from a.e. derivative sign. **[hard]**
- **`taylor_moment`.** Apply `taylor_integral_remainder_of_absolutelyContinuous` to
  `g = Ω^{(n-s)}` at base point `-T`, order `s-1`, with `g^{(k)}(-T) = 0` for `k ≤ s-1`
  from (1.1). Bookkeeping of `taylorWithinEval` is the main work. Medium.
- **`orth_S`.** Linearity plus `Submodule.span_induction`. `P_{n-1}` is handled by
  `tpow T (s-1)`, `1 ≤ s ≤ n`, which span polynomials of degree `< n`. Small.
- **`cor23`.** `Φ ω > 0` off a finite set and `Ω^{(n)}` a.e. nonneg after sign flip, so
  `∫ Φ Ω^{(n)} ≥ 0` with equality forcing `Ω^{(n)} = 0` a.e. Then (1.1) gives `Ω = 0`. Small.

### 3.2 Section 3 (degrees 1, 2, 3)

- **`hat_integral`.** Split each integral at `a, b, c`. Small.
- **`thmA_deg1`, `thmA_deg2`.** Verify the sign conditions on each interval. Define
  `Ω` as an integral of `u` (for degree 2, `Ω = ∫_{-1}^x u`), so `Ω' = u` by FTC. Medium
  (bookkeeping only).
- **`mirror_reflect`.** Chain rule for `t ↦ Ω(-t)`: the `k`-th derivative is `(-1)^k Ω^{(k)}(-t)`.
  Signs cancel as in the paper. Small–medium.
- **`admB_convex`.** Convex combinations preserve nonnegativity, Lipschitz, support,
  monotonicity, and non-triviality. Small.
- **`deg3_test_functions`.** Pure computation: `d1`, `d3` from (3.5), the limit
  `M(B'') → σ(d3 - d1)`, and dominated convergence (or direct integration) for `M(B')`.
  Medium–hard. Watch the integrals of `k` piecewise.
- **`deg3_ivt`.** `s ↦ M((1-s)B₁ + sB₂)` is affine, hence continuous. Apply IVT on `[0,1]`
  and use convexity of `admB`. Small.
- **`deg3_v_exists`.** Take `B* ∈ admB` with `M(B*) = 0` and set
  `v = p B1 - B* + q B3`. Check (3.3), (3.4), monotonicity, and `v ≠ 0` (on `(m1,m2)`,
  `v = -B*`). Medium–hard.
- **`thmA_deg3`.** Define `Ω(t) = ∫_{-1}^t (∫_{-1}^s v)ds`, so `Ω' = ∫_{-1}^t v` and
  `Ω'' = v` by FTC twice. This avoids differentiating under the integral. Then apply
  `prop21` and reflection to get WLOG `x2 ≥ µ`. Medium.

### 3.3 Section 4 (certificate in degree four)

- **`prop41_mem`.** `Phi0` is `q4 + 1440 tpow 21 1 - κ tpow (-21) 1 + 249 tpow 0 2`, which
  is in `Sgen` by construction. Need `ω''(±21) = 0`, `ω'''(0) = 0` for `ω0`. Small.
- **`prop41_pos`.** Split `[-64,64]` into `[-64,-21]`, `[-21,0]`, `[0,21]`, `[21,64]`. On
  each piece `tpow` reduces to `if`-free polynomial (`split_ifs`/`simp`), and the identities
  (4.4) are `ring`. Sign arguments use `nlinarith`. The convexity step on `[-21,0]` uses
  `second derivative > 0`, or an explicit `nlinarith` bound. Medium.
- **`prop41_derivs`.** Each root lies in the interior of a polynomial piece, so use
  `Filter.EventuallyEq.deriv_eq` and `HasDerivAt` of polynomials. The `ω0` values are
  `norm_num`. Small.

### 3.4 Section 5 (stability)

- **`quartic_formula`.** Compute `pderiv 2` and `pderiv 3` of `rootPoly y` from the
  elementary symmetric functions. Use `Fin.prod_univ_four`, `ring`, and the identity
  `12σ² = Σ(yᵢ-µ)²`. Medium (symmetric-function bookkeeping).
- **`stab_mem`.** Same as `prop41_mem`, with `µ_y ± σ_y` and `µ_y` as breakpoints. Needs the
  hypotheses that these lie in `(-64,64)`. Small.
- **`corr_tendsto`.** Coefficients of the Lagrange interpolant are continuous in the nodes and
  values, since the denominators `∏(yi-yj)` are nonzero near `τ`. The values
  `Ψ_y(y_i) → Φ0(t_i) = 0` by continuity of `Psi` jointly in `(y,t)`. Medium.
- **`local_sign`.** Mean value / strict monotonicity on `J`, then product of two signs. Small.
- **`prop51`.** Choose `δ` with `Φ0'`, `ω0'` nonvanishing on each `J_i` (compactness, (4.5)).
  Uniform convergence of `Φ_y'`, `ω_y'` on `J_i` keeps the signs for `y` near `τ`. Apply
  `local_sign` on `J_i`. On the compact complement `I'`, `Φ0 ω0 ≥ c > 0`, and uniform
  convergence gives `Φ_y ω_y > 0` there. Conclude with `cor23`. **[hard]** (assembly).

### 3.5 Final assembly

- **`scaling`.** `iteratedDerivWithin_comp_const_smul` (exists in Mathlib) gives the
  derivative formula, and the products rescale by positive constants. Medium.
- **`thmA`.** `interval_cases n`, then the degree lemmas with `x = ![…]`. Small.
- **`thmB`.** Take `U = (1/64) • U_I`, where `U_I = {y | root vector and |yi - τi| < ε}`
  from `prop51`. Openness via the homeomorphism `v ↦ (1/64)•v`. Containment of `(1.3)` is
  `τ/64`. Mirror vanishing follows from `scaling`. Small–medium.

## 4. Checks performed on the paper

- **Section 4 numerics** (sympy, `$TMPDIR/chk.py`): all four expansions in (4.4) are
  exact; the breakpoints match, with values `0` at `-21` and `0`; `Φ0` vanishes at all four
  roots; the derivative values (4.5) match; `ω0` has coefficients `[1,0,-2646,59800,-352275]`;
  `Σ(τi)² = 5292 = 12σ²` with `σ = 21`.
- **Proposition 2.1 (converse)**: the sign argument is correct once it is written with the
  case split on `e = ±1`. In the case `e = -1`, `ω^{(s)} > 0` on `(c_{i-1}, z_i)`, so
  `a ≥ 0` and `G' = a ≥ 0`. The paper's stated signs of `G'` hold.
- **Degree 1, 2**: signs of `Ω`, `Ω'`, `Ω''` and the boundary conditions check out.
- **Degree 3**: the functional computation `M(B) = ∫ k B` is correct; `d1 = µ - x1`,
  `d3 = x3 - µ - η/6`; `d3 < d1` (since `x2 ≥ µ`); `d3 > σ`; `M(B'') → σ(d3 - d1) < 0`; and
  `M(B') > 0` for small `δ` because `k ≥ d3 - σ > 0` on `[µ, m2]`. The monotonicity pattern
  of `v` gives `-v' ω ≥ 0` on each root interval.
- **Section 5**: the breakpoints `-21, 0, 21` are at distance at least 6 from each `t_i`,
  so `Ψ_y` is a cubic on each `J_i`. The sign argument on `J_i` and compactness on `I'` are
  correct.

I found **no mathematical gap** in the paper's proof of Theorem 1.1. The only subtle point is
the sign bookkeeping in Prop 2.1, noted above.

## 5. Risks and open choices

- **Biggest risks:** (a) `prop21` backward direction, because of absolutely continuous
  monotonicity; (b) `taylor_moment`, because of `taylorWithinEval` bookkeeping; (c)
  `prop51` assembly, because of uniform convergence and sign persistence; (d)
  `deg3_test_functions`, because of piecewise integrals.
- **Possible simplification:** state Section 4 numerics with `Φ0` given by its four explicit
  polynomial pieces, and prove the equality with the `tpow` form once.
- **Possible weakening:** `deg3_v_exists` could be stated for degree-three roots with `µ`, `σ`
  as variables, as now. Fine as is.
- The `IsW` definition needs `ContDiffOn` with `WithTop ℕ∞` exponents. It compiled, so this
  is settled.

## 6. Suggested order of work

1. `roots_pderiv`, `interlace`, `prop21` (the core of §2).
2. `taylor_moment`, `orth_S`, `cor23` (certificate machinery).
3. `prop41_mem`, `prop41_pos`, `prop41_cert`, `prop41_derivs` (certificate for `τ`). This gives
   the first real proof of a counterexample in the formal development.
4. `thmA_deg1`, `thmA_deg2`, then `thmA_deg3`.
5. `quartic_formula`, `stab_mem`, `corr_tendsto`, `local_sign`, `prop51`.
6. `scaling`, `thmA`, `thmB`.
