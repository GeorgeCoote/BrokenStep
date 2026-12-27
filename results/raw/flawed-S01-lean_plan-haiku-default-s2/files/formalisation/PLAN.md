# Lean 4 / Mathlib plan: Theorem 1.1 of "Mirroring the sign patterns of the derivatives of a polynomial with real roots"

Files:
- `Mirror.lean`: definitions and statements of all key results, with `sorry` proofs. It type-checks against the installed Mathlib (only `sorry` warnings). It contains **no `axiom`s**.
- `PLAN.md`: this document.

## 0. Summary

The proof needs no axioms. Everything the paper uses from analysis is already in Mathlib (v4.37.1):

| Paper ingredient | Mathlib |
|---|---|
| `W^{n,1}`: `C^{n-1}` with `(n-1)`-th derivative absolutely continuous | `ContDiffOn`, `AbsolutelyContinuousOnInterval` (`Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean`) |
| Taylor with integral remainder for AC derivatives (Lemma 2.2) | `taylor_integral_remainder_of_absolutelyContinuous` (`Mathlib/Analysis/Calculus/Taylor.lean`), applied with order `n-1` (it only needs AC of the `(n-1)`-th derivative) |
| FTC for AC functions | `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` |
| Rolle | `exists_deriv_eq_zero`, `exists_hasDerivAt_eq_zero` |
| Root count of `p'` (for Section 2 counting) | `Polynomial.card_roots_le_derivative` (`Analysis/Calculus/LocalExtr/Polynomial.lean`) |
| IVT, compactness, `Continuous` on segments | standard |

The only things to *build* are the definitions, the piecewise/explicit computations and the continuity argument in Section 5.

## 1. Definitions (in `Mirror.lean`)

- `pderiv s p`: `s`-th derivative of a polynomial.
- `rootPoly x := ∏ i, (X - C (x i))`, with `x : Fin n → ℝ`.
- `RootData T n`: strictly increasing roots in `(-T, T)`.
- `tpow u k`: truncated power `u₊^k` (with the paper's convention `u₊⁰ = 1_{u>0}`).
- `hat a b c`: hat function `H_{a,b,c}`.
- `IsMirrorT T n ω Ω`: mirror on `[-T, T]`. Fields:
  - `regularity`: `Ω ∈ W^{n,1}(-T,T)`;
  - `boundary`: (1.1);
  - `sign_zero`: (1.2) for `s = 0`, a.e.;
  - `sign_pos`: (1.2) for `1 ≤ s ≤ n`, pointwise.
- `IsMirror n ω := IsMirrorT 1 n ω`.
- `Somega n ω`: `S_ω` as a `Submodule ℝ (ℝ → ℝ)`, spanned by monomials of degree `< n` and the truncated powers `(c-x)₊^{s-1}` with `1 ≤ s ≤ n-1`, `ω^{(s)}(c) = 0`. Using the monomial basis of `P_{n-1}` is harmless, since the paper's `(1-x)^{s-1}` span the same space.
- `IsCertificate n ω Φ`: `Φ ∈ S_ω` and `{x ∈ [-1,1] | ¬ Φ(x) ω(x) > 0}` is finite.
- `tRoots := ![-61, 11, 15, 35]`, `qpoly`, `kappa = 171393/40`, `Phi0`, `Psi y`, `Uset ε`.

Design choices:
- Mirrors are parametrised by `T` from the start, so the scaling of Section 1 is a lemma (`mirror_scaling`), not an informal remark.
- Derivatives are `iteratedDerivWithin ... (Icc (-T) T)`, so endpoint values are one-sided.
- `ω` is always `rootPoly x` for an admissible root vector `x`.

## 2. Lemma-by-lemma plan

Each item lists the Lean name, its status in the skeleton and the proof strategy.

### 2.1 Root structure (Section 2, first paragraph)
- `zeros_of_derivs`: for `s ≤ n-1`, `(pderiv s ω).roots` is nodup, has card `n-s`, and lies in `(-1,1)`.
  - Proof: induction on `s` with `card_roots_le_derivative` (upper bound) and a Rolle-based lower bound (a root in each gap between consecutive roots). Nodup comes from the strict interlacing. Roots of `ω^{(s)}` lie in `(-1,1)` because they lie between roots of `ω`.
  - Difficulty: medium. This is the only "bookkeeping-heavy" structural lemma.
- Interlacing (exactly one zero of `ω^{(s+1)}` between consecutive zeros of `ω^{(s)}`): a corollary of the above.

### 2.2 Proposition 2.1: characterisation of mirrors
- `mirror_conditions` (⇒) and `mirror_of_conditions` (⇐).
  - ⇒: continuity of `Ω^{(n-s)}` for `s ≥ 1`, then a sign-change argument at a simple zero `c` of `ω^{(s)}`.
  - ⇐: induction on `s` as in the paper. On each `(c_{i-1}, c_i)` define `G = e(-1)^{n-s-1} Ω^{(n-s-1)}`, use monotonicity of AC functions (`AbsolutelyContinuousOnInterval` plus FTC for `G' ≥ 0` a.e.), and the boundary and zero conditions at the `c_i`.
  - Difficulty: medium-high (a.e. bookkeeping).

### 2.3 Lemma 2.2: orthogonality
- `integral_orthogonal`: `∫_{-1}^1 Φ Ω^{(n)} = 0` for `Φ ∈ S_ω`.
  - Strategy: the statement is linear in `Φ`, so it suffices to check it on the spanning set. Each generator gives an identity `∫ (c-x)₊^{s-1} Ω^{(n)} dx = (s-1)! Ω^{(n-s)}(c)`. Obtain it from Mathlib's Taylor lemma applied to `g = Ω^{(n-s)}` (order `s-1`, whose `(s-1)`-th derivative is `Ω^{(n-1)}`, which is AC). Then use `boundary` (for `c = 1` and monomials) and `Prop 2.1(ii)` (for `ω^{(s)}(c) = 0`).
  - Monomial generators: use the `c = 1` identity with `(1-x)^{k}` and the fact that the span of `(1-x)^k` is `P_{n-1}`.
  - Difficulty: medium.

### 2.4 Corollary 2.3
- `zero_mirror_of_certificate`: `Φω > 0` off a finite set gives `(-1)^n Φ Ω^{(n)} ≥ 0` a.e., and the integral is `0`, so `Φ Ω^{(n)} = 0` a.e., so `Ω^{(n)} = 0` a.e., so `Ω = 0` (using the boundary conditions and the fact that `Ω^{(n-1)}` is AC with `Ω^{(n-1)}(-1) = 0`).
  - Difficulty: low-medium.

### 2.5 Part (a), Section 3
- `deg_one_mirror`: `Ω = H_{-1,x₁,1}`. Check (i) and (1.1). Low.
- `deg_two_mirror`: `Ω(x) = ∫_{-1}^x u`. Check (1.1) (the hats have integrals `(µ+1)/2` and `(1-µ)/2`), (ii) (`u(µ) = 0`), and the sign of `Ω'' = u'`. Piecewise linear computations, so `ring`/`field_simp` plus `hat` unfolding. Medium.
- `hat_integral`, `hat_moment` (3.1): direct computation. Low.
- Degree 3:
  - `mirror_reflect` (for `n = 3` only, as an `iff`) and `rootPoly_reflect` (`-ω(-X) = rootPoly (t ↦ -x(rev t))`). Both are checked by hand; the sign factors cancel because `n` is odd. Medium (the Lean bookkeeping of `iteratedDerivWithin` under `x ↦ -x` is the painful part).
  - `deg_three_mirror_of_mean_le`: the construction `v = pB₁ - B + qB₃`, `Ω(x) = ∫_{-1}^x (x-y) v(y) dy`, with (3.3)-(3.4) and the monotonicity pattern. Medium-high.
  - `exists_B_moment_zero`: IVT on the segment `[B'', B']`. `M` is linear in `B`, so `M(λB' + (1-λ)B'') = λM(B') + (1-λ)M(B'')`. The IVT gives `λ ∈ (0,1)`, and the point is non-zero because `B', B''` are non-negative and non-zero. Medium.
  - Explicit `B'` and `B''` and the limits `M(B') > 0` and `M(B'') → σ(d3 - d1) < 0` as `δ → 0`. Medium (limit arguments; or pick explicit `δ`).
- `theorem_1_1_a`: case split on `n ∈ {1,2,3}`.

### 2.6 Section 4: degree-4 certificate (fully explicit)
- `Phi0_mem`: `Φ₀ ∈ S_{ω₀}`. The generators are `(21-t)₊`, `(-21-t)₊`, `(-t)₊²` and `P₃`. `q` is cubic, so `q ∈ P₃`. Requires `rootPoly tRoots` to have `ω'' = 12(t²-441)` and `ω''' = 24t`, both by `ring`. Low.
- `Phi0_pieces`: each piece is a polynomial identity on an interval, where all `tpow` reduce to `max` of linear functions. Prove by `simp [tpow]` with `max` case splits, then `ring`/`norm_num`. Low-medium (lots of cases, but mechanical).
- `Phi0_sign`: on each piece, a polynomial inequality on an interval. The paper's argument uses monotone/convexity facts. In Lean, `nlinarith` with the explicit factors (or the factorisations (4.4) written out) should suffice. Medium.
- `prop_4_1`: from `Phi0_mem`, `Phi0_sign` (finite exceptional set `{-61,11,15,35}`).
- `prop_4_1_derivs`: `deriv` of a piecewise function at interior points, via `Filter.EventuallyEq.deriv_eq`. Low.

Verified by sympy (not yet in Lean): the four pieces of (4.4) agree with the piecewise definition, `Φ₀` is continuous at `-21, 0, 21` (values `-3087, -12705, -3360`), the derivative values (4.5) are correct, `ω₀'` values are correct, `12σ² = 5292`, `ω₀'' = 12(t² - 441)`, and the sign claim holds at 20000 random sample points.

### 2.7 Section 5: stability (the hardest analytic part)
- `prop_5_1`: as in the paper, with the correction described in Section 3 below. Steps:
  1. `Psi y` is continuous in `(y,t)`, and `ω_y → ω₀` uniformly.
  2. Choose `δ` with `Φ₀'` and `ω₀'` non-zero and of the same sign on `J_i = [t_i-δ, t_i+δ]` (from (4.5)). No breakpoint `-21, 0, 21` lies in `J_i`.
  3. Interpolation correction: `ℓ_y ∈ P₃` with `ℓ_y(y_i) = -Ψ_y(y_i)`, `i = 1..4`. Set `Φ_y = Ψ_y + ℓ_y ∈ S_{ω_y}`. Since `Ψ_y(y_i) → 0`, `ℓ_y → 0` in coefficients, hence uniformly with derivatives on `I`.
  4. On `J_i`: `Φ_y` and `ω_y` are strictly monotone in the same direction and both vanish at `y_i`, so `Φ_y ω_y > 0` on `J_i \ {y_i}`.
  5. On the compact `I' = I \ ⋃ (t_i-δ, t_i+δ)`: `Φ₀ω₀ ≥ c > 0`, hence `Φ_y ω_y > 0` for `y` close to `t`.
  6. Corollary 2.3.
  - Difficulty: high (uniform convergence, monotonicity from derivative bounds, compactness). Expect this to be the longest part.

### 2.8 Scaling and Theorem 1.1(b)
- `mirror_scaling`: `IsMirrorT T n (rootPoly x) Ω ↔ IsMirrorT 1 n (rootPoly (x/T)) (t ↦ Ω(Tt))`. The polynomials differ by the positive factor `T^{-n}`, and each derivative picks up a positive factor `T^k`, so every sign condition is preserved. Medium (bookkeeping).
- `theorem_1_1_b`: take `U = Uset ε` with `ε := min ε₀ 1`, where `ε₀` comes from `prop_5_1`.
  - `IsOpen`: preimage of open sets under a continuous map.
  - Nonempty and `(1.3) ∈ U`: `|64·(-61/64) + 61| = 0 < ε`.
  - Ordering and `(-1,1)`: `|64xᵢ - tᵢ| < ε ≤ 1` and the gaps between the `tᵢ` are at least `4`.
  - Mirror conclusion: by `mirror_scaling` and `prop_5_1`.

## 3. Issues found in the paper

1. **Gap in Proposition 5.1 (must be fixed to formalise).** The paper says: "Φ_y and ω_y pass from negative to positive on J_i, so Φ_yω_y > 0 on J_i except at finitely many points." This does not follow. Their zeros `w_y` (of `Φ_y`) and `z_y` (of `ω_y`) need not coincide, and then `Φ_yω_y < 0` on the interval between them. **Fix:** add the cubic correction `ℓ_y ∈ P₃` with `ℓ_y(y_i) = -Ψ_y(y_i)`. This forces the zero of `Φ_y` at `y_i`, which is also the zero of `ω_y` (the zeros of `ω_y` are exactly the `y_i`). `P₃ ⊂ S_{ω_y}`, so `Φ_y` is still admissible. The correction tends to `0` uniformly, so the rest of the argument is unchanged. This is implemented in the skeleton (`Psi`, `prop_5_1` comment).
2. **Convexity of 𝔅 (Section 3, degree 3).** The paper says 𝔅 is convex, but its definition requires "not identically zero", which is not preserved under convex combinations. The fix is the one used in `exists_B_moment_zero`: only open-segment points are needed, and those are non-zero. This is cosmetic, not a mathematical error.
3. **Reflection in degree 3.** The paper's map `Ω(x) ↦ Ω(-x)` (mirror of `-ω(-x)`) is valid only because `n = 3` is odd. `mirror_reflect` is stated for `n = 3` for that reason. For a general `n` one would need `(-1)^n ω(-x)`, which is not the paper's construction. Harmless for Theorem 1.1, but worth saying in the write-up.
4. **Remark 6.3.** I checked it: `Ω` a mirror of `ω₁` (degree `n+1`, `ω₁' = (n+1)ω`) implies `Ω` is a mirror of `ω`, because the conditions for `ω₁` at `s = 1, …, n+1` are the conditions for `ω` at `s-1 = 0, …, n`. The paper's text does not spell out this index shift, but the conclusion is right.
5. Everything else I checked by hand is correct: Proposition 2.1 (including the induction), Lemma 2.2, Corollary 2.3, the degree 1 and 2 constructions, the degree 3 computations (3.5) and the signs of `k` on each piece, the Section 4 expansions, and the Section 5 uniform-convergence set-up. Section 6 (Jacobi examples) is not needed for Theorem 1.1 and is not formalised.

## 4. Suggested order of work

1. Structural lemmas (`zeros_of_derivs`), since Prop 2.1 and Lemma 2.2 depend on them.
2. Prop 2.1, Lemma 2.2 and Corollary 2.3. These give the general "certificate ⇒ zero mirror" tool.
3. Section 4 (`Phi0_*`, `prop_4_1`). Self-contained and computational, so it is a good early milestone. It also checks the definitions of `tpow`, `Somega` and `IsCertificate` against real examples.
4. Part (a), degrees 1 and 2 first, then degree 3.
5. Section 5 (`prop_5_1`) with the Section 3 correction.
6. `mirror_scaling` and `theorem_1_1_b`.

Rough size: the definitions and statements are done. The hardest parts are `mirror_of_conditions`, `prop_5_1` and the degree-3 construction, each a few hundred lines of Lean. The computational parts (Section 4 and degrees 1–2) are mostly `ring`, `norm_num`, `nlinarith` and case splits.

## 5. Checks run so far

- `lake env lean Mirror.lean`: compiles, with only `declaration uses 'sorry'` warnings for the 21 unproved declarations.
- sympy (script run in the sandbox): the four pieces of (4.4) equal the piecewise definition of `Φ₀`; `Φ₀` is continuous at the breakpoints; `Φ₀'` and `ω₀'` at the roots match (4.5); `ω₀'' = 12t² - 5292 = 12(t²-441)`; and `Φ₀ω₀ > 0` off the roots at 20000 random sample points in `[-64,64]`.
- By hand: the sign patterns in Section 2, the degree 3 construction (checked line by line, including `d1`, `d3` and `M(B'') → σ(d3-d1)`), and the stability argument modulo the gap in Section 3.
