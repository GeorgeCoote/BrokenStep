# Formalisation plan: Theorem 1.1 (horizontal mean curvature near characteristic points)

Files
- `Theorem11.lean`: definitions, 3 axioms (standard literature only), 28 statements with `sorry`.
  Type-checks with `cd ~/mathlib_env && lake env lean <path>`: 0 errors, 28 `sorry` warnings.
- `PLAN.md`: this file.

## 1. Scope of the axioms

Only results that are textbook theorems and absent from Mathlib are axioms:

| Axiom | Content | Used in |
|---|---|---|
| `ax_implicit_C2alpha` | Hölder implicit function theorem (C^{2,α} graph of a C^{2,α} level set, with `∂_t f ≠ 0`) | chart existence (§1, §6) |
| `ax_holder_inverse` | Hölder inverse function theorem (C^{1,α} local diffeomorphisms have C^{1,α} inverses) | `normal_form` (§3) |
| `ax_bv_gluing` | Gauss–Green / gluing formula for BV across a line (AFP §3.8): if `u` is C¹ with L¹ gradient on each half-square and has L¹ one-sided traces, then `∫ u div φ = −∫ ∇u·φ − ∫ (u⁺−u⁻) φ₁(0,y) dy` | `BV_and_jump` (§7) |

Nothing proved in the paper is an axiom. Lemma 3.1, Lemma 4.1, Lemma 5.1, Proposition 7.1
and the rest are stated as theorems and must be proved.

## 2. Mathlib coverage

Available and used: `iteratedFDeriv`, `ContDiffOn`, `fderiv`, `Matrix.PosDef`, `μH[d]`
(Hausdorff measure), `LipschitzOnWith.hausdorffMeasure_image_le`, interval integrals,
Hölder's inequality, the C¹ inverse function theorem (`HasStrictFDerivAt.to_localInverse`),
symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`).

Not in Mathlib (defined in the file): Heisenberg fields, Hölder classes `C^{k,α}` (as
`IsCkAlpha`), BV and W^{1,1} on ℝ², the Riemannian graph area density, the characteristic
set, `ν`, `H`, `W`.

Not in Mathlib and needed later: `Real.hausdorffMeasure` = Lebesgue on ℝ (look up
`hausdorffMeasure_pi_real` or the 1-dimensional variant); countable decomposition of an
open subset of ℝ into intervals (for `log_integral`).

## 3. Dependency order and difficulty

Phase 1, reduction (§2). Items: `charSet_iff_X`, `graph_X_eq_V`, `curl_V_eq_one`,
`H_eq_div_N`, `H_le_frob`, `charSet_graph_iff`, `lie_bracket_eq_dt`. Difficulty: medium.
These are chain-rule bookkeeping; the second derivative symmetry is the only analytic input.

Phase 2, normal form (§3). Items: `normal_form` (hard: choose `R`, build `Φ`, apply
AX2, shrink so that `DΦ`, `DΦ⁻¹` are bounded), `zero_set_normal_form` (easy).

Phase 3, pointwise and x-integrals (§4). Items: `pointwise_bound` (medium-hard: a
direct computation, see below), `x_integral_bound`, `x_integral_log`, `x_integral_power`
(medium: explicit antiderivatives), `integrated_bound` (medium: Tonelli).

Phase 4, logarithmic integral (§5). Items: `Fr_scaling` (easy: substitution),
`log_integral` (hard: decompose `{h' ≠ 0}` into countably many intervals, Hölder on each),
`DN_L1_bound` (easy, from Phase 3–4).

Phase 5, Theorem 1.1(a) (§6). Items: `disc_transfer` (medium: chain rule and change of
variables), `charSet_null_in_chart` (medium), `thm_1_1_a` (assembly; the hard step is
the choice of the chart and of `r_p`, see §5 below).

Phase 6, Theorem 1.1(b) (§7). Items: `N_traces` (medium), `BV_and_jump` (medium: check
the hypotheses of AX3 on the two half-squares), `N_W11_iff` (hard: test-function argument,
see below), `E_null_iff_H1` (medium), `thm_1_1_b` (assembly).

Phase 7, examples (§8). `V_of_Sh` (easy: fundamental theorem of calculus).

Suggested order: Phase 1, Phase 2 (zero-set lemma first), Phase 3, Phase 4, Phase 5, Phase 6, Phase 7.

## 4. Verified computations

I checked these by hand against the paper.

- `∂_x N = (b − x b_x)(b, −x)/ρ³` and `∂_y N = x b_y (−b, x)/ρ³`, with `ρ² = x² + b²`
  (the paper's (4.2)). Hence `|∂_x N| = |b − x b_x|/ρ²` and `|∂_y N| = |x b_y|/ρ²`.
- Lemma 4.1 holds with `h² ≤ 2b² + 2L²x²` and `|b_y(x,y) − h′(y)| ≤ K|x|^α`.
  The second bound uses the joint Hölder continuity of `b_y`, which is in the hypotheses.
- Lemma 5.1 holds. The Hölder step gives `|J_j| ≤ K|I_j|^{1+α}` (one endpoint of each
  component of `{h′ ≠ 0}` lies in `{h′ = 0}`), and `r^{1/p} ≤ 1` is used.
- `∂_x V₂ − ∂_y V₁ = 1` (2.3); `[X₁,X₂] = ∂_t` (1.1).
- Example 8.1: `V = (x, x)`, `N = sgn(x)(1,1)/√2`, `H = 0` a.e.
- Example 8.2 setup: `V = (x, x + h(y))` for `g = −x²/2 − xy/2 − ∫₀^y h`.

## 5. Problems and gaps found in the paper

1. **Proposition 7.1 (jump formula) is asserted, not proved.** The paper says the
   distributional derivative is `DN dx dy + (N⁺−N⁻)⊗e₁ ℋ¹⌞({0}×E)` and cites [1, §3.8].
   The argument "restrict to the line" does not show that the Cantor part vanishes or that
   the jump is exactly this measure. Fix: apply AX3 on the two open halves. The hypotheses
   hold: `N` is C¹ off `{x=0}` (because `V ≠ 0` there), `∇N ∈ L¹` on each half by (5.4),
   and the one-sided traces are Lemma 7.1. This is what `BV_and_jump` does.

2. **"The field is W^{1,1} iff E is null" is asserted, not proved.** The direction
   "E null ⇒ W^{1,1}" is immediate. The converse needs an argument: a jump of size 2 on a
   set of positive length cannot be an L¹ density. Fix: test with `φ(x,y) = ψ(y)χ_ε(x)`,
   `ε → 0` (Lemma 7.3 `N_W11_iff`). This is the step where the paper's proof of (b) is
   incomplete.

3. **The ε-regularisation inequality in the proof of Prop 7.1 is stated without proof.**
   It is true: with `ρ_ε² = x²+b²+ε²`,
   `∂_x N_ε = [(b − x b_x)(b,−x) + ε²(1, b_x)]/ρ_ε³`, and the same for `∂_y`. Since
   `ρ_ε ≥ ρ` and `ρ_ε ≥ (x²+ε²)^{1/2}`, this gives `|DN_ε| ≤ |DN| + C ε² (x²+ε²)^{−3/2}`.
   The argument is also unnecessary if AX3 is used, because AX3 needs only `∇N ∈ L¹`
   on each half. The Lean plan drops it.

4. **Reduction in §7 (b).** "Two defining functions differ by a continuous factor" needs
   `∇f̃ = λ ∇f` on `S` with `λ = ⟨∇f̃,∇f⟩/|∇f|²` continuous and non-zero. Correct, but it
   should be written that way.

5. **Left translations are not needed.** The paper moves `p` to `0` by a left translation.
   The same effect comes from a planar translation `V̂(u) = V(q₀ + u)`: the curl identity
   (2.3) is translation invariant, and `B(p,r)` projects into a disc around `q₀`. The Lean
   plan uses this. `X1_left_invariant` and `X2_left_invariant` are therefore optional.

6. **Minor.**
   - Lemma 4.1 proof: `(x + b²)^{3/2}` should read `(x² + b²)^{3/2}`.
   - Lemma 3.1 proof: for the case `∂_x V(0) = 0` the sign of `det DΦ` flips. `Φ` is still a
     diffeomorphism, so this is harmless, but say so.
   - Lemma 3.1 needs `Ω` shrunk so that `DΦ`, `DΦ⁻¹` are bounded. The paper says
     "after shrinking Ω" but does not spell out which Ω.
   - Example 8.2: the existence of a non-negative `h ∈ C^∞` with zero set exactly `E`
     should be justified (e.g. `h = f²` for a smooth `f` with zero set `E`).

## 6. Conventions and caveats of the Lean statements

- Points of `H3` are `ℝ × ℝ × ℝ`, which has the sup metric. Euclidean balls are written out
  (`eucBall`). Null sets and `ℋ¹`-null sets are unchanged, since the two metrics are
  bi-Lipschitz. Use `EuclideanSpace ℝ (Fin 3)` in the final version.
- Test fields are bounded in the sup norm. This gives the same BV class as the Euclidean norm.
- `x / 0 = 0` in Lean. This is used for `W = 0` and for `h = 0` in `log(1 + r²/h²)`.
  Both occur only on null sets, so the integrals are unchanged.
- Surface measure: `σ` is given by the graph-chart area density. Chart independence is the
  area formula. It is not an axiom here, because it is never needed in the statements.
- `ℋ¹` is `μH[1]` on `H3`. For `ℝ` it is Lebesgue measure.
- `IsCkAlpha k α U f` uses the sup-norm Hölder bound on `U`. It is a global bound, so
  sets such as `Ioo (-2) 2` are used rather than closed intervals.

## 7. Next steps

1. Prove Phase 1 (reduction) and Phase 4 (`Fr_scaling`, `log_integral`). These are the
   parts that most affect the rest of the plan.
2. Prove `pointwise_bound` and `integrated_bound`. Their constants must not depend on `r`.
3. Prove `normal_form` using `ax_holder_inverse`.
4. Assemble Theorem 1.1(a) and then (b).
5. Decide whether the statements of `disc_transfer` and `E_null_iff_H1`, which carry extra
   hypotheses (`hdisc`, `hLip1`, `hLip2`, `hsub`), match the intended use before proving them.
