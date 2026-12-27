# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Source: `paper.pdf` — Pinamonti/Rossi-style note on the horizontal mean curvature `H` of a
C^{2,α} surface in the first Heisenberg group. Theorem 1.1:
**(a)** `σ(C(S)) = 0` and `∫_{S∩B(p,r)} |H| dσ ≤ C r`; **(b)** `ν ∈ BV_loc`, and
`ν ∈ W^{1,1}_loc ⇔ H¹(C(S)∩U) = 0`.

Skeleton: `HeisenbergCurvature.lean` (same directory). It typechecks against the Mathlib in
`~/mathlib_env` (Lean v4.37.1) with **0 errors and 16 `sorry`s**, one per result still to prove.

## 1. Architecture

| Layer | Content | Status in skeleton |
|---|---|---|
| Definitions | `X1`, `X2`, `W`, `ν`, `H`, `C^{k,α}` (generic), embedded C^{2,α} surface, `IsCharPt`, `charSet`, `Vfield`, `Nb`, `frobDN`, `IsBVScalar`, `IsW11Scalar`, `Qbox`, `Eset`, `jumpN` | Written; elaborate |
| Literature axioms | `c1alpha_local_inverse` (C^{1,α} inverse function theorem); `bv_jump_by_parts` (BV integration by parts across a segment, AFP Thm 3.77/3.78/3.80, Prop 3.92) | Axioms, documented |
| Paper results | §2 (2.1–2.3), Lemma 3.1, Lemma 4.1, (4.3), Lemma 5.1, (5.4), Thm 1.1(a), Prop 7.1, Thm 1.1(b) (normal form), Example 8.1 | `sorry` statements |

Design choices:
- Points of R³ are `ℝ × ℝ × ℝ`; Mathlib's product norm is sup, so Euclidean norms are written
  out (`eu2`, `eu3`) and balls are explicit.
- Surfaces: a C^{2,α} embedded surface is given by regular local defining functions
  (`IsEmbeddedC2AlphaSurface`), so no manifold machinery is needed.
- `C(S)` is defined as `T_pS = ker dt` (`IsCharPt`), not via `W = 0`, to match the paper's
  definition. The equivalence with `W = 0` is a lemma still to prove.
- Surface measure σ is abstract. The only property used is `HasBoundedProjDensity`:
  `σ(A) ≤ C·Leb(π A)` on graph charts. This is true for any smooth Riemannian area measure.
- BV and W^{1,1} are defined from scratch (Mathlib has neither). `IsBVScalar` is the
  total-variation sup over C¹_c test fields.
- Integrals of nonnegative functions are `lintegral`s, so no integrability side conditions.
- Planar Lebesgue measure is `volume` on `ℝ × ℝ`. For `H¹` on the vertical segment `{0}×E`,
  the skeleton uses 1-dimensional Lebesgue measure of `E`. Mathlib's `hausdorffMeasure` uses
  the sup metric on `R³`, which is not the Euclidean H¹, so Thm (b) must be transferred by a
  bi-Lipschitz argument.

## 2. Mathematical check of the paper

I checked every step by hand, and the sympy checks noted below.

**Correct, and checked:**
- (2.1), (2.3), (2.2): `X1 f = −g_x − y/2`, `X2 f = −g_y + x/2`, `∂xV2 − ∂yV1 = 1`
  (from `[X1,X2]=∂t`), and `H = ∂xN1 + ∂yN2`, `|H|² ≤ 2|DN|²`.
- Lemma 3.1: the case split on `∂xV(0)` vs `∂yV(0)` is correct.
- (4.2) and Lemma 4.1: the formulas for `∂xN`, `∂yN`, the bound `x²+h² ≤ (2+2L²)(x²+b²)`,
  and the Taylor estimates are correct. The bound is `C(|h| + |x|^{1+α} + |x||h'|)/(x²+h²)`.
- (4.3): `∫ |h|/(x²+h²) dx ≤ π`, `∫ |x|/(x²+h²) dx = log(1+r²/h²)`, and `∫|x|^{α−1} dx = 2r^α/α`.
- Lemma 5.1: correct, including the endpoint argument (every component of `(−r,r)∖{h'=0}`
  has an endpoint in `{h'=0}`), the Hölder exponent `p=(1+α)/α`, and the scaling (5.2).
- Example 8.1: `V = (x,x)`, `N = sgn(x)(1,1)/√2`, so `H = 0` off `{x=0}`. Verified.

**Gaps and errors found:**

1. **Proposition 7.1 pointwise estimate is false.** The paper claims `|∂xN_ε| ≤ |∂xN|`, but
   the `ε²` terms in the numerator do not vanish. Counterexample `b = x` (Example 8.1):
   `∂xN_{ε,1} = ε²/(ε²+2x²)^{3/2} ≠ 0 = ∂xN_1` (sympy-verified at x=0.5, ε=0.1).
   *Repair:* `|∂xN_ε| + |∂yN_ε| ≤ C(|DN| + ε²(1+|b_x|+|b_y|)/(B+ε²)^{3/2})` with `B = x²+b²`.
   The extra term is bounded in L¹ uniformly in ε, since `∫dx ε²/(x²+a²)^{3/2} = 2ε²/a²` with
   `a² = h²+ε²`, and then `∫ dy 2ε²/(h²+ε²) ≤ 4r`. The BV conclusion survives. (`lem_7_1_eps`.)
2. **Proposition 7.1, identification of the singular part, is only sketched.** The argument
   needs: no Cantor part on sets of finite H¹ measure; no a.c. part on Lebesgue-null sets;
   and jump values equal the one-sided limits. This is the standard AFP theory, so I encoded
   it as the axiom `bv_jump_by_parts`. It should be cited explicitly in the write-up.
3. **Independence of H from the defining function is not proved.** The paper uses `f = t−g`
   after a translation, but never shows that `H` on `S∖C(S)` is independent of the choice of
   `f` (only `ν` is shown to be independent, up to sign). A sympy check at one generic point
   (`f` vs `(1+x²+y/3+t)f`) gave the same value, which is suggestive but not a proof. The
   skeleton's `thm_1_1_a` quantifies over *all* defining functions, so the proof needs this
   lemma as a step. Alternatively, restrict the statement to a fixed `f`.
4. **Lean convention note for Lemma 5.1.** In Lean `log(1 + r²/0²) = 0`, whereas the paper's
   integrand is `+∞` at `h=0`. The difference is confined to `{h=0, h'≠0}`, which is
   Lebesgue-null, and to `{h=h'=0}` where the integrand is 0 in both readings. Harmless, but
   the proof must say so.
5. **Minor.** The `H¹`-null vs Lebesgue-null transfer in Thm 1.1(b) uses the bi-Lipschitz map
   `(0,v) ↦ (z, g(z))`, which the paper states without detail. The sup-vs-Euclidean metric
   point in §1 also needs a sentence.

## 3. Proof-formalisation order and rough cost

1. **§2 computations** (`lem_2_1`, `lem_2_2`, `lem_2_3`). Routine: `deriv` computations and
   Schwarz symmetry (`ContDiffAt.isSymmSndFDerivAt`, present in this Mathlib). Small.
2. **Lemma 3.1.** Explicit `Φ = (Z1, y)` or `(Z1, x)`, the chain rule, and the axiom
   `c1alpha_local_inverse` for the C^{1,α} inverse. Medium.
3. **Lemma 4.1 (pointwise).** Algebra for the partials of `(x,b)/|(x,b)|`, then bounds.
   Mostly `nlinarith`/`positivity` plus `HasDerivAt` for the partials. Medium, tedious.
4. **x-integrals** (`int_x_bound`, `int_x_log`). Arctangent primitive, Mathlib
   `integral_one_div_one_add_sq`-style lemmas. Small.
5. **Lemma 5.1, the key one-variable estimate.** Needs: splitting `(−r,r)∖{h'=0}` into
   countably many intervals (Mathlib: open sets in ℝ as disjoint unions of intervals);
   change of variables on each interval (`integral_image_eq_integral_abs_deriv_smul`);
   Hölder (`integral_mul_le_Lp_mul_Lq`); the scaling `lem_5_2`. Medium–hard.
6. **Prop 7.1 and Thm 1.1(b).** ε-regularisation (with the repaired estimate), L¹
   lower semicontinuity of total variation (provable from the definition, not an axiom),
   then `bv_jump_by_parts`, then trace computation with `|N⁺−N⁻| = 2`. Medium.
7. **Thm 1.1(a).** Left translation, Lipschitz change of ball, the density bound on `σ`,
   and `σ(C(S)) = 0` via the projection. Needs the independence lemma (item 3). Medium.
8. **Surface transfer for (b).** Gluing charts, the `ν`-to-`N` relation, and
   `ν = (N1, N2, (xN2−yN1)/2)`. Largest bookkeeping cost. The graph chart is fixed after
   left translation.

Roughly: items 1–4 and 7 are straightforward. Item 5 is the mathematical core and is the
one most worth doing carefully. Item 8 is the largest effort in Lean.

## 4. Decisions for you

- Accept `c1alpha_local_inverse` and `bv_jump_by_parts` as the only literature axioms? Both
  are standard (Gilbarg–Trudinger; Ambrosio–Fusco–Pallara). If you want fewer, the BV axiom
  can be replaced by a longer development of BV traces.
- Fix `f` in Thm 1.1(a) (as in §2 of the paper), or prove the independence lemma (item 3)?
- Keep `H¹` as 1-dimensional Lebesgue measure of the parameter set in Thm 1.1(b), or
  transfer to the Euclidean Hausdorff measure via a bi-Lipschitz lemma?

Nothing has been committed; this is not a git repository.
