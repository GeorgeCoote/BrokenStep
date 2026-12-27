# Formalisation plan: Theorem 1.1 (horizontal mean curvature near characteristic points in ℍ¹)

Source: `paper.pdf` (Section numbers below refer to it).
Skeleton: `HorizontalCurvature.lean` in this directory. It compiles with `lake env lean`;
the only messages are 13 `sorry` warnings (proof obligations) and no errors.

## 1. Status of the skeleton

| Item | Status |
|---|---|
| Definitions (Heisenberg fields, `W`, `ν`, `H`, `C(S)`, graph chart, `C^{k,α}`, surfaces, BV, W^{1,1}) | Written and typecheck |
| Statements of Sections 2–7 intermediate results | Written; proofs are `sorry` |
| Main theorems 1.1(a), 1.1(b) | Written; proofs are `sorry` |
| Axioms (standard results absent from Mathlib) | 3 axioms, listed in §4 |

Nothing proved in the paper is an axiom. The paper's own lemmas appear as `lemma`s with `sorry`.

## 2. Check of the paper's argument (done while writing the plan)

I checked each step against the statements. Most of it is correct. Findings:

**(F1) Real gap in Lemma 5.1 (the logarithmic integral).** The paper's Cauchy–Schwarz step
`Σ_j ∫_{J_j} F_r ≤ ‖F_r‖_{L²} (Σ_j |J_j|)^{1/2}` needs the intervals `J_j = h(I_j)` to be
pairwise disjoint. They need not be: `h` may take the same values on different monotone pieces
(a zigzag gives `M` copies of the same interval). The bound `Σ|J_j| ≤ 2Lr` is correct, but it does not
rescue the step. So as written, the proof of (5.1) is invalid.

*Repair (I checked it on paper, not in Lean).* Let `G_r(τ) = log(1 + r²/τ²)`, `Z = {h' = 0}`, and let
`I_j` be the components of `(−r,r) \ Z`, with `w_j = |I_j|` and `ℓ_j = |J_j| = ∫_{I_j}|h'|`.
Then `∫_{I_j}|h'| G_r(h) = ∫_{J_j} G_r ≤ Ψ(ℓ_j/2)`, where `Ψ(a) = ∫_{−a}^{a} G_r`. This uses that
`G_r` is even and decreasing in `|τ|`, so the integral over an interval is largest when centred at 0.
- (i) For `0 < a ≤ r`: `Ψ(a) ≤ C a (1 + log(r/a))`.
- (ii) An interior component `I_j` has an endpoint `e` with `h'(e) = 0`. The Hölder continuity of `h'`
  gives `|h'| ≤ K w_j^α` on `I_j`, so `ℓ_j ≤ K w_j^{1+α}`. This input is the one the paper never uses.
- (iii) The at most two components touching `±r` have `ℓ_j ≤ 2Lr`, so they contribute `O(r)`.
- (iv) For interior components put `s = w_j/r ∈ (0,2]`. Then `Ψ(ℓ_j/2)/w_j ≤ C r^α (1 + log(1/r))`,
  since `s^α log(1/s)` is bounded. Summing with `Σ w_j ≤ 2r` gives `O(r^{1+α} log(1/r)) = O(r)`.
- The range `r ∈ [r₁, r₀]` (where `(ii)` is not yet small) is handled by the same estimates with
  constants depending on `r₁`.

In Lean, `log_integral_bound` already carries the extra Hölder hypothesis on `h'`, so this repair can be
formalised as stated.

**(F2) Minor: Lemma 3.1, case `∂ₓV(0) = 0`.** The paper says "argue in the same way". The correct
step is to rotate so that `R ∂_yV(0) = |∂_yV(0)| e₁` and use `Φ(x,y) = (Z₁(x,y), x)`. Its
determinant at 0 is `−∂_yZ₁(0) ≠ 0`. This is routine.

**(F3) Checked and correct:** `(2.1)`, `(2.3)`, `(2.2)` (`H = ∂ₓN₁ + ∂_yN₂`, so `|H| ≤ 2|DN|`),
`(4.1)` with the `|∂ₓN| = |b − xb_x|/(x²+b²)` formula, the three integrals in `(4.3)`, the
`(3.3)` change of variables, `(7.1)` and its sign, `(7.2)`, the reduction in Section 7 (bi-Lipschitz
map of `E` onto `C(S)` near 0), and Examples 8.1–8.2 (the formulas for `V` check out).

**(F4) Not checked:** Example 8.2 asserts that a `C^∞` function with zero set exactly a fat Cantor
set exists. I did not verify this, and the theorem does not depend on it.

**(F5) Typo:** in the PDF, `X₁ = ∂ₓ − y²∂_t` is `∂ₓ − (y/2)∂_t` (the `/2` is lost in text extraction).
The formulas `(2.1)` and `[X₁,X₂] = ∂_t` force `y/2`, and the skeleton uses that.

## 3. Mathlib coverage

| Needed | Mathlib (this install) | Plan |
|---|---|---|
| Heisenberg group, `X₁, X₂`, left translations | none | Define on `EuclideanSpace ℝ (Fin 3)` (done) |
| `C^{k,α}` on open sets, Hölder derivatives | none (only `ContDiff`) | `IsCkAlpha` via `iteratedFDeriv` + local Hölder (done) |
| Inverse function theorem | `HasStrictFDerivAt.localInverse` (C¹) | Derive the `C^{1,α}` version (see A2) |
| Implicit function theorem | yes (C^k) | Derive the graph representation (see A1) |
| Hausdorff measure, Lipschitz images | `LipschitzOnWith.hausdorffMeasure_image_le`, `μH[d]` | Used in Section 7 |
| 1-D integration by parts | `intervalIntegral.integral_mul_deriv_eq_deriv_mul` | Used in Prop 7.1 |
| Fubini on `ℝ×ℝ` | yes | Used in Prop 7.1 and Section 5 |
| Bump functions | `ContDiffBump` | Used in the BV definitions |
| BV / W^{1,1} on open sets | none | Defined (`IsBVloc`, `IsW11loc`, `IsBVlocVec`) |
| Riemannian surface measure | none | Defined abstractly (`IsRiemannianSurfaceMeasure`) |

## 4. Axioms (standard results absent from Mathlib)

- **A1** `ax_implicit_graph`. Near a point where `∂_t f ≠ 0`, `{f = 0}` is a `C^{2,α}` graph over
  `(x,y)`. Standard; Mathlib's C^k implicit function theorem gives the `C²` part, so the Hölder
  refinement is the only thing the axiom adds.
- **A2** `ax_C1alpha_inverse`. The `C^{1,α}` inverse function theorem. Derivable from
  `HasStrictFDerivAt.localInverse` plus the fact that the derivative of the inverse is a
  Hölder-continuous expression of `DΦ`. Kept as an axiom to save effort.
- **A3** `ax_BV_chain_rule`. Composition of BV with a bi-Lipschitz `C¹` map (Ambrosio–Fusco–Pallara,
  Thm 3.16). Used to transfer BV from normal-form coordinates to the surface chart.

Items I considered and did not axiomatise: the `W^{1,1}` criterion (the paper proves it from Prop 7.1),
the Lipschitz-image bound for Hausdorff measure (in Mathlib), and the Riemannian area density (encoded
by `IsRiemannianSurfaceMeasure`, which is its definition).

## 5. Lemma dependency graph and proof plan

Each line is one Lean declaration. Difficulty is my rough estimate, assuming the statements stand.

1. **Section 2, reduction (easy–medium).**
   - `left_invariance_X1/X2`: direct calculation with the group law `leftMul`. Easy.
   - `horizontal_gradient_graph`, `commutator_identity`: differentiate under `deriv`. Easy (needs C²).
   - `horizNormal_graph`, `horizMeanCurv_graph`: algebra plus the quotient rule. Medium.
2. **Section 3, normal form (medium).**
   - `normal_form`: apply A2 to `Φ(x,y) = (Z₁(x,y), y)` after rotating by `R`, as in the paper. Medium.
   - Area comparison `(3.3)` and the projection of `C(S)` to a null set. Medium.
3. **Section 4, pointwise bound `pointwise_bound` (medium).** Quotient-rule calculus with the two
   Hölder estimates. The estimates `|b − xb_x| ≤ |h| + K|x|^{1+α}` and `|b_y| ≤ |h'| + K|x|^α` are
   one-line integrals.
4. **Section 5, `log_integral_bound` (hard).** Use the repaired argument in F1. It needs the
   rearrangement inequality for `G_r` and the Hölder estimate at critical endpoints. The
   bookkeeping over components of `(−r,r) \ Z` is the main effort.
5. **`DN_integral_bound` (5.4) (easy once 4 and 5 are done).**
6. **Section 6, part (a) (medium).** Continuity away from `C(S)`; then `σ(C(S)) = 0`, the chart
   estimate, and summation over a countable cover.
7. **Section 7, `prop_7_1` (hard).** One-variable integration by parts on each side of `x = 0`,
   Fubini, and `E` closed with `h = 0` at the jump set. Note that the paper's `N^±` need
   `b(x,y) = x b_x(0,y) + o(x)`, which holds since `b(0,y)=0` on `E`.
8. **Section 7, part (b) (medium).** Combine with A3 and the bi-Lipschitz map `(0,v) ↦ (z,g(z))`.
   The equivalence "`H¹(C∩U) = 0` iff `W^{1,1}_loc`" needs a countable cover of `C(S) ∩ U`.

## 6. Decisions and caveats

- **Integrals.** Lean's Bochner integral of a non-integrable function is 0, so a bound like
  `∫ … ≤ C r` is only meaningful with an integrability conjunct. `log_integral_bound` has one.
  `prop_7_1` and `DN_integral_bound` still need one added before they are faithful. Part (a) uses
  `lintegral`, which avoids this.
- **`IsRiemannianSurfaceMeasure`** is an abstract model of the induced area measure (density
  continuous and positive in graph charts). A concrete version could be built from a metric field,
  if the user wants that.
- **`charSet` and `IsAbsMeanCurvature`** are phrased through local defining functions, because the
  paper's `H` and `ν` are only defined up to sign off `C(S)`.
- **Example 8.2 and the examples section** are not formalised.
- **Constants.** Statements use `∃ C`. The paper's `C` may depend on `h`, `α`, `p`; that dependence is
  kept implicit in the quantifiers.

## 7. Suggested order of work

1. Prove the easy Section 2 identities (they validate the definitions).
2. Prove `pointwise_bound` (validates `IsCkAlpha` and `normalField`).
3. Prove `log_integral_bound` with the repaired argument (F1). This is the only genuinely new mathematics.
4. Prove `DN_integral_bound`, then part (a).
5. Prove `prop_7_1`, then part (b).
6. Replace A1–A3 by proofs if wanted; A2 is the cheapest to remove.

Decision for you: keep the three axioms as they are, or prove A2 from `localInverse` first? I
would prove A2, because it is the least standard of the three.
