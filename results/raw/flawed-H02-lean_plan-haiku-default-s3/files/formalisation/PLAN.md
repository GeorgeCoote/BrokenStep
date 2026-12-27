# Lean 4 / Mathlib formalisation plan: Theorem 1.1

Source: `paper.pdf` (Horizontal mean curvature and the horizontal normal near characteristic
points in the Heisenberg group). Skeleton: `formalisation/HorizontalCurvature.lean`.

Status of the skeleton: it **typechecks** under the project's Mathlib (v4.37.1).
It has 15 `sorry` placeholders (statements fixed, proofs planned) and 5 `axiom`s
(literature inputs). The only fully proved declarations are `H_sq_le` and
`denominator_bound`; their axiom footprint is the standard three
(`propext`, `Classical.choice`, `Quot.sound`).

Check with:

    cd ~/mathlib_env && lake env lean /home/runner/runs/5b618935b70fd540086dc25eb2497b48/formalisation/HorizontalCurvature.lean

---

## 1. Design decisions (the choices I made; easy to change)

| Topic | Choice | Reason |
|---|---|---|
| Ambient space | `EuclideanSpace ℝ (Fin 3)`, coordinates `p 0 = x, p 1 = y, p 2 = t` | Balls in the statement must be Euclidean; `Fin 3 → ℝ` would give the sup metric. |
| Heisenberg fields | `X1`, `X2` as `fderiv` combinations, equation (1.1) | Direct transcription. |
| Surfaces | `DefFunAt α S f p`: local C^{2,α} defining function with nonvanishing gradient | Paper's definition of an embedded C^{2,α} surface. |
| Characteristic set | `charSet`: ∃ defining f at p with `X1 f p = X2 f p = 0` | Equivalent to `T_pS = D_p` (T_pS = ker df). |
| ν, H, W | Literal transcription of (1.2); ν as a vector of R³ via `X1vec, X2vec` | Matches Section 7's formula ν = (N1, N2, (xN2 − yN1)/2). |
| Surface measure σ | `opaque IsRiemannianArea S σ` plus two area-type axioms | The Riemannian metric is not formalised; only the area formula is used. |
| Integrals of bounds | `∫⁻` (ENNReal) with `ENNReal.ofReal` | Avoids Lean's silent `∫ = 0` for non-integrable functions. |
| Norm of DN | `frob` (Frobenius, as in the paper) | Paper's convention. |
| BV / W^{1,1} on the plane | Distributional definitions with C¹_c / C^∞_c test fields, local versions | Mathlib has no BV or Sobolev spaces on R². |
| BV / W^{1,1} on S | Through C² local charts `LocalChart` | Paper's convention ("local coordinates of class C²"). |
| Zero set E | `Eset b r0 = {y : |y|<r0, h(y)=0}` | Paper's (3.4). |
| Jumps N^± | `jumpPlus b y`; N⁻ = −N⁺ | Paper's (7.2). |

Two points where Lean's total-function conventions differ from the paper and do not matter:
* `H`, `ν` at characteristic points are junk values (division by `W = 0`). The paper's
  statements are about S \ C(S) or a.e., and σ(C(S)) = 0 is part of Theorem 1.1(a).
* `Real.log (1 + r²/0) = 0` in Lean, but `+∞` in the paper, at points with h(y)=0 and
  h'(y) ≠ 0. These points form a countable set, so they are Lebesgue-null and do not affect
  any integral.

## 2. Statement map (paper → Lean)

| Paper | Lean declaration | Status |
|---|---|---|
| Thm 1.1(a) | `theorem_1_1a` | sorry (proof planned, §4) |
| Thm 1.1(b) | `theorem_1_1b` | sorry (proof planned, §4) |
| eq. (1.1) | `X1`, `X2`, `lmul` | defined |
| left-invariance (§2) | `X_leftInvariant` | sorry |
| eq. (2.3) curl V = 1 | `curl_V` | sorry |
| eq. (2.2) \|H\|² ≤ 2\|DN\|² | `H_sq_le` (trace form) | **proved** |
| Lemma 3.1 normal form | `normal_form` | sorry |
| Lemma 4.1 pointwise bound | `pointwise_bound` (uses `denominator_bound`) | sorry; the algebra step `denominator_bound` is **proved** |
| (4.3) x-integrals | `x_integrals` | sorry |
| (4.3) integrated bound | `normal_form_integral_bound` | sorry |
| Lemma 5.1 log integral | `log_integral_le` | sorry (gap G1 below) |
| (5.4) ∫_{Q_r}\|DN\| ≤ Cr | `normal_form_DN_integral` | sorry |
| §6 projection of C(S) null | `zero_set_of_V_null` | sorry |
| Prop 7.1 BV and jump formula | `distr_derivative_normal_form` | sorry (uses `bv_jump_formula`) |
| ε-regularisation in §7 | `regularised_bound` | sorry; **statement is corrected** (gap G2) |
| Prop 7.2 / end of §7 | `W11_iff_zero_set` | sorry |
| Independence of H from f (not in paper) | `Hmc_indep` | sorry (gap G3) |

## 3. Literature inputs (the 5 axioms)

None of these is proved in the paper; each is standard and not in Mathlib.

1. `defining_functions_ratio`: two local defining functions are related by a C¹
   nonvanishing factor (Hadamard's lemma in flow-box coordinates). Provable with moderate effort.
2. `riemArea_ball_bound`: σ(S ∩ B(p,r)) ≤ C r² for small r.
3. `riemArea_chart_null`: area formula. A set A ⊆ S ∩ W is σ-null if its preimage in the
   chart is Lebesgue-null. (The paper uses the weaker-looking "graph over a null set" step;
   this is the correct form, see gap G4.)
4. `bv_jump_formula`: Gauss–Green/jump decomposition across a line for bounded planar
   functions, C¹ off Γ = {0} × Y, with L¹ gradient and one-sided limits. The paper cites
   AFP [1, §3.8] for exactly this.
5. `bv_w11_compose_bilipschitz`: BV and W^{1,1} are invariant under C¹ diffeomorphisms
   with bounded derivatives (both directions).

## 4. Proof plan for the theorem and the intermediate results

Dependency order (each arrow = "needed by"):

    curl_V ─┐
    normal_form ─┬─ pointwise_bound ─ x_integrals ─ normal_form_integral_bound
                 │                                       │
                 │   log_integral_le ────────────────────┤
                 │                                       ▼
                 │                          normal_form_DN_integral (5.4)
                 │                                       │
                 ├─ distr_derivative_normal_form ◄───────┤  (bv_jump_formula)
                 │                                       │
                 ├─ W11_iff_zero_set ◄───────────────────┘
                 │
                 ├─ zero_set_of_V_null ─ theorem_1_1a (σ(C(S)) = 0, and the H¹ bound)
                 │
                 └─ theorem_1_1b (BV via 1 & 4; W^{1,1} iff via 5 and Lipschitz images of H¹)

Suggested order of work, cheapest and most risky first:

1. **Pure real analysis (no measure theory):** `pointwise_bound` (derivatives via
   `HasFDerivAt` and the quotient rule; the two formulas for ∂_x N, ∂_y N were checked by hand
   and symbolically), `x_integrals` (antiderivatives `arctan` and `½ log(x²+h²)`).
   Mathlib: `integral_comp_mul_deriv`, `HolderOnWith`.
2. **Lemma 5.1**: change of variables on each component of {h' ≠ 0}
   (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`), Hölder inequality
   (`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, both present), and the scaling
   computation ‖F_r‖_{L^p} = c_p r^{1/p}. Needs the gap fix G1.
3. **§6 (theorem 1.1(a))**: Fubini on Q_r (Mathlib: `MeasureTheory.lintegral_prod`), the
   chain rule to pull |DN| back through Φ, and `riemArea_chart_null` for σ(C(S)) = 0. The
   estimate |H| ≤ √2 |DN| is `H_sq_le` plus the trace identity for H = ∂xN1 + ∂yN2.
4. **§7 (BV and W^{1,1})**: `bv_jump_formula` gives the BV bound with
   total variation ≤ ∫|DN| + 2·H¹(Γ) ≤ C (since H¹(Γ) ≤ 2 r0). The
   W^{1,1} equivalence: if H¹(Γ) > 0 the jump measure is singular (it lives on the
   Lebesgue-null set Γ), but it is nonzero, so it cannot be an L¹ density. Conversely if
   H¹(Γ) = 0 there is no jump and the distributional derivative is DN ∈ L¹.
5. **Transfer to S (theorem 1.1(b))**: `bv_w11_compose_bilipschitz` for the change between
   (x,y) and (u,v); Lipschitz images for H¹ (Mathlib: `LipschitzOnWith.hausdorffMeasure_image_le`).

Effort guess (rough): step 1 and step 2 are the bulk of the analysis, several hundred lines.
Step 3 and step 4 depend on how much of BV and the area formula is axiomatised. Most of the
risk is in the Hölder-derivative inverse function theorem (`normal_form`), for which Mathlib
provides only the C^n version (`ContDiffAt.to_localInverse`).

## 5. Gaps and errors found in the paper

I checked each computation in the paper (equations (2.1)–(2.3), (3.1)–(3.3), (4.1)–(4.3),
(5.2)–(5.4), (7.1)–(7.2) and Examples 8.1–8.2). Most are correct. The following are not:

**G1 (Lemma 5.1, proof). Real but easy to fix.** The paper says every component I_j of
{h' ≠ 0} ∩ (−r, r) has an endpoint in Z = {h' = 0}, so that |J_j| ≤ K|I_j|^{1+α}. This fails for
the (at most two) components whose endpoint is ±r. Fix: those two components contribute at
most ∫_{-Lr}^{Lr} F_r = c_1 r each, because ‖F_r‖_{L¹} = c_1 r. The lemma's conclusion is
unchanged.

**G2 (§7, the ε-regularisation). Real error, and the argument can be dropped.** The paper
claims |∂_x N_ε| ≤ |∂_x N| and |∂_y N_ε| ≤ |∂_y N| pointwise, "since ε² only increases the
denominators". This is false: the ε² also enters the numerators. Symbolic check (sympy):

* ∂_x N_ε has numerator (b² − x b b_x + ε², −x(b − x b_x) + ε² b_x) / (x²+b²+ε²)^{3/2}.
* ∂_y N_ε has numerator b_y·(−x b, x² + ε²) / (x²+b²+ε²)^{3/2}.

Concrete counterexample to the pointwise claim: x = 0, b = 0.1, b_y = 1, ε = 0.1. Then ∂_y N = 0
but ∂_y N_ε = (0, 3.54) ≠ 0.

The uniform bound sup_ε ∫|DN_ε| < ∞ still holds (the extra terms are bounded in L¹ by
C r0, or by Lemma 5.1 using monotonicity of log in the denominator). But the cleaner route is
to skip ε entirely: `bv_jump_formula` applies directly to N, because N is bounded, C¹ off Γ,
∇N ∈ L¹ by (5.4), and has traces N^± on Γ. This is what `distr_derivative_normal_form`
uses. `regularised_bound` is kept only as a record of the corrected estimate and is not needed.

**G3 (well-definedness of H, not addressed in the paper). Missing lemma.** The paper defines
H by (1.2) for "a" defining function f, but never shows that H on S \ C(S) is independent
of f. The required statement is H_g = sign(λ) H_f on S \ C(S) when g = λ f near p. Proof
sketch: write (Xg)/|Xg| = sign(λ)(N + f·B + O(f²)) with B = (I − N⊗N)(Xλ/λ)/|Xf|. Then
div_H(f·B) = ∇_H f · B = 0 on S because ∇_H f ∥ N, and div_H(f²·C) = 0 on S. This is the
lemma `Hmc_indep`. Without it, Theorem 1.1(a) and (b) are statements about f, not S.

**G4 (§6, σ-null of C(S)). Imprecise rather than wrong.** The paper says "the projection of
C(S) is Lebesgue-null, so σ(C(S) ∩ B) = 0 since σ has a bounded density in (x,y)". This
step holds on graph charts only. Where S is vertical, the projection of a piece of S is
not an injective image. The correct statement is the area formula on a C² chart, which is
the axiom `riemArea_chart_null`. The projection of C(S) is contained in the C¹ curve
{u = 0}, so the chart preimage of C(S) lies in a Lebesgue-null set. That is fine.

**G5 (Lemma 3.1 / §6). Minor.** Φ(x,y) = (Z1(x,y), y) is C^{1,α} and the inverse function
theorem gives a C^{1,α} inverse. That is correct, but the Hölder continuity of DΦ^{-1} is not
mentioned. It follows from the formula DΦ^{-1} = (DΦ ∘ Φ^{-1})^{-1} and the Hölder continuity
of matrix inversion. This is the only nontrivial part of `normal_form`.

Checked and correct (for the record): (2.1) and (2.3); ∂_x N and ∂_y N in (4.2); the
inequality x² + h² ≤ (2+2L²)(x²+b²) (proved in Lean); the bound |x|^{1+α}/(x²+h²) ≤ |x|^{α−1};
the Hölder exponent 1/p = α/(1+α) in Lemma 5.1; |N⁺ − N⁻| = 2 on E (so the jump is nonzero
wherever E has positive length); Example 8.1, V = (x, x + h(y)) with h = 0.

## 6. Open choices for you to confirm

* **Whether to take Hmc_indep (G3) as a proved lemma or as an axiom.** I recommend proving it,
  since the argument is short. The skeleton marks it `sorry`.
* **Whether to keep the ε-regularisation (G2) or drop it.** I recommend dropping it;
  `regularised_bound` is only a record.
* **Level of detail for the surface charts.** The current `LocalChart` requires an injective
  C² immersion with image S ∩ W. Relaxing this (e.g. graphs only) would simplify the
  statement but is weaker than the paper's setting.
* **Examples 8.1–8.2 are not formalised.** They are sanity checks rather than part of
  Theorem 1.1. Example 8.1 is a short computation, and 8.2 needs a smooth function with a fat
  Cantor zero set, so I would leave 8.2 as a remark.
* **References.** The paper cites Ambrosio–Fusco–Pallara for the BV trace theorem. The
  skeleton only cites §3.8 as the paper does; I did not verify the numbering against the book.

## 7. What is not done

* No proofs of the 15 `sorry` statements (except `H_sq_le` and `denominator_bound`).
* No proof of the 5 axioms. They are stated as the literature inputs and are not checked
  against the cited sources.
* No formal check of Examples 8.1–8.2.
* `defining_functions_ratio` and `Hmc_indep` take the factor λ to be C¹. The paper says only
  "continuous factor λ ≠ 0" (§7). For C² defining functions Hadamard's lemma gives a C¹ factor,
  so the skeleton is slightly stronger than the paper's statement and is what `Hmc_indep`
  needs.
