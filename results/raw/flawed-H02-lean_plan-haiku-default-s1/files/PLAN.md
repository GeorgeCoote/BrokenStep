# Lean 4 / Mathlib plan for Theorem 1.1

Source: `paper.pdf` ("Horizontal mean curvature and the horizontal normal near characteristic points in the Heisenberg group").
Skeleton: `HorizontalCurvature.lean` in this directory. It compiles with `lake env lean`: 0 errors, 17 `sorry` warnings (the proof obligations), 4 `axiom`s (standard results not in Mathlib).

## 1. Proof structure and dependencies

```
Theorem 1.1 (a)  ◀── Lemma 6.1 (disc→box)  ◀── Prop 5.2 (5.4) ◀── Lemma 5.1 (log integral)
                  ◀── area formula axioms         ◀── Lemma 4.3 (4.3) ◀── Lemma 4.1 (pointwise)
                                                                       ◀── Lemma 4.2 (x-integrals)
                  ◀── Lemma 3.1 (normal form) ◀── Lemma 2.1 (curl = 1, §2 reduction)

Theorem 1.1 (b)  ◀── Prop 7.1 (BV + jump)     ◀── axiom bv_line_jump, Lemma 4.1, 3.1
                  ◀── Lemma 7.2 (ε-regularised bound) ◀── Lemma 4.1
                  ◀── Prop 7.3 (W^{1,1} iff |E|=0)   ◀── Prop 7.1, |N⁺−N⁻|=2
                  ◀── axiom bv_compose_diffeo (N = Rᵀ Ñ∘Φ), smooth-multiplier product rule
                  ◀── Lemma 3.3 (C(S) null), Lemma 3.2 (zero set)
```

Part (a) needs only Lemmas 2.1, 3.1, 4.1–4.3, 5.1, 3.2–3.3, 6.1 and the surface axioms. Part (b) additionally needs Prop 7.1, Lemma 7.2 and Prop 7.3.

## 2. Design decisions in the Lean file

| Object | Lean choice | Reason |
|---|---|---|
| `H` | `Pt := EuclideanSpace ℝ (Fin 3)`, `p 0, p 1, p 2 = x,y,t` | Euclidean balls and `H²`/`H¹` are the right notions. |
| plane `(x,y)`, `(u,v)` | `Plane := ℝ × ℝ` | `fderiv`, `volume` (product Lebesgue) work directly. Discs and boxes are written as explicit sets (`discBox`, `Qbox`), because `ℝ × ℝ` has the sup norm. |
| `X1, X2` | `fderiv ℝ f p (e3 0) − (p 1 / 2) * fderiv ℝ f p (e3 2)`, etc. | Literal translation of (1.1). |
| `C^{k,α}` | `ContDiffOn` plus `HolderOnWith C α (fderiv …)` | Mathlib has `HolderOnWith`, but no `C^{k,α}` class. |
| defining function | `IsDefining α S U f` (open `U`, `C^{2,α}`, `S∩U = {f=0}`, `∇f ≠ 0`) | Matches the paper. |
| `C(S)` | `charSet α S` = points where `X1 f = X2 f = 0` for every local defining function | Equivalent to `T_pS = D_p`. |
| `σ` | `σ = (H²⌞S).withDensity ρ`, `ρ` continuous, positive on `S` | Mathlib has `Measure.hausdorffMeasure`, but no Riemannian surface measure. Modelling assumption. |
| `H`, `ν` | `Hcurv f`, `nuR3 f : Fin 3 → ℝ` | Only `|H|` and the BV/W¹¹ class of `ν` matter, so the sign ambiguity of `f` is harmless. |
| BV / W^{1,1} | `tvScalar` (sup over test fields), `IsBVlocS`, `IsW11locS`, vector versions | Not in Mathlib. Mathlib's `BoundedVariationOn` is 1-D only. |
| surface BV/W¹¹ | `IsBVOnSurface`, `IsW11OnSurface` via `C²` local parametrisations `IsLocalParam` | Follows the paper's "local coordinates of class C²". |
| `N`, `div` | `unitField V`, `divPl N = ∂x N1 + ∂y N2` | Used for both test fields and `H = div N`. |
| rotation `R` | `rot θ`, i.e. SO(2) only | Enough for the proof (`R c = |c| e1` is always achievable by a rotation). |
| integrals | `∫ x in −r..r`, `∫ z in Qbox r`, `∫⁻ q in S ∩ ball p r` | Mathlib names. |

## 3. Item-by-item map (paper → Lean)

| Paper | Lean | Status | Proof route in Mathlib |
|---|---|---|---|
| §1 defs (1.1)–(1.2) | `X1`, `X2`, `Wfun`, `Hcurv`, `nuR3` | defs | — |
| Thm 1.1 | `theorem_1_1` | sorry | assembles (a) and (b) |
| §2 (2.3) `curl V = 1` | `curl_planarV` | sorry | `ContDiffAt.isSymmSndFDerivAt` (symmetry of second derivatives) |
| §2 (2.2) `H = div N` | `Hcurv_eq_divN` | sorry | chain rule; `N` independent of `t` |
| §2 `\|H\|² ≤ 2\|DN\|²` | `divPl_sq_le` | sorry | `abs_add`, `Cauchy–Schwarz` for 2 terms |
| Lemma 3.1 normal form | `normal_form` | sorry | `HasStrictFDerivAt.localInverse` (inverse function theorem, C¹ suffices) |
| (3.2) zero set | `zero_set_normal_form` | sorry | `rot` injective |
| (3.4) `C(S)` null | `null_zero_set_of_normal_form` | sorry | `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` (C¹ image of a null set is null) |
| Lemma 4.1 pointwise bound | `pointwise_bound` | sorry | calculus; two Hölder estimates; `x²+h² ≤ (2+2L²)(x²+b²)` |
| Lemma 4.2 x-integrals | `x_integral_bounds` | sorry | `integral_comp_mul_deriv`, `arctan`, `log` |
| (4.3) | `integrated_gradient_bound` | sorry | Fubini (`MeasureTheory.integral_prod`), Lemma 4.2 |
| Lemma 5.1 log integral | `log_integral_bound` | sorry | change of variables on each monotone piece (`integral_comp_mul_deriv`), Hölder (`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`); see G1 |
| (5.4) | `gradient_L1_bound` | sorry | combine 4.3 and 5.1 |
| Lemma 6.1 disc→box | `disc_to_box_comparison` | sorry | `lintegral_image_eq_lintegral_abs_det_fderiv_mul` (change of variables) |
| Thm 1.1(a) | in `theorem_1_1` | sorry | `surface_ball_bound`, `graph_upper_bound` (axioms), Lemmas above |
| Prop 7.1 | `distributional_derivative_jump` | sorry | `bv_line_jump` (axiom); Lemma 4.1–5.1; see G3 |
| Lemma 7.2 | `regularised_gradient_bound` | sorry | pointwise bounds; extra term `ε²/ρ³` integrates to ≤ 2 in `x`; see G2 |
| lsc of TV | `tvScalar_lsc` | sorry | `le_liminf`, supremum (provable from the definition, no axiom needed) |
| Prop 7.3 | `W11_iff_null_set` | sorry | jump has norm 2 on `E` (7.1), so the singular part vanishes iff `𝓛¹(E) = 0` |
| Thm 1.1(b) reduction | in `theorem_1_1` | sorry | `bv_compose_diffeo`; smooth-multiplier product rule (standard, not separately axiomatised, see §4) |
| §8 examples | not formalised yet | — | Examples 8.1, 8.2 are checkable once the main theorem is in place |

## 4. Axioms (standard results not in Mathlib)

1. `bv_line_jump` — Ambrosio–Fusco–Pallara (AFP), Thm 3.77–3.78 (jump part of `Du` for a scalar BV function that is `C¹` off a line, with one-sided limits on `E`). Used in Prop 7.1.
2. `bv_compose_diffeo` — AFP Thm 3.16 and Ziemer, Thm 2.2.2: composition with a `C¹` diffeomorphism with bounded derivatives preserves `BV_loc` and `W^{1,1}_loc`.
3. `surface_ball_bound` — area formula: `σ(S ∩ B(p,r)) ≤ C r²` for `C²` surfaces.
4. `graph_upper_bound` — area formula for a `C¹` graph: the σ-integral is bounded by a constant times the planar integral.

Still to add when proving: the product rule for BV and W^{1,1} with `C¹` multipliers (used for the third component `(x ν2 − y ν1)/2` of `ν`, AFP Prop 3.2 and standard Sobolev calculus). Also needed, but not yet stated: that a BV function with `Du ≪ 𝓛²` is in `W^{1,1}` (this is essentially the definition of `IsW11locS` used here).

## 5. Gaps and errors found in the paper

Each item comes from a line-by-line check of the argument. None changes the theorem, but each needs a fix in the write-up and in the formal proof.

- **G1, Lemma 5.1.** The claim "every `I_j` has an endpoint in `Z`" is false for the at most two components of `(−r,r) \ Z` that touch `±r`. *Fix:* for such a component `I`, `|J| ≤ L|I| ≤ 2Lr`, so Hölder gives `∫_J F_r ≤ c_p r^{α/(1+α)} |J|^{1/(1+α)} ≤ C r`. This is the same estimate the paper already uses in the case `Z = ∅`.
- **G2, Prop 7.1 / ε-regularisation.** "The additional term ε² only increases the denominators" is not right: `ε²` also appears in the numerators. Precisely, with `ρ² = x²+b²+ε²`:
  `∂x N_{ε,1} = (b(b−x b_x) + ε²)/ρ³`, `∂x N_{ε,2} = (−x(b−x b_x) + ε² b_x)/ρ³`, `∂y N_{ε,1} = −x b b_y/ρ³`, `∂y N_{ε,2} = (x²+ε²) b_y/ρ³`.
  *Fix:* since `|b|/ρ ≤ 1` and `ρ ≥ |V|`, the parts without `ε²` are bounded by the `ε = 0` bounds. The `ε²` remainders satisfy `∫_R ε²/(x²+c²+ε²)^{3/2} dx ≤ 2` for every `c`, so they contribute `O(r0)` uniformly in `ε`.
- **G3, Prop 7.1.** The identification `[DN] = ∇N 𝓛² + (N⁺−N⁻)⊗e1 𝓗¹⌞Γ` is correct but its justification is one sentence. It needs the AFP structure theorem: the Cantor part vanishes on `S_u \ J_u`, which is `𝓗¹`-null, and `S_u ⊆ Γ`. This is why it is an axiom here.
- **G4, change of defining function (proof of 1.1(b)).** The paper says two defining functions differ by a continuous factor `λ`, so the horizontal derivatives change by `λ`. For `∇_H f̃ = λ ∇_H f` on `S`, `λ` must be differentiable, which continuity does not give. *Fix:* on `S` both Euclidean gradients are normal to `S`, so `∇f̃ = λ'∇f` pointwise with `λ'` continuous and non-vanishing. Hence `ν̃ = sgn(λ')·ν` with constant sign on connected neighbourhoods.
- **G5, Lemma 3.1, case `∂x V(0) = 0`.** "Argue in the same way" hides the fact that `R` must be chosen with `R ∂y V(0) = |∂y V(0)| e1`, so that `det DΦ(0) = −∂y Z1(0) ≠ 0`. Say this explicitly.
- **Not gaps (checked):** the formulas (2.1), (2.3), (4.2), the bound (4.1), the `x`-integrals in (4.3), the Hölder estimate `|J_j| ≤ K|I_j|^{1+α}`, the trace formulas (7.2), and Example 8.1/8.2 (`h ∈ C^∞, h ≥ 0` with prescribed closed zero set exists by Whitney).

## 6. Mathlib gaps (what must be built or axiomatised)

- No Heisenberg group, horizontal calculus, or `C^{k,α}` classes (defined here).
- No BV(ℝ²) or `W^{1,1}` theory (only 1-D `BoundedVariationOn`). Defined here; the structural facts are axioms.
- No Riemannian surface measure or area formula (`hausdorffMeasure` exists, the area formula does not). Axioms 3–4.
- Available and used: `HolderOnWith`, `hausdorffMeasure`, the inverse function theorem (`HasStrictFDerivAt.localInverse`), `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`, `ContDiffAt.isSymmSndFDerivAt`, `integral_comp_mul_deriv`, `integral_mul_le_Lp_mul_Lq_of_nonneg`, and the change-of-variables formula for Lebesgue measure.

## 7. Suggested order of work

1. Prove the elementary calculus: `curl_planarV`, `Hcurv_eq_divN`, `divPl_sq_le`, `x_integral_bounds`, `tvScalar_lsc`.
2. Prove `pointwise_bound` (Lemma 4.1), then `integrated_gradient_bound`.
3. Prove `log_integral_bound` (fix G1 first), then `gradient_L1_bound`.
4. Prove the normal form `normal_form`, then `zero_set_normal_form` and `null_zero_set_of_normal_form`.
5. Prove part (a) from `disc_to_box_comparison`, the axioms, and `gradient_L1_bound`.
6. Prove `distributional_derivative_jump` (fix G3 in the write-up), `regularised_gradient_bound` (fix G2), then `W11_iff_null_set`.
7. Prove part (b) with `bv_compose_diffeo` and the change-of-defining-function argument (fix G4).
8. Check Examples 8.1 and 8.2 as corollaries.

The hardest pieces are `normal_form` (Lean's inverse function theorem for `C^{1,α}` fields) and the BV jump identity. The BV jump identity is axiomatised here, not proved.
