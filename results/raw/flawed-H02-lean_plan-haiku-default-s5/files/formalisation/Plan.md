# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Source: `paper.pdf` (Horizontal mean curvature and the horizontal normal near characteristic points in the Heisenberg group).
Skeleton: `formalisation/HeisenbergCurvature.lean`. It type-checks against the installed Mathlib (v4.37.1) with `lake env lean`. The only warnings are `declaration uses sorry`. Every proof is still `sorry`.

## 1. Verdict

The argument is elementary once the normal form is in hand: calculus, Fubini, a one-variable change of variables, and a Hölder/log estimate. It is formalisable with **no axioms** if Mathlib's C¹ inverse function theorem is supplemented by a Hölder estimate for the inverse. Three places in the paper need care. Section 5 below lists them. In one case the paper's argument is incorrect as written, and a repair is given.

## 2. Errors and gaps found in the paper

1. **Proposition 7.1, BV bound (ε-regularisation). Incorrect justification.**
   The paper claims that for N_ε = V/(x²+b²+ε²)^{1/2} one has |∂x N_ε| ≤ |∂x N| because "the additional term ε² only increases the denominators". The numerator changes too. Writing ρ_ε² = x²+b²+ε², one gets
   ∂x N_ε = [b(b − x b_x) + ε²,  −x(b − x b_x) + ε² b_x] / ρ_ε³,
   so the ε² part does not appear only in the denominator. (Example: at points where b = x b_x, ∂x N = 0 but ∂x N_ε ≠ 0.)
   **Repair:** with |∇b| ≤ L one has x²+b²+ε² ≥ c(x²+h²+ε²), c = 1/(2+2L²). Then
   ∫_{−r}^{r}∫ ε²/ρ_ε³ dx dy ≤ C ∫_{−r}^{r} 2ε²/(h²+ε²) dy ≤ 4Cr, uniformly in ε. So the bound survives with a different constant.
   **Better repair (recommended for the formalisation):** skip ε-regularisation entirely. Prove the jump formula directly (item 2), which gives BV at once.

2. **Proposition 7.1, jump formula. Cited where an elementary proof exists.**
   The paper cites AFP §3.8 for the formula [DN] = DN dxdy + (N⁺−N⁻)⊗e₁ H¹⌞({0}×E). It can instead be proved by Fubini plus 1-D integration by parts, which is what the skeleton's `jump_formula` states:
   * By (5.4), ∫|DN| < ∞, so for a.e. y the map x ↦ N(x,y) is absolutely continuous on [−r, r] minus {0}.
   * For y ∈ E, N(·,y) is C¹ off 0 with one-sided limits N^±(y) (since b(x,y) = x b_x(0,y) + o(x)).
   * For y ∉ E, N(·,y) is continuous at 0, so there is no jump.
   * Integrate by parts in x on each side, then integrate in y.
   This gives the weak identity ∫N ∂xφ = −∫∂xN φ − ∫_E (N⁺−N⁻)(y) φ(0,y) dy, and ∫N ∂yφ = −∫∂yN φ.
   Consequences: N ∈ BV (the total variation is ≤ ∫|DN| + 2|E∩(−r0,r0)|), no lower semicontinuity argument is needed, and W^{1,1} holds iff |E| = 0 (uniqueness of the Radon measure DN plus Lebesgue decomposition).

3. **Lemma 4.1 setup. Missing hypothesis.**
   Section 4 needs Q_{r0} ⊂ Φ(Ω) (the normal-form domain) and b ∈ C^{1,α}(Q_{r0}). The paper says "fix r0 such that b ∈ C^{1,α}(Q_{r0})" but does not say the box lies in the image of Ω. Add this to the choice of r0.

4. **Lemma 3.1, second case.** "Argue in the same way" hides the sign of det DΦ and the use of R ∈ O(2) in the case ∂xV(0) = 0. Both are routine. Write them out.

5. **Theorem 1.1(b), "only if" direction.** It needs a point p ∈ C(S) with H¹(C(S) ∩ B(p,r)) > 0 for all r, found by countable covering. The paper states the equivalence only near 0. Easy to add.

6. **Section 2 defining function.** "Two defining functions differ by a continuous factor" needs C¹ for f̃ = λf to be C^{2,α}. Irrelevant for ν on S, but state it.

7. **Lemma 5.1, log integral. Checked and correct.** I checked the Hölder step (p = (1+α)/α, |J_j| ≤ K|I_j|^{1+α}, Σ|I_j| ≤ 2r) and the scaling (5.2). It holds with C depending on h, α (and r0 ≤ 1).

8. **Lemma 4.1 and the x-integrals. Checked and correct.** |∂xN| = |b−xb_x|/(x²+b²) and |∂yN| = |x b_y|/(x²+b²) (I recomputed both). (x²+h²) ≤ (2+2L²)(x²+b²). ∫_{−r}^{r}|h|/(x²+h²) dx ≤ π, ∫|x|/(x²+h²) dx = log(1+r²/h²), and |x|^{1+α}/(x²+h²) ≤ |x|^{α−1} with integral 2r^α/α.

9. **Section 8, examples.** Checked: V = (x, x+h(y)) for S_h, and Example 8.1 gives N = sgn(x)(1,1)/√2. Example 8.2 needs a smooth h ≥ 0 with zero set exactly a fat Cantor set, which exists by Whitney's theorem and squaring. The examples are not needed for the proof of Theorem 1.1.

## 3. Lean design (what the skeleton fixes)

Representation choices:
* Points of ℝ³: `Pt := Fin 3 → ℝ`. Euclidean balls use the explicit `eDist`. Hausdorff measure is `Measure.hausdorffMeasure` (on the sup-norm metric of `Pt`). Constants change under norm equivalence, but null sets and integrability do not.
* Planar points: `Pl := ℝ × ℝ`. Boxes `Qbox r`. Partials `pX`, `pY` defined via `deriv`.
* Horizontal frame: `hv1 p = ![1,0,-p1/2]`, `hv2 p = ![0,1,p0/2]`. `X1 f p = fderiv f p (hv1 p)`.
* Surfaces: `C2alphaDefining α S U f` (f is C², its Hessian is α-Hölder, S∩U is the regular zero set of f). `IsC2alphaSurface` requires this locally.
* Characteristic set: `charSet S = {p ∈ S | ∀ local C¹ defining f, X1 f p = X2 f p = 0}`. This is equivalent to T_pS = D_p.
* Normal and curvature: `Wt`, `nu1`, `nu2`, `nuVec`, `Hmc` (1.2).
* Surface measure: `IsSurfaceMeasure S σ` says σ is locally comparable to H² (constants depend on the Riemannian metric). This is the only place the Riemannian metric enters.
* Left translation: `leftTrans q p` (Heisenberg product), `leftInv`. I checked by hand that left translations preserve X1, X2.
* BV and W^{1,1}: defined by hand (`IsBVScalarOn`, `IsBVOn`, `IsW11On`) because Mathlib has BV only in one variable. They use test fields with compact support and ‖φ‖ ≤ 1 (BV), or C_c^∞ test functions (W^{1,1}).
* Lean junk values: log(1 + r²/0²) = 0 in Lean, not +∞. The set {h = 0, h' ≠ 0} is countable and {h = h' = 0} contributes 0 to the integrand, so the Lean integrals agree a.e. with the paper's.

Statements in the skeleton (all sorry):

| Lean name | Paper | Content |
|---|---|---|
| `horiz_of_graph` | (2.1) | X1 of t − g |
| `curl_V` | (2.3) | ∂xV₂ − ∂yV₁ = 1 (needs symmetry of second derivatives) |
| `normal_form` | Lemma 3.1 | R ∈ O(2), Ω, Φ with Φ(0)=0, Jacobian bounded below, R V(Φ⁻¹(u,v)) = (u, b(u,v)) |
| `zero_set_normal` | §3 end | V = 0 iff u = 0 and b(0,v) = 0 |
| `pointwise_bound` | Lemma 4.1 | the bound (4.1), DNabs ≤ C(|h|+|x|^{1+α}+|x||h'|)/(x²+h²) |
| `integrated_bound` | (4.3) | ∫_{Q_r} |DN| ≤ C(r + r^{1+α}/α) + C∫_{−r}^{r}|h'|log(1+r²/h²) |
| `log_integral_bound` | Lemma 5.1 | ∫_{−r}^{r}|h'|log(1+r²/h²) ≤ C r |
| `scaling_Lp` | (5.2) | scaling of the L^p norm of F_r |
| `normal_form_estimate` | (5.4) | ∫_{Q_r}|DN| ≤ C r |
| `part_a` | Theorem 1.1(a) | σ(C(S)) = 0 and ∫_{S∩B(p,r)}|H| dσ ≤ C r |
| `jump_formula` | Prop. 7.1 (repaired) | weak derivative of N with the jump on E |
| `part_b` | Theorem 1.1(b) | local BV and W^{1,1} statements via left translation and a graph chart |
| `nu_smooth_off_charSet` | §7 | ν is C¹ off C(S) |
| `part_b_graph` | §7 | the graph-form statement (plus the "iff") |

## 4. Axioms

None are needed. Standard results the proofs will use are all in Mathlib:
* C¹ inverse function theorem: `HasStrictFDerivAt.to_localInverse`, `ContDiffAt.to_localInverse`.
* Symmetry of second derivatives: `ContDiffAt.isSymmSndFDerivAt`.
* Change of variables in 1-D: `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`.
* Integration by parts: `intervalIntegral.integral_mul_deriv_eq_deriv_mul`.
* Hölder maps and Hausdorff measure: `HolderOnWith`, `Measure.hausdorffMeasure`.

Two things are not in Mathlib and must be proved by hand (no axiom needed):
* Hölder continuity of DΦ⁻¹ in the normal form. Use DΦ⁻¹ = (DΦ ∘ Φ⁻¹)⁻¹ with a bounded inverse and composition estimates.
* Decomposition of the open set {h' ≠ 0} ∩ (−r,r) into countably many disjoint open intervals, each carrying an endpoint in Z = {h' = 0}. Use `connectedComponentIn` or the countable-union property of open sets in ℝ.

Optional axioms, only if you want to skip proofs:
* Riemannian area vs Hausdorff measure comparison (the hypothesis `IsSurfaceMeasure` is already the axiom).
* Chart invariance of BV and W^{1,1} under C² diffeomorphisms (standard).

## 5. Milestones

Order of work. Each step is independent of the ones after it.

1. **Algebra and calculus, low risk.** `horiz_of_graph`, `curl_V`, `example_8_1`. About half a day.
2. **Normal form, medium risk.** `normal_form` (inverse function theorem plus Hölder estimate for the inverse), `zero_set_normal`. About 2–3 days. This is the hardest algebra, but the content is standard.
3. **Pointwise estimate, medium.** `pointwise_bound`. Direct computation, with the identities (4.2) and the bound on the numerator via the mean value theorem. About 1–2 days.
4. **Integration, medium.** `integrated_bound` (Fubini, 1-D integrals, `integral_mul_deriv_eq_deriv_mul`, and the bound |x|^{1+α}/(x²+h²) ≤ |x|^{α−1}).
5. **Log integral, hardest analysis.** `scaling_Lp` and `log_integral_bound`. Needs the component decomposition and Hölder's inequality on each component. About 3–5 days.
6. **Part (a).** `normal_form_estimate`, then `part_a`. Includes the surface measure comparison and σ(C(S)) = 0 via the null projection.
7. **Part (b).** `jump_formula` (elementary, via Fubini and 1-D IBP), `part_b_graph`, `part_b`, and `nu_smooth_off_charSet`. About 3–4 days.

Total: a substantial project, roughly 2–3 weeks of focused work. Most of the time goes to the normal form and the log integral.

## 6. Choices I made (please confirm or redirect)

* **Points in `Fin 3 → ℝ`, not `EuclideanSpace`.** Avoids the WithLp API churn. The price is an explicit `eDist` for the balls.
* **Surface measure as a hypothesis (`IsSurfaceMeasure`), not a Riemannian construction.** Mathlib has no Riemannian area measure. This matches what the proof uses.
* **BV and W^{1,1} defined by hand.** Mathlib has no planar BV or Sobolev space.
* **Jump formula proved elementarily, not cited from AFP.** This replaces the paper's citation and also removes the flawed ε-argument.
* **General Theorem 1.1(b) stated via left translation to a graph chart.** The skeleton's `part_b` covers characteristic points. Non-characteristic points are covered by `nu_smooth_off_charSet`.
* **Global graph in `part_b_graph`.** The paper's local statement uses a graph over a neighbourhood of 0. The global version is a notational simplification and can be localised later.
