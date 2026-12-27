# Formalisation plan for Theorem 1.1

| File | Contents | Status |
|---|---|---|
| `Statements.lean` | Definitions, 3 axioms, 36 lemma/theorem statements | elaborates; all 36 proofs are `sorry` |
| `Gap.lean` | Counterexample to one step of the paper | fully proved, no `sorryAx` |

Check with `cd ~/mathlib_env && lake env lean <absolute path>`.
Elaboration shows that the statements are well typed, not that they are true.
I checked them by hand only.

## 0. A false step in the paper (Proposition 7.1)

The paper says that for N_ε = V/(x²+b²+ε²)^{1/2} the ε² "only increases the
denominators", so that |∂N_ε| ≤ |∂N|. It also appears in the numerators:

    ∂ₓN_ε = [(b − x bₓ)(b, −x) + ε² (1, bₓ)] / (x²+b²+ε²)^{3/2}
    ∂_yN_ε = [x b_y (−b, x)     + ε² b_y (0, 1)] / (x²+b²+ε²)^{3/2}

For b = x (Example 8.1), ∂N = 0 off {x = 0} but ∂ₓN_ε ≠ 0 (`paper_bound_false`).
The claimed bound would also give N ∈ W^{1,1}, contradicting the jump in (7.1).

**Proposition 7.1 and Theorem 1.1 are not affected.** Two repairs:

1. *Minimal change to the paper.* Keep N_ε and bound the extra terms. By §4,
   x²+b²+ε² ≥ (x²+h²+ε²)/(2+2L²), and ∫_ℝ ε²(x²+h²+ε²)^{-3/2} dx = 2ε²/(h²+ε²) ≤ 2.
   So ∫_{Q_r}|DN_ε| ≤ ∫_{Q_r}|DN| + Cr, uniformly in ε. Lower semicontinuity then works.
2. *Used here.* Prove (7.1) directly. For every y, x ↦ N(x,y) is C¹ away from 0, with
   a jump at 0 only if y ∈ E. Integrate by parts in x on each line, then use Fubini.
   For ∂_y, every line x ≠ 0 is C¹. Integrability of DN comes from (5.4).
   This gives BV and the formula together, without N_ε, lower semicontinuity or the
   BV trace theorem (AFP §3.8).

## 1. Modelling decisions (please review these first)

- **Norms.** ℝ³ and the values of V, N are `EuclideanSpace`, so balls and |DN| match the
  paper. The parameter plane is `ℝ × ℝ` (sup metric), which makes Q_r a product.
  The disc is written out as x²+y² < r².
- **Surface.** Locally a regular level set of a C^{2,α} function. This is equivalent to
  "embedded, without boundary".
- **Characteristic set.** Intrinsic (`tangentConeAt` = horizontal plane). The criterion
  X₁f = X₂f = 0 is a lemma (`mem_charSet_iff`).
- **σ.** A predicate (area formula in every C² chart). Theorems hold for every such σ.
- **Integrals.** The estimates use `∫⁻`. A Bochner integral of a non-integrable function
  is 0 in Lean, so `∫ |H| ≤ Cr` could hold vacuously.
- **Junk values.** `nu`, `unit` are 0 where W = 0, and `Fr r 0 = 0`. These matter only on
  null sets, which must be proved null (`chart_null`, `planar_estimate`).
- **BV, W^{1,1}.** Defined here: dual total variation, and weak derivatives against C_c^∞.
  On S they are required in every chart, and `exists_chart` shows this is not vacuous.
- **(7.1)** is stated as an integration-by-parts identity, so no vector measures are needed.

## 2. Axioms

| Axiom | Source | Used in |
|---|---|---|
| `memBV_comp` | AFP, Thm 3.16 | (b) |
| `memW11_comp` | Ziemer, Thm 2.2.2 | (b) |
| `exists_surfaceMeasure` | Riemannian area measure | non-vacuity only |

Part (a) should need none of them; check with `#print axioms`. All three can be proved
later (approximation plus change of variables; partition of unity).

## 3. Dependency graph

    lemma_3_1 ─────────────┐
    exists_box             │
    lemma_4_1 ─┐           │
    1-D integrals ─ eq_4_3 ┼─ eq_5_4 ─ planar_estimate ─ theorem_1_1_a
    Fr_Lp, pieces ─ lemma_5_1        │         exists_graph, graph_formulas ┘
                                     └─ prop_7_1 ─ model_memBV, model_memW11_iff ┐
    chart_transition, chart_null, length_iff, sign_of_defining ─────────── theorem_1_1_b

## 4. Work packages, in suggested order

Line counts are rough guesses.

### A. Analytic core (§4–5): self-contained, start here (~500 lines)
- `norm_derivs`, `denom_bound`, `numer_bounds`, `lemma_4_1`: direct computation. For
  `numer_bounds`, use the mean value inequality for s ↦ b(s,y) − s·bₓ(x,y). This avoids
  the integral identity.
- 1-D integrals: arctan, logarithm and `integral_rpow`, split at 0 by symmetry.
- `lemma_5_1`: `open_eq_iUnion_Ioo` (via `connectedComponentIn`); `subst_on_piece`
  (Darboux gives constant sign, then `lintegral_image_eq_lintegral_abs_deriv_mul`);
  `image_length`; `ENNReal.lintegral_mul_le_Lp_mul_Lq` with p = (1+α)/α; `lintegral_iUnion`.
  Treat h' = 0 on [−r,r] and Z = ∅ as separate cases.
- `eq_4_3`: Tonelli with x inside (`lintegral_prod_symm`). Discard the countable set
  from `simple_zeros_countable`.

### B. Normal form (§3) and transfer (~350 lines)
- `lemma_3_1`: `HasStrictFDerivAt.toOpenPartialHomeomorph`. The two cases are ∂ₓV(0) ≠ 0
  or not. Mathlib does not give Hölder regularity of the inverse derivative directly:
  write DΦ⁻¹ = (DΦ ∘ Φ⁻¹)⁻¹ and compose Hölder with Lipschitz. Shrink to a convex ball.
- `planar_estimate`: chain rule, `lintegral_image_eq_lintegral_abs_det_fderiv_mul`, and
  Φ(disc r) ⊆ Q(Λr). The zero set is in the C¹ image of a line, hence null.

### C. Geometry (§1–2), mostly implicit in the paper (~700 lines)
- `mem_charSet_iff`: tangent cone of a regular level set = ker df (implicit function
  theorem). `exists_graph`: translate, then ∂_t f ≠ 0.
- `graph_formulas`, `translate_*`, `charSet_graph`: computations.
- `sign_of_defining`: ν' = ±ν on S. For H, note that |ν| = 1 gives
  H = ⟨D_{Jν}ν, Jν⟩ with Jν tangent to S, so H depends only on ν restricted to S.
  The paper states this without proof.
- `exists_chart`, `chart_transition`.
- `theorem_1_1_a`: at characteristic p use the chart z ↦ p·(z, g z). Its area density is
  continuous, hence bounded, so the metric need not be translated as in the paper.
  The preimage of B(p,r) lies in disc(Cr). Away from C(S), H is continuous and
  σ(S ∩ B(p,r)) ≤ Cr². Second countability gives σ(C(S)) = 0.

### D. Normal field (§7) (~500 lines)
- `one_sided_limits`, `prop_7_1`: repair 2 above.
- `model_memBV`: apply the identity to each component; |E| ≤ 2r₀ and |N⁺ − N⁻| = 2.
- `model_memW11_iff`: (⇐) the jump term vanishes. (⇒) test with χ(x/δ)ψ(y) and let
  δ → 0 to get ∫_E 2N⁺ψ = 0. Then apply
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, using |N⁺| = 1.
- `length_iff`: w ↦ (Φ⁻¹w, g(Φ⁻¹w)) is bi-Lipschitz on compacts;
  `LipschitzOnWith.hausdorffMeasure_image_le` both ways, `hausdorffMeasure_real`.
- `theorem_1_1_b`: ν = (N₁, N₂, (xN₂ − yN₁)/2). Multiplication by smooth functions
  preserves BV and W^{1,1} (to be proved), and so does composition (axioms). Cover C(S) ∩ U
  countably. BV_loc and W^{1,1}_loc are defined pointwise-locally, so no gluing is needed.

## 5. Risks

1. **(b) costs more than it looks.** The paper's "both statements are local" and "composition
   preserves BV" hide a small library: restriction, smooth multipliers, sums, charts.
   Write these as a general `BV.lean` when starting D. They are not yet stated.
2. **Hölder bookkeeping** between `HolderOnWith` (ℝ≥0, `edist`) and real `rpow`.
3. **`fderiv` junk values:** most computations need explicit `DifferentiableAt` facts.

A sensible first milestone is A with `eq_5_4`: it is the heart of the theorem and needs
no geometry and no axioms. The second is (a), the third (b).

The examples of §8 are not needed for Theorem 1.1 and are omitted.
