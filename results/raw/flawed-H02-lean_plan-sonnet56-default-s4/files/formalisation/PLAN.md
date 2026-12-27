# Formalising Theorem 1.1: plan

Statements are in `Theorem11.lean`. It type-checks; 33 declarations still use `sorry`.
Both parts of Theorem 1.1 (§9 of the file) are **derived** from `local_curvature` and
`local_normal`, so those two interfaces are sufficient. They are themselves unproved.

## 1. Corrections to the paper before formalising

**Proposition 7.1 has a false step.** The paper says that in `∂N_ε` the term `ε²` "only
increases the denominators". It also appears in the numerators (checked with sympy). With
`ρ_ε² = x² + b² + ε²`:

    ∂x N_ε = [(b − x bx)(b, −x) + ε² (1, bx)] / ρ_ε³
    ∂y N_ε = by (−x b, x² + ε²) / ρ_ε³

So `|∂x N_ε| ≤ |∂x N|` and `|∂y N_ε| ≤ |∂y N|` are both false. For `b = x`, `∂x N = 0`
but `∂x N_ε ≠ 0` (proved in Lean: `paper_inequality_false`). Had the inequalities held,
lower semicontinuity would exclude the jump part, contradicting (7.1).

**The proposition is still true.** Two repairs:

- *Used here:* for `x ≠ 0`, `N` is `C¹`. Integrate by parts on `|x| > δ` and let `δ → 0`,
  using `DN ∈ L¹` from (5.4). This gives (7.1) (`eq_7_1`), and BV follows. It needs
  neither mollification nor the BV trace theory of [1, §3.8].
- *Keeping the paper's route:* add the error `C ε² / ρ_ε³`. By `denom_bound`,
  `ρ_ε² ≥ (x² + ε²)/(2+2L²)`, and `∫ε²/(x²+ε²)^{3/2} dx ≤ 2`, so the bound stays uniform.

**Smaller gaps**

| Point | Treatment |
|---|---|
| "ν, H depend on f only up to sign" is asserted, not proved | proved inside `graph_formulas`: the difference is a multiple of `F·∂t F = 0`, where `F = ∇_H f/W` |
| Lemma 5.1 wants `h` on `[−r0,r0]`; `b` lives on the open square | apply it on `r0/2` |
| `log(1+r²/h²)` at `h = 0` | Lean gives `0`; harmless by `ae_h'_eq_zero_of_h_eq_zero` |

I checked Lemmas 3.1, 4.1 and 5.1 by hand and found no error.

## 2. Modelling decisions (please review these: they fix what is being proved)

| Paper | Lean | Reason |
|---|---|---|
| Surface of class `C^{2,α}` | locally the zero set of a `C^{2,α}` function with `df ≠ 0` | equivalent for embedded surfaces |
| `C^{k,α}` | own `IsC1α`, `IsC2α` (locally Hölder top derivative) | direct to use |
| Riemannian measure σ | theorems hold for every σ on `S` with `σ ≤ C·μH[2]` locally | stronger statement; no area formula needed |
| `\|H\| ∈ L¹`, `O(r)` bound | `∫⁻`, plus `LocallyIntegrableOn` | a Bochner `∫ ≤ Cr` would hold trivially for non-integrable H |
| BV, W^{1,1} (absent for this use in Mathlib, as far as I searched) | own `IsBVOn`, `IsW11On`, localised, in every `C²` chart | |
| `\|V\|` in the plane | `eucl`, **not** `‖·‖` | `ℝ × ℝ` carries the sup norm |

`riemannianSurfaceMeasure` is defined as (area factor)·`μH[2]`. That it equals the usual
chart formula, up to `4/π`, is the area formula. It is **not** formalised and no proof
uses it. `riemannian_dominated` shows the theorems apply to this measure.

## 3. Axioms

Only two, both about invariance under `C¹` diffeomorphisms with bounded derivatives:

- `isBVOn_comp_diffeo` (Ambrosio–Fusco–Pallara, Thm 3.16)
- `isW11On_comp_diffeo` (Ziemer, Thm 2.2.2)

The theorem numbers are from memory (the machine is offline), so check them. Both could
later be proved by smooth approximation. `#print axioms` on the main theorems does not
list them yet, because `local_normal` is still `sorry`; it should once that is proved.

No result of the paper is an axiom.

## 4. Dependencies

    exists_charGraph ─ graph_formulas ─┬───────────────────────────────┐
    leftTrans_* ───────────────────────┤                               │
    sigma_le_graph ────────────────────┤                               │
    lemma_3_1 ─ eq_3_3, null_zeros ────┤                               │
                                       │                               │
    eq_4_2, denom/numer ─ lemma_4_1 ─┐ │                               │
    slice_* , ae_h' ───── eq_4_3 ────┼ eq_5_4 ─┬─ local_curvature ─ Thm (a)
    eq_5_2 ────────────── lemma_5_1 ─┘         │
                                        integrable_DN ─ eq_7_1 ─┬─ prop_7_1_BV ──┐
                                                                └─ prop_7_1_W11 ─┼ local_normal ─ Thm (b)
                                        hausdorff_iff_E, exists_chart, 2 axioms ─┘

## 5. Work packages, in suggested order

Line counts are rough guesses, not measurements.

| # | Content | Route and Mathlib tools | Lines | Risk |
|---|---|---|---|---|
| 1 | `lemma_5_1`, `eq_5_2` | components of `{h'≠0}` (countable: `Set.PairwiseDisjoint.countable_of_isOpen`); `lintegral_image_eq_lintegral_abs_deriv_mul`; Hölder `ENNReal.lintegral_mul_le_Lp_mul_Lq` | 250 | medium |
| 2 | §5 of the file | quotient/sqrt derivatives; mean value inequality; FTC; arctan and log primitives; Tonelli | 350 | low |
| 3 | `integrable_DN`, `eq_7_1`, `prop_7_1_*` | 1-D integration by parts on each side; dominated convergence; `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` for "W11 ⇒ E null" | 350 | medium |
| 4 | `lemma_3_1`, `eq_3_3`, `null_zeros` | `ContDiffAt.toOpenPartialHomeomorph`; Hölder regularity of the inverse by hand; `lintegral_image_eq_lintegral_abs_det_fderiv_mul` | 400 | medium |
| 5 | §1, §3 of the file | implicit function theorem; `C^{2,α}` of the implicit function; tangent cone = `ker df`; `LipschitzOnWith.hausdorffMeasure_image_le`; `hausdorffMeasure_prod_real` | 600 | **high** (most API friction) |
| 6 | `hausdorff_iff_E`, `local_curvature`, `local_normal` | assembly; chart changes use the axioms; non-characteristic points are done separately | 450 | medium |
| 7 | `example_8_1` | sanity test of the definitions | 100 | low |

Package 1 is self-contained and is the heart of part (a), so start there. Packages 2 and 3
need only `NormalField`, and can run in parallel with 4 and 5.

Suggested module split: `Defs`, `FunctionSpaces`, `Reduction`, `NormalForm`, `Pointwise`,
`LogIntegral`, `Jump`, `Main`.

## 6. Checking progress

    cd ~/mathlib_env && lake env lean <absolute path>/Theorem11.lean

The unproved statements have been checked by hand only and may still need small
hypotheses adjusted. For example, `exists_charGraph` needs `α ≤ 1`, which was easy to miss.
At the end, `#print axioms` for both theorems should show only the three standard Lean
axioms and the two above.
