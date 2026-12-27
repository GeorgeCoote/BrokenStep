# Formalisation plan for Theorem 1.1

Statements are in [`Skeleton.lean`](Skeleton.lean). It typechecks on Lean/Mathlib v4.37.1:

    cd ~/mathlib_env && lake env lean <path>/Skeleton.lean

State of the file: 38 `sorry`s and 2 axioms. Two results are already handled:

- `hausdorff_graph_le` is fully proved.
- `Profile.main_estimate`, i.e. (5.4), is derived from the still-unproved (4.3) and Lemma 5.1.

A statement that typechecks can still be false or too weak. The statements have been checked by
hand only, except where proved.

## 1. Modelling choices (please confirm these first)

These determine what the final theorem means.

| Paper | Lean | Remark |
|---|---|---|
| Embedded `C^{2,α}` surface | `IsSurface`: locally the zero set of a regular `C^{2,α}` function | `S` need not be closed |
| `ν`, `H` | `nu f`, `meanCurv f` for a defining function `f` | Junk values on `C(S)`, a null set. `abs_meanCurv_eq` shows `\|H\|` depends only on `S` |
| `σ`, Euclidean | `μH[2]` on `ℝ³` | Mathlib's normalisation is `4/π` times area, which only changes `C` |
| `σ`, metric `g` | `μH[2].withDensity √(det g · nᵀg⁻¹n)` | This takes the area formula as the definition |
| `BV`, `W^{1,1}` in the plane | `MemBV`, `MemW11`, via `C¹_c` test functions | Mathlib has neither |
| `BV_loc(S∩U)` | `MemBVLoc`: some `C²` chart around each point | `MemBVLoc.chart` shows the choice is irrelevant |
| `H ∈ L¹_loc`, `O(r)` bound | `LocallyIntegrableOn`, and a bound on `∫⁻` | A Bochner integral is `0` when non-integrable, so a bound on `∫` would be vacuous |

## 2. Axioms

Only two, both about invariance under a `C¹` diffeomorphism with bounded derivatives:

- `memBV_comp_diffeo`: Ambrosio–Fusco–Pallara, Theorem 3.16.
- `memW11_comp_diffeo`: Brezis, Proposition 9.6.

I cited both from memory (this machine is offline), so check the numbering and hypotheses against
the books. Part (a) should use no axioms. Both could later be removed: prove the `W^{1,1}` case by
the chain rule and mollification, and the `BV` case by smooth approximation.

The other literature results the paper leans on are not needed as axioms:

- **BV trace theory** [AFP §3.8] is bypassed (see §4).
- **Lower semicontinuity of total variation** is bypassed too.
- **Area formula:** only the upper bound `μH²(Γ(A)) ≤ M² vol(A)` is used, and it is proved.
- **Inverse and implicit function theorems, 1D and 2D change of variables, Hölder's inequality:**
  in Mathlib.

## 3. Modules and dependencies

    Defs ─┬─ Invariance ── GraphReduction ── NormalForm ──┐
          │                                               ├── MainA
          ├─ Pointwise ── LogIntegral ── MainEstimate ────┘     │
          └─ FunctionSpaces ── Jump (Prop 7.1) ── Surfaces ── MainB

`Pointwise`, `LogIntegral` and `Jump` depend only on `Profile`, so they can be done in parallel
with the geometry.

Line counts are rough guesses, not measurements.

| Module | Main statements | Lines | Difficulty |
|---|---|---|---|
| Invariance (§1) | `mem_charSet_iff`, `abs_meanCurv_eq`, `nu_eq_or_eq_neg`, `*_leftT` | 250 | medium |
| GraphReduction (§2) | `exists_graphData`, `curl_Vg`, `meanCurv_graph` | 250 | medium |
| NormalForm (§3) | `exists_holder_local_inverse`, `exists_normalForm`, `zeros`, `transfer` | 400 | **high** |
| Pointwise (§4) | `Profile.partials`, `pointwise_bound`, `integrated_bound` | 250 | medium |
| LogIntegral (§5) | `lintegral_log_pow`(`_lt_top`), `lintegral_logTerm_component`, `log_integral` | 250 | medium |
| MainA (§6) | `graph_estimate`, `charSet_null`, `theorem_1_1_a`(`_riemannian`) | 200 | medium |
| FunctionSpaces | `MemBV.mul`, `MemW11.mul`, sums, restriction, locality | 200 | low–medium |
| Jump (§7) | `weak_formula_N1/N2`, `memBV_N`, `memW11_N_iff` | 350 | medium–high |
| Surfaces, MainB | `*.chart`, `nu_graph`, `graph_normal`, `theorem_1_1_b` | 400 | **high** |

## 4. Proof routes, including where they leave the paper

### Geometry (§§1–3)

- **`abs_meanCurv_eq`.** The paper asserts this without proof. Write `f' = λf` with `λ ∈ C¹`,
  `λ ≠ 0` (Hadamard lemma in a chart straightening `f`). On `S`, `n'ᵢ = sgn(λ) nᵢ`. The
  derivative of `n` normal to `S` drops out of the divergence because `Σ nᵢ ∂nᵢ = 0`.
- **`exists_graphData`.** Use `contDiffAt_implicitFunction`. The Hölder bound follows from
  `∇g = −(f_x, f_y)/f_t ∘ Γ`.
- **`exists_holder_local_inverse`.** Use `ContDiffAt.toOpenPartialHomeomorph`. Then
  `D(Φ⁻¹) = (DΦ ∘ Φ⁻¹)⁻¹` is Hölder, being smooth ∘ Hölder ∘ Lipschitz.
- **`exists_normalForm`.** A rotation suffices in place of `O(2)`. Split on `∂ₓV(0) ≠ 0`, then
  shrink so that the target is exactly `Q r₀` with `r₀ ≤ 1`.

### Estimates (§§4–5)

- **Squares replace discs.** The sup metric on `ℝ × ℝ` makes `ball 0 r = Q r`, and Fubini is direct.
- **`integrated_bound`.** Use `lintegral_prod_symm` (integrate in `x` first). The arctan and log
  integrals come from FTC. The zeros of `h` with `h' ≠ 0` are isolated, hence countable.
- **`log_integral`.** Index over the connected components of `{h' ≠ 0} ∩ (−r, r)`, which are
  countably many. Use `lintegral_image_eq_lintegral_abs_deriv_mul` on each, then
  `ENNReal.lintegral_mul_le_Lp_mul_Lq`. Treat separately `K = 0`, `h' ≡ 0`, and the case of no
  critical point. For finiteness of `c_p`, use `Real.log_le_rpow_div` with exponent below `1/p`.

### Part (a) (§6)

`hausdorff_graph_le` + `meanCurv_graph` (`|H| ≤ gradNorm`) + `transfer` + `main_estimate`.
Then translate back with `leftT`, which is bi-Lipschitz near `0`. `charSet_null` follows from
`volume_zeros` and `measure_null_of_locally_null`. The non-characteristic case is continuity of
`H` plus `μH²(S ∩ B(p,r)) ≤ Cr²`.

### Proposition 7.1: a more elementary route

The paper mollifies `N`, applies lower semicontinuity, then quotes BV trace theory. Instead,
prove the integration-by-parts formula (7.1) directly (`weak_formula_N1/N2`):

- **In `x`:** for every `y`, apply FTC on `(−r₀,0)` and `(0,r₀)`. The one-sided limits at `0`
  give the jump when `h y = 0`; otherwise `N` is `C¹` across `0`.
- **In `y`:** for every `x ≠ 0`, `N(x,·)` is `C¹`, so there is no boundary term.
- **Then:** apply Fubini, using `DN ∈ L¹` from (5.4).

`BV` follows at once, since `|∫N ∂φ| ≤ ‖DN‖_{L¹} + 4r₀` for `|φ| ≤ 1`.

For "`W^{1,1}` implies null", compare the weak gradient with (7.1) on `φ(x,y) = ψ(y) χ(x/δ)` and
let `δ → 0`. The area term vanishes and the jump term does not depend on `δ`.

### Part (b)

`graph_normal` follows from `memBV_N`, `memW11_N_iff` and the two axioms applied to
`N = Rᵀ Ñ ∘ Φ`. Bi-Lipschitz maps preserve `μH¹`-null sets in both directions. To reach
`theorem_1_1_b`:

1. Change the defining function to `t − g` (`nu_eq_or_eq_neg`).
2. Translate (`nu_leftT`), and check that `leftT p ∘ Γ g` is a chart of `S`.
3. Apply `nu_graph` and the product and sum rules. `N₁`, `N₂` are the first two components of `ν`.
4. Cover `C(S) ∩ U` countably for the "only if" direction.

Items 2 and 4 are glue that has no separate statement in the skeleton yet.

## 5. Order of work

1. **Confirm §1.** Then prove that the surface of Example 8.1 satisfies `IsSurface`, and that its
   characteristic set has positive `μH[1]`. This tests that the definitions are not vacuous.
2. **LogIntegral, Pointwise.** This is the analytic core. It is self-contained and validates `Profile`.
3. **Jump.** This finishes the normal-form results.
4. **Invariance, GraphReduction, NormalForm.** This is the most laborious part.
5. **MainA.** A complete, axiom-free milestone.
6. **FunctionSpaces, Surfaces, MainB.**

Main risks:

- Hölder regularity bookkeeping through the implicit and inverse function theorems.
- Passing between `ℝ × ℝ` (sup norm) and `EuclideanSpace ℝ (Fin 3)`.
- Chart plumbing in part (b).

## 6. Notes on the paper

I found no error in the argument. These points need more detail when formalised:

- Invariance of `H` and `ν` under change of defining function is only asserted (§1, §7).
- The sign in "`ν` changes at most by a sign" is constant only on a small enough neighbourhood.
- Part (b) needs the `W^{1,1}` criterion on arbitrary open sets, not only on the squares `Q r`,
  because chart invariance returns an arbitrary neighbourhood. `memW11_N_iff` is stated that way.
- In Lemma 5.1, the last chain of inequalities drops a factor `r^{1/p}`, using `r ≤ 1`.

Section 8 (examples) is not needed for Theorem 1.1 and is left out, apart from the test in step 1.
