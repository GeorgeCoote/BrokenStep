# Formalisation plan for Theorem 1.1

Statements are in `HeisenbergMC.lean`. It type-checks against the installed Mathlib with 41 `sorry`s
and 3 axioms. **Nothing is proved yet.** Type-checking shows the statements are well formed, not
that they are true; I checked that by hand only.

## 1. Assessment of the paper

I checked the computations in §§2–7 by hand and found no errors. These points are brief or
implicit in the paper and need their own lemmas:

| Point | Lean | How to prove it |
|---|---|---|
| `H` and `C(S)` do not depend on `f` (asserted after (1.2)) | `defining_indep`, `nu_sign` | On `S`, `hgrad g = λ · hgrad f` with `λ ≠ 0`. Since `\|ν\| = 1`, `H` involves only the derivative of `ν` along the horizontal vector `ν₂X₁ − ν₁X₂`, which is tangent to `S`. So `H` depends only on `ν` restricted to `S`. |
| `σ` exists and has a density in coordinates | `exists_surfaceMeasure` | Area formula |
| Passing between `C²` charts in (b) | used with `BVLoc_comp`, `W11Loc_comp` | Project the chart onto the graph chart; the inverse function theorem applies |
| Translated graph is again an admissible `f` and chart | `graph_isDefiningFn_isPatch` | `leftTr (-p)` inverts `leftTr p` |

## 2. Modelling decisions (please check these; they fix what the theorem means)

- **Ambient space** is `EuclideanSpace ℝ (Fin 3)`, so `ball` and `μH[1]` are Euclidean.
- **Planar space** is `ℝ × ℝ`, which makes Fubini easy. Its built-in norm is the sup norm, so
  `nrm` is defined for the Euclidean norm. `dnorm` is an ℓ¹ norm of `DN`, comparable to Frobenius.
- **Surface** means: locally the regular zero set of a `C^{2,α}` function. This covers
  non-closed and non-orientable surfaces.
- **`σ`** is described by a predicate (`IsSurfaceMeasure`): `√det(Gram)` in every `C¹` patch.
  Theorem 1.1(a) then holds for every such `σ` and needs no axiom. Only existence needs one.
- **`H` and `ν` at characteristic points** take Lean junk values (`0⁻¹ = 0`). This is harmless
  because `C(S)` always has zero area, so these values affect no integral in (a) or (b).
- **`L¹_loc`** is stated as `IntegrableOn` plus the bound. Without the first part the Bochner
  integral of a non-integrable function would be `0` and the bound would hold vacuously.
- **BV and W^{1,1}** are defined locally with `C¹_c` test functions. `BVOn` bounds the
  distributional derivative without constructing it as a measure, so Riesz representation is not needed.
- **(b)** quantifies over all `C²` patches of `S ∩ U`.

## 3. Axioms

| Axiom | Source | Used for |
|---|---|---|
| `area_formula` | Federer 3.2.3, 3.2.5 | only non-vacuity (`exists_surfaceMeasure`) |
| `BVLoc_comp` | Ambrosio–Fusco–Pallara, Thm. 3.16 | the `C^{1,α}` change `Φ`; chart changes |
| `W11Loc_comp` | Ziemer, *Weakly Differentiable Functions*, Thm. 2.2.2 | same |

The reference numbers are from memory (we are offline), so check them before citing. None of the
three is a result of the paper. All could be proved later: the composition axioms by mollification
and change of variables.

## 4. One deliberate departure: Proposition 7.1

The paper gets BV by mollifying and using lower semicontinuity, then identifies `[DN]` using BV
trace theory. Mathlib has neither. Formula (7.1) can be proved directly:

- **`x`-derivative** (`distrib_x`). For a.e. `y`, `∂ₓN(·,y)` is integrable (by (5.4) and Fubini)
  and `N(·,y)` is `C¹` on each side of `0`. Apply the fundamental theorem of calculus on each side.
  The boundary terms give `−(N⁺ − N⁻) φ(0,y)`, which vanishes for `y ∉ E`.
- **`y`-derivative** (`distrib_y`). For each `x ≠ 0`, `N(x,·)` is `C¹`. Integrate by parts, then Fubini.

BV follows at once. For W^{1,1}: if `|E ∩ (−r,r)| = 0` the jump term vanishes. Conversely,
suppose a weak derivative exists. Test against `η(x/δ) ψ(y)` and let `δ → 0`. This gives
`∫_E jump₀ ψ = 0`, where `jump₀ = 2/√(1+bₓ²) > 0`, so `|E ∩ (−r,r)| = 0`.

This removes mollification and the trace theorem, and needs no extra axiom.

## 5. Dependency structure

```
curl_Vg, exists_graph_at_char, C1a_Vg
        └─> normal_form (3.1) ─> exists_normalForm
                                   ├─> pointwise_bound (4.1) ─> integrated_bound (4.3) ─┐
   logKer_scaling, monotone_piece ─┴─> log_integral (5.1) ──────────────────────────────┴─> main_estimate (5.4)
main_estimate ─> planar_estimate ─> theorem_1_1_a   (+ defining_indep, estimate_noncharacteristic)
main_estimate ─> integrable_pd_N ─> distrib_x, distrib_y ─> N_BV, N_W11_iff
        └─> theorem_1_1_b   (+ char_length_iff, BVLoc/W11Loc calculus, nu_sign)
```

## 6. Work order

Line counts are rough guesses, meant for comparing stages.

**Stage 1: analytic core (~400 lines).** Self-contained and the most distinctive mathematics, so do it first.
- `logKer_memLp`: compare `log(1+s⁻²)^p` with `C·|s|^(-1/2)` near `0`.
- `logKer_scaling`: linear substitution.
- `monotone_piece`: Darboux gives a constant sign of `h'`
  (`hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne`). Then use
  `lintegral_image_eq_lintegral_abs_deriv_mul` and `ENNReal.lintegral_mul_le_Lp_mul_Lq`
  with `p = (1+α)/α`.
- `log_integral`: the components of `{h' ≠ 0} ∩ (−r,r)` are open (`IsOpen.connectedComponentIn`),
  disjoint and countable, with total length `≤ 2r`. Treat separately the case where `h'` has
  no zero. Otherwise each component has a zero of `h'` at an end, so `|h'| ≤ K·length^α`.
- `norm_pd_N`, `pointwise_bound`: quotient rule, mean value theorem, and FTC for the remainder.
- `integrated_bound`: Tonelli, then the two explicit `x`-integrals (`arctan`, `log`). The zeros of
  `h` with `h' ≠ 0` are isolated, hence countable.

**Stage 2: distributional identities (~300 lines).** `traces`, `integrable_pd_N`, `distrib_x`,
`distrib_y`, `N_BV`, `N_W11_iff`, as in §4.

**Stage 3: normal form (~350 lines).**
- `normal_form`: `HasStrictFDerivAt.toOpenPartialHomeomorph` applied to `(Z₁, y)` or `(Z₁, x)`.
  The work is showing the inverse is `C^{1,α}`: `D(Φ⁻¹) = (DΦ ∘ Φ⁻¹)⁻¹`, with `Φ⁻¹` locally
  Lipschitz and matrix inversion smooth.
- `exists_normalForm`: compactness on a small closed square.
- `planar_estimate`: `lintegral_image_eq_lintegral_abs_det_fderiv_mul`. The zero set maps into
  `{0} × ℝ`, which is null.

**Stage 4: geometry (~700 lines).** Probably the most tedious stage, and the biggest risk.
- Translation lemmas, graph lemmas, `curl_Vg` (symmetry of the second derivative,
  `ContDiffAt.isSymmSndFDerivAt`).
- `exists_graph_at_char`: implicit function theorem, keeping track of Hölder regularity.
- `defining_indep`, `nu_sign`: see §1.
- `estimate_noncharacteristic`: parametrise by whichever coordinate plane is transverse.
- `char_length_iff`: the map is locally bi-Lipschitz; use `LipschitzOnWith.hausdorffMeasure_image_le`,
  `hausdorffMeasure_real` and a countable cover.
- `exists_surfaceMeasure`: density times `μHE[2]` restricted to `S`.
- `W11Loc_of_contDiffOn`, `W11Loc.bvLoc` and the sum and product rules.

**Stage 5: assembly (~250 lines).**

*Theorem 1.1(a).*
1. Non-characteristic `p`: `H` is bounded near `p` and `σ(B(p,r)) ≤ Cr²`.
2. Characteristic `p`: take the graph at `p`. Apply `planar_estimate` to `Vg g`, with `DV(0) ≠ 0`
   from `curl_Vg`.
3. `S ∩ B(p,r)` lies in the image of `disc (C'r)`, and the area density is bounded there.
   Transfer `|H|` using `defining_indep`, `hmc_leftTr` and `abs_hmc_graphFn_le`.
4. `σ(C(S)) = 0`: it is locally null, and `ℝ³` is second countable.

*Theorem 1.1(b).*
1. Away from `C(S)`, `ν` is `C¹`.
2. At `p ∈ C(S)`: `ν` in the graph chart is, up to a constant sign and a constant matrix,
   `(N₁, N₂, (xN₂ − yN₁)/2)`, and `N = R⁻¹ Ñ ∘ Φ`. Push `N_BV` through `BVLoc_comp`.
3. Any other `C²` patch differs from the graph chart by a local `C²` diffeomorphism.
4. `⇐`: `H¹ = 0` gives `|E| = 0` by `char_length_iff`; then apply `N_W11_iff` and `W11Loc_comp`.
5. `⇒`: pull back to `Ñ` near `0`; `N_W11_iff` gives `|E ∩ (−r,r)| = 0`. Cover `C(S) ∩ U`
   by countably many such neighbourhoods.

## 7. Risks and checks

- **Hölder bookkeeping.** `LocHolder` is custom. Build its API (composition, product, inverse)
  before stages 3 and 4.
- **Definitions that are wrong but still type-check.** As an early test, formalise Example 8.1
  (`g = −x²/2 − xy/2`): show `hmc = 0` off `x = 0`, and that `ν` is BV but not W^{1,1}.
  This exercises `IsSurface`, `hmc`, `BVLoc` and `W11Loc` against a known answer.
- **False statements among the `sorry`s.** Constants, junk values and edge cases may need small
  adjustments once proofs are attempted. The two main theorems are the ones to review carefully now.
