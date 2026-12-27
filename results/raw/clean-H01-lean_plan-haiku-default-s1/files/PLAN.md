# Formalisation plan: Theorem 1.1 (horizontal mean curvature in H¹)

Source: `paper.pdf` (Horizontal mean curvature and the horizontal normal near characteristic points in the Heisenberg group).
Skeleton: `HorizCurv/Statements.lean`. It compiles against the installed Mathlib (`lake env lean`) with only `declaration uses sorry` warnings. Every proof is a `sorry`. There are 3 axioms, all standard results from the literature that Mathlib lacks.

## 0. Scope and reading taken

- Formalise **both parts of Theorem 1.1**: (a) `σ(C(S)) = 0` and the quantitative bound `∫_{S∩B(p,r)} |H| dσ ≤ C r`; (b) `ν ∈ BV_loc`, and `ν ∈ W^{1,1}_loc ⇔ ℋ¹(C(S)∩U) = 0`.
- Section 8 (examples) is not part of Theorem 1.1, so it is left out.
- Everything the paper proves (Lemmas 2.1, 2.2, 3.1, 3.2, 4.1, 5.1, Prop. 7.1, Thm. 1.1) is a `theorem` with `sorry`. None is an axiom.

## 1. Errata and gaps found while checking the paper

I checked each step by hand. The argument is sound; these are the issues.

1. **(1.1) typo.** The paper writes `X₁ = ∂x − y²∂t`, `X₂ = ∂y + x²∂t`. With those fields `[X₁,X₂] = (2x+2y)∂t ≠ ∂t`. The intended fields are `∂x − (y/2)∂t`, `∂y + (x/2)∂t`, which match (2.1) and (2.3). The skeleton uses the `/2` version.
2. **Lemma 4.1 constant.** The paper writes `x² + h² ≤ (2+2L²)x² + b²`. Since `h² ≤ 2b² + 2L²x²`, the correct bound is `x² + h² ≤ (1+2L²)x² + 2b² ≤ 2(1+L²)(x²+b²)`. Only constants change.
3. **Lemma 3.1, case `∂ₓV(0) = 0`.** "Argue in the same way" hides a step. One needs `R` rotating `∂ᵧV(0)` to `|∂ᵧV(0)|e₁` and `Φ = (Z₁, x)`, with `det DΦ(0) = −|∂ᵧV(0)| ≠ 0`. That `∂ᵧV(0) ≠ 0` follows from (2.3), since `∂ₓV₂(0) = 1 + ∂ᵧV₁(0)`.
4. **Lemma 5.1, Lean convention.** `log(1 + r²/0²) = ∞` in the paper, but Lean gives `0`. The two integrals agree because `{h = 0, h' ≠ 0}` is discrete and the integrand is `0` where `h' = 0`.
5. **Theorem 1.1(b), "iff".** The forward direction needs Lindelöf to pass from local `W^{1,1}` at each `p ∈ C(S)` to `ℋ¹(C(S)∩U) = 0`. The paper says this in one sentence.
6. **Definitions missing from the paper.** `BV_loc(S∩U)` and `W^{1,1}_loc(S∩U)` are defined only as "through local coordinates of class C²". The skeleton makes this precise with `C²` graph/parametrisation charts (`IsC2ParamAt`, `IsLocBVSurface`, `IsW11LocSurface`). Also, `C(S)` and `σ` are not defined formally. We use `IsCharPt` (horizontal gradient of a local defining function vanishes) and `IsRiemannSurfMeasure` (locally `ρ·ℋ²⌞S` with `ρ` continuous and positive).

## 2. Architecture

Three layers. Layer A is the bulk of the mathematics; Layers B and C are plumbing.

- **A. Planar analysis** (§§3–7 core). Statements are about `b : ℝ² → ℝ`, `h = b(0,·)`, `N = (x,b)/|(x,b)|`, with `IsC1Alpha`, `deriv`, `fderiv`, `lintegral`, `intervalIntegral`. Mathlib has the needed tools: Fubini, `HolderOnWith`, `ContDiffOn`, `intervalIntegral`.
- **B. Heisenberg geometry** (§2, §6). Vector fields `X1`, `X2` (as `fderiv` on `ℝ×ℝ×ℝ`), group law `mulH`, `HMC`, `nuEuclid`, `IsLocalDefining`, `IsEmbeddedC2AlphaSurface`, `IsCharPt`. Left invariance is Lemma 6.0.
- **C. Measure, BV, Sobolev** (§§6–7). `TV` and `IsLocBVPlanar` (by sup over test fields), `IsW11LocPlanar` (weak partials), surface versions via charts, `IsRiemannSurfMeasure`. The Hausdorff measure is `Measure.hausdorffMeasure` (exists in Mathlib).

## 3. Axioms (the only non-proved inputs)

| Axiom | Why it is needed | Standard reference |
|---|---|---|
| `holder_inverse_function_theorem` | Lemma 3.1 (`Φ` is a `C^{1,α}` diffeo) | Mathlib has the `C^k` inverse function theorem (`HasStrictFDerivAt.localInverse`), not the `C^{1,α}` version with Hölder inverse derivative. |
| `holder_graph_representation` | Reduction to `t = g(x,y)` at a characteristic point (§2) | Implicit function theorem, Hölder version. Mathlib has the `C^k` version only. |
| `bv_w11_invariant_under_diffeo` | Composition with `Φ`, `G` (Thm 1.1(b) proof, §3 and §7) | Ambrosio–Fusco–Pallara, Thm 3.16; Sobolev chain rule. Not in Mathlib. |

Only three axioms are needed. Everything else is proved from Mathlib or from the paper's own lemmas. Two standard facts are used implicitly and can also be proved in Lean with Mathlib tools: the Hausdorff-measure bound for Lipschitz images (for the `ℋ¹` null-set arguments), and the fact that a `C¹` curve has Lebesgue measure zero in `ℝ²`.

## 4. Statement inventory (in `Statements.lean`)

Definitions: `sq`, `dball`, `eballH`, `pX`, `pY`, `IsC1Alpha`, `IsC2Alpha`, `X1`, `X2`, `mulH`, `invH`, `Wfun`, `nuCoeff`, `nuEuclid`, `HMC`, `IsLocalDefining`, `IsEmbeddedC2AlphaSurface`, `IsCharPt`, `charSet`, `IsRiemannSurfMeasure`, `TV`, `IsLocBVPlanar`, `IsW11LocPlanar`, `IsC2ParamAt`, `IsLocBVSurface`, `IsW11LocSurface`, `planarV`, `Nplanar`, `IsO2`, `Vn`, `Nn`, `hfun`, `Nplus`, `Nminus`.

Intermediate results:

| Paper | Lean name | Content |
|---|---|---|
| Lemma 2.1 | `lemma_2_1_defining_function`, `lemma_2_1_curl` | `X_i(t−g) = V_i`; curl identity `∂ₓV₂ − ∂ᵧV₁ = 1` |
| Lemma 2.2 | `lemma_2_2_divergence` | `H = div N` where `V ≠ 0` |
| Lemma 3.1 | `lemma_3_1_normal_form` | Normal form `R V(z) = (Φ z₁, b(Φ z))` |
| Lemma 3.2 | `lemma_3_2_char_projection_null` | Projection of `C(S)` is Lebesgue-null |
| Lemma 4.1 | `lemma_4_1_pointwise_bound` | Pointwise bound (4.1) on `|DN|` |
| Prop 4.2 | `prop_4_2_integrated_bound` | Integrated bound (4.3) |
| Lemma 5.1 | `lemma_5_1_log_integral` | `∫ |h'| log(1 + r²/h²) ≤ C r` |
| (5.4) | `cor_5_4_DN_L1` | `∫_{Q_r} |DN| ≤ C r` |
| Lemma 6.0 | `lemma_6_0_left_invariance` | `H` is left-invariant (needed for translation in §6) |
| Prop 7.1 | `prop_7_1_jump_structure` | Distributional derivative with jump `(N⁺−N⁻)⊗e₁ℋ¹⌞{0}×E` |
| Lemma 7.2 | `lemma_7_2_W11_iff_null` | `W^{1,1}` near `0` iff `E` null |
| Thm 1.1(a) | `thm_1_1_a` | `σ(C(S)) = 0` and `∫_{S∩B(p,r)}|H| ≤ C r` |
| Thm 1.1(b) | `thm_1_1_b` | `ν ∈ BV_loc`, and `W^{1,1}_loc ⇔ ℋ¹(C(S)∩U) = 0` |

## 5. Proof route (per statement)

1. **Lemma 2.1, 2.2.** Direct computation with `fderiv` on `ℝ×ℝ×ℝ`. Chain rule for `fun p => p.2.2 − g(p.1,p.2.1)`. The `X₁` formula needs `fderiv` of `(x,y,t)↦ t−g(x,y)` at `(1,0,−y/2)`. The `HMC` formula then follows from the `X₁(X₁f/W)` chain rule, using `W ≠ 0`. Estimated effort: small to medium.
2. **Lemma 3.1.** Build `R` from the nonzero column of `DV(0)` (from the curl identity). Set `Φ(x,y) = (Z₁,y)`. Apply `holder_inverse_function_theorem`. Then `b = Z₂∘Φ⁻¹`. Medium. The `O(2)` condition is `IsO2`.
3. **Lemma 3.2.** `V = 0 ⇔ u = 0 ∧ b(0,v)=0`, so the zero set is `Φ⁻¹({0}×E)`, contained in a `C¹` curve. Use Mathlib's null-set lemmas for Lipschitz/`C¹` images. Small.
4. **Lemma 4.1.** Direct calculation. The `fderiv` formulas (4.2) are `(b−xb_x)(b,−x)/ρ³` and `x b_y(−b,x)/ρ³`. Then the Hölder estimate for `b − x b_x` and for `b_y`, and the denominator comparison. Medium; the main technical work in Layer A.
5. **Prop 4.2.** Integrate (4.1) in `x` first. `∫ |h|/(x²+h²) dx = π` for `h ≠ 0`; `∫ |x|/(x²+h²) dx = log(1+r²/h²)`; `∫ |x|^{1+α}/(x²+h²) ≤ ∫ |x|^{α−1}`. Then the `y`-integration with Fubini. Medium.
6. **Lemma 5.1.** This is the key one-variable argument. Splitting `{h' ≠ 0}` into intervals `I_j`. Each `I_j` has an endpoint in `{h'=0}`, so `|J_j| ≤ K|I_j|^{1+α}`. Hölder with `p = (1+α)/α`, and the scaling `F_r ∈ L^p` with norm `c_p r^{1/p}`. Use `MeasureTheory.integral_union`/`intervalIntegral` substitution and `Hölder` (`MeasureTheory.integral_mul_le_Lp_mul_Lq`). Hardest elementary step; expect a few hundred lines.
7. **Cor 5.4.** Combine Lemma 4.1, Prop 4.2 and Lemma 5.1. Small.
8. **Thm 1.1(a).** Regular points: `H` continuous, `σ(B(p,r)∩S) ≤ Cr²`. Characteristic points: translate by `invH p` (Lemma 6.0), use the normal form at `0`, change variables (3.3) with `Φ` bi-Lipschitz, then Cor 5.4. Null `C(S)` via Lemma 3.2 and bounded density of `σ`. Medium to large (measure-theoretic bookkeeping: `lintegral` change of variables, `withDensity`).
9. **Prop 7.1.** The distributional derivative of `N` by integration by parts on `(−r₀,0)` and `(0,r₀)` for a.e. `y`, Fubini, and the boundary term `N⁺−N⁻` from the limits at `x → 0±`. Medium.
10. **Lemma 7.2.** Jump part vanishes iff `ℋ¹(E∩(−r,r)) = 0`, since `|N⁺−N⁻| = 2` on `E`. Medium.
11. **Thm 1.1(b).** Reduction via `holder_graph_representation` and `bv_w11_invariant_under_diffeo`, then Lemma 7.2. The "iff" needs the Lindelöf covering (paper's final sentence). Medium.

Rough total: about 1500–3000 lines of Lean beyond the statements. Layer A (Lemmas 4.1, 5.1, Prop 4.2, Prop 7.1) is the core. Layer C (BV/Sobolev on surfaces) is the most fiddly.

## 6. Mathlib gaps and risks

- **No BV or `W^{1,1}` on `ℝⁿ`** in Mathlib (`BoundedVariationOn` is 1-D; the vector-measure BV is different). We define them by test-function sup, as in `TV`. The definition must be checked against the usual one (Ambrosio–Fusco–Pallara Def. 3.1).
- **No `C^{1,α}`/`C^{2,α}` calculus.** We state it as `ContDiffOn` plus `HolderOnWith` on `fderivWithin` / `iteratedFDerivWithin`. Mathlib has `ContDiffOn` and `HolderOnWith`, but not Hölder-inverse or Hölder-implicit theorems. These are the axioms above.
- **Riemannian surface measure.** Not in Mathlib. We define it as `ρ·ℋ²⌞S` with continuous positive `ρ`, which is the standard form for the induced measure. We use the sup-metric Hausdorff measure on `H3`. This differs from the Euclidean one by bounded factors locally, which does not change any statement.
- **Lean's division-by-zero convention.** Affects `r²/h²` (only on null sets, see erratum 4) and the normalised field `N` (only on the null set `{x=0, h=0}`). Both are harmless.
- **`fderiv` at points where the function is not differentiable** returns junk in Lean. Every statement that involves `DN` or `H` either restricts to `V ≠ 0` (Lemma 4.1, Lemma 2.2 via `hVne`) or integrates over a set where it is a.e. defined.
- **Two different "BV/W^{1,1}" conventions.** The paper uses charts; our definitions use `C²` parametrisations. The axiom `bv_w11_invariant_under_diffeo` is stated for planar maps, so it applies after pulling back through charts.

## 7. Suggested order of work

1. Discharge Lemmas 2.1, 2.2 (small, fixes conventions).
2. Lemmas 4.1, Prop 4.2, Lemma 5.1, Cor 5.4 (the analytic core, no measure theory beyond Fubini).
3. Lemma 3.1 and 3.2 (needs the axiom `holder_inverse_function_theorem`).
4. Thm 1.1(a) (combines the above with the measure bookkeeping).
5. Prop 7.1, Lemma 7.2, Thm 1.1(b).

Each step can be checked independently with `lake env lean`, because each statement is self-contained.
