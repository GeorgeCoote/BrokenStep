# Formalisation plan for Theorem 1.1

Statements are in `Theorem11.lean`. It elaborates against the installed Mathlib with no errors.

**Status:** this is a skeleton. 34 declarations still contain `sorry`. The only argument written out is the characteristic / non-characteristic case split in `theorem_1_1_a_mass`. A statement that type-checks can still be wrong or need extra hypotheses once it is proved.

**On the paper:** I checked the computations of §§2–7 by hand and found no error in the argument. One fact is asserted without proof and must be proved: ν and H depend on `f` only up to sign (see M6).

## 1. Targets

| Paper | Lean |
|---|---|
| (a) σ(C(S)) = 0 | `theorem_1_1_a_null` |
| (a) mass bound O(r), hence H ∈ L¹_loc | `theorem_1_1_a_mass` |
| (b) ν ∈ BV_loc; W^{1,1}_loc iff H¹(C(S)∩U)=0 | `theorem_1_1_b` |

## 2. Modelling decisions

Please check these, because they determine what the theorem means.

| Object | Encoding | Reason |
|---|---|---|
| ℝ³ | `EuclideanSpace ℝ (Fin 3)` | `ball` is the Euclidean ball. |
| Plane | `ℝ × ℝ` | Fubini is direct. The norm is the sup norm, so discs use `enorm2`. |
| \|DN\| | operator norm of `fderiv` | Equivalent to Frobenius; constants absorb the difference. |
| Surface | locally a level set of a `C^{2,α}` function with nonzero gradient | Matches "defining function" in (b). Not assumed closed. |
| C^{k,α} | `ContDiffOn` plus locally Hölder k-th derivative | Uniform constants are introduced only in `Model`. |
| σ | any measure satisfying `IsSurfaceMeasure S G σ` (area formula in every chart) | Mathlib has no Riemannian surface measure. `existsUnique_surfaceMeasure` keeps the theorem from being vacuous. |
| H | `Hf f` for each defining function `f` | Avoids choosing a sign. |
| BV, W^{1,1} | dual and distributional definitions on open planar sets, then pulled back by **all** C² charts | Mathlib has no multivariable BV or domain Sobolev space. |

**Junk values.** A Bochner integral of a non-integrable function is `0`, so every bound on an integral also asserts `IntegrableOn`. `0/0 = 0` makes `unit` and `nu` vanish on the characteristic set, which is a null set.

## 3. Axioms

There are two, both textbook results absent from Mathlib:

- `MemBV.comp_diffeo`: Ambrosio–Fusco–Pallara, Theorem 3.16.
- `MemW11.comp_diffeo`: Ziemer, Theorem 2.2.2.

Both require a C¹ diffeomorphism with bounded derivatives in both directions. Nothing proved in the paper is an axiom. The two could later be proved by smooth approximation.

The trace theory cited in Proposition 7.1 (AFP §3.8) needs no axiom (see M4).

## 4. Where the plan departs from the paper

1. **No left translation (§2).** The graph and normal form are taken at the base point `z₀`. This avoids transporting σ, ν and H under translations.
2. **Proposition 7.1.** Integrate by parts on each coordinate line. This gives formula (7.1) directly, and BV follows from it. The mollification `N_ε` and lower semicontinuity are then unnecessary.
3. **Sign independence** is proved explicitly (`GraphData.H_eq`, `mem_charSet_iff`).

Lemmas 3.1, 4.1 and 5.1 and estimate (5.4) follow the paper.

## 5. Dependencies

```
lemma_5_1_component, integral_Fr_rpow ─► lemma_5_1 ─┐
lemma_4_1 ──────────────────────────────────────────┴► model_estimate
lemma_3_1 ─► exists_model
model_estimate ─► prop_7_1_formula ─► prop_7_1_BV, prop_7_1_W11_iff

model_estimate + lemma_3_1 ─► planar_estimate
prop_7_1_* + lemma_3_1 + [comp_diffeo] ─► planar_normal

exists_graphData + planar_estimate + surface measure ─► mass_char ─┐
surfaceMeasure_ball_le ─► mass_noncar ─────────────────────────────┴► (a)
exists_graphData + planar_normal + chart_transition + [comp_diffeo] ─► (b)
```

## 6. Work packages, in suggested order

Line counts are rough guesses, meant only to compare the packages.

### M1. Lemma 5.1 (about 250 lines, self-contained, do first)
- `integral_Fr_rpow`: substitute τ = rs. For integrability at 0 use `log(1+s⁻²) ≤ C·|s|^(-q)` with `q·p < 1`.
- Component estimate:
  - Hölder continuity and the endpoint limit give `|h'| ≤ K(b−a)^α`, so the image has length at most `K(b−a)^(1+α)`.
  - Change variables with `integral_image_eq_integral_abs_deriv_smul`.
  - Apply `integral_mul_le_Lp_mul_Lq_of_nonneg`.
- Sum over the countably many components of `{h' ≠ 0}`. Work with `lintegral` until the end. Treat separately the case where `h'` never vanishes.

### M2. Lemma 4.1 (about 150 lines)
- Compute `fderiv (unit V)` and the two norms in (4.2).
- Use the mean value inequality for `|b(x,y) − h(y)| ≤ L|x|`.
- Use the fundamental theorem of calculus for `b − x bₓ = h + ∫₀ˣ (bₓ(s,y) − bₓ(x,y)) ds`.

### M3. `model_estimate` (about 200 lines)
- Apply Tonelli, integrating in x first. The three integrals are `2 arctan(r/|h|) ≤ π`, `log(1 + r²/h²)` and `≤ 2r^α/α`.
- The points with `h = 0` and `h' ≠ 0` are isolated, hence countable.

### M4. Proposition 7.1 (about 300 lines)
- `∂ₓ` formula: for a.e. y, split at x = 0 and extend `N(·,y)` to each closed half by its one-sided limit `±Nplus y`. Then integrate by parts. Fubini and M3 give integrability.
- `∂ᵧ` formula: for x ≠ 0, `N(x,·)` is C¹, so there is no jump term.
- W^{1,1} ⇒ null set:
  - Testing away from `{x = 0}` identifies the weak derivative with the classical one, using `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
  - The formula then forces `∫_E ψ(0,y) Nplus y = 0` for all test functions ψ.
  - The first component of `Nplus` is positive, so E is null.
- **Early test of the definitions:** `b(x,y) = x` (Example 8.1) must give `MemBV` and `¬ MemW11`.

### M5. Lemma 3.1 (about 250 lines)
- By the curl identity, one column `c` of `DV(z₀)` is nonzero. Take `R` with `Rc = |c| e₁`.
- Apply `ContDiffAt.toOpenPartialHomeomorph` to `(Z₁(x,y), y − y₀)`, or `(Z₁(x,y), x − x₀)`.
- Hölder continuity of `DΦ⁻¹`: inversion of linear maps is locally Lipschitz, and `Φ⁻¹` is Lipschitz.

### M6. Graph data and sign independence (about 300 lines)
- At a characteristic point `∂ₜf ≠ 0`, since otherwise `∇f = 0`. Apply the implicit function theorem.
- On the graph, `Xᵢf = ∂ₜf · Vᵢ`, which gives `normal_eq`.
- For `H_eq`, let `a` be the unit coefficient vector built from `f`, let `â = V/|V|` (independent of t), and set `F = a − sâ`.
  - F vanishes on the level set `{f = 0}`, so `dF = λ ⊗ df` there.
  - `(a + sâ)·F = |a|² − |â|² ≡ 0`. Differentiating gives `a·λ = 0`.
  - Hence `X₁F₁ + X₂F₂ = W (a·λ) = 0`.

### M7. Surface measure and charts (about 400 lines, mostly infrastructure)
- Existence: take countably many charts, make their images disjoint, and push forward the densities. Compatibility on overlaps is `integral_image_eq_integral_abs_det_fderiv_smul`.
- Also needed: `surfaceMeasure_restrict`, `areaDensity_pos_continuous`, `surfaceMeasure_ball_le`, `exists_chart_at`, `chart_transition`, `GraphData.toChart`.

### M8. Function space basics (about 150 lines)
`MemW11.memBV`, `mono`, `smooth_smul`, `clm_comp`.

### M9. Assembly of (a) (about 200 lines)
- `planar_estimate`: `|Hpl| ≤ C‖DN‖` and `N = Rᵀ Ñ ∘ Φ`. Change variables so that the disc of radius r maps into `Q (Λr)`. The zero set is `Φ⁻¹({0}×E)`, a null set.
- `mass_char`: transfer from σ to the plane. The projection of `S ∩ ball p r` lies in the disc of radius r.
- `theorem_1_1_a_null`: cover `C(S)` by countably many graph neighbourhoods.

### M10. Assembly of (b) (about 250 lines)
- `planar_normal`: `z ↦ graphPt g (Φ⁻¹(0,z))` is bi-Lipschitz. Combine `LipschitzOnWith.hausdorffMeasure_image_le` with `hausdorffMeasure_real`.
- In graph coordinates `ν = s · (N₁, N₂, (xN₂ − yN₁)/2)`. Use `smooth_smul` with the coefficients x and y, then `chart_transition` and `comp_diffeo`.
- For the converse, recover N by linear projection, then cover `C(S) ∩ U` countably.

## 7. Main risks

- **M7** has the most infrastructure and the least mathematical content. Until it is done, everything in the plane can proceed independently.
- **Hölder bookkeeping.** Mathlib has little on C^{k,α} closure under inverses and implicit functions. Expect helper lemmas in M5 and M6.
- **Definition fidelity.** The Example 8.1 test in M4 catches a BV or W^{1,1} definition that is trivially true or false. A second useful check is that `areaDensity` equals `√(1 + |∇g|²)` for a graph with the Euclidean metric.
