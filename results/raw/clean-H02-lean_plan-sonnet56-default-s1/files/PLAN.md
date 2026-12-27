# Formalisation plan for Theorem 1.1

Statements are in `Plan.lean`. It type-checks against the installed Mathlib; every
theorem is `sorry`, so nothing is proved yet.

## 0. Summary

- **Axioms: none are needed.** The only literature results the paper uses that are not
  readily available (BV under C¹ diffeomorphisms, traces of BV functions, AFP §3) can be
  bypassed by one explicit limit computation (step D).
- **The paper's argument looks sound.** I checked the computations in §§2–7 by hand and
  found no error. This is a reading, not a formal verification.
- **Core of the work:** a theorem about a planar `C^{1,α}` field `V` with `V(z₀)=0`,
  `DV(z₀)≠0` (`planar_main`). The Heisenberg geometry is a thin layer around it.

## 1. Modelling decisions

| Paper | Lean | Why |
|---|---|---|
| Surface of class C^{2,α} | `IsSurface`: local level sets `f=0`, `df≠0`, `D²f` locally Hölder | Mathlib's manifold API has no C^{k,α} |
| Characteristic set | `charSet` (horizontal gradient of some C¹ defining function vanishes) | independent of `α` and of `f` (to be proved inside `chartField_props`) |
| Riemannian surface measure σ | `IsSurfaceMeasure`: area formula in all C² charts | Mathlib has no submanifold area measure; `surfaceMeasure_existsUnique` shows the predicate is meaningful |
| BV | L¹ and `|∫u ∂ⱼφ| ≤ C sup|φ|` | equivalent to "derivative is a finite measure" (AFP Prop. 3.6); Mathlib's `BoundedVariation` is 1-D |
| W^{1,1} | L¹ weak gradient against `C_c^∞` | Mathlib's Sobolev spaces are Bessel potential spaces on the whole space |
| Function spaces on S | `OnSurface`: in *every* C² chart | strongest reading; no choice of atlas |
| `∫|H| dσ ≤ Cr` | `∫⁻ ‖H‖ₑ` | a Bochner integral of a non-integrable function is `0`, which would make the bound vacuous |
| `H` | `meanCurv f`, quantified over all defining functions | avoids a global choice of sign |

`example_8_1` is an acceptance test: it fails if `charSet`, `IsSurface` or `IsW11` has been
set up so that the theorem is trivially true.

## 2. Deviations from the paper

1. **No left translation (§2).** At a characteristic point the tangent plane is `D_p`,
   which projects isomorphically to the (x,y)-plane. So `S` is a graph there, and
   `∂ₓV₂ − ∂ᵧV₁ = 1` holds at any base point.
2. **§7 is done in the original coordinates.** Instead of proving BV in normal coordinates
   and composing with Φ, pass to the limit in `N_ε = V/(|V|²+ε²)^{1/2}` directly
   (`jump_formula`). This gives BV and both directions of the W^{1,1} equivalence.
3. **Every chart is treated directly.** In a C² chart `F`, the field
   `chartField f F = (X₁f, X₂f)∘F` is again C^{1,α} with non-zero derivative at its zeros.
   So `planar_main` applies to it, and no chart-change lemma for BV or W^{1,1} is needed.
4. **Prop. 7.1** is still stated (`prop_7_1`, `prop_7_1_bv`), but the main theorem no
   longer depends on it. It is the `Φ = id` case of `jump_formula`.

To follow §7 literally instead, you would need to prove, or assume, AFP Theorem 3.16
(composition) and the trace/jump theorem. I do not recommend it.

## 3. Proof steps

Difficulty: S = routine, M = some real work, L = substantial.

### A. Planar estimates (§§4–5): start here, no dependencies

**`lemma_5_1` (M).**
- Split `(-r,r)` into the zero set of `h'` and the connected components `I` of its
  complement (`connectedComponentIn`; countably many).
- On `I`, `h` is strictly monotone. Substitute with
  `lintegral_image_eq_lintegral_abs_det_fderiv_mul` or its 1-D form.
- If `h'` has no zero there is one component, bounded by the L¹ norm of `F_r`.
  Otherwise `|h(I)| ≤ K|I|^{1+α}`, and Hölder with `p=(1+α)/α` applies
  (`ENNReal.lintegral_mul_le_Lp_mul_Lq`).
- Auxiliary: `∫_ℝ log(1+s⁻²)^p ds < ∞` for `p ≥ 1`, then scaling.
- `L = 0` needs no separate case in Lean if the bounds are written with `≤`.

**`lemma_4_1` (S).** Differentiate, then use the identity
`b − x bₓ = h + ∫₀ˣ (bₓ(s,y) − bₓ(x,y)) ds` and `x²+h² ≤ (2+2L²)(x²+b²)`.
The operator norm is bounded by the two partial derivatives.

**`estimate_4_3` (M).** Tonelli, x first: `∫|h|/(x²+h²) ≤ π`,
`∫|x|/(x²+h²) = log(1+r²/h²)`, `∫|x|^{α−1} = 2r^α/α`. Discard the countable set
`{h=0, h'≠0}`.

**`estimate_5_4` (S).** Combine 4.3 and 5.1, using `r^{1+α} ≤ r`.

### B. Normal form (§3)

**`lemma_3_1` (M/L).**
- Pick the non-zero column of `DV(z₀)`; `(c,s)` rotates it to the first axis.
- Take `Φ z = (Z₁ z, z.2 − z₀.2)`, or `(Z₁ z, z.1 − z₀.1)`. The subtraction is needed
  because we no longer translate to 0.
- Use `ContDiffAt.toOpenPartialHomeomorph`.
- The work is Hölder continuity of `D(Φ⁻¹) = (DΦ∘Φ⁻¹)⁻¹`. Write a small library for
  `LocHolderOn`: composition with C¹ maps, sums, products, inversion of linear maps.
  Step E reuses it.

**`exists_setup` (S).** Compactness turns local Hölder bounds into a uniform one on the
closed square.

### C. Consequences in the original coordinates (§6)

- `{V=0}` near `z₀` is `Φ⁻¹({0}×E)`, hence Lebesgue-null
  (`addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`).
- `∫_{ball ρ} ‖DN‖ ≤ Cρ`: chain rule, `N = Rᵀ Ñ∘Φ`, change of variables, and
  `Φ(ball ρ) ⊆ sq (Λρ)`. (M)

### D. Jump formula (replaces §7)

**`jump_formula` (L), the main new argument.**
1. `N_ε` is C¹, so `∫N_ε ∂ⱼφ = −∫∂ⱼN_ε φ`.
2. Off `{V=0}`: `∂ⱼN_ε = (|V|/ρ_ε)³ ∂ⱼN + ε² ∂ⱼV/ρ_ε³`, where `ρ_ε² = |V|²+ε²`.
3. The first term tends to `∂ⱼN` with domination by `|∂ⱼN| ∈ L¹` (step C).
4. In the second, substitute `z = Φ⁻¹(u,v)`, then `u = εs`. It is dominated by
   `C(1+s²)^{-3/2}`.
5. Pointwise: if `v ∉ E` the limit is 0. If `v ∈ E` then `b(εs,v)/ε → s·bₓ(0,v)`.
   Also `h'(v)=0` except for countably many `v`.
6. `∫ds/(1+s²(1+β²))^{3/2} = 2/√(1+β²)` gives `jumpTerm`.

So a single dominated convergence in `(s,v)` does it. I checked the final formula
numerically on one non-trivial `Φ`, `b` and rotation, with `b(0,·)=0`; both sides agreed
to all printed digits. A case with `E` a proper subset was not tested.

**`planar_main` (M).**
- *BV:* `jump_formula` with `‖DN‖ ∈ L¹` and `jumpTerm` bounded by `C sup|φ|`.
- *`H¹=0 ⇒ W^{1,1}`:* `v ↦ Φ⁻¹(0,v)` is bi-Lipschitz and `μH[1] = volume` on ℝ. So the
  relevant part of `E` is null, `jumpTerm = 0`, and `DN` is the weak gradient.
- *`W^{1,1} ⇒ H¹=0`:* the weak gradient equals `DN` a.e.
  (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` off `{V=0}`). So `jumpTerm = 0`
  for all `φ`. Around each zero pick `j` with `∂ⱼΦ₁ ≠ 0`, `i` with `(Rᵀn⁺)_i ≠ 0`, and a
  bump `φ ≥ 0`. The integrand then has one sign, so `E` is null nearby. Finish with
  Lindelöf.

### E. Geometry

| Statement | Size | Idea |
|---|---|---|
| `graph_at_char` | M | implicit function theorem in `t`, plus Hölder calculus |
| `graphField_props` | S | symmetry of `D²g` |
| `chartField_props` | M | `chartField f F = λ · (V_g∘τ)` near a zero, with `λ = ∂ₜf∘F` and `τ = proj∘F` a C² diffeomorphism |
| `abs_meanCurv_indep` | M | since `|N|=1`, `H` only involves the derivative of `N` along `N^⊥`, which is tangent to `S`; and `N_f = ±N_{f'}` on `S` |
| `exists_chart` | S | graph parametrisation in whichever coordinate has `∂ᵢf ≠ 0` |
| `surfaceMeasure_existsUnique` | M/L | countably many charts, disjointify, push forward `areaDensity`; overlaps agree by change of variables |

The paper states without proof that `H` depends on `f` only up to sign. It is
`abs_meanCurv_indep` here.

### F. Assembly

**`theorem_1_1_a` (M).**
- σ-nullity: in each graph chart `charSet` lies over a null set, and σ has a density.
  Then use second countability.
- Non-characteristic `p`: `H` is bounded nearby and `σ(ball p r) ≤ Cr²`.
- Characteristic `p`: `ball p r ∩ S` lies over a disc of radius `r` about `proj p`,
  `meanCurv f = ±div N` by `abs_meanCurv_indep`, `|div N| ≤ 2‖DN‖`, the density is
  bounded, and then apply `planar_main`.

**`theorem_1_1_b` (M).**
- In a chart, `ν∘F = (N₁, N₂, (x N₂ − y N₁)/2)` with `(x,y) = proj∘F ∈ C²`. Multiplying
  by C¹ functions preserves BV and W^{1,1}, and `N` can be recovered from the first two
  components.
- Away from zeros `N` is C¹. At zeros use `planar_main`.
- `F` is bi-Lipschitz on compact sets, so `H¹` of the planar zero set vanishes iff
  `H¹` of `charSet ∩ F''ball` does. Cover `charSet ∩ U` by countably many such pieces.

## 4. Order of work and risks

1. A (`lemma_5_1`, `lemma_4_1`, 4.3, 5.4): the heart of part (a), testable on its own.
2. B and C.
3. D.
4. E, then F. The surface measure can be done in parallel at any point.

Risks, in the order I would watch them:
- **Hölder calculus** (B, E): little ready-made support, so expect boilerplate.
- **`jump_formula`** (D): the domination and change of variables need care with
  extension by zero outside the chart domain.
- **Interface lemmas** (E): several identifications between `ℝ³`, `ℝ × ℝ` and `fderiv`
  components. Settle `simp` lemmas for `pd`, `X1f` and `X2f` early.
- **The `sorry`ed statements may still need small hypothesis changes.** Type-checking
  does not show that they are provable.

Not planned: Example 8.2 and the rest of §8, which are not part of Theorem 1.1.
