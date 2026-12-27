# Formalisation plan: Theorem 1.1 (horizontal mean curvature near characteristic points)

Files: `HorizontalCurvature.lean` (statements; compiles with 22 `sorry`s, no errors;
check with `cd ~/mathlib_env && lake env lean <abs path>`).

## 1. Scope and modelling decisions

| Object | Lean encoding |
|---|---|
| ℍ ≅ ℝ³, Euclidean metric | `E3 := EuclideanSpace ℝ (Fin 3)`, `p 0, p 1, p 2 = x, y, t` |
| `X₁, X₂` (1.1) | `v1, v2 : E3 → E3`, `Xd v f p := fderiv f p (v p)` |
| `C^{1,α}(U)`, `C^{2,α}(U)` | `IsC1Holder`, `IsC2Holder`: α-Hölder derivative on all of `U` (global on U; equivalent to local on compacts) |
| Embedded `C^{2,α}` surface | `IsC2alphaSurface`: locally a regular level set `IsDefiningFn` |
| Characteristic set | `charSet`: `ker df_p = span{X₁p, X₂p}` (tangent-space definition, independent of `f`) |
| `ν, W, H` (1.2) | `nuH, Wf, Hcurv` |
| `σ` (Riemannian area) | `riemannSurfMeasure S ρ := (𝓗²⌞S).withDensity ρ`, `ρ` continuous, positive |
| BV / W^{1,1} on `S ∩ U` | pull back under every `C²` chart (`C2Chart`) with image in `U` |
| BV / W^{1,1} on planar domains | `IsBVLoc` (via `totalVar`, a sup over C¹_c test fields and functionals), `IsW11Loc` |

Deviations from the paper (all harmless for the theorem):
* `totalVar` uses functionals `ℓ` rather than matrix-valued test fields. Only finiteness is used; it is equivalent for finite-dimensional targets.
* `|tr A| ≤ 2‖A‖` (operator norm) replaces `|H|² ≤ 2|DN|²` (Frobenius).
* Lean division by `0` is used for `ν, H` off `S∖C(S)`. This is harmless because `σ(C(S)) = 0` and BV/W^{1,1} ignore null sets.

## 2. Axioms (literature results not in Mathlib; not proved in the paper)

1. `fedVol_segment`: Federer–Vol'pert restricted to a vertical segment (AFP, Thm 3.78 and §3.8). Used only for the jump formula in Prop 7.1.
2. `bv_comp_biLipschitz`, `w11_comp_biLipschitz`: BV and W^{1,1} are invariant under bi-Lipschitz `C¹` changes of variable (AFP, Thm 3.16). Needed because the normal-form map `Φ` is only `C^{1,α}`, so it is not a `C²` chart change.

Not axioms, to be proved (the paper's own content or Mathlib facts):
* The `C^{1,α}` inverse function theorem for `Φ(x,y) = (Z₁(x,y), y)`: use `HasStrictFDerivAt.to_localInverse`, then Hölder continuity of `DΦ⁻¹`.
* Lipschitz images and null sets: `LipschitzWith.hausdorffMeasure_image_le` (in Mathlib).
* Change of variables: `integral_image_eq_integral_abs_det_fderiv_smul` (in Mathlib).
* Monotone substitution: `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` (in Mathlib).
* Lower semicontinuity of total variation: immediate from the sup definition.
* Whitney's theorem (for Example 8.2) is a standard result. It can be stated as an axiom if Mathlib lacks it.

## 3. Dependency graph and work packages

```
§1 planar reduction ──► §2 normal form (Lemma 3.1) ──► §3 pointwise bound (Lemma 4.1)
                                                            │
1D integrals (4.2) ───────────────────────────────────────►  4.3 integrated bound
                                                            │
§5 log integral (Lemma 5.1)  ◄── sub-lemmas: scaling, monotone subst., Hölder piece,
   (hardest 1D analysis)         interval decomposition of (−r,r)∖Z
                                                            │
                                                  Prop 5.2 (5.4): ∫_{Q_r}|DN| ≤ Cr
                                                            │
              ┌─────────────────────────────────────────────┤
              ▼                                             ▼
 Thm 1.1(a): change of variables,                Prop 7.1: BV of N, jump formula
 σ(C(S)) = 0, H¹-independence                    (uses fedVol_segment)
                                                            │
                                                            ▼
                                       Thm 1.1(b): chart invariance, H¹(C∩U)=0 ⇔ |E|=0
                                                            │
                                                            ▼
                                                 §8 examples (8.1, 8.2)
```

Suggested order: the 1D core (4.2, 5.1 and its sub-lemmas) first, since it has no
dependencies and is where the real analysis lies. Then the planar algebra (§1, §2), then
the normal form, then (a), then Prop 7.1 and (b).

Estimated difficulty (my judgement):
* Easy: 2.1–2.3 (calculus with `fderiv`), 4.2 (1D integrals), `log_scaling`, `H1_image_null_iff`.
* Medium: Lemma 3.1 (Hölder inverse function theorem), Lemma 4.1 (quotient-rule bounds), `monotone_piece_subst`, `open_minus_closed_intervals`.
* Hard: Lemma 5.1 (Hölder + substitution + summation over components), Prop 7.1 (BV structure and jump identification), chart invariance in (b).

## 4. Issues found in the paper (to settle before or during formalisation)

1. **Prop 7.1, jump identification.** The paper writes that the derivative of a BV function on the line `{x = 0}` equals `(u⁺ − u⁻) ⊗ e₁ 𝓗¹`, citing AFP §3.8. The correct justification needs three things: (i) the Cantor part vanishes on `𝓗¹`-σ-finite sets (Federer–Vol'pert); (ii) the one-sided pointwise limits coincide with the approximate traces; (iii) the absolutely continuous part gives no contribution on a Lebesgue-null line. Each is standard. The paper's sketch is correct but thin, and `fedVol_segment` is the precise form it relies on.
2. **§7(b), changing the defining function.** "Two defining functions differ by a continuous factor `λ ≠ 0`" needs a Hadamard-type lemma (for regular level sets, `f₂ = λ f₁` with `λ` continuous). This is standard but unproved in the paper.
3. **§7(b), chart regularity.** The normal form `Φ` is only `C^{1,α}`, not `C²`. So the "local `C²` coordinates" of the statement do not directly give the `BV`/`W^{1,1}` statement in the normal form. Bi-Lipschitz invariance (axiom 2) closes the gap. The paper should say so.
4. **§5, Lemma 5.1.** The constant `C` depends on `r0` through `r0 ≤ 1` (used in `r^{1/p} ≤ 1`). This is harmless, but the statement "depending on h and α only" should read "and on `r0 ≤ 1`". The argument for "every `I_j` has an endpoint in `Z`" should also say that `±r` is not in `Z` when `Z ≠ ∅` and the component is `(−r, r)`. (That case cannot occur when `Z ≠ ∅`, which is fine.)
5. **§4, the set `{h = 0}`.** The points with `h = 0, h' ≠ 0` are isolated, hence countable. The paper says "null set", which is correct. Points with `h = h' = 0` are handled by the `|x|^{1+α}` term alone. No error, but the case split should be explicit.
6. **§2, the Frobenius bound.** `|H|² ≤ 2|DN|²` is correct with Frobenius norm. Either norm works for the argument.
7. **§1 claim `H = ∂ₓN₁ + ∂_yN₂`.** This holds because `N` depends only on `(x,y)` and `X_i` acts on such functions as `∂ₓ, ∂_y`. It is worth stating this explicitly.

None of these changes the truth of Theorem 1.1 as far as I can tell from reading. I did not find a gap in the core estimates (4.1), (5.1), (5.4) or in the proof of (a).

## 5. Checks already done
* Checked by hand: (2.1), (2.3), `Vfield` for `g_h` in §8 (V = (x, x + h(y))), the 1D integrals, the Hölder estimate `∫|h'| ≤ K|I|^{1+α}`, the scaling `τ = rs` in (5.2), the `L^p` Hölder exponent `p = (1+α)/α`, the monotonicity bound `|DN_ε| ≤ |DN|`.
* Examples 8.1 and 8.2 match the theorem.
