# Lean 4 / Mathlib plan: Theorem 1.1 (horizontal mean curvature in the Heisenberg group)

Files:
- `HeisenbergCurvature.lean` — definitions, axioms for standard results, and the intended statements of all key intermediate results. It typechecks with `lake env lean` (Lean 4.37.1, Mathlib as installed). The only warnings are `declaration uses sorry`, one per result still to be proved.
- `PLAN.md` — this file.

## 1. What the file contains

| Layer | Content | Status |
|---|---|---|
| Ambient | `R3 = ℝ×ℝ×ℝ` (coords `(x,y,t)`), `R2`, explicit Euclidean norms/balls, `Qbox r`, `disc r` | defined |
| Hölder classes | `IsC1Alpha`, `IsC2Alpha` via `HolderOnWith` | defined |
| Heisenberg | `X1v`, `X2v`, `X1 f`, `X2 f` | defined |
| Surface | `IsLocalDefining`, `IsEmbeddedC2AlphaSurface`, `CharSet` | defined |
| Curvature | `Wf`, `nuV`, `Hc` (= `X₁(X₁f/W)+X₂(X₂f/W)`) | defined |
| Measure | `IsRiemannianSurfaceMeasure` (continuous positive density w.r.t. `ℋ²`) | defined |
| Function spaces | `IsBVScalar`, `IsBVVec`, `IsW11Scalar`, `IsW11Vec` (planar); `IsC2Chart`, `IsBVSurfaceField`, `IsW11SurfaceField` (surface, via charts) | defined |
| Standard axioms | `c1alpha_inverse_function_theorem`, `bv_line_jump_formula` | axioms (see §3) |
| Section 2 | `curl_identity` (2.3), `H_le_DN` (2.2), `bracket_X1_X2` (sanity), `charSet_iff_tangent` | statements, `sorry` |
| Section 3 | `normal_form` (Lemma 3.1), `change_of_variables` (3.3) | statements, `sorry` |
| Section 4 | `pointwise_bound` (Lemma 4.1), `integrated_bound` (4.3) | statements, `sorry` |
| Section 5 | `log_integral` (Lemma 5.1), `normal_estimate` (5.4) | statements, `sorry` |
| Section 6 | `part_a_local`, `part_a` (Thm 1.1(a)) | statements, `sorry` |
| Section 7 | `jump_formula` (Prop 7.1), `part_b` (Thm 1.1(b)) | statements, `sorry` |
| Main | `theorem_1_1` = `part_a` ∧ `part_b` | proof is the one-line combination; compiles once the parts are proved |

No result of the paper is an axiom. Only the two standard facts in §3 are.

## 2. Dependency graph and proof order

```
curl_identity (2.3) ──► normal_form (3.1) ◄── c1alpha_inverse_function_theorem [axiom]
                              │
                              ▼
                    change_of_variables (3.3)
                              │
pointwise_bound (4.1) ──► integrated_bound (4.3) ──┐
                                                    ├─► normal_estimate (5.4)
log_integral (5.1) ────────────────────────────────┘        │
                                                             ├─► part_a_local ─► part_a (1.1a)
H_le_DN (2.2) ───────────────────────────────────────────────┘
                                                             
normal_estimate + jump_formula ──► part_b (1.1b)
jump_formula ◄── bv_line_jump_formula [axiom] + BV bound on N (from lower semicontinuity)
```

Suggested order of work (each step is independent of the ones after it):
1. `curl_identity`, `H_le_DN`, `bracket_X1_X2` — calculus; `ContDiffAt.isSymmSndFDerivAt` for symmetry of second derivatives.
2. `pointwise_bound` — direct differentiation of `N = (x,b)/√(x²+b²)`; the formulas (4.2) were checked by hand and are correct. Denominator `x²+h² > 0` when `V ≠ 0` (if `x = 0` then `h(y) = b(0,y) ≠ 0`).
3. `integrated_bound` — Tonelli (`lintegral_prod`), plus `∫ |x|/(x²+h²) dx = log(1+r²/h²)`, `∫ |h|/(x²+h²) dx = 2 arctan(r/|h|) ≤ π`, `∫ |x|^{α−1} dx = 2r^α/α`. Mathlib has the arctan and log integrals.
4. `log_integral` — the substitution `τ = h(y)` on each component of `{h' ≠ 0}` (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`/`lintegral` analogue), Hölder with `p = (1+α)/α` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`). The constant `c_p = ‖log(1+s⁻²)‖_{L^p(−L,L)}` is finite. Components of an open set are countable (`IsOpen.exists_iUnion_isOpen_disjoint` / `Set.Countable`).
5. `normal_estimate` — combine 3 and 4 (routine `ENNReal` arithmetic).
6. `normal_form` — from `c1alpha_inverse_function_theorem` with `R` chosen to rotate `∇V₁(0)` (or `∂_yV(0)` if `∂_xV(0)=0`). Uses `DV(0) ≠ 0`, which follows from `curl_identity` at 0.
7. `change_of_variables` — `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` with `|det DΦ⁻¹|` bounded, and the chain-rule bound `‖DN‖ ≤ ‖R‖‖DÑ‖‖DΦ‖`.
8. `part_a_local` — the surface piece: `σ = w · ℋ²⌞S` with `w` bounded on compacts; the graph chart `(x,y) ↦ (x,y,g(x,y))` pushes `ℋ²` to area; translate `p` to `0` (left translation preserves `X_i`, `H`, `C(S)`).
9. `jump_formula` — (i) BV of `N` by the `ε`-regularisation `N_ε = V/(|V|²+ε²)^{1/2}`; the inequality `|DN_ε| ≤ |DN| + Cε²/ρ_ε³` (checked: the difference is `V Vᵀ DV ε²/(ρ_ε³|V|²)`, norm `≤ C ε²/ρ_ε³`); `∫ ε²(x²+ε²)^{−3/2} dx = 2`; lower semicontinuity of total variation. (ii) Identify one-sided limits: `N(x,y) → N^±(y)` as `x → 0^±` on `E` (uses `b(x,y) = x b_x(0,y) + o(x)`). (iii) Apply `bv_line_jump_formula`.
10. `part_b` — chart transfer (`ν = (N₁, N₂, (xN₂−yN₁)/2)` in the graph chart; multiplication by `C¹` functions preserves BV/W^{1,1}); `E∩(−r,r)` null iff `ℋ¹(C(S)∩U′) = 0` via bi-Lipschitz image (Mathlib: `LipschitzOnWith.hausdorffMeasure_image_le`).
11. `part_a` / `theorem_1_1` — assemble. `σ(C(S)) = 0` by covering with countably many chart neighbourhoods (`Set.Countable`, second countability of `ℝ³`).

Items 1–5 are the analytic heart (Lemmas 4.1 and 5.1 and their integration). Item 9 is the largest piece.

## 3. Standard results assumed as axioms

1. `c1alpha_inverse_function_theorem`. Mathlib has the `C^k` inverse function theorem (`HasStrictFDerivAt.to_localInverse`, `ContDiffAt.to_localInverse`), but not the Hölder refinement. Only the `C^{1,α}` regularity of the inverse and the boundedness of both derivatives are needed. This is standard (e.g. Gilbarg–Trudinger Appendix B, or Krantz–Parks).
2. `bv_line_jump_formula`. Statement: for a planar `BV` function that is `C¹` off the segment `{0}×E`, with one-sided limits on `E`, the `x`-derivative equals the classical one plus `(u⁺−u⁻) ℋ¹⌞({0}×E)`, and the `y`-derivative has no singular part. Justification: the Federer–Vol'pert decomposition of `Du` (jump part on the jump set), together with the fact that the Cantor part does not charge sets of finite `ℋ¹`-measure. **The exact theorem numbers in Ambrosio–Fusco–Pallara must be checked against the book; I could not access it offline.** The paper itself cites only "[1, Section 3.8]" for the same step.

Everything else used is in Mathlib (Hölder maps, Hausdorff measure, integration by parts, change of variables, Tonelli, Hölder's inequality, lower semicontinuity of lintegrals) or is a routine calculus identity.

## 4. Points where the paper's argument needs care

These are not errors; I checked each by hand. They are the places where a formal proof will need more than the paper says.

1. **Prop 7.1, jump identification.** The paper's justification is one sentence ("on the line the derivative of a BV function is `(u⁺−u⁻)⊗e₁ H¹`"). That is true for functions that are `C¹` off the line, but it needs the Cantor-part argument (§3, item 2). This is why item 2 is an axiom in the file.
2. **Prop 7.1, BV bound.** The inequality `|DN_ε| ≤ |DN| + Cε²/ρ_ε³` is correct, but it is not stated in the paper with its proof. The proof is the identity `DN_ε − (|V|/ρ_ε)DN = VVᵀDV ε²/(ρ_ε³|V|²)`.
3. **Lemma 5.1, junk values.** `log(1 + r²/h²)` is `+∞` on `{h = 0}`. The paper restricts to the non-zero-derivative part, and the set `{h = 0, h' ≠ 0}` is countable (isolated zeros), so Lean's `r²/0 = 0` convention does not change the integral. The statement in the file uses the Lean convention on purpose.
4. **Constant in (2.2).** The paper's `|H|² ≤ 2|DN|²` (Frobenius) gives `√2`. With the operator norm on the sup-normed `ℝ²`, the constant is `2`. Immaterial, but the Lean statement uses `2`.
5. **Theorem 1.1(b), sign and scaling.** Two defining functions differ by a continuous non-vanishing factor `λ` only; `ν` changes by a locally constant sign. This suffices for the BV/W^{1,1} statements, but `X_i(λf) = λ X_i f` on `S` needs `λ` to be at least continuous up to `S`. This is standard but deserves one line in the formal proof.
6. **Measure.** `σ` is modelled as a continuous positive density w.r.t. `ℋ²` of the sup-normed ambient space. Any smooth Riemannian metric gives this form (the area density of a norm on tangent planes is continuous and positive), so the hypothesis is no weaker than the theorem's.

## 5. Modelling decisions

- Points of `H` are `ℝ×ℝ×ℝ`. `ℝ×ℝ×ℝ` carries the sup norm in Mathlib, so Euclidean balls and norms are explicit. Affects only the definition of `eball`.
- `C(S)` is defined through a local defining function. `charSet_iff_tangent` shows it equals the tangent-plane definition `T_pS = D_p`. Independence of the choice of `f` follows from the same lemma.
- `BV` and `W^{1,1}` are defined directly (total variation via test fields with `|φ| ≤ 1`; weak derivatives via `C¹_c` test functions). Mathlib has no BV theory.
- Surface `BV`/`W^{1,1}` are defined through local `C²` charts `Γ` with `Γ` injective, an immersion, and a homeomorphism onto `S ∩ N`. This is the paper's definition, "defined through local coordinates of class C²". Chart-independence is a lemma still to be proved.
- The integrals in the key estimates are `lintegral` (in `ℝ≥0∞`), avoiding Bochner junk values for non-integrable functions. The log integral is an interval integral, with the integrability that a Lean statement must carry made explicit.

## 6. Current status

- File typechecks: yes (`lake env lean`, no errors).
- Proofs: none yet. 14 result statements carry `sorry` (Lean reports 14 "declaration uses sorry" warnings). `theorem_1_1` is proved from them. Two axioms (§3). The rest of the file is definitions.
- Nothing has been committed to git (the directory is not a repository).
