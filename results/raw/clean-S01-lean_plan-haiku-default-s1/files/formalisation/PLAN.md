# Formalisation plan: Theorem 1.1 (mirrors of polynomials with real roots)

Source: `paper.pdf` (Theorem 1.1, Sections 2–5).
Skeleton: `MirrorPlan.lean` in this directory. It compiles against Mathlib (v4.37.1) with
**0 errors**, **no axioms**, and **32 `sorry` stubs**, one per statement to be proved.

Check with: `cd ~/mathlib_env && lake env lean <abs path>/MirrorPlan.lean`

## 1. Design decisions

| Decision | Reason |
|---|---|
| Everything parametrised by `T > 0`, interval `Ivl T = [-T,T]` | Sections 4–5 work on `[-64,64]`; the paper says Section 2 holds verbatim on `[-T,T]`. |
| Roots as `r : Fin n → ℝ`, `StrictMono r`, `r i ∈ (-T,T)` (`GoodRoots`); `ω = polyOfRoots r` | Avoids Lean's root multisets, which need `Splits` over ℝ. |
| `W^{n,1}` as `ContDiffOn (n-1) f [-T,T]` ∧ `AbsolutelyContinuousOnInterval (f^{(n-1)}) (-T) T` (`InW`) | Mathlib already has `AbsolutelyContinuousOnInterval`, so no hand-rolled Sobolev space is needed. |
| `Ω^{(n)}` := `iteratedDerivWithin n f [-T,T]` | Defined a.e. as the AC derivative; this is exactly what (1.2) uses. |
| (1.2) split into `SignZero` (s = 0, a.e.) and `SignPos` (1 ≤ s ≤ n, everywhere) | Mirrors the paper's "almost all" vs "all" exactly. |
| `Sspace` = `Submodule.span` of `P_{n-1}` ∪ `{(c-x)₊^{s-1} : 1≤s≤n-1, ω^{(s)}(c)=0, c∈[-T,T]}` | Direct transcription of (2.1). |
| `truncPow u k` = `u₊^k` with the paper's convention `u₊^0` = indicator of `u>0` | Needed for `(c-x)₊^0` in the span. |
| Literature results as axioms | **None needed.** Taylor's formula with AC remainder is `taylor_integral_remainder_of_absolutelyContinuous` in Mathlib. Rolle is `exists_deriv_eq_zero`. |
| `Lipschitz` as `∃ K, LipschitzOnWith K f s` (`LipschitzOnAny`) | Mathlib has no `LipschitzOn` predicate. |

## 2. Statement inventory (all in `MirrorPlan.lean`)

- Definitions: `Ivl`, `truncPow`, `polyOfRoots`, `GoodRoots`, `Admissible`, `dpow`,
  `InW`, `BoundaryZero`, `SignZero`, `SignPos`, `IsMirrorOn`, `HasNonzeroMirror`,
  `OnlyZeroMirror`, `Sspace`, `hat`, `deg2Witness`, `VPattern`, `Bclass`, `q4`, `kappa4`,
  `Phi0`, `omega0`, `muOf`, `sigmaOf`, `Psi`, `pCorr`, `PhiY`, `LipschitzOnAny`,
  `scaledPoly`.
- Target: `theorem_1_1_a`, `theorem_1_1_b`.
- Section 2: `prop_2_1`, `taylor_identity` (2.2), `lemma_2_2`, `cor_2_3`.
- Section 3: `hat_integrals` (3.1), `deg1_mirror`, `deg2_mirror`, `reflect_mirror`,
  `deg3_from_v`, `deg3_exists_v`, `Bclass_convex`, `M_sign_change`, `deg3_mirror`.
- Section 4: `omega0_admissible`, `omega0_derivs`, `Phi0_mem_S`, `Phi0_piece_1..4` (4.4),
  `Phi0_sign`, `Phi0_deriv_values` (4.5), `prop_4_1`, `omega0_only_zero`.
- Section 5: `quartic_derivs` (4.1), `PhiY_mem_S`, `local_sign`, `prop_5_1`.
- Section 6: `mirror_scaling`, `polyOfRoots_scale`.
- Assembly (Section 7 of the file, comment only): `theorem_1_1_b` from `prop_5_1` + scaling.

## 3. Dependency DAG and proof sketches

```
taylor_identity ──► lemma_2_2 ──► cor_2_3 ──► omega0_only_zero ──► prop_5_1 ──► theorem_1_1_b
prop_2_1 ───────────────┘                 ▲                          ▲
hat_integrals ──► deg1_mirror, deg2_mirror                          │
                  deg3_from_v ◄── deg3_exists_v ◄── Bclass_convex, M_sign_change
                  reflect_mirror ──► deg3_mirror ──► theorem_1_1_a
omega0_derivs, Phi0_mem_S, Phi0_piece_1..4 ──► Phi0_sign ──► prop_4_1
Phi0_deriv_values (finite computation) ──► prop_5_1
quartic_derivs ──► PhiY_mem_S ──► prop_5_1 (uses local_sign, compactness)
mirror_scaling, polyOfRoots_scale ──► theorem_1_1_b
```

Per-item notes:

1. **taylor_identity (2.2).** Apply `taylor_integral_remainder_of_absolutelyContinuous` to
   `g = f^{(n-s)}` at base point `-T`, with `g^{(s-1)} = f^{(n-1)}` AC, and use (1.1) at `-T`
   to kill the Taylor polynomial. Moderate; the main work is matching `iteratedDerivWithin`
   indices and the `(s-1)!` factor.
2. **prop_2_1.** Forward: (1.2) with continuity of `Ω^{(n-s)}` (C^{n-1}) gives the zero at a
   simple zero `c` of `ω^{(s)}`. Converse: induction on `s` as in the paper. The induction needs
   the sign pattern of `ω^{(s)}` between consecutive zeros, which is Rolle plus simplicity. Hard.
3. **lemma_2_2.** `Submodule.span_induction` over `Sspace`; the monomial part uses
   `taylor_identity` with `c = T`; the truncated-power part is `taylor_identity` directly.
   Easy once (2.2) is done.
4. **cor_2_3.** Off a finite set, `Φ` and `ω` share a sign, so `(-1)^n Φ g ≥ 0` a.e. Its integral
   is zero by `lemma_2_2`, so `Φ g = 0` a.e., so `g = 0` a.e. since `Φ ≠ 0` a.e. Then `(1.1)` plus
   iterated integration gives `f = 0` on `[-T,T]`. Moderate.
5. **hat_integrals (3.1).** Direct integration of piecewise-linear functions. Easy to moderate
   (`integral_comp`/`integral_add` splitting at `b`).
6. **deg1_mirror.** `hat(-1,x₁,1)`; signs of `-Ω'ω` and `Ω·1` read off piecewise. Easy.
7. **deg2_mirror.** Normalised hats; `Ω(1) = 0` from `∫u = 0`; `(ii)` at `µ`; signs of `Ω''=u'`.
   Moderate: the derivative of `∫_{-1}^x u` at points of non-differentiability of `u`
   (hat kinks) needs a.e. statements.
8. **reflect_mirror.** Chain rule for `f(-x)` and `iteratedDerivWithin`; sign identity reduces
   to `(-1)^{n+1} = 1` for `n = 3` (checked by hand; see §5). Moderate, tedious.
9. **deg3_from_v.** Mirror conditions from (3.3)–(3.4) and the monotone pattern. Sign (i) is
   `-v' ω ≥ 0`, using the signs of the cubic between its roots. Moderate.
10. **deg3_exists_v.** Core of Section 3:
    - `Bclass_convex`: preservation of each clause under convex combinations.
    - `M_sign_change`: `B'` (hat at `x₂`) gives `M(B') > 0`, and `B''` (plateau) gives
      `M(B'') → ∫k < 0` (dominated convergence, since `k` is bounded but has a jump at `µ`).
    - Then `M` is affine on segments of `Bclass`, and IVT on a segment gives `M(B) = 0`.
    - Build `v = p·B₁ - B + q·B₃` with `p, q` as in the paper. Hardest analytic part of (a).
11. **deg3_mirror.** WLOG `x₂ ≥ µ` by `reflect_mirror`, then `deg3_exists_v` + `deg3_from_v`.
12. **Phi0_mem_S.** `q4 ∈ P₃`; `truncPow (21-·) 1` and `truncPow (-21-·) 1` from zeros of
    `ω₀'' = 12(t²-441)`; `truncPow (-·) 2` from `ω₀''' = 24t`. Easy with `quartic_derivs`.
13. **Phi0_piece_1..4 and Phi0_sign.** Polynomial identities (`ring`), then sign arguments
    on each piece: `nlinarith` on `[-64,-21]`; convexity on `[-21,0]` (second derivative
    `6t+292 > 0`, endpoint values `-3087`, `-12705`); factorised signs on `[0,21]` and `[21,64]`.
    Moderate, mechanical.
14. **Phi0_deriv_values.** `norm_num`/`ring` after computing `deriv` of each piece. Easy.
15. **quartic_derivs (4.1).** Expand `∏(X - y_i)`; uses `Finset` sums and Vieta-type identities.
    Moderate.
16. **PhiY_mem_S.** `Ψ_y ∈ S` by (4.2); `p_y ∈ P₃`; so `Φ_y = Ψ_y - p_y ∈ S`. Easy once `Sspace`
    is a submodule.
17. **local_sign.** Monotonicity of `F`, `G` from derivative signs (mean value theorem), then
    the product sign. Moderate.
18. **prop_5_1.** Steps:
    (a) uniform convergence `Ψ_y → Φ₀`, `ω_y → ω₀` on `[-64,64]` (parameters enter continuously);
    (b) `δ` with `Φ₀'`, `ω₀'` non-vanishing with common sign on `J_i`; `local_sign` on each `J_i`;
    (c) compactness of `I' = [-64,64] \ ⋃(t_i-δ,t_i+δ)` and `Φ₀ω₀ > 0` there, so positivity
    persists for `y` near `τ`;
    (d) `cor_2_3`. Hardest analysis step in (b). The points `y_i` are finitely many exceptions,
    as `cor_2_3` allows.
19. **mirror_scaling.** `f ↦ f(·/T)` with `T^n ω(·/T)`. Chain rule plus `T^n` factors. Moderate.
20. **theorem_1_1_b.** `U = {r | GoodRoots 1 r ∧ ∀ i, |64 r_i - τ_i| < ε}`. Open, contained in
    `GoodRoots 1` (take `ε ≤ 1`, then `64 r_i` is within 1 of `τ_i`, which keeps the order),
    contains the point (distance 0). Then apply `mirror_scaling` to pass from zero-only on
    `[-64,64]` to zero-only on `[-1,1]`. Easy once `prop_5_1` is done.

Suggested order: §2 (taylor_identity → lemma_2_2 → cor_2_3), then §4 (pure computation,
independent), then §3 (deg 1, 2, then deg 3), then §5, then scaling and assembly.
§4 can be done in parallel with everything else.

## 4. Checks already done on the paper (before formalising)

- Sympy (`chk.py` in the scratch directory): the four pieces of (4.4) agree with (4.3) on random
  sample points and symbolically on each interval; the derivative values in (4.5) are correct;
  `ω₀''' = 24(t-µ)` and `ω₀'' = 12((t-µ)²-σ²)` with `12σ² = Σ(y_i-µ)²` (identities for general `y`).
- Sign certificate: `Φ₀ω₀` on a 2,000,001-point grid of `[-64,64]` minus the roots has minimum
  ≈ 1.58 > 0, consistent with the paper's Proposition 4.1 proof.
- Derivative signs at roots: `Φ₀'` and `ω₀'` have the same sign at each `t_i` (needed in §5).
- Degree 3 (3.5): hand-checked `∫(µ-x)B₁ = µ-x₁` and `∫(x-µ)B₃ = (x₃-µ) - η/6` using the hat
  moments (3.1), and `d₁ = (x₂-µ)+(x₃-µ)`.
- Degree 3 reflection: `x ↦ Ω(-x)` is a mirror of `-ω(-x)` for `n = 3`; the general sign
  identity needs `(-1)^{n+1} = 1`, so the statement is specific to `n = 3`. The paper's
  wording is consistent with this.

I did **not** verify the degree-3 construction numerically or the stability argument beyond
the checks above.

## 5. Points to watch / decisions for the formaliser

1. `M` in Section 3 has a jump at `µ` (`k` is not continuous there), so `M_sign_change` is
   stated with `IntegrableOn k`, not continuity. The paper's limit argument still goes through
   by dominated convergence.
2. `Bclass_convex`: the paper's claim is correct. The non-vanishing clause is preserved because
   the weights are non-negative and sum to 1, so a combination of non-zero, non-negative
   functions is non-zero where one of them is.
3. `Sspace` requires the zeros `c` of `ω^{(s)}` to lie in `[-T,T]`. The paper leaves this
   implicit. By Rolle they always do, so the restriction loses nothing.
4. `prop_5_1` requires `GoodRoots 64 y` (ordered, in range). The paper's `y` is implicitly
   ordered (it indexes `y_1 < … < y_4` in (4.1)).
5. `prop_2_1` is stated with `SignZero` as a hypothesis. The paper's proposition is
   "mirror ⟺ (i) ∧ (ii)" under (1.1), and "(i) ∧ (1.2)" is the mirror condition. So the Lean
   statement is the right equivalence, and it is the one used in `cor_2_3`.
6. `iteratedDerivWithin n f` is a.e. the AC derivative. Each lemma that integrates it needs
   `AbsolutelyContinuousOnInterval`'s a.e. differentiability (available in Mathlib, to check
   at proof time).
7. Degree-2 and degree-3 witnesses use hat functions with kinks, so the derivative statements
   hold only a.e. Any `deriv` step should go through `iteratedDerivWithin` on `Ivl`, or use
   `HasDerivWithinAt` on each piece.

## 6. Not included

- Example 6.1 (Jacobi mirrors) and Remarks 6.2–6.4 are not needed for Theorem 1.1.
- Foucart's computer-assisted certificate [3] is not used; Section 4 verifies it directly, so
  no literature result is assumed.
