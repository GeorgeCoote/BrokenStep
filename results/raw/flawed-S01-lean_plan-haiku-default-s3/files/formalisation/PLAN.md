# Lean 4 / Mathlib formalisation plan: Theorem 1.1

Source: `paper.pdf` ("Mirroring the sign patterns of the derivatives of a polynomial with real roots").
Skeleton: `formalisation/Mirror.lean` (typechecks under `~/mathlib_env`, Lean v4.37.1; 20 declarations
still `sorry`, 1 `axiom`, 1 proven lemma group).

## 1. What the statement needs

Theorem 1.1 has two parts.

* (a) For `n ≤ 3` and any monic `ω` with `n` distinct roots in `(-1,1)`, there is a non-zero mirror on `[-1,1]`.
* (b) There is a non-empty open `U` of root vectors, containing `(-61/64, 11/64, 15/64, 35/64)`, such that
  for `x ∈ U` the only mirror of `ω_x` is `0`.

The Lean file states both as `theorem_1_1_a` and `theorem_1_1_b`.

## 2. Design decisions

* **Functions, not Sobolev spaces.** Mirrors are `ℝ → ℝ` functions. Only their values on `[a,b]` matter.
  `IsW n a b f` = `ContDiffOn` of order `n-1` on `Icc a b` plus `AbsolutelyContinuousOnInterval`
  of the `(n-1)`-st derivative (Mathlib has this predicate). Derivatives are `iteratedDerivWithin` on `Icc a b`.
* **General interval `[a,b]` in Section 2.** The paper says Section 2 "holds on `[-T,T]` with the same
  proofs". I formalise it that way, so Section 4 can use `[-64,64]` directly. The only rescaling
  needed is `mirror_rescale` / `omega_rescale` in Section 6.
* **Mirror conditions.** `IsMirror` has `bc` for (1.1), `pos` for (1.2) with `s ≥ 1` (all x), and
  `pos0` for `s = 0` (a.e. x, via `volume.restrict`).
* **`S_ω`.** `Somega n ω` is `Submodule.span` of `P_{n-1}` and the truncated powers `(c-x)₊^{s-1}`
  with `ω⁽ˢ⁾(c)=0`, `1 ≤ s ≤ n-1`. Here `c` ranges over all of `ℝ`. This is harmless because zeros of
  `ω⁽ˢ⁾` lie in the root hull. `u₊⁰` is `plusPow` with the paper's convention.
* **Certificate.** `IsCertificate` = `Φ ∈ S_ω` and `{x ∈ [a,b] | Φ x ω x ≤ 0}` is finite.

## 3. Dependency graph (order to formalise)

```
defs (omega, IsRootVector, plusPow, D, IsW, IsMirror, Somega, IsCertificate, hat)
 │
 ├─ zeros_of_derivative (Rolle, interlacing)         [Mathlib: Polynomial.card_roots_le_derivative etc.]
 │
 ├─ mirror_iff_conditions (Prop 2.1)                  [needs taylor_integral_W for ⇐ via induction on s;
 │     │                                              G-monotonicity from AC FTC]
 │     ├─ orthogonality_Somega (Lemma 2.2)            [needs taylor_integral_W]
 │     └─ certificate_forces_zero (Cor 2.3)           [needs orthogonality + sign + finiteness ⇒ Ω⁽ⁿ⁾=0 a.e.
 │                                                     ⇒ Ω=0 via (1.1)]
 │
 ├─ Section 3 (Theorem 1.1(a))
 │     ├─ deg 1: Ω = hat(-1, x1, 1)                    [direct; hat_integral]
 │     ├─ deg 2: Ω = ∫ u, u = 2(µ+1)⁻¹H(-1,x1,µ) - 2(1-µ)⁻¹H(µ,x2,1)  [direct]
 │     └─ deg 3: mirror_reflect + deg3_v_exists + deg3_mirror_of_v
 │
 ├─ Section 4 (certificate in degree 4, ω₀ with roots (-61,11,15,35), µ=0, σ=21)
 │     ├─ Phi0_piecewise                              [PROVEN in Lean: `ring` after `max_eq_*`]
 │     ├─ Phi0_mem                                    [from (4.2): truncated powers at µ±σ and µ]
 │     ├─ Phi0_sign                                   [four sign arguments; convexity on [-21,0]]
 │     ├─ Phi0_deriv_at_roots, omega0_deriv_at_roots  [derivative of factored form; `norm_num`]
 │     └─ Phi0_is_certificate                         [Phi0_sign + finite-bad-set = ∅ ⊆ roots]
 │
 ├─ Section 5 (stability; REPAIRED, see §4 below)
 │     ├─ muOf/sigmaOf identities: 12σ²=Σ(y_i-µ)², ω''=12((t-µ)²-σ²), ω'''=24(t-µ)   [Vieta]
 │     ├─ PhiY_zero_at_roots, PhiY_mem
 │     ├─ uniform convergence Psi_y → Phi0, PhiY_y → Phi0, derivatives on J_i
 │     └─ stability: local sign on J_i (monotone, same zero y_i) + compactness on I'
 │
 └─ Section 6: mirror_rescale, omega_rescale, theorem_1_1_b
        U := {x | ∀ i, |64·x_i - t0_i| < ε}  (open; contains (1.3); ε ≤ 1 gives root ordering
        since the gaps of t0 are 72, 4, 20 > 2)
```

## 4. Gap found in the paper (Proposition 5.1)

The paper takes `Φ_y = Ψ_y` (5.1) and argues that `Φ_y` and `ω_y` are strictly monotone on each `J_i`
with the same sign of derivative, so both change sign on `J_i`, hence `Φ_y ω_y > 0` on `J_i`
except at finitely many points.

**This does not follow.** Two monotone functions that each change sign on `J_i` need not change sign at the
same point. Their product is negative between the two zeros. Here `ω_y` vanishes at `y_i`, but the zero
of `Ψ_y` is generically at some `z ≠ y_i`, so the product is negative on the interval between them.

Numerical check (`checks/stab.py`, five perturbations of `τ` by 0.01):
the zero of `Ψ_y` near `-61` is at `-61.297` for `y₁ = -61.01`. The sign of `Ψ_y ω_y` is wrong on
a set of length about 0.3. Such mismatches occur for every perturbation tested.

**Repair (used in the Lean statement).** Let `Corr_y ∈ P₃` be the cubic interpolant of `Ψ_y` at the four
roots `y_i`, and set `Φ_y = Ψ_y − Corr_y`. Then:
* `Φ_y ∈ S_{ω_y}`, since `P₃ ⊆ P_{n-1}` for `n = 4`;
* `Φ_y(y_i) = 0` for all `i`, so `Φ_y` and `ω_y` have the same zeros on each `J_i`;
* `Corr_y → Corr_τ = 0` uniformly on `I`, because `Φ₀(t_i) = 0` for all `i`. Hence `Φ_y → Φ₀` uniformly, and the
  rest of the paper's argument goes through.

Numerically the repaired `Φ_y` has zero sign mismatches off the roots for all five perturbations.
The Lean statement `stability` is for `PhiY`, not `Psi`.

## 5. Standard results used as axioms (not in Mathlib)

1. `taylor_integral_W`: Taylor's formula with integral remainder for `W^{n,1}` at the left endpoint,
   `∫ₐᵇ (c-x)₊^{s-1} f⁽ⁿ⁾ = (s-1)! f⁽ⁿ⁻ˢ⁾(c)` when `f⁽ʲ⁾(a)=0` for `j<n`. This is the only axiom.
   It can be proved from `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and
   `integral_mul_deriv_eq_deriv_mul` by induction on `s`, so it could be removed later.

Other facts I expect to derive rather than assume:
* "AC with a.e. nonnegative derivative is monotone": from `integral_deriv_eq_sub`.
* "Lipschitz ⇒ AC" for `v` in degree 3. `v` is piecewise affine in the construction, so this is direct.

## 6. Hand and machine checks done so far

* Degree 1, 2, 3 constructions re-derived by hand, including the reflection sign identity, `d1 - d3 = (x2-µ)+η/6 > 0`,
  and `M(B'') → σ(d3-d1) < 0`. No errors found.
* Section 4 (sympy, `checks/verify.py`): all four pieces of (4.4) match `Φ₀`; the breakpoint values
  `-3087, -12705, -3360` agree; `Φ₀'` and `ω₀'` values in (4.5) are correct; the sign of `Φ₀ ω₀` on a
  grid of 12801 points of `[-64,64]` has no failures.
* Section 5 gap confirmed and repaired numerically (§4 above).
* Lean: `Phi0_piecewise` (the four identities of (4.4)) is proved in `Mirror.lean`.

## 7. Work breakdown (suggested order, with rough difficulty)

| # | Item | Difficulty | Notes |
|---|------|-----------|-------|
| 1 | `Phi0_sign`, `Phi0_deriv_at_roots`, `omega0_deriv_at_roots` | easy | `nlinarith`/`norm_num` on the pieces |
| 2 | Degree 1 and 2 mirrors | easy–medium | hat integrals; `Ω` as an integral; sign checks |
| 3 | `zeros_of_derivative` | medium | Mathlib Rolle + card bounds |
| 4 | `mirror_iff_conditions` | medium–hard | Taylor axiom; FTC for AC |
| 5 | `orthogonality_Somega`, `certificate_forces_zero` | medium | |
| 6 | `mirror_reflect` | easy | `iteratedDeriv` of `ω(-·)` |
| 7 | `deg3_v_exists` | hard | convexity argument with B, B', B''; Lipschitz; in Lean, perhaps take the explicit `v` |
| 8 | `deg3_mirror_of_v` | medium | `Ω(1)=0` from the three integrals; monotone signs |
| 9 | `PhiY_*`, `stability` | hard | uniform convergence, Lagrange interpolation, compactness |
| 10 | `mirror_rescale`, `omega_rescale`, `theorem_1_1_b` | medium | |

Items 1, 2 and 6 look achievable quickly. Items 7 and 9 are where most of the effort will be.
