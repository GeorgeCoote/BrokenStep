# Lean 4 / Mathlib formalisation plan: Theorem 1.1

Source: `paper.pdf` ("Mirroring the sign patterns of the derivatives of a polynomial with real roots").
Statements: `Mirror/Statements.lean`. It typechecks against the local Mathlib (`lake env lean`) with
exit 0. Every theorem proof is `sorry`, and the only warnings are "declaration uses `sorry`".

## 1. Axioms

Only one axiom, which is a standard result and not in Mathlib:

* `taylor_integral_remainder`: Taylor's formula with integral remainder for `W^{n,1}`,
  `Ω^{(n-s)}(c) = (1/(s-1)!) ∫_{-T}^{c} (c-t)^{s-1} Ω^{(n)}(t) dt`.

Nothing proved in the paper is axiomatised. Rolle's theorem is taken from Mathlib
(`Polynomial.card_roots_toFinset_le_derivative`). The Jacobi-polynomial facts of Example 6.1 are
not needed for Theorem 1.1, so they are left out.

## 2. Modelling choices

| Paper object | Lean | Why |
|---|---|---|
| root vector `-1<x₁<…<xₙ<1` | `x : Fin n → ℝ`, `GoodRoots T x` (StrictMono, entries in `(-T,T)`) | matches Theorem 1.1(b) |
| `ω` | `omegaOf x t = ∏ i, (t - x i)` (monic, as a function) | no `Polynomial` needed in the mirror definition |
| `W^{n,1}(-T,T)` | `IsW1 T n Ω g`: `C^{n-1}` on `[-T,T]` and `Ω^{(n-1)}(t) = Ω^{(n-1)}(-T) + ∫_{-T}^t g`, `g ∈ L¹` | Mathlib has absolute continuity only for measures, not for functions on intervals |
| `Ω^{(n)}` | the function `g` | the a.e. derivative in the FTC |
| `u₊^k` | `truncPow u k := if 0 < u then u^k else 0` | gives the paper's convention for `k = 0` as well |
| mirror (Def., §1) | `IsMirror T n x Ω g` | (1.1) and (1.2), with `s=0` a.e. and `s≥1` everywhere |
| `S_ω` (2.1) | `InSpaceS T n x Φ` (polynomial of degree `≤ n-1` plus truncated powers at zeros of `ω^{(s)}`) | direct transcription |
| certificate | `IsCertificate T n x Φ` (`Φ ∈ S_ω` and `Φω>0` off a finite set) | Cor. 2.3 |
| `[-T,T]`, `T = 1` or `64` | every definition takes `T` | §1 says the results hold on `[-T,T]`; scaling is then a lemma |

## 3. Dependency graph and proof plan

Items are listed in dependency order. Effort is a rough guess for a Lean developer.

**Phase 1. Foundations**
1. `mirror_scaling` (§1). Chain rule plus `ω_x(t) = T^n ω_{x/T}(t/T)`. Effort: small.
2. `deriv_zeros` (§2, Rolle count). Induction on `s` with `card_roots_toFinset_le_derivative`,
   plus interlacing of zeros of `ω^{(s)}` and `ω^{(s+1)}`. Simplicity from the count. Effort: medium.

**Phase 2. Linear characterisation and certificates (§2)**
3. `mirror_iff_linear` (Prop 2.1). Two directions. The forward direction is continuity at a simple
   zero. The backward direction is induction on `s`. Monotonicity of `G = e(-1)^{n-s-1}Ω^{(n-s-1)}`
   follows from `G(b) - G(a) = ∫_a^b G'` with `G'` of constant sign a.e. Effort: medium-large.
4. `orthogonality_of_mirror` (Lemma 2.2). Apply the Taylor axiom at `c` to each basis element
   `(c-t)₊^{s-1}`, and at `c = T` for the `P_{n-1}` part, since `(T-t)^{s-1}` for `s=1..n` spans
   `P_{n-1}`. Effort: small-medium.
5. `zero_mirror_of_certificate` (Cor 2.3). With `Φ Ω^{(n)}` of constant sign and integral 0, get
   `g = 0` a.e. Then the Taylor axiom with `s = n` gives `Ω ≡ 0`. Effort: small.

**Phase 3. Degrees 1, 2, 3 (§3)**
6. `hat_integral`, `hat_moment` (3.1). Split the integral at `b`. Effort: small.
7. `deg1_mirror`. `Ω = hat(-T, x₁, T)`, with `g = Ω'` a.e. Check the signs of `Ω'` against `ω`. Effort: small.
8. `deg2_mirror`. Explicit `u`, `Ω = ∫u`. Check `Ω(1)=0`, `u(µ)=0`, the signs of `Ω''`. Effort: medium.
9. `mirror_reflect_odd`. Only `n=3` is used. Effort: small.
10. `deg3_v_exists`, the main degree-3 step. Parts:
    * `d1_formula`, `d3_formula` (3.5) from `hat_moment`. Effort: small each.
    * the convex set `𝓑` and the affine functional `M`;
    * `M(B') > 0`, `M(B'') < 0`, then a convex combination with `M = 0`, using the IVT on a segment;
    * the monotonicity pattern and the three moment equations (3.4).
    Effort: large, mostly bookkeeping for `LipschitzOnWith`, `MonotoneOn` and the integrals.
11. `deg3_mirror_of_v`. `Ω = ∫_{-1}^t (t-y)v(y)dy` has `Ω'' = v` (FTC), `Ω''' = v'` a.e. Check (1.1),
    (1.2). Effort: medium.
12. `thm_1_1_a`. For `n = 3`, if `x₂ < µ`, apply `mirror_reflect_odd` (after reflecting the
    roots) so that `x₂ ≥ µ`. Effort: small once 10 and 11 are done.

**Phase 4. Degree-four certificate (§4)**
13. `quartic_derivs` (4.1). Vieta, `e₁ = 4µ`, `e₂ = (12µ² - Σ(yᵢ-µ)²)/2`. Effort: medium.
14. `plus_generators_in_S` (4.2), and `Phi0_mem`. Explicit witnesses `p ∈ P₃` (with `Ψ` built in).
    Effort: small.
15. `Phi0_piece_A/B/C/D` (4.4). Each is a `ring` identity after unfolding `truncPow` on the
    interval. Checked with sympy (Section 4 pieces and values agree). Effort: small.
16. `Phi0_sign`. On each piece, polynomial sign facts: a product of linear factors plus one
    quadratic. Convexity on `[-21,0]` via `6t+292>0`. Effort: medium.
17. `Phi0_deriv_values`, `omega0_deriv_values` (4.5). Values from the pieces. Checked with sympy.
    Effort: small.
18. `tau_only_zero_mirror`. Follows from 5 and 14–16. Effort: trivial once 5 is done.

**Phase 5. Stability (§5)**
19. `Psi_mem` and `uniform_approx`. Use continuity of `µ_y`, `σ_y = √sigSq4 y`, and of `truncPow` for
    powers `k ≥ 1`. Uniform on the compact `I`. Effort: medium.
20. `sign_near_roots`. On `J_i`, `Φ₀` and `ω₀` are strictly monotone with the same direction
    (from (4.5)). Use the derivative bounds and IVT to get the sign pattern for `y` close to `τ`.
    Effort: medium-large.
21. `stability`. Combine 19 and 20 with compactness of `I' = I \ ⋃(t_i-δ, t_i+δ)` and
    `Φ₀ω₀ > 0` there (Phi0_sign), so `min > 0`. Then Cor 2.3. Effort: medium.

**Phase 6. Main theorem**
22. `thm_1_1_b`. Take `U = {v : |64 vᵢ - τᵢ| < ε}`. Then `mirror_scaling` with `T = 64` and
    `stability`. `GoodRoots 1 v` follows from `ε ≤ 1`. Effort: small.

## 4. Checks already done

* (4.4): the four piecewise formulas for `Φ₀` agree with (4.3). Verified in sympy.
* (4.5): the derivative values at the roots agree (sympy).
* Sign of `Φ₀ω₀` off the roots: 0 violations on a 200k-point grid, and analytically on each piece.
* `σ = 21`, `µ = 0` for `τ`. `ω₀''' = 24(t-µ)`, `ω₀'' = 12((t-µ)²-σ²)` (4.1) checked.
* Jacobi example: `P₃^{(7/2,7/2)}(x) = (143/16)·x(4x²-1)`, so its monic version is `x³ - x/4`
  (sympy). This matches Example 6.1.
* Degrees 1 and 2: the mirror conditions were checked by hand.
* Degree 3: the monotonicity pattern, (3.3), (3.4) and the sign of `M` were checked by hand.

## 5. Issues noticed in the paper

1. **§3, reflection.** The claim that `x ↦ Ω(-x)` is a mirror of `-ω(-x)` holds only for odd `n`.
   The sign of the reflected condition is `(-1)^{n+1}`. The text's "(-1)^{n-s}, (-1)^{n+s}" is
   only a sketch. The conclusion is correct for `n = 3`. Stated as `mirror_reflect_odd`.
2. **§5, Prop 5.1.** The sentence "Φ₀ and ω₀ take values of opposite sign at the two endpoints of
   `J_i`" is misleading. What is used is that they have the **same** sign at each endpoint, because
   both are strictly monotone in the same direction with a zero at `t_i`. The conclusion is right.
3. **§1 vs §2.** The paper says Section 2 holds on `[-T,T]` "with the same proofs". Right, and
   the formalisation does this uniformly in `T`.
4. **Remark 6.2 count.** `Σ_{s=1}^{n-1}(n-s) = n(n-1)/2` is correct. For `n=4` the certificate uses
   the `s=2` and `s=3` conditions (three of six), as claimed.

No error that affects the theorem was found. The only gaps are that the sign of the reflection needs
`n` odd, and the wording in item 2.

## 6. Open choices for you to confirm

* **W^{n,1} via integral form** (see §2). The alternative is a weak-derivative definition, which
  needs more Mathlib infrastructure.
* **`IsMirror` takes the value `g` as an argument.** So "the only mirror is zero" quantifies over
  all `(Ω, g)` with `g` representing `Ω^{(n)}`. Since `g` is determined a.e. by `Ω`, this is
  equivalent to quantifying over `Ω` alone.
* **Axiom choice.** I took Taylor's formula with integral remainder as the only axiom. If you want
  zero axioms, it can be derived by induction from the FTC for `W^{n,1}`, which needs more work.
