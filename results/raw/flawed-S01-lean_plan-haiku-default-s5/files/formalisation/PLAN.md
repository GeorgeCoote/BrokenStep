# Plan: Lean 4 formalisation of Theorem 1.1

Source: `paper.pdf` (mirrors of monic polynomials with real roots; Theorem 1.1 (a) degrees 1–3 have non-zero mirrors; (b) degree 4 has an open set of root vectors whose only mirror is 0).

Files in this directory:

- `MirrorStatements.lean`: definitions and statements of all key results, with `sorry` proofs. It compiles against the installed Mathlib (`lake env lean`) with only `declaration uses 'sorry'` warnings, and uses **no axioms**.
- `PLAN.md`: this document.

## 1. Mathematical dependency graph

```
Prop 2.1 (mirror ⇔ (i)+(ii))           Taylor/Fubini: plusPow_integral
        │                                        │
        └──────────► Lemma 2.2 (orthogonality) ◄─┘
                              │
                     Cor 2.3 (certificate ⇒ zero mirror)
                    ┌─────────┴──────────┐
     §3 (degrees 1–3, Thm (a))      §4 (Φ0 certificate for ω0)
                                          │
                                   §5 stability (Prop 5.1) + scaling
                                          │
                                   Theorem 1.1 (b)
```

## 2. Formalisation design decisions

1. **Interval parameter `T`.** All definitions take `T` and work on `[-T, T]`. The paper's §1 scaling (`t ↦ Ω(t/T)`) is then a lemma (`scale_mirror`) and §4–5 use `T = 64` directly. This avoids a second copy of §2.
2. **Roots.** `x : Fin n → ℝ`, `StrictMono x`, all in `(-T,T)`; `polyOfRoots x = ∏ (X - x_i)` is automatically monic. `GoodRoots` is the hypothesis everywhere.
3. **W^{n,1}.** `ContDiffOn` for order `n-1`, plus Mathlib's `AbsolutelyContinuousOnInterval` for `iteratedDerivWithin (n-1) Ω`. Mathlib's AC definition is the ε-δ/variation one, so `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` (FTC) applies directly.
4. **Derivatives.** `D T j f := iteratedDerivWithin j f (Icc (-T) T)`, one-sided at endpoints. Polynomial derivatives use `derivative^[s] ω`.
5. **Sign conditions.** Following the paper exactly: `CondI` (s = 0) is "almost everywhere" on `[-T,T]`, and `CondPos` (1 ≤ s ≤ n) is "everywhere". The two are kept separate.
6. **`(u)_+^k`.** `plusPow u k := if 0 < u then u^k else 0`. This matches the paper for every k ≥ 0, including the indicator convention for k = 0.
7. **S_ω.** Defined as a `Submodule` (`polyFuns (n-1) ⊔ span {...}`), not as a set, so that "∈ span" reasoning is available.
8. **Certificate.** `{x ∈ [-T,T] | ¬ 0 < Φ x * ω x}` is finite, which is the paper's "all but finitely many".
9. **Mirror = regularity ∧ CondI ∧ CondPos.** `HasNonzeroMirror` is the existential used in Theorem 1.1(a). Part (b) is stated as "every mirror vanishes on `[-1,1]`".
10. **Part (b) open set.** `U` is an open subset of `Fin 4 → ℝ` contained in `GoodRoots 1`, containing the point (1.3) `(-61/64, 11/64, 15/64, 35/64)`. The proof takes `U = {x : |64 x_i - t_i| < ε}` with `ε ≤ 1`.

**Axioms.** None are needed. Everything used is in Mathlib (AC functions and FTC, `iteratedDerivWithin`, `Lagrange.interpolate`, `Polynomial.card_rootSet_le_derivative`, Fubini and `intervalIntegral`). Optional fallback, if the Fubini proof of `plusPow_integral` is too costly: state the standard repeated-integration (Cauchy) formula as an axiom. Its statement is the same as `plusPow_integral`.

## 3. Key intermediate results (statements in the file)

| Paper | Lean name | Notes |
|---|---|---|
| Rolle, §2 | `zeros_of_derivatives` | Simple zeros of ω^(s), count n−s, in (−T,T). Uses `card_rootSet_le_derivative` and `exists_deriv_eq_zero`. |
| Prop 2.1 | `prop_2_1` | Induction on s with G = e(−1)^{n−s−1}Ω^{(n−s−1)}. Monotonicity of AC G from G' ≥ 0 a.e. via `integral_deriv_eq_sub`. |
| (2.2) | `plusPow_integral` | `∫ (c−x)_+^{s−1} Ω^{(n)} = (s−1)! Ω^{(n−s)}(c)`. Integrate by parts / Fubini in s. |
| Lemma 2.2 | `orthogonality` | Uses `plusPow_integral` for generators of S_ω, plus c = 1 for P_{n−1}. |
| Cor 2.3 | `certificate_no_mirror` | Φ(−1)^n Ω^{(n)} ≥ 0 a.e., integral 0 ⇒ Ω^{(n)} = 0 a.e. (`const_of_ae_hasDerivAt_zero`) ⇒ Ω = 0 by (1.1). |
| (3.1) | `hat_integral`, `hat_moment` | Direct computation. |
| §3 deg 1 | `deg_one` | Ω = H_{−1,x_1,1}. |
| §3 deg 2 | `deg_two` | Ω = ∫u, u as in the paper. |
| §3 deg 3 | `mirror_of_good_v`, `exists_good_v`, `mirror_reflect`, `deg_three` | `IsGoodV` packages (3.3), (3.4), monotone pattern. Existence: convex set 𝔅, affine M, IVT on a segment. |
| (4.1) | `quartic_third_deriv`, `quartic_second_deriv` | Vieta. |
| (4.2) | `Phi0_mem_SOmega` | Membership of Φ0 in S_{ω0}. |
| (4.4) | `Phi0_piece_*` | Four polynomial identities. `ring` / `nlinarith` after `plusPow` is split with `split_ifs`. |
| Prop 4.1 | `Phi0_sign` | Convexity on [−21,0] (second derivative 6t+292 > 0), then sign analysis on each piece. |
| (4.5) | `Phi0_deriv_at_roots`, `w0_deriv_at_roots` | Derivatives of polynomial pieces. |
| Prop 5.1 | `stability` (via `local_sign`, `compact_sign`, `PhiY`) | See §4 below: corrected version. |
| Scaling §1 | `scale_mirror` | Positive constant factors do not change sign conditions. |
| Thm 1.1 | `theorem_1_1_a`, `theorem_1_1_b` | |

## 4. Gap found in the paper: Proposition 5.1

**The problem.** The paper's proof takes Φ_y = Ψ_y, and on J_i says: Φ_y and ω_y are strictly monotone in the same direction and both change sign, "so Φ_y ω_y > 0 on J_i except at finitely many points". This does not follow. Let a be the zero of Φ_y in J_i and b the zero of ω_y in J_i. Suppose a < b. Then on (a, b) we have Φ_y > 0 and ω_y < 0, so the product is **negative** on a whole open interval. Nothing in the paper forces a = b, and a = b fails for Ψ_y in general, because Ψ_y(y_i) ≠ 0 in general.

**The fix (used in the statements).** Make Φ_y vanish at the roots. Set

  Φ_y := Ψ_y + p_y,  where p_y ∈ P_3 is the Lagrange interpolant of −Ψ_y at the nodes y_1,…,y_4.

Then:
- Φ_y ∈ S_{ω_y}, since P_3 ⊂ S_ω and Ψ_y ∈ S_{ω_y} by (4.2) (`PhiY_mem_SOmega`).
- Φ_y(y_i) = 0 (`PhiY_vanish_at_roots`), so Φ_y and ω_y share the zero y_i on J_i. Both are strictly monotone in the same direction there, so their product is positive on J_i \ {y_i}.
- p_y → 0 uniformly on I with derivatives, because Ψ_y(y_i) → Φ0(t_i) = 0 and the Lagrange basis is uniformly bounded for nodes near τ. Hence the compact-set argument goes through unchanged.

The rest of Prop 5.1 is correct. I checked the constants used there: Φ0 vanishes at all four t_i, the Φ0' and ω0' values in (4.5) have matching signs at each t_i, and no breakpoint lies in [t_i − 1, t_i + 1].

## 5. Checks already done (not all of them in Lean yet)

- (4.4): all four pieces agree with the definition of Φ0 at 19 sample points per piece (exact rational arithmetic). The two-piece continuity at 0 and at −21 holds, and Φ0(−21) = −3087, Φ0(0) = −12705, Φ0(−64) = 9261/40.
- Sign of Φ0 ω0 on a grid of 128001 points of [−64, 64], excluding the four roots: 0 violations.
- (4.5): Φ0'(−61) = −7887/40, Φ0'(11) = 264, Φ0'(15) = −248, Φ0'(35) = 72; ω0'(−61) = −525312, ω0'(11) = 6912, ω0'(15) = −6080, ω0'(35) = 46080.
- Constants: κ = 171393/40 makes the first piece match the second, and ω0'' = 12(t² − 441), σ = 21.
- Degree-one, two and three constructions, the reflection, and the affine/IVT argument in §3 were checked by hand. Specifically: the sign pattern of Ω'' for degree two; d1 = (x2−µ)+(x3−µ) and d3 = (x3−µ)−η/6; M(B'') → σ(d3−d1) < 0; monotonicity of pB1 − B + qB3 on the four intervals.
- Remark 6.2's count n(n−1)/2 = 6 equations for n = 4 is correct.

## 6. Remaining work, roughly in order of difficulty

1. **Easy (1–2 days of Lean work each):** `hat_integral`, `hat_moment`, `polyOfRoots_reflect`, `quartic_*` (Vieta via `Polynomial.prod_X_sub_C_coeff` or induction), `Phi0_piece_*`, `Phi0_deriv_at_roots`, `w0_deriv_at_roots`, `scale_mirror`, `Phi0_mem_SOmega`.
2. **Medium:** `zeros_of_derivatives` (Rolle counting), `deg_one`, `deg_two`, `Phi0_sign` (case analysis, convexity on [−21,0] via `nlinarith`), `certificate_no_mirror`.
3. **Medium–hard:** `orthogonality` and `plusPow_integral` (Fubini), `prop_2_1` (induction with AC functions and the sign bookkeeping of the paper), `mirror_of_good_v`, `mirror_reflect`, `deg_three`.
4. **Hard:** `exists_good_v` (the B-set construction, convexity, IVT on the segment), `local_sign` and `compact_sign` (uniform convergence and monotonicity arguments), `uniform_convergence`, `stability` with the Lagrange correction, `theorem_1_1_b` (choice of ε ≤ 1, ordering, openness of U).

I have not attempted any of the proofs yet. The statements are the deliverable, and they compile. Some statements may need adjustment once the proofs are attempted (for example, `prop_2_1` may need the hypothesis that all s-sign conditions hold a.e.), and those adjustments would be recorded here.

## 7. Notes on the paper (for the write-up, not blocking)

- §3, degree three: the reflection identity is written with (−1)^{n+s}. It is correct only for n = 3 (since (−1)^{3+s} = −(−1)^s). Harmless, but worth stating for n = 3 explicitly.
- §1: "(1.2) required for all x if s ≥ 1 and for almost all x if s = 0". The formal `CondPos`/`CondI` follow this exactly.
- Remark 6.3 is correct. The sign conditions for ω1 with s ≥ 1 are those for ω with index s−1, which includes s−1 = 0.
