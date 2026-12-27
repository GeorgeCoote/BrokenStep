# Lean 4 formalisation plan for Theorem 1.1

Companion file: `Mirror.lean` (Lean + Mathlib). It type-checks with 44 `sorry`s and declares
no axioms. One statement is already proved: `paper_Ψ_not_certificate`.

## 0. First: the proof of Proposition 5.1 has a gap (it can be repaired)

The paper takes `Φ_y = Ψ_y` and argues on `J_i = [t_i-δ, t_i+δ]`: `Φ_y` and `ω_y` are both
monotone in the same direction and both change sign, "and it follows that `Φ_y ω_y > 0` on
`J_i` except at finitely many points". This needs the two sign changes to be at the **same**
point. `Ψ_y` does not vanish at `y_i` in general.

Counterexample: `y = (-61, 11, 15, 35+h)` with `0 < h ≤ 1`. Then `μ = h/4`, `σ ≥ 21`, and
`Ψ_y(11) = 1440(μ+σ-21) ≥ 360h > 0`. So `Ψ_y ω_y < 0` just to the left of 11.
This is proved in Lean (`paper_Ψ_not_certificate`, standard axioms only).

**Repair.** Let `p_y` be the cubic with `p_y(y_i) = Ψ_y(y_i)`, and set `Φ_y = Ψ_y - p_y`.

- `p_y ∈ P_3 ⊆ S_ω`, so `Φ_y ∈ S_{ω_y}`.
- `Φ_y(y_i) = 0`.
- `Ψ_τ(τ_i) = Φ_0(τ_i) = 0`, so `p_y → 0` with its derivative as `y → τ`.

The paper's argument then works on `J_i`, and is unchanged away from the roots. So
Theorem 1.1(b) and the set `U` around (1.3) stand. §5 of the skeleton follows the repaired
proof. The paper should be corrected in the same way.

I found no other problem in §§2–4 on reading them, but that is not machine-checked until the
corresponding `sorry`s are filled.

## 1. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| `W^{n,1}` | `ContDiffOn` of order `n-1` on `Icc a b`, and `D^{n-1}Ω` absolutely continuous | Literal version of the paper's definition. Mathlib has no `W^{n,1}` on an interval that fits |
| `Ω^{(j)}` | `iteratedDerivWithin j Ω (Icc a b)`; `Ω^{(n)} := deriv (D^{n-1}Ω)` | One-sided at the ends, a.e. at top order |
| `Ω : ℝ → ℝ` | Values outside `[a,b]` are irrelevant; "Ω = 0" is `EqOn Ω 0 (Icc a b)` | Avoids subtypes |
| `ω` | `ℝ[X]` with `GoodPoly n a b ω` (distinct roots in `(a,b)`) | Derivatives are `derivative^[s]` |
| `u_+^k` | `tpow k u = if 0 < u then u^k else 0` | One formula, including `k = 0` |
| `S_ω` | `Submodule.span` of functions | Lemma 2.2 follows by span induction |
| Interval | General `[a,b]` in §§1–2 | §4 uses `[-64,64]`, so no need to repeat proofs |
| Axioms | None | See §3 below |

## 2. Dependency structure

```
goodPoly_derivative, interlace (Rolle)
      │
isMirror_iff (2.1) ── integral_tpow_topD (2.2) ── integral_S_topD (L.2.2)
      │                                              │
      │                    eqOn_zero_of_topD ── onlyZeroMirror_of_certificate (C.2.3)
      │                                              │
degree_one, degree_two, Cubic.*, reflect        certificate_τ (P.4.1)    eventually_certificate (P.5.1)
      │                                              └──────────┬──────────────┘
    partA                                        onlyZeroMirror_scale ── partB
```

Part (a) needs only the converse direction of Proposition 2.1. Part (b) needs the forward
direction, Lemma 2.2 and Corollary 2.3. The two parts can be done independently.

## 3. Results from Mathlib (instead of axioms)

- FTC for absolutely continuous (AC) functions: `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`
- Integration by parts: `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`
- Taylor with AC remainder (for (2.2)): `taylor_integral_remainder_of_absolutelyContinuous`
- Primitives are AC: `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`
- Lebesgue differentiation: `IntervalIntegrable.ae_hasDerivAt_integral`
- Lipschitz implies AC: `LipschitzOnWith.absolutelyContinuousOnInterval`
- Rolle: `exists_deriv_eq_zero`
- Interpolation: `Matrix.vandermonde`, `Matrix.det_vandermonde_ne_zero_iff`, `continuousAt_matrix_inv`
- Compactness step: `IsCompact.eventually_forall_of_forall_eventually`

## 4. Work packages, in suggested order

Difficulty is a judgement made before proving: S routine, M some care, L the main effort.

1. **Polynomials (M).** `goodPoly_derivative` by induction on `s` with Rolle and a degree
   count. `interlace` follows from it.
2. **Corollary 2.3 chain (M).** Do this early, because it tests the definitions.
   - `integral_tpow_topD`: apply Taylor to `f = D^{n-s}Ω` at order `s-1`. The friction is
     moving `iteratedDerivWithin` between `uIcc a c` and `Icc a b`. Treat `c = a` separately.
   - `integral_S_topD`: `Submodule.span_induction`, with integrability of
     (bounded function) × (`topD`).
   - `eqOn_zero_of_topD`: integrate downwards `n` times.
3. **Proposition 2.1 (L).** Forward: a continuous function that changes sign at `c` vanishes
   there. Converse: induction on `s`; monotonicity of `G` comes from the AC FTC.
4. **§4 (S).** `split_ifs`, `ring`, `nlinarith`. The sign proof splits at `-21, 0, 21`, as in
   the paper. Convexity on `[-21,0]` can be replaced by a direct polynomial inequality.
5. **Repaired §5 (M).**
   - `tendsto_coeffs`: continuity of the matrix inverse at `τ`.
   - `Ψ_eq_branch`: near each root `Ψ_y` is an explicit polynomial, so `deriv_sign` is joint
     continuity of an explicit expression.
   - `mul_pos_of_common_zero`: mean value theorem applied to `f` and `g` separately.
6. **Degrees 1 and 2 (M).** Piecewise-linear bookkeeping through `isMirror_iff`.
7. **Degree 3 (L).**
   - `integral_hat`, `integral_id_mul_hat`: split the integral at the three knots.
   - `mirror_of_good`: derivatives of `∫ (x-y) v y`, then `isMirror_iff`.
   - `exists_M_pos`, `exists_M_neg`: small-`δ` limits. Explicit bounds on the error over the
     short intervals are probably easier than dominated convergence.
   - `exists_M_zero`: take the explicit convex combination. No intermediate value theorem.
8. **Assembly (S).** `partA` (cases `n = 1,2,3`; reflect when `x₂ < μ`), then
   `onlyZeroMirror_scale` and `partB`.

## 5. Targets

```lean
def PartA : Prop :=
  ∀ n, 1 ≤ n → n ≤ 3 → ∀ ω, GoodPoly n (-1) 1 ω → HasNonzeroMirror n (-1) 1 ω

def PartB : Prop :=
  ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ pt ∈ U ∧
    ∀ y ∈ U, Admissible (-1) 1 y ∧ OnlyZeroMirror 4 (-1) 1 (rootPoly y)
```

Review these, `IsMirror` and `IsSobolev` against the paper before proving anything: they
determine what the final theorem means. The other statements are checked by being used.

## 6. Out of scope

Example 6.1 and Remarks 6.2–6.4 are not used in Theorem 1.1. The attribution of (1.3) to [3]
is not needed, because §4 verifies the certificate directly.

To check the file: `cd ~/mathlib_env && lake env lean <path>/Mirror.lean`
