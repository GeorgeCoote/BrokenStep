# Formalisation plan for Theorem 1.1

Companion file: `Mirror.lean`. It elaborates under `~/mathlib_env`, declares no axioms, and has 20 `sorry`s.

## 0. A gap in the paper (Proposition 5.1)

Section 5 takes `Φ_y = Ψ_y`. Near each `t_i` it argues that `Φ_y` and `ω_y` are monotone in the
same direction and both change sign, so `Φ_y ω_y ≥ 0`. This needs the two zeros to **coincide**.
`ω_y` vanishes at `y_i`, but `Ψ_y` in general does not.

Counterexample: translate all roots, `y = τ + h` with `0 < h < 1`. Then `μ = h`, `σ = 21`,
`Ψ_y(11) = 1440 h > 0` and `ω_y(11) < 0`. So `Ψ_y` is not a certificate, however small `h` is.
This is proved in Lean (`printed_certificate_fails`, `printed_certificate_not_certificate`).

**Repair.** Let `L_y ∈ P₃` interpolate `Ψ_y` at `y₁,…,y₄`, and take `Φ_y = Ψ_y − L_y`.

- `Φ_y ∈ S_ω`, because `P₃ ⊆ S_ω`.
- `Φ_y(y_i) = 0`.
- `L_y → 0` as `y → τ`, because `Ψ_τ(τ_i) = Φ₀(t_i) = 0`.
- Near `t_i`, `Φ_y ω_y = (t − y_i)² · G(y,t)`, with `G` continuous and `G(τ,t_i) > 0` by (4.5).

So Theorem 1.1(b) is true as stated. The repair is proved in Lean (`local_pos`). I found no other
gap on reading Sections 2–4, but most of that is not yet machine-checked.

## 1. What is proved and what is not

| Part | State |
|---|---|
| Prop. 4.1 positivity, `Ψ_y ∈ S_ω`, repaired stability argument | proved, no `sorry` |
| Prop. 5.1, Theorem 1.1(b) | assembled; rest on `cor_2_3` and `isMirror_scale` |
| Theorem 1.1(a), degree-three case split | assembled; rest on the Section 2 and 3 leaves |
| Section 2, Section 3 lemmas, scaling | statements only |

The `sorry`'d statements type-check. That does not show they are true or convenient, so expect to
adjust some while proving them.

## 2. Design decisions

1. **No axioms.** Everything needed appears to be in Mathlib: FTC and integration by parts for
   absolutely continuous functions, and Taylor with integral remainder.
2. **A faithful definition, then a working representation.** `IsMirror` follows the paper
   (`W^{n,1}`, endpoint zeros, sign conditions). All later work uses `f = Ω^(n) ∈ L¹` with moment
   conditions `∫ y^k f = 0` for `k < n`. The two are linked by `rep_of_sobolev` and
   `sobolev_of_moments`.
3. **`T` is a parameter** throughout Section 2, so `[-1,1]` and `[-64,64]` share proofs.
4. **Roots are a `StrictMono` tuple** `x : Fin n → ℝ`, and `ω = Lagrange.nodal univ x`.
5. **Divided differences replace the derivative argument** in Section 5. This needs only
   continuity of polynomial coefficients, not uniform convergence of derivatives.

## 3. Key definitions

```lean
noncomputable def D (T : ℝ) (k : ℕ) (f : ℝ → ℝ) := iteratedDerivWithin k f (Icc (-T) T)
noncomputable def topD (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) := deriv (D T (n - 1) Ω)

structure IsSobolev (n : ℕ) (T : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-T) T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

structure IsMirror (n : ℕ) (T : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  sob : IsSobolev n T Ω
  ends : VanishesAtEnds n T Ω        -- ∀ j < n, D T j Ω (±T) = 0
  top : TopSign n T ω Ω              -- a.e., 0 ≤ (-1)^n * topD n T Ω t * ω(t)
  lower : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
    0 ≤ (-1 : ℝ) ^ (n - s) * D T (n - s) Ω t * (derivative^[s] ω).eval t

def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ)                    -- (2.1)
def IsCertificate n T ω Φ :=
  Φ ∈ S n ω ∧ ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ Icc (-T) T, t ∉ E → 0 < Φ t * ω.eval t
```

Target theorems:

```lean
theorem theorem_1_1_a {n} (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : RootVector 1 x) :
    HasNonzeroMirror n 1 (om x)
theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧
      ∀ x ∈ U, RootVector 1 x ∧ OnlyZeroMirror 4 1 (om x)
```

## 4. Remaining work, in dependency order

Line counts are rough guesses.

### Stage A: analytic bridge (about 200 lines; do first, highest risk)
- `rep_of_sobolev`: induct on `s` with `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, or
  apply `taylor_integral_remainder_of_absolutelyContinuous` at `x₀ = -T`. The moments follow from
  the vanishing at `T` and the binomial expansion.
- `sobolev_of_moments`: show `HasDerivAt (prim (s+1) T f) (prim s T f t) t` for `s ≥ 1`. For `s = 1`
  use `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral` and
  `IntervalIntegrable.ae_hasDerivAt_integral`.
- Main friction: `iteratedDerivWithin` at the endpoints, and `uIcc` versus `Icc`.

### Stage B: Section 2 (about 300 lines)
| Lemma | Route |
|---|---|
| `roots_derivative` | Rolle (`Polynomial.card_roots_le_derivative`) and a degree count |
| `interlace` | Rolle on each `(x_i, x_{i+1})`, then pigeonhole |
| `nonneg_of_up_down` | FTC from `a` on `[a,z]`, from `b` on `[z,b]` |
| `prop_2_1` | (⇒) sign change at a simple zero; (⇐) induction on `s` with the two lemmas above |
| `integral_tpow_mul` | cut the integral at `c` |
| `lemma_2_2` | `Submodule.span_induction`, carrying integrability along |
| `cor_2_3` | a non-negative integrand with zero integral vanishes a.e.; then `f = 0` a.e., so `Ω = 0` by Stage A |
| `mirror_of_data` | `sobolev_of_moments` and `prop_2_1` |

### Stage C: degrees one and two (about 120 lines)
Apply `mirror_of_data` with explicit step functions. No hat functions are needed.
- n = 1: `f = 1/(x₁+1)` on `(-1,x₁)` and `-1/(1−x₁)` on `(x₁,1)`.
- n = 2: with `μ = (x₁+x₂)/2`, the values on the four intervals are `2/((μ+1)(x₁+1))`,
  `−2/((μ+1)(μ−x₁))`, `−2/((1−μ)(x₂−μ))` and `2/((1−μ)(1−x₂))`.

### Stage D: degree three (about 250 lines)
- `cubic_shape`: the quadratic formula and the signs of `ω'` at the roots.
- `exists_B_zero`: take the hat `B'` and the trapezoid `B''`. Compute `M` exactly for small `δ`, or
  use dominated convergence. No IVT is needed, since `M` is linear and
  `λ = −M B'' / (M B' − M B'')` works.
- `exists_cubicData`: build `B₁`, `B₃`, `v_B`. Uses `integral_hat` and `integral_id_mul_hat`.
  Monotonicity of `v_B` on each piece is the fiddly part.
- `mirror_of_cubicData`: apply `mirror_of_data` with `f = deriv v`, integrating by parts.
- `reflect_three`: `om (fun i => -x i.rev)` equals `-(om x).comp (-X)`.
- `degree_three` (the case split) is already proved from these.

### Stage E: scaling (about 80 lines)
`isMirror_scale`. Needs absolute continuity under `t ↦ t/a` and `iteratedDerivWithin` of a
linear reparametrisation. Stages E and A–B finish part (b). Stages C and D are independent of
each other.

## 5. Suggested module split
`Defs`, `Primitive` (A), `Criterion` (B), `LowDegree` (C), `Cubic` (D), `Quartic` (Section 4),
`Stability` (Section 5), `Main`.

## 6. Out of scope
Example 6.1 and Remarks 6.2–6.4 are not used in the proof of Theorem 1.1.
