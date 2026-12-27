# Formalising Theorem 1.1 in Lean 4 / Mathlib

Companion file: `Mirror.lean`. It elaborates against the installed Mathlib with 15 `sorry`s
and declares no axioms. The top-level theorems are already assembled from the lemmas.

## 0. A gap in the paper: Proposition 5.1

The proof sets `Φ_y := Ψ_y = q + 1440(μ_y+σ_y−t)₊ − κ(μ_y−σ_y−t)₊ + 249(μ_y−t)₊²` with `q`
fixed. It argues that `Ψ_y` and `ω_y` are monotone in the same sense on `J_i` and both change
sign there, so `Ψ_y ω_y > 0` off a finite set. This does not follow: the two zeros in `J_i`
must also **coincide**, and `Ψ_y(y_i) ≠ 0` in general.

Counterexample: take `y = τ + (h,h,h,h)` with `0 < h ≤ 1`. Then `μ_y = h`, `σ_y = 21`, and at
`t = 35 + h/2` we have `Ψ_y(t) = q(t) > 0` but `ω_y(t) < 0`
(`paper_certificate_fails`, fully proved).

**Repair.** Let the cubic depend on `y`: take `q_y ∈ P₃` to be the interpolant with
`Ψ_y(y_i) = 0`, `i = 1..4`, and set `Φ_y = q_y + (the same three truncated powers)`.
Then `Φ_y ∈ S_{ω_y}`, `q_τ = q`, `Φ_τ = Φ₀`, and `Φ_y(y_i) = 0 = ω_y(y_i)`, so the paper's
monotonicity argument goes through. The repaired statement `prop_5_1` is **fully proved** in
`Mirror.lean` (no `sorry`). So Proposition 5.1 and Theorem 1.1(b) are not in doubt on this
account, but the paper's text should be corrected.

I found no other gap in the parts needed for Theorem 1.1. This rests on reading them and on the
proofs below; the 15 open lemmas are not machine-checked.

## 1. Key definitions

```lean
noncomputable def omega (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

structure Admissible (a b : ℝ) (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo a b

noncomputable def D (a b) (Ω : ℝ → ℝ) (j : ℕ) := iteratedDerivWithin j Ω (Icc a b)
noncomputable def topD (a b) (n : ℕ) (Ω : ℝ → ℝ) := deriv (D a b Ω (n - 1))

structure IsMirror (a b : ℝ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where   -- n = ω.natDegree
  smooth   : ContDiffOn ℝ (n - 1) Ω (Icc a b)
  ac       : AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b
  left     : ∀ j < n, D a b Ω j a = 0
  right    : ∀ j < n, D a b Ω j b = 0
  sign_top : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ (-1)^n * topD a b n Ω x * ω.eval x
  sign     : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc a b,
               0 ≤ (-1)^(n-s) * D a b Ω (n-s) x * (derivative^[s] ω).eval x
```

Encoding decisions:

- `W^{n,1}` is "`C^{n-1}` and the last derivative is absolutely continuous", as in the paper.
  Mathlib has no Sobolev type that would be more convenient here.
- `Ω : ℝ → ℝ`, and only its values on `[a,b]` matter. "Non-zero" and "zero" are therefore
  stated on `Icc a b`.
- The interval is a parameter, because §4–5 work on `[-64,64]`.
- `truncPow k c x = if x < c then (c-x)^k else 0` covers the `u₊⁰` convention.
- `S ω` is a `Submodule.span` in `ℝ → ℝ`. `IsCertificate` is membership in `S ω` together with
  finiteness of the set where `Φ·ω ≤ 0`.

## 2. Main statements

```lean
theorem theorem_1_1_a {n} (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 (omega x)

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧
      ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror (-1) 1 (omega x)
```

The intermediate statements are in `Mirror.lean`: `prop_2_1`, `moment_identity`, `lemma_2_2`,
`cor_2_3`, `Good` / `exists_good`, `prop_4_1`, `prop_5_1`.

## 3. Dependency graph

```
(a)  rolle_roots, interlace ──► prop_2_1 ──► degree_one, degree_two
                            └─► exists_good (M_pos, M_neg) ──► mirror_of_good ──► degree_three_aux
     degree_three_aux + reflect ──► degree_three                                   [assembled ✓]

(b)  rolle_roots ──► prop_2_1 (⇒) ─┐
                     moment_identity ─► lemma_2_2 ─┐
                     eq_zero_of_topD_ae_zero ──────┴► cor_2_3 ─┐
     prop_4_1 ✓, Φ_mem_S ✓, near_root ✓ ──► prop_5_1 ✓ ───────┼► theorem_1_1_b   [assembled ✓]
                                             onlyZero_scale ───┘
```

## 4. Done

| Item | Content |
|---|---|
| `prop_4_1` | (4.4) on the four intervals and positivity of `Φ₀ ω₀` |
| `root_third`, `root_second`, `Φ_mem_S` | (4.1), (4.2) |
| `Φ_root`, `Φ_τ` | interpolation property; `Φ_τ = Φ₀` |
| `near_root`, `prop_5_1` | mean value theorem near each root, compactness away from them |
| `degree_three_aux`, `degree_three`, `theorem_1_1_a`, `theorem_1_1_b` | assembly (still rest on the open lemmas) |

## 5. Remaining work, in suggested order

Line counts are rough guesses.

**Milestone A: certificates, which completes (b). About 250–350 lines.**

| Lemma | Method | Lines |
|---|---|---|
| `rolle_roots` | Induct on `s` with `Polynomial.card_roots_le_derivative` or `exists_deriv_eq_zero`; count against the degree; leading coefficient `n.descFactorial s` | 60 |
| `prop_2_1` (⇒) | A simple root means `ω^(s)` changes sign; continuity of `D (n-s)` gives the zero | 40 |
| `moment_identity` | `taylor_integral_remainder_of_absolutelyContinuous` at `x₀ = a`; the Taylor polynomial vanishes by `left`. Restrict to `[a,c]` with `AbsolutelyContinuousOnInterval.mono` | 60 |
| `lemma_2_2` | `Submodule.span_induction`. For monomials, rewrite in the basis `(b-x)^k` and use `c = b` | 70 |
| `eq_zero_of_topD_ae_zero` | `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, then induct downwards on `j` | 30 |
| `cor_2_3` | `intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae` | 30 |
| `onlyZero_scale` | `Ω ↦ Ω(·/T)`: chain rule for `iteratedDerivWithin`, AC under an affine change of variable | 60 |

**Milestone B: constructions, which completes (a). About 450–600 lines.**

| Lemma | Method | Lines |
|---|---|---|
| `interlace` | Rolle gives a root of the derivative in each gap; a counting argument shows these are all of them | 40 |
| `prop_2_1` (⇐) | Downward induction: monotonicity of an AC function from the a.e. sign of its derivative, via the FTC on subintervals | 80 |
| `degree_one` | `Ω = hat (-1) x₀ 1`, Lipschitz | 40 |
| `degree_two` | `Ω = ∫u`, using `prop_2_1` | 70 |
| `reflect` | `iteratedDerivWithin_comp_neg`; a.e. statements under `x ↦ -x` | 50 |
| `M_pos`, `M_neg` | Explicit hat and trapezoid; bound the boundary pieces by `O(δ)` | 100 |
| `exists_good` | Hats `B₁`, `B₃`, centroids (3.5), `intermediate_value_uIcc` along the segment `(1-λ)B' + λB''` | 120 |
| `mirror_of_good` | `Ω = ∫(t-y)v`; differentiate twice, then `prop_2_1` | 60 |

A lemma worth adding first: *if `w` is interval integrable with `∫ yᵏ w = 0` for `k < n`, then
the `n`-fold primitive of `w` satisfies `smooth`, `ac`, `left` and `right`.* `degree_two` and
`mirror_of_good` (and `degree_one`, with `w` a step function) all reduce to it.

## 6. Risks

- **Endpoints and junk values.** `deriv` and `iteratedDerivWithin` differ at `a` and `b`. Move
  between them only on `Ioo a b` or almost everywhere.
- **Casts in `Fin (n - s)`.** Using `interlace` after `rolle_roots` needs `n - s = m + 1`.
  `obtain` that equality and `subst` it early.
- **Elaboration cost.** Unfolding `cubic` or `dΦ` during unification caused timeouts. They are
  marked locally irreducible around `near_root`.
- **Axioms.** None are needed: absolute continuity, the FTC, Taylor's formula with integral
  remainder, Rolle and the intermediate value theorem are all in Mathlib. §6 of the paper,
  including the Jacobi polynomial example, is not used for Theorem 1.1 and is out of scope.

## 7. Checking

```
cd ~/mathlib_env && lake env lean <path>/Mirror.lean
```

The `#print axioms` lines at the end report `sorryAx` for `theorem_1_1_a` and `theorem_1_1_b`,
and only `propext`, `Classical.choice`, `Quot.sound` for `prop_5_1` and
`paper_certificate_fails`.
