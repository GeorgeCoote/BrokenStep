# Formalisation plan for Theorem 1.1

All statements are in `Mirror.lean`. It type-checks, with 31 `sorry`s and no `axiom`.
Check it with `cd ~/mathlib_env && lake env lean <path>/Mirror.lean`.

**No axioms are needed.** Every outside result the paper uses is in Mathlib (Rolle, calculus
for absolutely continuous functions, Taylor with integral remainder, Lagrange interpolation,
compactness).

## 1. Status

| | |
|---|---|
| Proved | Assembly of Theorem 1.1(a) and (b) from the lemmas; the IVT step and the reflection reduction in degree 3; Proposition 5.1 from the local lemmas; the four pieces (4.4); positivity in Proposition 4.1; scaling back to `(-1,1)`; admissibility near `τ` |
| Stated, `sorry` | The 31 results listed in §5 |

`theorem_1_1_a` and `theorem_1_1_b` currently depend on `sorryAx`. `Phi0_mul_pos` does not.

## 2. Key definitions

```lean
noncomputable def rootPoly (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))
def Admissible (a b : ℝ) (x : Fin n → ℝ) : Prop := StrictMono x ∧ ∀ i, x i ∈ Ioo a b
noncomputable abbrev D (a b : ℝ) (j : ℕ) (Ω : ℝ → ℝ) := iteratedDerivWithin j Ω (Icc a b)

structure MemW (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where      -- W^{n,1}
  contDiffOn : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b)
  ac : AbsolutelyContinuousOnInterval (D a b (n - 1) Ω) a b

structure IsMirror (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : MemW n a b Ω
  ends : VanishesAtEnds n a b Ω                                   -- (1.1)
  signTop : SignTop a b x Ω                                       -- (1.2), s = 0, a.e.
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc a b,                     -- (1.2), s ≥ 1
    0 ≤ (-1) ^ (n - s) * D a b (n - s) Ω t * omegaD x s t

noncomputable def S (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ)         -- (2.1)
def IsCertificate (a b) (x) (Φ) : Prop :=
  Φ ∈ S x ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ Icc a b \ F, 0 < Φ t * omegaD x 0 t
```

Design choices:

- **Intervals.** Everything is over `[a,b]`, because the paper needs both `[-1,1]` and `[-64,64]`.
- **One derivative operator.** `D a b j` covers `j ≤ n`. At `j = n` it is `derivWithin` of an
  absolutely continuous function, so it is meaningful a.e. The junk values on the null set
  do not affect `SignTop` or any integral.
- **Zero mirror.** "Zero" means `EqOn Ω 0 (Icc a b)`, since `Ω` is arbitrary off the interval.
- **`truncPow 0`** is the indicator of `u > 0`, as in the paper.

## 3. Main results

```lean
theorem theorem_1_1_a (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 x
theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
    ![-61 / 64, 11 / 64, 15 / 64, 35 / 64] ∈ U ∧
    ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror (-1) 1 x

theorem prop_2_1 … : IsMirror a b x Ω ↔ SignTop a b x Ω ∧ LinearConds a b x Ω
theorem lemma_2_2 … (hΦ : Φ ∈ S x) : ∫ t in a..b, Φ t * D a b n Ω t = 0
theorem corollary_2_3 … (hΦ : IsCertificate a b x Φ) : OnlyZeroMirror a b x
theorem prop_5_1 : ∀ᶠ y in 𝓝 tau, Admissible (-64) 64 y ∧ OnlyZeroMirror (-64) 64 y
```

## 4. Dependencies

```
iterate_derivative_rootPoly, roots_interlace ─► prop_2_1 ─┬─► lemma_2_2 ─► corollary_2_3 ─┐
integral_truncPow_mul_top (Taylor) ───────────────────────┘                               │
                                                                                          │
prop_2_1 ─► hasNonzeroMirror_of_profile ─► degrees 1, 2, 3 ─► theorem_1_1_a               │
                                                                                          │
Phi0 pieces ─► Phi0_mul_pos ─┐                                                            │
PhiY_factor, continuity ─────┴─► eventually_pos_local ─► prop_5_1 ◄───────────────────────┘
                                                            └─► theorem_1_1_b (+ scaling)
```

## 5. Proof notes, in suggested order

Line counts are rough guesses.

### Stage A: Section 2 (both halves depend on it; about 300 lines)

| Lemma | How |
|---|---|
| `iterate_derivative_rootPoly` | Induct on `s`. Rolle gives `n-s-1` distinct zeros; degree and leading coefficient then determine the factorisation. See `Polynomial.card_roots_le_derivative`. |
| `roots_interlace` | Rolle gives a zero of `ω⁽ˢ⁺¹⁾` in each gap. Both sides are strictly increasing enumerations of the same finite set. |
| `prop_2_1` | Forward: a sign change at a simple zero and continuity force `Ω⁽ⁿ⁻ˢ⁾(c)=0`. Converse: induction on `s`, with `monotoneOn` obtained from the integral of a nonnegative a.e. derivative (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`). `monotoneOn_of_deriv_nonneg` is not enough at `s = 0`, where the derivative exists only a.e. |
| `integral_truncPow_mul_top` | `taylor_integral_remainder_of_absolutelyContinuous` for `f = D (n-s) Ω` on `uIcc a c`. Needs a helper: derivatives within `[a,c]` agree with those within `[a,b]` (a.e. for the top one). Treat `c = a` separately. |
| `intervalIntegrable_S_mul_top`, `lemma_2_2` | `Submodule.span_induction`, proving integrability and vanishing together. |
| `eqOn_zero_of_top_ae_zero` | `const_of_ae_hasDerivAt_zero`, then descend through the derivatives using (1.1). |
| `corollary_2_3` | `(-1)ⁿ Φ Ω⁽ⁿ⁾ ≥ 0` a.e. with zero integral gives zero a.e. |

**Do `prop_2_1` and `integral_truncPow_mul_top` first.** They carry most of the risk, because
they depend on the `iteratedDerivWithin` and a.e. conventions. If `D` needs changing, it
shows up here.

### Stage B: Section 3, degrees 1 to 3 (about 450 lines)

`hasNonzeroMirror_of_profile` handles all three degrees with `Ω = prim a (n-1) w`, `w` Lipschitz:

| n | `w` | What is left to check |
|---|---|---|
| 1 | `hat (-1) x₁ 1` | signs of `deriv w` |
| 2 | difference of two normalised hats | `∫ w = 0`, `w μ = 0` |
| 3 | `v = vB …` | the fields of `IsProfile3` |

- The lemma needs `D a b j (prim a (n-1) w) = prim a (n-1-j) w` for `j < n`, and
  `D a b n … = deriv w` a.e. Then apply `prop_2_1`.
- Sign conditions on `deriv w` follow from `MonotoneOn`/`AntitoneOn` on open pieces.
  Breakpoints are null.
- Degree 3 also needs `∫ (1-t) v = 0` to give `prim (-1) 2 v 1 = 0` (Cauchy's formula for
  the double integral, by parts).
- `exists_bump_pos` and `exists_bump_neg` are the fiddliest estimates. Both are limits as
  `δ → 0`. Explicit bounds are probably easier than `Tendsto`: bumps are in `[0,1]` and the
  kernel is bounded, so each error term is at most a constant times `δ`.

### Stage C: Sections 4 and 5 (about 200 lines)

| Lemma | How |
|---|---|
| `quartic_derivatives` | Expand with `Fin.prod_univ_four`, `simp` the derivatives, `ring`, and `Real.sq_sqrt`. |
| `Psi_sub_cubic_mem` | Three span generators plus monomials. |
| `continuousAt_PhiY` | Write the interpolant with the Lagrange basis; denominators are nonzero near `τ`. |
| `PhiY_tau` | `Φ₀(τᵢ)=0`, so the interpolant of `τ` is zero. |
| `PhiY_factor` | Near `τᵢ`, `Ψ_y - p_y` is an explicit cubic. `Q` is its divided difference at `yᵢ`. |
| `deriv_Phi0_mul_pos` | The numbers (4.5), by `norm_num` on the local polynomial. |
| `eventually_pos_local` | Away from roots: continuity and `Phi0_mul_pos`. At `τᵢ`: `Φ_y ω_y = (t-yᵢ)² Q R`, with `Q R > 0` at `(τ,τᵢ)`. |

Stage C is independent of B and can be done in parallel after the statement of `corollary_2_3`.

## 6. Where the plan departs from the paper

1. **Section 5.** The paper shows `Φ_y' → Φ₀'` uniformly and uses monotonicity on intervals
   `Jᵢ`. The plan factors out `(t - yᵢ)` and uses
   `IsCompact.eventually_forall_of_forall_eventually`. The certificate `Φ_y` is the same, and
   neither derivative convergence nor a choice of `δ` is needed.
2. **Part (a).** One constructor lemma replaces three separate checks of (1.1).
3. **Section 6** (examples and remarks) is left out; Theorem 1.1 does not use it.

## 7. Check of the paper

I found no errors on reading Sections 2 to 5. The pieces (4.4) and the values (4.5) agree with
a symbolic computation, and (4.4) and the positivity of `Φ₀ ω₀` are also proved in Lean.
The other steps are not yet machine-checked.
