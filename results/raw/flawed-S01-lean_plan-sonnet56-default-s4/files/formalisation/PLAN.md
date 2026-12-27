# Formalisation plan for Theorem 1.1

## 0. Read this first: the proof of Proposition 5.1 has a gap

The paper takes `Φ_y = Ψ_y` (formula (5.1)) and argues that on `J_i = [t_i-δ, t_i+δ]`
both `Φ_y` and `ω_y` are strictly monotone in the same sense and both change sign, so
`Φ_y ω_y > 0` except at finitely many points. That does not follow. The two functions must
also vanish **at the same point**, and `Ψ_y(y_i)` is not zero in general.

Counterexample: `y = (-61, 11, 15, 35+h)` with `0 < h ≤ 1`. On `(35, 35+h)` we have
`Ψ_y = q > 0` and `ω_y < 0`. So `Ψ_y` is not a certificate, for arbitrarily small `h`.
This is proved in Lean (`paper_choice_fails'`).

**Repair.** Let `L_y ∈ P_3` interpolate `Ψ_y` at `y_1,…,y_4`, and put `Φ_y = Ψ_y − L_y`.

- `Φ_y ∈ S_{ω_y}`, because `P_3 ⊂ S_ω`.
- `Φ_y(y_i) = 0 = ω_y(y_i)`.
- `Ψ_y(y_i) → Φ_0(t_i) = 0` and the nodes stay separated, so `L_y → 0` together with `L_y'`.

The rest of the paper's argument then works. **Proposition 5.1 and Theorem 1.1(b) are true
as stated.** The repaired proposition is proved in Lean (`eventually_certificate'`).

A smaller slip in Section 3: `Ω''(1) = 0` follows from `v(1) = 0` in (3.3), not from (3.4).
It has no effect on the result.

I found no other gap on reading the rest. That is a reading, not a machine check, except for
the items listed in section 1.

## 1. Files and status

| File | Content | Status |
|---|---|---|
| `Statements.lean` | definitions, intermediate results, Theorem 1.1 | type-checks; 22 `sorry`s |
| `Checks.lean` | proofs of the delicate items | no `sorry`, standard axioms only |
| `check.sh` | `sh check.sh` checks both | |

Proved in `Checks.lean`:

- `prop41'`: Proposition 4.1.
- `paper_choice_fails'`: the gap above.
- `eventually_certificate'`: the repaired Proposition 5.1.
- `isMirror_zero`: a sanity check on the definition of a mirror.
- `Ψ_mem`: (4.2), assuming `μ` and `μ ± σ` lie in `[-64, 64]`.

`main_a` and `main_b` are proved in `Statements.lean` **from the sorried lemmas**, so the
intermediate statements are known to suffice. It is not yet known that each sorried lemma is
true as typed; I checked them by hand only.

**No axioms are needed.** The analytic tools are all in Mathlib.

## 2. Key definitions

```lean
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

structure Admissible {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo a b

def D (a b : ℝ) (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin j f (Icc a b)
def topD (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := deriv (D a b (n - 1) f)

structure InW0 (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where          -- W^{n,1} and (1.1)
  smooth : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) Ω (Icc a b)
  ac : AbsolutelyContinuousOnInterval (D a b (n - 1) Ω) a b
  left : ∀ j < n, D a b j Ω a = 0
  right : ∀ j < n, D a b j Ω b = 0

def TopSign (n a b) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=              -- (1.2), s = 0
  ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ (-1) ^ n * topD n a b Ω x * ω.eval x
def LowerSigns (n a b) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop :=           -- (1.2), s ≥ 1
  ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc a b,
    0 ≤ (-1) ^ (n - s) * D a b (n - s) Ω x * (derivative^[s] ω).eval x

structure IsMirror (n a b) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  mem : InW0 n a b Ω
  top : TopSign n a b ω Ω
  lower : LowerSigns n a b ω Ω

def HasNonzeroMirror (n a b ω) : Prop := ∃ Ω, IsMirror n a b ω Ω ∧ ∃ x ∈ Icc a b, Ω x ≠ 0
def OnlyZeroMirror (n a b ω) : Prop := ∀ Ω, IsMirror n a b ω Ω → EqOn Ω 0 (Icc a b)

def tp (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0         -- u₊ᵏ
def Sspace (n a b) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=             -- (2.1)
  Submodule.span ℝ
    (range (fun k : Fin n => fun x : ℝ => x ^ (k : ℕ)) ∪
     {f | ∃ s, 1 ≤ s ∧ s ≤ n - 1 ∧ ∃ c ∈ Icc a b,
        (derivative^[s] ω).IsRoot c ∧ f = fun x => tp (s - 1) (c - x)})
def IsCertificate (n a b) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ Sspace n a b ω ∧ {x ∈ Icc a b | ¬ 0 < Φ x * ω.eval x}.Finite
```

Design choices:

- **General interval `[a, b]`.** Section 4 works on `[-64, 64]`, so nothing has to be
  restated. Only one scaling lemma is needed.
- **`Ω : ℝ → ℝ`, with all conditions on `[a, b]`.** Values outside the interval are irrelevant.
- **`1 ≤ n` is a hypothesis of the lemmas.** At `n = 0` the subtraction `n - 1` is meaningless.

## 3. Main intermediate results

```lean
-- Rolle
theorem derivative_rootPoly (hs : s < n) (hx : Admissible a b x) :
    ∃ c : Fin (n - s) → ℝ, Admissible a b c ∧
      derivative^[s] (rootPoly x) = C (n.descFactorial s : ℝ) * rootPoly c

-- Proposition 2.1
theorem lowerSigns_iff_linear (hn : 1 ≤ n) (hab : a < b) (hx : Admissible a b x)
    (hΩ : InW0 n a b Ω) (htop : TopSign n a b (rootPoly x) Ω) :
    LowerSigns n a b (rootPoly x) Ω ↔ LinearConditions n a b (rootPoly x) Ω

-- (2.2), Lemma 2.2, Corollary 2.3
theorem integral_tp_mul_topD (hs : 1 ≤ s) (hsn : s ≤ n) (hab : a < b) (hc : c ∈ Icc a b)
    (hΩ : InW0 n a b Ω) :
    ∫ x in a..b, tp (s - 1) (c - x) * topD n a b Ω x = (s - 1)! * D a b (n - s) Ω c
theorem integral_eq_zero_of_mem_Sspace ... (hΦ : Φ ∈ Sspace n a b (rootPoly x)) :
    IntervalIntegrable (fun t => Φ t * topD n a b Ω t) volume a b ∧
      ∫ t in a..b, Φ t * topD n a b Ω t = 0
theorem onlyZero_of_certificate (hn : 1 ≤ n) (hab : a < b) (hx : Admissible a b x)
    (hΦ : IsCertificate n a b (rootPoly x) Φ) : OnlyZeroMirror n a b (rootPoly x)

-- Part (a): one construction lemma, used three times (w plays the role of Ω^(n-1))
theorem hasNonzeroMirror_of_primitive (hn : 1 ≤ n) (hab : a < b) (hx : Admissible a b x)
    (w : ℝ → ℝ) (hw : AbsolutelyContinuousOnInterval w a b) (ha : w a = 0) (hb : w b = 0)
    (moments : ∀ j, j + 1 < n → ∫ y in a..b, (b - y) ^ j * w y = 0)
    (top : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ (-1) ^ n * deriv w t * (rootPoly x).eval t)
    (lin : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc a b,
      (derivative^[s] (rootPoly x)).IsRoot c → prim a (s - 1) w c = 0)
    (ne : ∃ t ∈ Icc a b, w t ≠ 0) : HasNonzeroMirror n a b (rootPoly x)

-- Degree three: the intermediate value argument, free of any mirror notions
theorem exists_classB_moment_zero (hσ : 0 < σ) (hz : μ ≤ z) (hz' : z < μ + σ)
    (h3 : σ < d₃) (h13 : d₃ < d₁) :
    ∃ B, ClassB (μ - σ) z (μ + σ) B ∧
      ∫ t in (μ - σ)..(μ + σ), kern μ d₁ d₃ t * B t = 0

-- Repaired Proposition 5.1
theorem eventually_certificate :
    ∀ᶠ y in 𝓝 τ, IsCertificate 4 (-64) 64 (rootPoly y) (Φ y)

-- Theorem 1.1
theorem main_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror n (-1) 1 (rootPoly x)
theorem main_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ {x | Admissible (-1) 1 x} ∧
    ![-61/64, 11/64, 15/64, 35/64] ∈ U ∧ ∀ x ∈ U, OnlyZeroMirror 4 (-1) 1 (rootPoly x)
```

## 4. Dependencies

```
derivative_rootPoly, interlacing ─┐
nonneg_of_up_down ────────────────┴─> Prop 2.1 ─┬─> Lemma 2.2 ─> Cor 2.3 ─┐
integral_tp_mul_topD (Taylor) ──────────────────┘                          │
                                                                           ├─> main_b
prop41' ─> eventually_certificate' (both done) ────────────────────────────┤
onlyZero_scale ────────────────────────────────────────────────────────────┘

D_prim + Prop 2.1 ─> hasNonzeroMirror_of_primitive ─┬─> degree_one, degree_two ─┐
hat integrals ──────────────────────────────────────┤                           ├─> main_a
exists_classB_moment_zero + interlacing ─> degree_three_of_mean_le ─┐           │
hasNonzeroMirror_reflect ───────────────────────────────────────────┴─> degree_three
```

## 5. Work order, with proof routes

Line counts are rough guesses.

**Stage 1: finish part (b).** Little is left, and it gives a complete headline result early.

| Lemma | Route | Lines |
|---|---|---|
| `derivative_rootPoly` | induction on `s`; Rolle (`exists_deriv_eq_zero`) on each gap, then a degree count. `Polynomial.card_roots_le_derivative` is an alternative | 80 |
| `interlacing` | Rolle gives a root of `d` in each gap; counting shows these are all | 40 |
| `nonneg_of_up_down` | `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` on `[l,x]` or `[x,r]`, then `intervalIntegral.integral_nonneg_of_ae_restrict` | 40 |
| `lowerSigns_iff_linear` | forward: a simple root changes the sign of `ω^(s)`, so continuity gives `Ω^(n-s)(c) = 0`. Backward: induction on `s` using the previous three | 150 |
| `integral_tp_mul_topD` | `taylor_integral_remainder_of_absolutelyContinuous`, then extend the integral from `[a,c]` to `[a,b]`; `c = a` separately | 70 |
| `integral_eq_zero_of_mem_Sspace` | `Submodule.span_induction`, carrying integrability. Monomials: expand in powers of `b - x` | 80 |
| `eqOn_zero_of_topD_ae_zero` | `const_of_ae_hasDerivAt_zero`, then integrate down the derivatives | 50 |
| `onlyZero_of_certificate` | `intervalIntegral.integral_eq_zero_iff_of_nonneg_ae` | 50 |
| `onlyZero_scale` | `t ↦ Ω (t / T)`; chain rule for `iteratedDerivWithin`, preservation of absolute continuity and a.e. statements | 90 |

**Stage 2: part (a).**

| Lemma | Route | Lines |
|---|---|---|
| `D_prim` | induction on `k`; write `prim` as an iterated integral, or differentiate under the integral | 90 |
| `hasNonzeroMirror_of_primitive` | `Ω = prim a (n-1) w`, then Prop 2.1 | 80 |
| hat integrals, `hat` Lipschitz and monotonicity (add as lemmas) | split at `a, b, c` | 80 |
| `degree_one`, `degree_two` | explicit `w`; sign analysis on 2 and 4 intervals | 100 |
| `hasNonzeroMirror_reflect` | `iteratedDerivWithin_comp_neg` or induction | 70 |
| `exists_classB_moment_zero` | see below | 120 |
| `degree_three_of_mean_le` | choose `η`; `v = p·B₁ − B + q·B₃` | 150 |

For `exists_classB_moment_zero`, avoid limits. Take explicit small `δ` and bound the error by
`δ · sup|kern|`:

- `B' = hat (z-δ) z (μ+σ)`: the part over `(z, μ+σ)` is a fixed positive number.
- `B''`, the trapezoid: it differs from the integral of `kern` by at most `2δ · sup|kern|`,
  and that integral is `σ(d₃ − d₁) < 0`.
- Apply `intermediate_value_Icc` to `λ ↦ M((1−λ)B' + λB'')`.

**Stage 3: tidy up.** Move the proofs from `Checks.lean` into the matching `sorry`s, and drop
the extra hypotheses of `Ψ_mem` using `derivative_rootPoly`.

A possible module split: `Defs`, `Rolle`, `LinearConditions` (§2), `LowDegree` (§3),
`Certificate` (§4), `Stability` (§5), `Main`.

## 6. Risks

- **Endpoints of `iteratedDerivWithin`.** Moving between `iteratedDerivWithin` on `Icc` and
  `deriv` in the interior is where most friction is likely. Prove the conversion lemmas once.
- **Kernel timeouts.** Applying `simp` directly to `derivative^[3] (rootPoly y)` hit one.
  Rewrite with `Function.iterate_succ_apply'` first.
- **Not covered.** Section 6 (Jacobi example and remarks) plays no part in Theorem 1.1.
