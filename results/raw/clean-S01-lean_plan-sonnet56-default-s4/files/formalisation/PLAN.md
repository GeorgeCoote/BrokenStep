# Plan: formalising Theorem 1.1 in Lean 4 / Mathlib

Companion file: `Mirror.lean`. It type-checks with Lean 4.37.1 and the installed Mathlib.

## 1. Status

- **Axioms:** none are needed. The analytic facts required (FTC and integration by parts for
  absolutely continuous functions, Lebesgue differentiation) are in Mathlib.
- **Proved:** `isMirror_zero`, `tau_admissible`, `eval_rootPoly_four`, `Phi0_pos`
  (Prop. 4.1, positivity), `Psi_tau`, `derivative_omega0`.
- **Proved from unproved lemmas:** `degree_three` (the reflection step), `eventually_certificate`,
  `eventually_only_zero` (Prop. 5.1), `theorem_1_1_a`, `theorem_1_1_b`.
- **Unproved:** 29 `sorry`s. So Theorem 1.1 is **not** yet formally proved. The assembly shows
  that the lemmas suffice; it does not show that each one is true as stated.
- **The paper:** I checked the arguments and constants of §§2–5 by hand and found no error.

## 2. Design decisions

**Mirror = the paper's definition.** `Ω : ℝ → ℝ`, with derivatives taken within `[-T,T]`.

```lean
structure Admissible (T : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop where
  strictMono : StrictMono x
  mem : ∀ i, x i ∈ Ioo (-T) T

noncomputable def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

noncomputable def D (T : ℝ) (j : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := iteratedDerivWithin j Ω (I T)
noncomputable def topD (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ := deriv (D T (n - 1) Ω)

structure InW (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (I T)
  ac : AbsolutelyContinuousOnInterval (D T (n - 1) Ω) (-T) T

def EndZeros (T : ℝ) (n : ℕ) (Ω : ℝ → ℝ) : Prop := ∀ j < n, D T j Ω (-T) = 0 ∧ D T j Ω T = 0

structure IsMirror (T : ℝ) {n : ℕ} (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  memW : InW T n Ω
  ends : EndZeros T n Ω
  sign_top : ∀ᵐ t ∂volume.restrict (I T),
    0 ≤ (-1) ^ n * topD T n Ω t * (rootPoly x).eval t
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ I T,
    0 ≤ (-1) ^ (n - s) * D T (n - s) Ω t * (derivative^[s] (rootPoly x)).eval t
```

Points to review, since no proof will catch a mistake in them:

- "Non-zero" is `∃ t ∈ I T, Ω t ≠ 0`, not `Ω ≠ 0`. Values outside `[-T,T]` are junk.
- `n - 1` and `n - s` are natural-number subtraction. All uses have `1 ≤ n` and `s ≤ n`.
- `iteratedDerivWithin`, not `iteratedDeriv`, so that endpoint values are one-sided.
- `isMirror_zero` and `legendre_test` (Example 6.1, `n = 4`) guard against a definition so
  strong that part (b) is vacuous. Only the first is proved.

**Proofs run on the density `g = Ω⁽ⁿ⁾`,** through the iterated primitive `J`:

```lean
noncomputable def J (T : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g => g
  | k + 1, g => fun t => ∫ y in (-T)..t, J T k g y
```

**Constructions prescribe `v = Ω⁽ⁿ⁻¹⁾`.** For `n = 1, 2, 3` the paper's `v` is Lipschitz (a hat,
a difference of hats, `p B₁ − B + q B₃`), so one criterion serves all three.

**Certificates** use `tpow k u = if 0 < u then u ^ k else 0`, which covers `u₊⁰`, and
`Sω x = span (polys n ∪ gens x)` as a submodule of `ℝ → ℝ`.

## 3. Targets

Implicit binders are omitted from the signatures below; `Mirror.lean` has the exact statements.

```lean
theorem theorem_1_1_a {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible 1 x) :
    ∃ Ω, IsMirror 1 x Ω ∧ ∃ t ∈ I 1, Ω t ≠ 0

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
      ∀ x ∈ U, Admissible 1 x ∧ ∀ Ω, IsMirror 1 x Ω → ∀ t ∈ I 1, Ω t = 0
```

## 4. Dependencies

```
bridge (J, topD) ─┬─> Prop 2.1 ──┬─> primitive criterion ─> degrees 1, 2, 3 ─> Thm (a)
Rolle step ───────┘              │
bridge ──> Lemma 2.2 ──> Cor 2.3 ┤
Prop 4.1 ──> Prop 5.1 (certificate for y near τ) ─> scaling ─> Thm (b)
```

## 5. Work packages, in order

Sizes are rough guesses in lines of Lean.

### WP1. Analytic bridge (≈150)

```lean
theorem J_eq_integral_tpow (hg : IntervalIntegrable g volume (-T) T) (k : ℕ) (hc : c ∈ I T) :
    J T (k + 1) g c = (∫ y in (-T)..T, tpow k (c - y) * g y) / k.factorial

theorem D_eq_J_topD (hT : 0 < T) (hn : 0 < n) (hW : InW T n Ω) (h0 : ∀ j < n, D T j Ω (-T) = 0) :
    IntervalIntegrable (topD T n Ω) volume (-T) T ∧
      ∀ s, 1 ≤ s → s ≤ n → EqOn (D T (n - s) Ω) (J T s (topD T n Ω)) (I T)

theorem exists_of_top_primitive (hT : 0 < T) (hn : 0 < n)
    (hv : AbsolutelyContinuousOnInterval v (-T) T) :
    ∃ Ω, InW T n Ω ∧ ∀ j < n, EqOn (D T j Ω) (J T (n - 1 - j) v) (I T)
```

- `D_eq_J_topD`: induction on `s`. Base case is
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`; the other steps are the C¹ FTC.
- `J_eq_integral_tpow`: induction on `k`, by Fubini or integration by parts.
- **Risk:** this is where the `derivWithin` friction sits. Do it first.

### WP2. Rolle and interlacing (≈80)

```lean
theorem exists_derivative_roots (hx : Admissible T x) :   -- x : Fin (n+1) → ℝ
    ∃ y : Fin n → ℝ, Admissible T y ∧ (∀ i, x i.castSucc < y i ∧ y i < x i.succ) ∧
      derivative (rootPoly x) = C ((n : ℝ) + 1) * rootPoly y
```

`exists_deriv_eq_zero` on each gap, then compare degrees and leading coefficients. Iterating
gives all `ω⁽ˢ⁾`: their zeros are simple, lie in `(-T,T)` and interlace.

### WP3. Section 2 (≈200)

```lean
structure Linear (T : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  sign_top : ∀ᵐ t ∂volume.restrict (I T), 0 ≤ (-1) ^ n * topD T n Ω t * (rootPoly x).eval t
  zeros : ∀ s c, 1 ≤ s → s < n → (derivative^[s] (rootPoly x)).IsRoot c → D T (n - s) Ω c = 0

theorem isMirror_iff_linear (hT : 0 < T) (hn : 0 < n) (hx : Admissible T x)          -- Prop 2.1
    (hW : InW T n Ω) (hE : EndZeros T n Ω) : IsMirror T x Ω ↔ Linear T x Ω

theorem integral_Sω_mul_topD (hT : 0 < T) (hn : 0 < n) (hx : Admissible T x)        -- Lemma 2.2
    (hΩ : IsMirror T x Ω) (hΦ : Φ ∈ Sω x) :
    IntervalIntegrable (fun t => Φ t * topD T n Ω t) volume (-T) T ∧
      ∫ t in (-T)..T, Φ t * topD T n Ω t = 0

structure IsCertificate (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ Sω x
  pos : ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ I T \ F, 0 < Φ t * (rootPoly x).eval t

theorem eqOn_zero_of_certificate (hT : 0 < T) (hn : 0 < n) (hx : Admissible T x)     -- Cor 2.3
    (hΦ : IsCertificate T x Φ) (hΩ : IsMirror T x Ω) : EqOn Ω 0 (I T)
```

- Prop 2.1, converse: `monotoneOn_of_deriv_nonneg` does **not** apply, because `G` is only
  absolutely continuous. Use `G b − G a = ∫ G′ ≥ 0` on subintervals (`.mono`, then FTC).
- Lemma 2.2: `Submodule.span_induction`. Carry integrability in the statement so that the
  addition step goes through.
- Cor 2.3: `intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae`, then `D_eq_J_topD`
  with `s = n`.

### WP4. Degrees 1–3 (≈350)

```lean
theorem hasNonzeroMirror_of_primitive (hn : 0 < n) (hx : Admissible 1 x) (v : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v (-1) 1) (hv0 : v (-1) = 0)
    (hends : ∀ k < n, J 1 k v 1 = 0)
    (hsign : ∀ᵐ t ∂volume.restrict (I 1), 0 ≤ (-1) ^ n * deriv v t * (rootPoly x).eval t)
    (hzeros : ∀ s c, 1 ≤ s → s < n → (derivative^[s] (rootPoly x)).IsRoot c → J 1 (s - 1) v c = 0)
    (hne : ∃ t ∈ I 1, v t ≠ 0) : HasNonzeroMirror 1 x

theorem sign_of_alternating (hx : Admissible 1 x) (v : ℝ → ℝ)
    (hmono : ∀ i : Fin (n + 1), Even (i : ℕ) →
      MonotoneOn v (Icc (knots 1 x i.castSucc) (knots 1 x i.succ)))
    (hanti : ∀ i : Fin (n + 1), Odd (i : ℕ) →
      AntitoneOn v (Icc (knots 1 x i.castSucc) (knots 1 x i.succ))) :
    ∀ᵐ t ∂volume.restrict (I 1), 0 ≤ (-1) ^ n * deriv v t * (rootPoly x).eval t
```

`sign_of_alternating` replaces the paper's case-by-case reading of `v′`. It excludes only the
knots, and needs no differentiability at the corners of the hats.

Degree 3 also needs:

```lean
theorem cubic_critical (hx : Admissible 1 x) : ...   -- ω′ = 3 (X − (μ−σ)) (X − (μ+σ)), interlacing
structure Bump (m₁ p m₂ : ℝ) (B : ℝ → ℝ) : Prop      -- the set ℬ
theorem exists_bump_moment_zero (hσ : 0 < σ) (h₁ : μ - σ < x₂) (h₂ : x₂ < μ + σ) (hμ : μ ≤ x₂)
    (hd₃ : σ < d₃) (hd : d₃ < d₁) :
    ∃ B, Bump (μ - σ) x₂ (μ + σ) B ∧ ∫ t in (μ - σ)..(μ + σ), kerK μ d₁ d₃ t * B t = 0
theorem hasNonzeroMirror_reflect (hx : Admissible 1 x)
    (h : HasNonzeroMirror 1 (fun i => -x i.rev)) : HasNonzeroMirror 1 x
```

- Replace both limits `δ → 0` by explicit bounds: `M(B′) ≥ (positive constant) − C δ` and
  `M(B″) ≤ σ (d₃ − d₁) + C δ`.
- No IVT is needed: take `λ = M(B′) / (M(B′) − M(B″))`.

### WP5. Certificate and stability (≈200)

The two results of this package are already stated and, respectively, proved and assembled:

```lean
theorem Phi0_pos (t : ℝ) (ht : t ∈ I 64) (h : t ∉ range τ) :                        -- Prop 4.1
    0 < Φ₀ t * (rootPoly τ).eval t
theorem eventually_only_zero :                                                      -- Prop 5.1
    ∀ᶠ y in 𝓝 τ, Admissible 64 y ∧ ∀ Ω, IsMirror 64 y Ω → EqOn Ω 0 (I 64)
```

It remains to do:

```lean
theorem quartic_derivative_roots (y) : (ω_y‴ root at μ y) ∧ (ω_y″ roots at μ y ± σ y)  -- (4.1)
theorem Psi_mem (y) : Ψ y ∈ Sω y
theorem hasDerivAt_Phi0 (i) : HasDerivAt Φ₀ (![-7887/40, 264, -248, 72] i) (τ i)     -- (4.5)
theorem Phi_mem (hy : Admissible 64 y) : Φ y ∈ Sω y
theorem Phi_root (hy : Admissible 64 y) (i) : Φ y (y i) = 0
theorem eventually_Psi_eq_Q : ∀ᶠ y in 𝓝 τ, ∀ i, EqOn (Ψ y) (Q y i) (Icc (τ i - 1) (τ i + 1))
theorem eventually_pos_near_roots : ∃ δ ∈ Ioo (0:ℝ) 1, ∀ᶠ y in 𝓝 τ, ∀ i,
    ∀ t ∈ Icc (τ i - δ) (τ i + δ), t ≠ y i → 0 < Φ y t * (rootPoly y).eval t
theorem eventually_pos_away (hδ : 0 < δ) : ∀ᶠ y in 𝓝 τ, ∀ t ∈ I 64,
    (∀ i, δ ≤ |t - τ i|) → 0 < Φ y t * (rootPoly y).eval t
```

(The first line is abbreviated; the exact statement is in `Mirror.lean`.)

- State closeness to `τ` with `∀ᶠ y in 𝓝 τ`, not with `ε`.
- Away from the roots: `IsCompact.eventually_forall_of_forall_eventually` replaces the uniform
  convergence argument. It needs joint continuity in `(y,t)` of `Ψ` and of the interpolant.
- Near the roots: `Q y i` is explicit, so the `t`-derivative of `Q y i − p_y` is jointly
  continuous, and (4.5) gives its sign. Finish with `mul_pos_of_common_zero`.
- **Risk:** continuity of `Lagrange.interpolate` in the nodes is likely not packaged. Expand it
  with `Lagrange.basis` and use that the nodes are distinct near `τ`.

### WP6. Scaling (≈50)

```lean
theorem isMirror_scale (hT : 0 < T) (hn : 0 < n)
    (h : IsMirror 1 (fun i => y i / T) Ω) : IsMirror T y (fun t => Ω (t / T))
```

Only this direction is used.

## 6. Order

1. **WP1**, because it tests the choice of definitions.
2. **WP2 and WP3.** After these, part (b) depends only on WP5 and WP6.
3. **WP5 and WP6**, which finish part (b).
4. **WP4**, the longest and independent of 3.

Total: about 1,000 further lines.

## 7. Out of scope

Section 6 is not used by Theorem 1.1. Only Example 6.1 appears, as the test `legendre_test`.
