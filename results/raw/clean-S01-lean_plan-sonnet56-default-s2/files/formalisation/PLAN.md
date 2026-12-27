# Formalisation plan for Theorem 1.1

`Mirror.lean` holds all definitions and statements. It type-checks with Mathlib:

    cd ~/mathlib_env && lake env lean <path>/formalisation/Mirror.lean

## 0. Status

- **No axioms.** Mathlib has every external result the paper uses. `#print axioms` on both parts of Theorem 1.1 shows only `propext`, `Classical.choice`, `Quot.sound` and `sorryAx`.
- **The assembly is proved.** `theorem_1_1_a` and `theorem_1_1_b` are derived from the intermediate lemmas, so those lemmas are sufficient.
- **26 `sorry`s remain.** A `sorry` statement can still turn out to need an extra hypothesis.
- **Already proved**, to test the riskiest points:

| Proved | What it tests |
|---|---|
| `IsTest.integral_trunc_mul` (2.2), `IsTest.intervalIntegrable_top` | The definition of W^{n,1} works with Mathlib's Taylor theorem |
| `Φ₀_I`–`Φ₀_IV`, `Φ₀_mul_pos`, `deriv_branch_τ` | The arithmetic of (4.3)–(4.5) |
| `iterate_derivative_rootPoly`, `mem_Ioo_of_isRoot_iterate_derivative` | Iterated Rolle, given the one-step lemma |
| `integral_eq_zero_of_mem_S` (Lemma 2.2), `IsCertificate.onlyZeroMirror` (Cor. 2.3) | §2 fits together; both still rest on `sorry`s (Prop. 2.1, Rolle, `eqOn_zero`) |

I found no mathematical error in the parts of the paper needed for Theorem 1.1. That rests on reading the proofs and on the compiled items above, not on a complete formal proof.

## 1. Modelling decisions

```lean
def rootPoly {n : ℕ} (r : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (r i))

def Admissible {n : ℕ} (a b : ℝ) (r : Fin n → ℝ) : Prop :=
  StrictMono r ∧ ∀ i, r i ∈ Ioo a b

structure IsTest (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where      -- W^{n,1} and (1.1)
  contDiff : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b)
  absCont : AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) Ω (Icc a b)) a b
  left : ∀ j < n, iteratedDerivWithin j Ω (Icc a b) a = 0
  right : ∀ j < n, iteratedDerivWithin j Ω (Icc a b) b = 0

structure IsMirror (n : ℕ) (ω : ℝ[X]) (a b : ℝ) (Ω : ℝ → ℝ) : Prop
    extends IsTest n a b Ω where
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc a b,
    0 ≤ (-1 : ℝ) ^ (n - s) * iteratedDerivWithin (n - s) Ω (Icc a b) x
          * (derivative^[s] ω).eval x
  sign₀ : ∀ᵐ x ∂volume.restrict (Icc a b),
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc a b) x * ω.eval x

def NonzeroOn (a b : ℝ) (Ω : ℝ → ℝ) : Prop := ∃ x ∈ Icc a b, Ω x ≠ 0
def HasNonzeroMirror n ω a b : Prop := ∃ Ω, IsMirror n ω a b Ω ∧ NonzeroOn a b Ω
def OnlyZeroMirror n ω a b : Prop := ∀ Ω, IsMirror n ω a b Ω → EqOn Ω 0 (Icc a b)

def trunc (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ p : ℝ[X], p.degree < n ∧ f = fun x => p.eval x} ∪
     {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).IsRoot c ∧
          f = fun x => trunc (s - 1) (c - x)})

structure IsCertificate (n : ℕ) (ω : ℝ[X]) (a b : ℝ) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ S n ω
  pos : {x ∈ Icc a b | ¬ 0 < Φ x * ω.eval x}.Finite
```

Points to check when reviewing these definitions:

1. **"Ω ≠ 0" means non-zero on `[a,b]`.** `Ω ≠ 0` as a function `ℝ → ℝ` would make part (a) trivially true: take Ω zero on the interval and non-zero outside.
2. **One-sided derivatives.** `iteratedDerivWithin` on `Icc a b` gives the right values at the endpoints.
3. **Ω⁽ⁿ⁾** is `iteratedDerivWithin n`. It takes a junk value only on a null set, and appears only under `∀ᵐ` or an integral.
4. **General `[a,b]`.** §2 is stated once and used on `[-1,1]` and `[-64,64]`.
5. **Non-vacuity.** A too-strong `IsMirror` would make part (b) true for the wrong reason. Proving part (a) rules this out for n ≤ 3, so `mirror_one` should be proved early.

## 2. Target statements

```lean
theorem theorem_1_1_a {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : Admissible (-1) 1 x) : HasNonzeroMirror n (rootPoly x) (-1) 1

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (fun i => τ i / 64) ∈ U ∧
    ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror 4 (rootPoly x) (-1) 1
```

Here `τ = ![-61, 11, 15, 35]`. Non-emptiness of `U` follows from the membership clause.

## 3. Key intermediate results

```lean
-- Proposition 2.1
theorem isMirror_iff (hn : 1 ≤ n) (hab : a < b) (hr : Admissible a b r) (hΩ : IsTest n a b Ω) :
    IsMirror n (rootPoly r) a b Ω ↔
      (∀ᵐ x ∂volume.restrict (Icc a b),
        0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n Ω (Icc a b) x * (rootPoly r).eval x) ∧
      (∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, (derivative^[s] (rootPoly r)).IsRoot c →
        iteratedDerivWithin (n - s) Ω (Icc a b) c = 0)

-- Corollary 2.3
theorem IsCertificate.onlyZeroMirror (hn : 1 ≤ n) (hab : a < b) (hr : Admissible a b r)
    (hΦ : IsCertificate n (rootPoly r) a b Φ) : OnlyZeroMirror n (rootPoly r) a b

-- §3, degree three: the function v = Ω'' exists and yields a mirror
theorem Cubic.exists_bump_M_eq_zero (c : Cubic) (hη : c.Small η) : ∃ B, IsBump c B ∧ c.M η B = 0
theorem Cubic.isProfile_of_bump ... : IsProfile c (fun x => p * B₁ x - B x + q * B₃ x)
theorem mirror_three_of_profile ... (hv : IsProfile c v) : -- Ω x = ∫ y in -1..x, (x - y) * v y

-- Proposition 4.1
theorem certificate_τ : IsCertificate 4 (rootPoly τ) (-64) 64 Φ₀

-- Proposition 5.1
theorem eventually_certificate : ∀ᶠ y in 𝓝 τ, IsCertificate 4 (rootPoly y) (-64) 64 (Φ y)
theorem eventually_onlyZeroMirror : ∀ᶠ y in 𝓝 τ, OnlyZeroMirror 4 (rootPoly y) (-64) 64
```

`∀ᶠ y in 𝓝 τ` is equivalent to the paper's "there is ε > 0 such that for |yᵢ − tᵢ| < ε".

## 4. Dependency graph

    derivative_rootPoly → iterate_derivative_rootPoly → isMirror_iff
    integral_trunc_mul (done) + isMirror_iff → Lemma 2.2 → Cor 2.3 ← eqOn_zero

    isTest_of_chain + hat lemmas + isMirror_iff → mirror_one, mirror_two, mirror_three_of_profile
    exists_cubic, exists_bump_M_eq_zero, isProfile_of_bump → mirror_three_of_le
    mirror_three_of_le + reflect → mirror_three → Theorem 1.1(a)

    Ψ_mem_S + Φ₀_mul_pos (done) → certificate_τ
    Φ_root, continuousAt_Φ, Φ_eq_branch, eventually_deriv_mul_pos,
      mul_pos_of_deriv_mul_pos → eventually_certificate
    eventually_certificate + Cor 2.3 + scaling → Theorem 1.1(b)

## 5. Work packages, in suggested order

Sizes are rough estimates of Lean lines still to write.

| # | Package | Lemmas and method | Lines |
|---|---|---|---|
| 1 | Rolle | `derivative_rootPoly`: `exists_deriv_eq_zero` on each gap, then m distinct roots and leading coefficient m+1 give the factorisation | 40 |
| 2 | Calculus for W^{n,1} | `eqOn_zero`: `const_of_ae_hasDerivAt_zero`, then descend through the orders. `isTest_of_chain`: induction with `HasDerivWithinAt.derivWithin` | 100 |
| 3 | **Prop. 2.1** | Forward: ω⁽ˢ⁾ changes sign at a simple root and Ω⁽ⁿ⁻ˢ⁾ is continuous. Backward: induction on s with the paper's G. For s = 0 get monotonicity from `integral_deriv_eq_sub`; for s ≥ 1 use `monotoneOn_of_deriv_nonneg` | 150 |
| 4 | Hat functions | Lipschitz from `min`/`max`; integrals by splitting at a, b, c | 80 |
| 5 | Degrees 1 and 2 | `isTest_of_chain`, then check (i) and (ii) piece by piece | 120 |
| 6 | **Degree 3** | `exists_cubic`, `exists_bump_M_eq_zero` (two limits as δ → 0, then IVT on the segment), `isProfile_of_bump`, `mirror_three_of_profile` | 300 |
| 7 | Reflection and scaling | `iteratedDerivWithin_comp_neg`, `iteratedDerivWithin_comp_const_smul`; transport the a.e. statement along the linear map | 80 |
| 8 | Stability | See below | 180 |

Packages 4–6 and 7–8 are independent of each other once 1–3 are stated, so they can be done in parallel.

**Notes for package 6.** This is the largest and most error-prone part.
- For B′ = `hat (x₂-δ) x₂ (μ+σ)`, split M(B′) at x₂. The left part is O(δ). The right part does not depend on δ and is positive, using μ ≤ x₂ and d₃ > σ.
- For B″ (the trapezoid), use dominated convergence or an explicit O(δ) bound to get M(B″) → σ(d₃ − d₁) < 0.
- The kernel `kern` jumps at μ, so integrals must be split there.
- Monotonicity of B on `[x₁,x₂]` uses B ≥ 0 and B = 0 below μ − σ, since x₁ < μ − σ.

**Notes for package 8.**
- `continuousAt_Φ`: μ, σ and Ψ are continuous. For the Lagrange part, unfold `Lagrange.basis`; the nodes are distinct near τ.
- `Φ_eq_branch`: the breakpoints stay near −21, 0, 21, away from every [τᵢ−1, τᵢ+1].
- `eventually_deriv_mul_pos`: joint continuity of polynomial evaluation in coefficients and point, a compactness argument, and `deriv_branch_τ` (done).
- `eventually_certificate`: away from the four small intervals use compactness and `Φ₀_mul_pos`; inside them use `mul_pos_of_deriv_mul_pos`.

## 6. Differences from the paper's presentation

- Rolle is stated as one differentiation step and then iterated.
- Lemma 2.2 also asserts integrability, which the span induction needs.
- The functions (1−x)^{s−1}₊ agree with (1−x)^{s−1} only almost everywhere when s = 1. The proof of Lemma 2.2 handles this.
- The reflection lemma assumes `Odd n`. The paper only uses it for n = 3.
- Section 6 (examples and remarks) is not needed for Theorem 1.1 and is omitted.

## 7. Suggested file split, once proofs grow

`Defs` · `Rolle` · `Linear` (§2) · `Hat` · `LowDegree` (n = 1, 2) · `Cubic` · `Certificate` (§4) · `Stability` (§5) · `Main`
