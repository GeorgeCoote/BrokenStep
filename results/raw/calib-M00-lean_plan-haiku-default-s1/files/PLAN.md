# Formalisation plan: Montador (1974), theorem on p. 1203

Source: B. Montador, *Le spectre des opérateurs de composition sur C[0,1]*, Can. J. Math. 26 (1974), 1199–1205.
Target: for continuous f : [0,1] → [0,1] that is ultimately surjective and ultimately injective with f(E) ≠ E, σ([f]) is
- (i) {0, 1} if f = id on J;
- (ii) {1, −1, 0} if f² = id on J and f ≠ id somewhere on J;
- (iii) {0} ∪ S¹ if f² ≠ id somewhere on J,

where J = fⁿ⁰(E) is the stable image and [f] g = g ∘ f on C(E, ℂ).

Skeleton: `Montador.lean` (typechecks with `lake env lean`; 22 `sorry`s, all in proof bodies; **no axioms**).

## 1. Encoding choices

- E := `unitInterval`; C(E, ℂ) is a Banach space, and `spectrum ℂ` is taken in the Banach algebra `C(E,ℂ) →L[ℂ] C(E,ℂ)`.
- `compOp φ hφ` is g ↦ g ∘ φ, built with `LinearMap.mkContinuous` (bound 1).
- `UltSurj`, `UltInj` are the paper's Définitions 1 and 2, with n₀ ≥ 1 and n ≥ 1.
- The main theorem takes n₀ together with the stabilisation hypothesis `∀ k ≥ 1, fⁿ⁰⁺ᵏ(E) = fⁿ⁰(E)`, rather than an existential. This is the same thing, since J = fⁿ⁰(E) is the paper's J and does not depend on the choice of n₀.
- J is kept as the set `iterImage f n₀`. Operators on C(J) take `[CompactSpace J]` as an instance argument, which the caller supplies from compactness.
- The three cases are the Props `CaseI`, `CaseII`, `CaseIII`. Their disjunction is exhaustive, and the conclusions are exact equalities of sets.

## 2. Dependency graph and proof strategy

Notation: T = [f] on C(E), T_J = [f|J] on C(J), σ_J = σ(T_J).

**Step 0. Norm bound (paper's Lemme 1).** ‖[φ]‖ ≤ 1, so σ([φ]) ⊆ closed unit disc. Mathlib: `spectrum.subset_closedBall_norm`. (`norm_compOp_le`, `spectrum_compOp_subset_closedBall`.)

**Step 1. Easy points of the spectrum.**
- 1 ∈ σ: constant eigenfunction (`one_mem_spectrum`, via `mem_spectrum_of_eigen`).
- 0 ∈ σ when f(E) ≠ E (`zero_mem_spectrum`): f(E) is compact and proper, so there is a nonzero continuous g vanishing on f(E) (Urysohn, `exists_continuous_zero_one_of_isClosed`). Then g ∘ f = 0, so g is an eigenfunction for 0.
- `mem_spectrum_of_eigen`: if g ≠ 0 and g ∘ φ = μ g, then μ ∈ σ. Proof: if μ − T were a unit it would be injective.

**Step 2. Ultimate sets (`bijOn_J`, `mapsTo_J`, `iterImage_isInterval`, `pow_mem_J`).**
- f(J) = J comes from the stabilisation with k = 1, via `iterImage_succ`.
- J is compact (image of univ) and connected, hence a closed interval [a,b]. In Lean this comes from `IsPreconnected` and `OrdConnected`, with a = sInf J and b = sSup J.
- f|J is injective. This is the paper's unstated remark, and the proof is: take N = max(n, n₀); if f(x) = f(y) with x, y ∈ J, write x = f^N(a), y = f^N(b). Then f^{n+k}(a) = f^{n+k}(b) with k = N + 1 − n ≥ 1, so f^n(a) = f^n(b) by UltInj, and applying f^{N−n} gives x = y.
- Hence f|J is a bijection of J. Also f^{n₀}(E) = J, so every point is sent into J.

**Step 3. Lifting from J to E (`not_mem_spectrum_of_not_mem_J`, `spectrum_subset_zero_union_J`).** For μ ≠ 0 with μ ∉ σ_J, we have μ ∉ σ.
- Inverse formula, with n = n₀: for h ∈ C(E), set g₀ = (μ − T_J)⁻¹(h|J) and
  g(x) = Σ_{i<n} μ^{−(i+1)} h(fⁱ x) + μ^{−n} g₀(fⁿ x).
- Check (μ − T) g = h. The telescoping gives an error term μ^{−n}(μ g₀(y) − g₀(f y) − h(y)) at y = fⁿ x ∈ J, and that vanishes by the J-equation.
- Injectivity: if (μ − T) g = 0, then g|J = 0 by injectivity of μ − T_J. Then μ g(x) = g(f x) gives μⁿ g(x) = g(fⁿ x) = 0, so g = 0.
- Consequence: σ ⊆ {0} ∪ σ_J.

**Step 4. σ_J ⊆ S¹ (`spectrum_compOpJ_subset_sphere`).** Since f|J is a bijection of J, T_J is invertible with inverse [(f|J)⁻¹], and both have norm ≤ 1.
- For 0 < |μ| < 1: μ − T_J = −T_J(1 − μ T_J⁻¹), and the Neumann series applies, so μ ∉ σ_J.
- For |μ| > 1: Step 0 applies.
- Hence σ_J ⊆ S¹. Step 0 also gives σ_J ⊆ closed disc, and T_J is invertible so 0 ∉ σ_J.

**Step 5. Cases (i) and (ii) (`spectrum_compOpJ_caseI`, `spectrum_compOpJ_caseII`, `neg_one_mem_spectrum_caseII`).**
- Case (i): T_J = id, so σ_J ⊆ {1} and hence σ ⊆ {0, 1}. Equality follows from Step 1.
- Case (ii): T_J² = id on J, and (μ − T_J)(μ + T_J) = μ² − 1. So if μ² ≠ 1, μ − T_J is a unit. Hence σ_J ⊆ {1, −1} and σ ⊆ {0, 1, −1}.
- −1 ∈ σ: take g₀(x) = x − f(x) on J. Then g₀(f x) = f(x) − f²(x) = −g₀(x) on J, and g₀(y) ≠ 0 at a y ∈ J with f y ≠ y. The eigenfunction on E is g(x) = (−1)^{n₀} g₀(f^{n₀} x) (`eigen_lift`).
- Note that this replaces the paper's sketched eigenfunction for −1. The lift formula μ^{−n} g₀(fⁿ x) is `eigen_lift`.

**Step 6. Case (iii): the whole circle lies in σ (`sphere_subset_spectrum_caseIII`).** This is the hard step. The paper's route goes through the bijection theorem on p. 1202 and an extension-by-zero, and that route is not needed. Work on E directly:

1. Pick y₀ ∈ J with f²(y₀) ≠ y₀.
2. `strictMonoOn_f_comp_f`: f|J is a continuous injection of an interval, so it is strictly monotone (`ContinuousOn.strictMonoOn_of_injOn_Icc'`). Hence p = f² is strictly increasing on J.
3. `orbit_injective`: if f^p(y₀) = y₀ with p ≥ 1, then p is odd or even. If p = 2k, then (f²)^k(y₀) = y₀ with f² strictly increasing, which forces f²(y₀) = y₀. If p is odd, use f^{2p}. Either way this contradicts the hypothesis.
4. `orbit_derived_disjoint`: the even subsequence y_{2k} = p^k(y₀) is strictly monotone, so it converges to some L with p(L) = L. The odd subsequence converges to some L' with p(L') = L'. Every accumulation point of the orbit is L or L'. If an accumulation point equals y_m, then p(y_m) = y_m, so y_{m+2} = y_m, contradicting injectivity.
5. `witness_exists`: for c_j → 0 there is h ∈ C(E) with h(y_j) = c_j. Proof: let F = closure(orbit) = orbit ∪ derivedSet(orbit). Define φ on F by φ(y_j) = c_j and φ = 0 on the derived set. φ is continuous on F: orbit points are isolated in F by step 4, and at an accumulation point z, the finitely many orbit points with j < N avoid a neighbourhood of z, while |c_j| < ε for j ≥ N. Extend by Tietze, using `ContinuousMap.exists_restrict_eq` (ℂ has the `TietzeExtension` instance).
6. `no_bounded_solution`: suppose λ − T is a unit, with |λ| = 1, and set h with h(y_j) = λ^j/(j+1). Let g = (λ − T)⁻¹ h, so λ g(y_j) − g(y_{j+1}) = λ^j/(j+1). Put a_m = λ^{−m} g(y_m). Then a_{m+1} = a_m − λ^{−1}/(j+1), so a_m = a_0 − λ^{−1} H_m, where H_m = Σ_{j<m} 1/(j+1). But |a_m| = |g(y_m)| ≤ ‖g‖, while H_m → ∞ (`Real.tendsto_sum_range_one_div_nat_succ_atTop`). Contradiction.
7. Hence every λ with |λ| = 1 lies in σ. The argument uses no restriction on λ, so it covers λ = ±1 too.

**Step 7. Assembly (`main_theorem`).** Case (i): {0} ∪ {1} ⊆ σ ⊆ {0} ∪ σ_J ⊆ {0, 1}. Case (ii): the same with {1, −1}. Case (iii): σ ⊆ {0} ∪ S¹ from Steps 3–4, and ⊇ from Step 1 (0) and Step 6 (S¹).

## 3. What is needed from Mathlib

All used directly, and no axioms:
- `spectrum.subset_closedBall_norm` (norm bound);
- `Continuous.iterate`, `Function.iterate_succ_apply'`;
- `exists_continuous_zero_one_of_isClosed` (Urysohn), used for 0 ∈ σ;
- `ContinuousOn.strictMonoOn_of_injOn_Icc'` (monotonicity);
- `ContinuousMap.exists_restrict_eq` (Tietze, using `TietzeExtension ℂ`);
- `derivedSet` (accumulation points);
- `Real.tendsto_sum_range_one_div_nat_succ_atTop` (harmonic divergence);
- standard Banach algebra facts: units, Neumann series, `ContinuousLinearEquiv.ofBijective` (open mapping), or the inverse formula directly.

## 4. Remarks on the paper

- The paper's case (iii) reduces to the bijection theorem of p. 1202 and then extends by zero. Its extension-by-zero step needs the witness to vanish at the endpoints of J, and the paper does not check this. Its bijection argument also rests on a "légères modifications" sketch in the decreasing case. Step 6 avoids both issues by working on E and using the orbit identity directly.
- The paper's eigenfunction for −1 in case (ii) is only sketched. Step 5 gives an explicit one.
- The paper states the remark that ultimate injectivity makes f|J bijective without proof. A proof is given in Step 2.
- The paper's Théorèmes 1 and 3 (the non-ultimately-surjective and the surjective-but-not-injective cases) are not needed for this theorem and are not formalised here.

## 5. Suggested order of work in Lean

1. `compOp` bound, `spectrum_compOp_subset_closedBall`, `mem_spectrum_of_eigen`, `zero_mem_spectrum`.
2. Step 2 (`iterImage_succ`, `bijOn_J`, `iterImage_isInterval`).
3. Step 3 (the lift), then Step 4 (Neumann).
4. Steps 5–7. Step 6 is the bulk of the work: the orbit lemmas first, then the Tietze witness, then `no_bounded_solution`.
