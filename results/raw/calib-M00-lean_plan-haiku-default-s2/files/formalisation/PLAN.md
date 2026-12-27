# Plan: Lean 4 formalisation of Montador's theorem (p. 1203)

File: `Montador1203.lean` (compiles against Lean 4.37.1 / Mathlib in `~/mathlib_env`; the only
warnings are `sorry`s). No axioms are used.

## 1. Statement formalised

`E = unitInterval` (= [0,1]), `f : C(E,E)`, operator `[f] g = g ∘ f` on `C(E,ℂ)` (sup norm),
`σ` = Mathlib `spectrum ℂ` in the Banach algebra of bounded operators.

Hypotheses: `UltimatelySurjective f`, `UltimatelyInjective f`, `range f ≠ univ`.
`J = stableImage f = ⋂ₙ fⁿ(E)`. Conclusions (`main_theorem`):

* (i) `f = id` on `J`  ⇒ `σ = {0,1}`;
* (ii) `f² = id` on `J`, `f ≠ id` somewhere on `J` ⇒ `σ = {0,1,-1}`;
* (iii) `f² ≠ id` somewhere on `J` ⇒ `σ = {0} ∪ S¹`.

Choices I made (easy to change):
* `J` is defined canonically as `⋂ fⁿ(E)`, not existentially, because for an ultimately
  surjective map this equals the stable image for every large `n`.
* `UltimatelyInjective` quantifies over all `k : ℕ`; `k = 0` is trivially harmless.
* `compOpOn` (the restriction `T_J`) takes `[CompactSpace J]`, supplied by
  `stableImage_compactSpace`.

## 2. Mathematical route (this is what the Lean lemmas follow)

Write `T_J` for the restriction of `[f]` to `C(J)`; `J` is invariant, `f|J` is a bijection.

| Lemma | Content | Status in Lean |
|---|---|---|
| `mem_spectrum_of_eigen` | eigenvector ⇒ spectral point | proved |
| `one_mem_spectrum` | `1 ∈ σ` (constants) | proved |
| `zero_mem_spectrum` | `f(E) ≠ E` ⇒ `0 ∈ σ` (nonzero `g` vanishing on `f(E)`) | sorry, easy |
| `mem_spectrum_of_restricted_eigen` | eigenvalue of `T_J` ⇒ in `σ([f])`, via `g = g₀ ∘ fᴺ` | sorry, easy |
| `not_mem_spectrum_of_restricted` | `z ≠ 0`, `z ∉ σ(T_J)` ⇒ `z ∉ σ([f])` | sorry, medium |
| `spectrum_restricted_subset_circle` | `σ(T_J) ⊆ S¹` (invertible isometry) | sorry, easy |
| `case_i` | `T_J = 1` ⇒ `σ ⊆ {0,1}` ⇒ equality | sorry, easy |
| `case_ii` | `T_J² = 1` ⇒ `σ(T_J) ⊆ {±1}`; `-1` eigenvalue via `g₀ = φ - φ∘f` | sorry, easy |
| `orbit_*`, `periodic_implies_sq_fixed`, `strictMono_or_strictAnti_on_stableImage` | monotone structure of `f|J`, orbit facts | sorry, medium |
| `exists_test_function` | `h ∈ C(E)` with `h(fⁿ y) = zⁿ⁺¹/(n+1)` | sorry, medium (Tietze) |
| `not_surjective_of_orbit` | `|z| = 1` ⇒ `z ∈ σ([f])` (non-surjectivity) | sorry, medium |
| `case_iii` | combine the two previous inclusions | sorry |

### Key steps

**Reduction (`not_mem_spectrum_of_restricted`).** Let `N = n₀`, `z ≠ 0`, `z − T_J` bijective.
* Surjective: given `h`, solve `(z − T_J) g₀ = h|J`, and put
  `g(x) = Σ_{j<N} z^{-j-1} h(fʲ x) + z^{-N} g₀(fᴺ x)`. Then `z g − g∘f = h` on all of `E`.
  (Checked numerically on a finite model; residual ~1e-16.)
* Injective: `z g = g∘f` gives `g∘fᴺ = zᴺ g`. On `J` this makes `g|J` a `T_J`-eigenvector, so
  `g|J = 0`. Then `zᴺ g = g∘fᴺ = 0`, so `g = 0`.
* Bounded inverse by the open mapping theorem (`ContinuousLinearEquiv.ofBijective`).

**Case (iii) non-surjectivity (`not_surjective_of_orbit`).** Let `y ∈ J` with `f² y ≠ y`,
`y_n = fⁿ y`, `|z| = 1`.
1. The orbit is injective. A periodic point of `f|J` has period ≤ 2 because `f²` is monotone on `J`.
2. Accumulation points of the orbit are `f²`-fixed, while no orbit point is `f²`-fixed.
   So the prescribed values `c_n = zⁿ⁺¹/(n+1)` (which tend to 0) define a continuous `h` on the
   closure of the orbit (value 0 at accumulation points), and Tietze gives `h ∈ C(E)`.
3. If `(z − [f]) g = h`, then `g(y_{n+1}) = z g(y_n) − c_n`. With `b_n = z^{-n} g(y_n)`:
   `b_n = b₀ − Σ_{j<n} 1/(j+1) = b₀ − H_n`. Since `|b_n| = |g(y_n)| ≤ ‖g‖`, this is impossible
   because `H_n → ∞`. So `h` is not in the range, and `z ∈ σ`.

This argument works for every `z ∈ S¹`, including `z = 1` and `z = -1`.

**Case (iii) containment.** `σ([f]) ⊆ {0} ∪ σ(T_J) ⊆ {0} ∪ S¹` (reduction plus circle lemma),
and `S¹ ⊆ σ([f])` (non-surjectivity). Together with `0 ∈ σ`, this gives equality.

## 3. Where I depart from the paper (gaps / repairs)

1. **Part (a) of the proof on p. 1203 (zero-extension).** The paper extends eigenfunctions on `J`
   to `E` by setting them to zero off `J`. This is not justified: `f(E∖J)` can meet `J`, and then
   `g∘f ≠ 0` off `J`, so the extension is not an eigenfunction. Replacement: `g₀ ∘ fᴺ`, which is
   exactly an eigenfunction on `E` (`case_ii`, `mem_spectrum_of_restricted_eigen`).
2. **Case (iii).** The paper proves the bijective case for `λ ≠ 1` only, relies on an unproved
   "légères modifications" in the decreasing case, and needs the bijective theorem of p. 1202 as
   a black box. The route above avoids the bijective theorem entirely, covers all `z ∈ S¹`
   uniformly, and handles non-bijective `f` directly. It proves a stronger statement: any
   continuous `f` with an infinite non-periodic orbit whose limit points are not orbit points has
   `S¹ ⊆ σ([f])`.
3. **Paper's (b) for `0 < |λ| < 1`.** The paper argues `λ ∉ σ` only via `J`; the reduction lemma
   above gives this as a special case (`σ(T_J) ⊆ S¹`).
4. **Remark after Définition 2** (ultimately surjective + injective ⇔ bijective on `J`): only
   the direction "UltimatelyInjective ⇒ injective on J" is needed; proof in `injOn_stableImage`.

## 4. Remaining work (in order)

1. `stableImage_mapsTo`, `range_iterate_eq_stable`, `image_stableImage`, `isConnected_stableImage`,
   `stableImage_compactSpace`, `injOn_stableImage`. These are routine set-theory and compactness.
2. `zero_mem_spectrum` (Urysohn/`infDist`), `spectrum_restricted_subset_circle`
   (`spectrum.subset_closedBall_norm` applied to `T_J` and `T_J⁻¹`, plus `spectrum.inv_mem_iff`).
3. `not_mem_spectrum_of_restricted`, `mem_spectrum_of_restricted_eigen`.
4. `case_i`, `case_ii`.
5. Monotonicity (`Continuous.strictMono_of_inj` on `J ⊆ ℝ`, using `isConnected_stableImage`),
   then the orbit lemmas, `exists_test_function` (Tietze: `ContinuousMap.exists_extension`), and
   `not_surjective_of_orbit`.
6. `case_iii`, then `main_theorem` (already assembled from the case lemmas).

No axioms are needed: every standard tool is in Mathlib. The paper's own results are not used as
axioms, so the formalisation is self-contained.
