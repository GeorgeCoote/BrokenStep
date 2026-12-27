# Formalisation plan: spectrum of composition operators (Montador 1974, p. 1203)

Source: B. Montador, *Le spectre des opérateurs de composition sur C[0,1]*, Can. J. Math. 26 (1974), 1199–1205.
Target theorem (p. 1203): `f : E → E` continuous, ultimately surjective and ultimately injective, `f(E) ≠ E`.
Let `J = f^{n₀}(E)` (stable set). Then `σ([f])` on `C(E)` is

1. `{1, 0}` if `f(x) = x` for all `x ∈ J`;
2. `{1, −1, 0}` if `f²(x) = x` for all `x ∈ J` and `f(y) ≠ y` for some `y ∈ J`;
3. `{0} ∪ S¹` if `f²(y) ≠ y` for some `y ∈ J`.

The Lean statements are in `Spectrum.lean` (same directory). They typecheck against the Lean/Mathlib install here; every proof is `sorry`. **No axioms are used.** Mathlib supplies the standard facts: Tietze extension (`ContinuousMap.exists_extension`), strict monotonicity of injective continuous maps on intervals (`Continuous.strictMono_of_inj`), spectrum basics, Neumann series, and divergence of the harmonic series.

---

## 1. Lean design

| Object | Lean |
|---|---|
| `E = [0,1]` | `abbrev E := Set.Icc (0:ℝ) 1` |
| `f : C(E,E)` | `ContinuousMap` |
| `[φ] g = g∘φ` on `C(X,ℂ)` | `compOp φ : C(X,ℂ) →L[ℂ] C(X,ℂ)` (`LinearMap.mkContinuous`, norm bound 1) |
| `f^n(E)` | `iterImage f n := (⇑f)^[n] '' univ` |
| Définition 1 (ult. surjective) | `IsStableAt f n₀ := 1 ≤ n₀ ∧ ∀ k ≥ 1, iterImage f (n₀+k) = iterImage f n₀`; `UltimatelySurjective f := ∃ n₀, IsStableAt f n₀` |
| Définition 2 (ult. injective) | `UltimatelyInjective f := ∃ n ≥ 1, ∀ k ≥ 1, ∀ x y, f^[n+k] x = f^[n+k] y → f^[n] x = f^[n] y` |
| `J` | `stableSet f n₀ := iterImage f n₀` (a subset of `E`) |
| `φ = f\|_J` | `restrictMap f (mapsTo_stableSet f n₀) : C(J,J)` |
| `σ` | `spectrum ℂ (compOp f)` |

Note: `λ` is a reserved word in Lean 4, so the file uses `c` for the spectral parameter.

The main theorem is stated as a conjunction of three implications, one per case. The cases are exhaustive: either `f = id` on `J`, or `f² = id` on `J` with `f ≠ id` somewhere, or `f² ≠ id` somewhere.

## 2. Proof outline and lemma map

Write `T = [f]` on `C(E)`, `K = J`, `φ = f|_K`, `T_K = [φ]` on `C(K)`. The formal lemma names are in `Spectrum.lean`.

**Step A (general facts).**
- `norm_compOp_le_one`, `spectrum_subset_closedBall_one`, `resolvent_of_one_lt_norm`, `mem_spectrum_of_eigenvector`.
- `zero_mem_spectrum_of_not_surjective`: if `f(E) ≠ E`, a bump function `g ≠ 0` vanishing on the closed set `f(E)` gives `g∘f = 0`.

**Step B (structure of J).** Needed facts:
- `iterImage_eq_stableSet`, `image_stableSet` (`f(J) = J`).
- `stableSet_ordConnected`: `J` is a continuous image of `E`, hence compact and connected, hence a closed interval `[a,b]` (possibly a point).
- `injOn_stableSet`: ultimate injectivity gives `f` injective on `J`. Proof: write `u = f^N(a)`, `v = f^N(b)` with `N = max(n,n₀)` (possible since `f^N(E) = J`). If `f(u)=f(v)` then `f^{N+1}(a) = f^{N+1}(b)`, so with `k = N+1−n ≥ 1` we get `f^n(a) = f^n(b)`, hence `u = v`.
- `bijective_restrictMap`: `φ` is a continuous bijection of `J`, hence a homeomorphism.

**Step C (reduction `C(J)` → `C(E)`).**
- `resolvent_transfer`: for `c ≠ 0`, `c ∈ ρ([φ]) ⇒ c ∈ ρ([f])`. Surjectivity uses the explicit formula
  `G(x) = Σ_{k=0}^{n₀−1} c^{−(k+1)} h(f^k x) + c^{−n₀} g₀(f^{n₀} x)`,
  where `g₀ = (c − [φ])⁻¹ h|_J`. Injectivity: `cG = G∘f` on `J` forces `G|_J = 0` (kernel of `c−[φ]` on `C(J)` is trivial), and then `G(x) = c^{−n₀} G(f^{n₀}x) = 0`. Boundedness: `‖G‖ ≤ Σ|c|^{−k}‖h‖ + |c|^{−n₀}‖g₀‖`.
- `surjective_restriction`: if `c ∈ ρ([f])`, then `c − [φ]` is surjective on `C(J)`. Extend `h` to `E` by Tietze, solve, restrict to `J` (`f(J) ⊆ J`).
- `eigen_transfer`: if `g∘φ = c g` on `J` with `c ≠ 0`, then `G := c^{−n₀} · g∘f^{n₀}` satisfies `G∘f = c G` on `E`, and `G ≠ 0`.

**Step D (facts about bijections on `J`, from the paper's bijection theorem).**
- `resolvent_of_ne_unit_circle`: if `c ≠ 0` and `|c| ≠ 1`, then `c ∈ ρ([φ])`. Since `φ` is a homeomorphism, `[φ]` is invertible with isometric inverse `[φ⁻¹]`, and a Neumann series handles the rest.
- `resolvent_of_sq_ne_one`: if `φ² = id` and `c² ≠ 1`, the inverse is `(c²−1)⁻¹(c + [φ])`.
- `resolvent_of_identity`: if `φ = id` and `c ≠ 1`, then `c − [φ] = (c−1)·id` is invertible.
- `strictMono_or_strictAnti_of_bijective`: continuous bijection of an interval.
- `eigen_neg_one_of_involution`: if `φ² = id`, `φ ≠ id`, then `φ` is decreasing with a unique fixed point `x₀`, and `g(x) = x − x₀` (for `x ≥ x₀`), `g(x) = x₀ − φ(x)` (for `x < x₀`) satisfies `g∘φ = −g`.
- `not_surjective_of_orbit`: if `φ²(y₀) ≠ y₀` and `|c| = 1`, then `c − [φ]` is not surjective on `C(J)`. Proof is in §3 below.

**Step E (assembly, main theorem).** Let `c ∈ ℂ`.
- *Case 1 (`f = id` on `J`, so `φ = id`):*
  - `0 ∈ σ` by Step A; `1 ∈ σ` (constant eigenfunction `1`).
  - For `c ∉ {0,1}`: if `|c| ≠ 1`, use `resolvent_of_ne_unit_circle`; if `|c| = 1`, use `resolvent_of_identity` (`c ≠ 1`). Then `resolvent_transfer` gives `c ∈ ρ(T)`.
  - `σ(T) ⊆ {0,1}` and `{0,1} ⊆ σ(T)`.
- *Case 2 (`φ² = id`, `φ ≠ id`):*
  - `1, −1, 0 ∈ σ(T)`: `1` by constants; `−1` by `eigen_neg_one_of_involution` + `eigen_transfer`; `0` by Step A.
  - For `c ∉ {0, 1, −1}`: if `|c| ≠ 1` use `resolvent_of_ne_unit_circle`; if `|c| = 1` then `c² ≠ 1` and use `resolvent_of_sq_ne_one`. Then `resolvent_transfer`.
- *Case 3 (`φ²(y) ≠ y` for some `y`):*
  - `0 ∈ σ(T)` by Step A.
  - `S¹ ⊆ σ(T)`: if `c ∈ ρ(T)` with `|c| = 1`, then `surjective_restriction` contradicts `not_surjective_of_orbit`.
  - `σ(T) ⊆ {0} ∪ S¹`: `|c| > 1` by norm bound; `0 < |c| < 1` or `|c| ≠ 1, c ≠ 0` by `resolvent_of_ne_unit_circle` + `resolvent_transfer`.

## 3. Corrections and gaps in the paper (found while planning)

1. **Application of the bijection theorem to `J` (p.1203 (b)).** The paper proves the bijection theorem (p.1202) for `E = [0,1]` and applies it to `J` "en vertu du théorème précédent" without comment. The fix: `J = f^{n₀}(E)` is compact and connected, so `J = [a,b]`. The proof then works on `[a,b]`; alternatively rescale affinely. This is `stableSet_ordConnected`.

2. **Eigenfunctions in case (ii) (p.1203 (a)).** The paper extends eigenfunctions from `J` to `E` by zero off `J`. This does **not** give eigenfunctions in general: `f(E∖J)` may meet the interior of `J`. Example: `f(x)=1/2−x` on `[0,1/2]`, `f(x)=x−1/2` on `(1/2,1]`. Here `J=[0,1/2]`, `f²=id` on `J`, and the eigenfunction for `−1` is `g(x)=4(x−1/4)` on `[0,1/2]`, extended to `[1/2,1]` by `−g(x−1/2)`, which is not zero there. The correct extension is `G := c^{−n₀}·g∘f^{n₀}` (`eigen_transfer`), which is exact.

3. **The orbit construction (p.1202, case iii) has sign and phase errors and a missing distinctness argument.** The paper's OCR'd formulas `h(y_n) = λⁿ(n+1)⁻¹` and `h(y_{2n}) = λ^{2n}(2n+1)⁻¹` do not match the recurrence `λ g(t) − g(φ t) = h(t)`. The corrected choices are:
   - increasing `φ`: `h(y_n) = c^{n+1}/(n+1)`;
   - decreasing `φ`: `h(y_{2n}) = c^{2n+1}/(n+1)`, `h(y_{2n+1}) = 0`.
   With these, `c^{−m}g(y_m)` (resp. `c^{−2m}g(y_{2m})`) telescopes to a partial sum of a divergent harmonic series, while `|g| ≤ ‖g‖`. The decreasing case also needs the orbit points to be distinct. This holds because `φ` is a bijection of `J`:
   - the even orbit `φ^{2n}(y₀)` is strictly monotone;
   - an odd orbit point coinciding with an even one would give an odd-period cycle of the order-reversing map `φ`, which must be a fixed point, hence `φ²(y₀) = y₀`.
   Also, `h` must be defined on the closure `{y_n} ∪ {x, φ(x)}` continuously, which holds since the prescribed values tend to `0` at the limit points.

4. **Case `|c| = 1` in cases (i) and (ii) (p.1203 (b)).** The paper says the proof is "analogous" and gives only `0 < |c| < 1`. The fix: for case (i) use `resolvent_of_identity` (`c ≠ 1`); for case (ii) use `resolvent_of_sq_ne_one` (`c² ≠ 1`). Then `resolvent_transfer` applies, since it works for any `c ≠ 0`.

5. **The Remarque (p.1200)** `f ultimately surjective and injective ⟺ bijective on J` is stated without proof. The forward direction used here is `injOn_stableSet`, proved above.

6. **Ultimate injectivity is read as `f^{n+k}`** (the paper's "f^{n+1c}" is OCR-garbled). This matches the usual definition.

## 4. Remaining work and risks

- Fill in the `sorry`s in the order: Step A, Step B, Step C, Step D, Step E. Step D items 3–4 (orbit argument) are the longest. The order on `↥K` (`K ⊆ E`) may need an explicit `OrderTopology` instance via `orderTopology_of_ordConnected`.
- `stableSet_compactSpace` is declared as an instance with a `sorry` proof. This is a provable fact (image of a compact space under a continuous map).
- I have not checked the Lean proofs, only the statements (they typecheck with `sorry`). Treat the proof plan as a plan until it is machine-checked.
- Estimated effort: Steps A and C are mechanical. Step D (orbit argument, monotonicity) and the instance setup for `C(K)` on subtypes are the main work.
