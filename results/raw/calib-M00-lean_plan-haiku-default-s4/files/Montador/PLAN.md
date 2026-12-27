# Formalisation plan: Montador (1974), theorem on p. 1203

Source: `paper.pdf` (B. Montador, *Le spectre des opérateurs de composition sur C[0,1]*, Can. J. Math. 26 (1974)).
Target: the theorem on p. 1203 for `f` ultimately surjective and ultimately injective with `f(E) ≠ E`.

Skeleton: `Montador/Spectrum.lean`. It typechecks against the Mathlib in `~/mathlib_env`
(only `sorry` warnings). It uses **no axioms**: every needed fact is in Mathlib or is a lemma to be proved.

## 1. Statement

With `E = [0,1]`, `[f]g = g∘f` on `C(E)`, `J = ⋂ₙ fⁿ(E)`:

| case | hypothesis on `J` | `σ([f])` |
|---|---|---|
| (i)   | `f(x) = x` for all `x ∈ J` | `{0, 1}` |
| (ii)  | `f²(x) = x` on `J`, and `f(y) ≠ y` for some `y ∈ J` | `{-1, 0, 1}` |
| (iii) | `f²(y) ≠ y` for some `y ∈ J` | `{0} ∪ S¹` |

The Lean statement is `Montador.main_theorem`.

## 2. Proof architecture

The paper proves this case by case with ad hoc constructions. The cleaner route is a reduction to the
bijective case on `J`, which is also the paper's p. 1202 theorem.

1. **Structure of `J`** (from Defs 1–2 and the remark on p. 1200).
   - `J` is decreasing-stable: `eventualImage_eq_iterImage`.
   - `J` is closed, hence compact (`isClosed_eventualImage`).
   - `f(J) = J` (`mapsTo_eventualImage`, `surjOn_eventualImage`).
   - `f|_J` is injective (`injOn_eventualImage`). This is the paper's remark: the proof takes `N ≥ n`
     and uses `k = N + 1 - n` in Def 2.
   - `f^{N}(E) ⊆ J` for `N = n₀` (`exists_mapsTo_eventualImage`).
   - `J` is an interval `[a,b]` (`eventualImage_isInterval`), as a continuous image of `E`.
   - So `f|_J` is a homeomorphism of `J`.

2. **Operator facts.**
   - `‖[φ]‖ ≤ 1` and `σ ⊆ closed disc` (`norm_compOpGen_le`, `spectrum_compOpGen_subset_closedBall`).
   - `1 ∈ σ` via constants.
   - `0 ∈ σ` if `f(E) ≠ E` (`zero_mem_spectrum_of_range_ne_univ`). A bump function supported in
     `E ∖ f(E)` is a nonzero eigenfunction for `0`.

3. **Reduction (new; the paper's part (b) made precise).** For `λ ≠ 0`,
   `λ ∈ σ([f]) ↔ λ ∈ σ([f|_J])` (`mem_spectrum_iff_mem_spectrum_restrict`). Ingredients:
   - Naturality of restriction (`restrict_compOpGen`).
   - Surjectivity of restriction `C(E) → C(J)` (`restrict_surjective`, Tietze).
   - **Lifting formula.** With `N = n₀` and `g₀` solving `(λ - [f|_J]) g₀ = h|_J`, set
     `g(x) = ∑_{i<N} λ^{-(i+1)} h(fⁱx) + λ^{-N} g₀(f^N x)`. Then `(λ - [f]) g = h`
     (`lift_solves`). The telescoping uses only `f(J) ⊆ J` and the equation on `J`.
   - **Injectivity.** If `(λ - [f])g = 0` and `g|_J = 0`, then `g∘f^N = λ^N g` and `g(f^N x) = 0`, so `g = 0`
     (`eq_zero_of_restrict_eq_zero`). Kernels of `λ - [f]` and `λ - [f|_J]` correspond, via extension
     `g(x) = λ^{-N} φ(f^N x)`.
   - Boundedness of inverses: open mapping theorem for Banach spaces (`ContinuousLinearEquiv.ofBijective`).
   - Hence `σ([f]) = {0} ∪ σ([f|_J])`.

4. **Bijective case on `J` (paper p. 1202).** Transfer `J` to `[0,1]` by an affine homeomorphism
   (`spectrum_compOpGen_conj`). The singleton case `J = {a}` is `f = id` on `J`, so it is case (i).
   - `σ ⊆ S¹` for homeomorphisms: Neumann series for `|λ|<1`, invertibility at `0`, norm bound
     (`spectrum_compOpGen_homeomorph_subset_sphere`).
   - Case (i), `φ = id`: `σ = {1}` (`spectrum_bijective_case_id`).
   - Case (ii), `φ² = id`, `φ ≠ id`: `(T-λ)(T+λ) = (1-λ²)I` gives `σ ⊆ {±1}`. Eigenfunction for `-1`:
     `g = x - x₀` on `[x₀,1]`, `g = x₀ - φ(x)` on `[0,x₀)` (`spectrum_bijective_case_involution`).
   - Case (iii), `φ²(y) ≠ y`: `S¹ ⊆ σ` (`sphere_subset_spectrum_of_orbit`). See §4.

5. **Assembly** (`main_theorem`): combine 2–4 with `σ([f]) = insert 0 σ([f|_J])`. The three cases
   of the hypotheses are exhaustive and exclusive in the right way.

## 3. Standard results needed (all in Mathlib, so no axioms)

- Spectrum in a Banach algebra lies in the closed disc of radius `‖a‖` (`spectrum.subset_closedBall_norm`).
- Neumann series (`NormedRing.inverse_one_sub`).
- Open mapping theorem for bijective continuous linear maps between Banach spaces.
- Tietze extension (`TietzeExtension`; take Re and Im for `ℂ`-valued functions on a closed subset).
- A continuous injection of an interval is strictly monotone (`Continuous.strictMono_of_inj_boundedOrder`).
- `spectrum.notMem_iff`, `Algebra.algebraMap_eq_smul_one`.

## 4. Gaps and corrections to the paper

I checked the paper's argument against the mathematics. These points need care in the formal proof.

1. **p. 1202, case (iii), increasing case.** The displayed relation `g(t) = λ g(f(t)) + ...` does not follow from
   `λg − g∘f = h`. The correct form is `g(t) = λ⁻¹(g(f t) + h(t))`. The paper also reaches
   `|g(y₀)|` bounded by `M` in a way that is hard to check. The decreasing case is dismissed as
   "quelques légères modifications".
   **Proposed replacement (used in `sphere_subset_spectrum_of_orbit`).** It treats both monotone cases at once.
   Let `F = φ²` (strictly increasing), `y` with `F(y) ≠ y`, and `y_j = φʲ(y)`.
   - `y_j` is injective: if `φʲ(y) = φᵏ(y)` then `y` is periodic, and `F`-orbits of a strictly increasing map
     are monotone, so `F(y) = y`. Contradiction.
   - Let `p = lim F^{k}(y)`; `F(p) = p`, and `φ(p)` is the limit of the odd terms. The closure of the orbit
     is `{y_j} ∪ {p, φ(p)}`, and each `y_j` is isolated in it (equality `y_j ∈ {p, φ p}` would make the orbit
     periodic).
   - Choose `h ∈ C(E)` with `h(y_j) = λʲ/(j+1)` and `h = 0` at `p, φ(p)`. Continuity holds because
     `h → 0` along the orbit. Tietze gives `h` on `E`.
   - If `(λ - [φ])g = h`, then `g(y₀) = λ^{-m} g(y_m) + λ^{-1} H_m` with `H_m = ∑_{j<m} 1/(j+1)`.
     Since `|λ| = 1`, `|g(y₀)| ≥ H_m − ‖g‖ → ∞`. Contradiction.
   - So `λ - [φ]` is not surjective, hence not invertible, for every `λ` with `|λ| = 1`. This gives `λ ∈ σ`.
   The argument does not use `λ ≠ 1` or the monotonicity of `φ` beyond the orbit facts above.
2. **p. 1203, part (a)** (showing the listed sets lie in `σ`). The paper says functions "semblables à celles du
   théorème précédent, qui s'annulent sur la frontière" exist, without construction. The reduction (§2.3)
   replaces this entirely, so the sets are contained in `σ` by reduction plus the bijective case.
3. **p. 1203, part (b)** (resolvent for `0 < |λ| < 1`). The paper gives the formula but no continuity or
   injectivity check. The Neumann argument on `C(J)` plus the lifting formula and injectivity (§2.3) suffice.
   Note: the paper uses the bijective theorem for `|λ|<1`, but only the Neumann series is needed.
4. **Remark p. 1200** (ultimately surjective and injective ⟺ bijective on `J`). The direction used is
   "⇒", proved above. The converse is not needed.
5. **The paper's notation.** `f^n(J)` in the statement of Def 1 is `f^n(E)`. The skeleton uses `iterImage`.
   Def 2 is stated for all `x, y ∈ E`, as in the paper.

## 5. Work breakdown and estimated difficulty

| step | Lean names | difficulty |
|---|---|---|
| J structure (closed, invariant, bijective, interval) | `eventualImage_*`, `injOn_eventualImage` | easy–medium |
| operator bounds, `0 ∈ σ`, `1 ∈ σ` | `norm_compOpGen_le`, `zero_mem_*`, `one_mem_*` | easy–medium |
| reduction `λ ≠ 0` | `restrict_*`, `lift_solves`, `eq_zero_of_restrict_eq_zero`, `mem_spectrum_iff_*` | hard (main new step) |
| `σ ⊆ S¹` for homeomorphisms | `spectrum_compOpGen_homeomorph_subset_sphere` | medium |
| case (i) | `spectrum_bijective_case_id` | easy |
| case (ii) | `spectrum_bijective_case_involution` | medium |
| case (iii) orbit argument | `sphere_subset_spectrum_of_orbit` | hard |
| transfer to `[0,1]`, final assembly | `spectrum_compOpGen_conj`, `main_theorem` | medium |

## 6. Status

- `Montador/Spectrum.lean` typechecks with `lake env lean` (only `sorry` warnings; one lemma is proved).
- All statements are checked by Lean. None of the `sorry` proofs has been done yet.
- No axioms are used.
- The mathematical checks in §4 were done by hand and not yet formalised.
