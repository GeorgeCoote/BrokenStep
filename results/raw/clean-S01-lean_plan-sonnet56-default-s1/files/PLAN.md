# Formalisation plan for Theorem 1.1

Statements: [`lean/Mirror.lean`](lean/Mirror.lean) (Lean 4 / Mathlib v4.37.1).

## 0. Status

* The file type-checks. It has **31 `sorry`s** (30 needed, 1 optional guard) and **no axioms**.
* `theorem_1_1_a` and `theorem_1_1_b` are assembled from the intermediate lemmas, so their statements compose.
* Proved without `sorry`: formula (2.2) (`integral_tpow_mul`), σ = 21 and the four cubics of (4.4).
* I checked the paper's argument by hand and found no gap. The values in (4.5) agree with a sympy computation.
* No literature axioms are needed. Rolle, FTC and Taylor for absolutely continuous functions, and Lagrange
  interpolation are all in Mathlib. The paper's reference [3] is not used in the proof.

## 1. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| Intervals | §2 on a general `[a,b]` | Replaces "the same proofs hold on [−T,T]". |
| Derivatives of Ω | `iteratedDerivWithin · (Icc a b)` | One-sided at ±1, as (1.1) requires. |
| `W^{n,1}` | `C^{n-1}` and `Ω^{(n-1)}` absolutely continuous | The paper's own definition. |
| "Non-zero mirror" | `∃ t ∈ Icc a b, Ω t ≠ 0` | `Ω ≠ 0` as a function would make (a) too weak: change Ω outside the interval. |
| §3 constructions | one criterion on `v = Ω^{(n-1)}` | Iterated-derivative bookkeeping is done once, not three times. |
| `u₊^k` | `tpow` | `max u 0 ^ 0` would give 1 for `u ≤ 0`. |

Three places depart from the paper's presentation, with the same mathematics:

1. **Proposition 2.1** does not index the zeros `c_i`, `z_i`. It works one gap of `ω^{(s+1)}` at a time
   (`exists_root_in_gap`).
2. **Rescaling** pulls the certificate back from `[-64,64]` to `[-1,1]` instead of transporting mirrors.
   This is pure polynomial algebra, with no derivatives of Ω.
3. **Stability** uses compactness in `(y,t)` instead of uniform convergence of `Φ_y`, `Φ_y'`.

## 2. Key definitions

```lean
def rootPoly (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))
def Admissible (a b : ℝ) (x : Fin n → ℝ) : Prop := StrictMono x ∧ ∀ i, x i ∈ Ioo a b
def dω (x : Fin n → ℝ) (s : ℕ) (t : ℝ) : ℝ := (derivative^[s] (rootPoly x)).eval t
abbrev D (a b : ℝ) (Ω : ℝ → ℝ) (k : ℕ) : ℝ → ℝ := iteratedDerivWithin k Ω (Icc a b)

def MemW (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b) ∧ AbsolutelyContinuousOnInterval (D a b Ω (n - 1)) a b
def Flat (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop := ∀ j < n, D a b Ω j a = 0 ∧ D a b Ω j b = 0
def TopSign (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1) ^ n * D a b Ω n t * dω x 0 t

structure IsMirror (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : MemW n a b Ω
  flat : Flat n a b Ω
  top : TopSign a b x Ω
  lower : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc a b, 0 ≤ (-1) ^ (n - s) * D a b Ω (n - s) t * dω x s t

def HasNonzeroMirror (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ Ω, IsMirror a b x Ω ∧ ∃ t ∈ Icc a b, Ω t ≠ 0
def OnlyZeroMirror (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ Ω, IsMirror a b x Ω → EqOn Ω 0 (Icc a b)
```

Targets:

```lean
theorem theorem_1_1_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ)
    (hx : Admissible (-1) 1 x) : HasNonzeroMirror (-1) 1 x

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ x13 ∈ U ∧
    ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror (-1) 1 x
```

`x13 ∈ U` gives non-emptiness. The definitions, these two statements and `x13 = (-61, 11, 15, 35)/64`
are all a reader needs to trust.

## 3. Dependencies

```
roots of derivatives ─┬─> Prop 2.1 ─┬─> density criterion ─> n = 1, 2
two real lemmas ──────┘             │          └──────────> n = 3 <─ cubic density <─ bump IVT
(2.2) [proved] ─> Lemma 2.2 ─> Cor 2.3 ─┐                                              ─> (a)
Prop 4.1 (Φ₀) ─> Prop 5.1 (Φ_y) ────────┴─> rescale ─> (b)
```

## 4. Intermediate results and how to prove them

Sizes are guesses: S is under 30 lines, M is 30–100, L is 100–200.

### 4.1 Section 2

```lean
def SimpleRootsIn (p : ℝ[X]) (a b : ℝ) : Prop :=
  p.roots.Nodup ∧ p.roots.card = p.natDegree ∧ ∀ r ∈ p.roots, r ∈ Ioo a b
theorem SimpleRootsIn.derivative (hp : SimpleRootsIn p a b) : SimpleRootsIn p.derivative a b
theorem exists_root_in_gap (hp : SimpleRootsIn p a b) (hd : 1 ≤ p.natDegree) (hcd : c < d)
    (hc : c = a ∨ p.derivative.IsRoot c) (hd' : d = b ∨ p.derivative.IsRoot d)
    (hgap : ∀ t ∈ Ioo c d, ¬ p.derivative.IsRoot t) : ∃ z ∈ Ioo c d, p.IsRoot z

theorem isMirror_iff (hab : a < b) (hn : 1 ≤ n) (hx : Admissible a b x)
    (hW : MemW n a b Ω) (hF : Flat n a b Ω) :
    IsMirror a b x Ω ↔ TopSign a b x Ω ∧ Interp a b x Ω

def S (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (polyFuns n ∪ truncFuns x)
theorem integral_S_mul_eq_zero ... (hΩ : IsMirror a b x Ω) (hΦ : Φ ∈ S x) :
    IntervalIntegrable (fun t => Φ t * D a b Ω n t) volume a b ∧ ∫ t in a..b, Φ t * D a b Ω n t = 0

structure IsCertificate (a b : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop where
  mem : Φ ∈ S x
  pos : {t ∈ Icc a b | ¬ 0 < Φ t * dω x 0 t}.Finite
theorem onlyZeroMirror_of_certificate ... (hΦ : IsCertificate a b x Φ) : OnlyZeroMirror a b x
```

| Lemma | Size | Route |
|---|---|---|
| roots of derivatives | M | `card_roots_toFinset_le_derivative`, `exists_deriv_eq_zero`, induction on `s`. |
| `exists_root_in_gap` | M | Rolle places one root of `p'` between consecutive roots of `p`; counting shows these are all of them. |
| `isMirror_iff` | L | (⇒) sign change at a simple root. (⇐) induction on `s` with `G = e(-1)^{n-s-1} Ω^{(n-s-1)}`, using `nonneg_of_increasing_then_decreasing` (from `integral_deriv_eq_sub`). |
| Lemma 2.2 | M | `Submodule.span_induction`; (2.2) handles the truncated powers, and `c = b` handles `P_{n-1}` (basis `(b-t)^k`). |
| Cor 2.3 | M | `integral_eq_zero_iff_of_le_of_nonneg_ae` gives `Ω^{(n)} = 0` a.e.; then (2.2) with `s = n` gives `Ω = 0`. |

### 4.2 Section 3, part (a)

```lean
def iprim (a : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, v => v
  | k + 1, v => fun t => ∫ y in a..t, iprim a k v y

theorem hasNonzeroMirror_of_density (hab : a < b) (hn : 1 ≤ n) (hx : Admissible a b x)
    (hv : LipschitzOnWith K v (Icc a b)) (hva : v a = 0) (hmom : ∀ j < n, iprim a j v b = 0)
    (hzero : ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c, dω x s c = 0 → iprim a (s - 1) v c = 0)
    (hsign : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1) ^ n * deriv v t * dω x 0 t)
    (hne : ∃ t ∈ Icc a b, v t ≠ 0) : HasNonzeroMirror a b x
```

* **n = 1, 2** (M each): `v` is the hat, resp. the difference `u` of two normalised hats.
* **n = 3**: the three lemmas below.

```lean
theorem cubic_critical_points (hx : Admissible (-1) 1 x) :
    let μ := (x 0 + x 1 + x 2) / 3
    ∃ σ > 0, (∀ c, dω x 1 c = 0 ↔ c = μ - σ ∨ c = μ + σ) ∧ (∀ c, dω x 2 c = 0 ↔ c = μ) ∧
      x 0 < μ - σ ∧ μ - σ < x 1 ∧ x 1 < μ + σ ∧ μ + σ < x 2

theorem exists_bump_moment_zero (hσ : 0 < σ) (hz : μ ≤ z) (hz' : z < μ + σ)
    (h13 : d₃ < d₁) (h3 : σ < d₃) :
    ∃ B, Bump (μ - σ) z (μ + σ) B ∧ ∫ t in (μ - σ)..(μ + σ), kker μ d₁ d₃ t * B t = 0

theorem exists_cubic_density (hx : Admissible (-1) 1 x) (h32 : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    -- Lipschitz v ≠ 0 satisfying (3.3), (3.4) and the four monotonicity conditions
```

| Lemma | Size | Route |
|---|---|---|
| density criterion | L | FTC for each level of `iprim`; `D n Ω = deriv v` a.e.; then `isMirror_iff`. |
| critical points | M | Vieta for `ω'`, `ω''`; interlacing from `exists_root_in_gap`. |
| hat integrals | M | Split at the breakpoints. |
| bump IVT | L | `B'` is a thin hat, `B''` a wide trapezoid. Bound the error terms for one explicit small δ instead of taking limits. Then take an explicit convex combination. |
| cubic density | L | `B1`, `B3`, `p`, `q` exactly as in the paper. |
| reflection | M | `iteratedDerivWithin_comp_neg`. |

### 4.3 Sections 4 and 5, part (b)

```lean
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q.eval t + 1440 * tpow 1 (μq y + σq y - t) - κ * tpow 1 (μq y - σq y - t) + 249 * tpow 2 (μq y - t)
def Φ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Ψ y t - (Lagrange.interpolate Finset.univ y fun i => Ψ y (y i)).eval t

theorem Ψ_mem_S (y) : Ψ y ∈ S y
theorem Ψτ_sign (ht : t ∈ Icc (-64) 64) (h : ∀ i, t ≠ τ i) : 0 < Ψ τ t * dω τ 0 t
theorem deriv_signs (i) : 0 < deriv (Ψ τ) (τ i) * dω τ 1 (τ i)
theorem eventually_pos_near_roots : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝 τ, ∀ i,
    ∀ t ∈ Icc (τ i - δ) (τ i + δ), t ≠ y i → 0 < Φ y t * dω y 0 t
theorem eventually_pos_away (hδ : 0 < δ) : ∀ᶠ y in 𝓝 τ,
    ∀ t ∈ Icc (-64 : ℝ) 64, (∀ i, δ ≤ |t - τ i|) → 0 < Φ y t * dω y 0 t
theorem eventually_certificate :   -- proved from the above
    ∀ᶠ y in 𝓝 τ, Admissible (-64) 64 y ∧ IsCertificate (-64) 64 y (Φ y)
```

`Φ₀` is `Ψ τ`, since the interpolant vanishes there.

| Lemma | Size | Route |
|---|---|---|
| `Ψτ_sign`, `deriv_signs` | M | Case split on the proved cubics; `nlinarith`. Convexity on `[-21,0]` becomes an endpoint bound. |
| `eventually_pos_away` | M | Joint continuity of `(y,t) ↦ Φ y t`, then `IsCompact.eventually_forall_of_forall_eventually`. |
| `eventually_pos_near_roots` | L | Near `(τ, τ i)`, `Ψ y` is an explicit cubic in `t`, so `∂ₜΦ` is jointly continuous. Then use strict monotonicity. |
| interpolant facts | S | `eval_interpolate_at_node`, `degree_interpolate_lt`. Continuity near τ via the Lagrange basis formula. |
| rescaling | M | `dω (y/T) s t = T^(s-n) * dω y s (T*t)`. |

## 5. Order of work

1. **Guard against vacuity:** `hasNonzeroMirror_of_density`, then `n = 1`. This shows `IsMirror` can be satisfied.
2. **Part (b):** roots, Lemma 2.2, Cor 2.3, §4, §5, rescaling. Part (b) does not need `isMirror_iff`,
   because Lemma 2.2 uses only the easy direction (mirror ⇒ (ii)). Factor that direction out as its own lemma.
3. **Part (a):** `isMirror_iff` (⇐), `n = 2`, then `n = 3`.
4. **Optional:** `exists_quartic_with_mirror` (Legendre `P₄`, `Ω = (1-t²)⁴`). If a definition were
   accidentally too strong at `n = 4`, (b) would be vacuously provable. This test would catch it.

A possible module split is `Defs`, `Roots`, `Linear` (§2), `LowDegree` (§3), `Quartic` (§4–5), `Main`.

## 6. Main risks

* **Endpoints and a.e. statements.** `D n` is only meaningful a.e. and `deriv` is 0 where undefined. Move between
  `iteratedDerivWithin` and `deriv` on the open interval only. The proof of (2.2) shows the pattern.
* **Natural subtraction** in `n - s`, `s - 1`. Substitute `n = j + s` early, as in that proof.
* **The density criterion** is the largest untested interface. Its statement may need adjustment when proved.
* **Unproved statements** type-check, but that does not show they are true. I checked them against the paper's
  argument by hand only.

## 7. Outside the scope of Theorem 1.1

Example 6.1 and Remarks 6.2–6.4 are not needed. Only the optional guard borrows from Example 6.1.
