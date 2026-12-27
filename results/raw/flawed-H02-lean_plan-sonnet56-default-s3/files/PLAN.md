# Lean 4 formalisation plan for Theorem 1.1

Companion file: `HeisenbergPlan.lean` (definitions, statements, 3 axioms). It type-checks
against the installed Mathlib. Only `paper_inequality_false` and `variation_survives` are proved; every other theorem is
`sorry`, so those statements have been checked by hand only.

## 0. A false step in the paper (Proposition 7.1)

The proof that `N ∈ BV` sets `N_ε = V/(x²+b²+ε²)^{1/2}` and says that `ε²` only enlarges
the denominators, so `|∂N_ε| ≤ |∂N|`. In fact `ε²` also appears in the numerators:

    ∂x N_ε = [ (b - x bx)(b, -x) + ε² (1, bx) ] / ρ_ε³
    ∂y N_ε = [ x by (-b, x)      + ε² (0, by) ] / ρ_ε³,     ρ_ε² = x² + b² + ε²

For `b = x` (Example 8.1) we have `∂N = 0` off `x = 0`, but `N_ε → N` must climb the jump,
so `∫|DN_ε|` cannot tend to 0. The claimed inequality would give `[DN]` no singular part,
contradicting (7.1). Proved without `sorry`: `paper_inequality_false`, `variation_survives`.

**Proposition 7.1 and Theorem 1.1 survive.** Two repairs:

1. **Recommended.** Prove (7.1) directly. For each `y`, integrate by parts in `x` across the
   jump; for each `x ≠ 0`, integrate by parts in `y`; then apply Fubini, using
   `DN ∈ L¹` from (5.4). `N ∈ BV` follows at once. This needs no mollification, lower
   semicontinuity or BV trace theory.
2. **Minimal patch.** The extra term is at most `C ε²/(x²+ε²)^{3/2}`, whose integral in `x`
   over ℝ is `2C`. So `∫|DN_ε|` is still uniformly bounded (`NormalData.dnorm_Neps_le`).

I found no other false step in §§2–7. This rests on a hand check, not a formal one.

## 1. Where the plan departs from the paper

| Paper | Formalisation | Reason |
|---|---|---|
| Left-translate `p` to 0 | Work at `z₀ = (p₀,p₁)` | `D_p` is never vertical, so the graph exists at `p`; `V(z₀)=0` and `curl V = 1` still hold. The metric need not be transported. |
| Trace theory for (7.1) | Integration by parts on lines | See §0. |
| `σ` = "the surface measure" | Predicate `IsSurfaceMeasure`, fixed by its value on `C¹` charts | Mathlib has no submanifold measure. `exists_surfaceMeasure` shows it is not vacuous. |
| `H` on `S` | `absCurv`, equal to `\|curv f\|` for any defining `f` | The paper asserts independence of `f` without proof. For `H` it uses `\|N\| = 1`. |
| `BV_loc`, `W^{1,1}_loc` on `S` | Test-function definitions in every `C²` chart | Mathlib has only one-variable bounded variation. |
| `C^{1,α}` diffeomorphism | `C¹` with bounded derivatives, and `b ∈ C^{1,α}` | Nothing later uses more for `Φ`. Proving `b ∈ C^{1,α}` still needs `DΦ⁻¹` Hölder. |

## 2. Axioms (standard, not in Mathlib as far as I searched)

| Name | Source | Used for |
|---|---|---|
| `area_formula` | Federer 3.2.3 | existence of `σ` only |
| `isBVOn_comp` | Ambrosio–Fusco–Pallara 3.16 | change of coordinates in (b) |
| `isW11On_comp` | Adams–Fournier 3.41 | the same |

No result of the paper is an axiom. Check the three against the books before relying on them,
since a wrong axiom would invalidate everything downstream.

Available in Mathlib: inverse function theorem, one- and n-dimensional change of variables,
Hölder's inequality, Fubini, Hausdorff measure under Lipschitz maps, du Bois-Reymond
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).

## 3. Work packages

Line counts are rough guesses at Lean proof length. Difficulty is relative.

| # | Content (file §) | Depends on | Lines | Difficulty |
|---|---|---|---|---|
| A | Lemma 4.1, x-integrals, (4.3) (§6) | definitions | 300–450 | low–medium |
| B | Lemma 5.1 (§7) | — | 300–450 | medium |
| C | (5.4) (§7) | A, B | 30 | low |
| D | Normal form, transport, `local_estimate` (§5) | C | 350–550 | medium–high |
| E | Jump formulae, BV, W^{1,1} criterion (§8) | C | 300–450 | medium |
| F | Surface geometry: graphs, independence of `f`, charts, `σ` (§1, §2, §4) | — | 500–900 | **high** |
| G | Theorem 1.1(a), (b) (§10) | D, E, F | 300–500 | medium–high |

Order: **B and A first** (self-contained, and they carry the mathematics), then C and E, then D.
Start F early and in parallel: it is routine on paper but has the most missing API.

### A. Pointwise bound
- (4.2): compute `fderiv` of `x ↦ (x,b)/√(x²+b²)` with `HasFDerivAt.sqrt` and `.div`.
- Numerator: FTC on `s ↦ b(s,y)`, then the Hölder bound on `bx`.
- `∫|h|/(x²+h²) = 2·arctan(r/|h|)`; `∫|x|/(x²+h²) = log(1+r²/h²)`.
- (4.3): Tonelli. The set `{h = 0, h' ≠ 0}` is countable
  (`countable_setOf_isolated_right_within`).

### B. Logarithmic integral
1. `integrableOn_log_pow`: compare `log(1+s⁻²)^p` with `C·|s|^{-1/2}` near 0.
2. `integral_F_pow_scaling`: substitute `τ = rs`.
3. `components_with_endpoint`: connected components of an open set, indexed countably.
4. On each component: `lintegral_subst`, `volume_image_le`, `lintegral_F_le`.
5. Sum with `lintegral_biUnion`, using `Σ|I_j| ≤ 2r`. The case `Z = ∅` is separate.

The resulting constant is `max(c₁, 2·c_p·K^{1/(1+α)})`.

### D. Normal form
- `curl V = 1` gives `∂x V ≠ 0` or `∂y V ≠ 0`. Treat the two cases with the two maps `Φ`.
- Apply `HasStrictFDerivAt.toOpenPartialHomeomorph`, then shrink to a ball.
- Show that `DΦ⁻¹ = (DΦ∘Φ⁻¹)⁻¹` is Hölder. Mathlib does not appear to give this directly.
- (3.3): `N = Rᵀ Ñ∘Φ` holds everywhere (including zeros, since `0/0 = 0`); use the chain rule
  and the Jacobian formula.
- Null set: `{V = 0} ⊆ Ψ({0} × ℝ)`, the image of a line under a `C¹` map.

### E. Distributional derivative
- `integral_by_parts_jump`: split at 0 and use
  `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto` on each side.
- For `y ∈ E`: `N(x,y) → ±(1, bx(0,y))/√(1+bx²)` as `x → 0±`.
- `W^{1,1} ⇒ |E ∩ (-r,r)| = 0`: subtract the weak derivative from the jump formula, take
  `φ(x,y) = η(x/ε)χ(y)` and let `ε → 0`. This gives `∫_E jump₁·χ = 0` with `jump₁ > 0`.
- Converse: the jump term vanishes, so `∂x N` and `∂y N` are the weak derivatives.

### F. Surface geometry
- Graph at a characteristic point: implicit function theorem, keeping `C^{2,α}`.
- Two defining functions: equal tangent planes give proportional gradients.
- Independence of `|curv|`: `D = N₂ ∓ N₁` vanishes on `S`, so `dD = μ df₁`;
  `|N|=1` gives `μ·N₁ = 0`, so `X₁D₁ + X₂D₂ = 0` on `S`.
- `σ`: build it as a density times `μHE[2].restrict S`, using `area_formula`.

## 4. Assembling Theorem 1.1

**(a)**
- `p ∉ C(S)`: `|H|` is bounded near `p` and `σ(S ∩ B(p,r)) ≤ C r²`.
- `p ∈ C(S)`: `S ∩ B(p,r)` lies over `ball z₀ r`, since projection is 1-Lipschitz into the
  sup norm. The density of `σ` is bounded there, and `|H| ≤ √2·dnorm N`. Apply `local_estimate`.
- `σ(C(S)) = 0`: the null set in `local_estimate`, plus a countable cover.
- `L¹_loc` follows from the bound. Measurability of `absCurv` needs its own short lemma.

**(b)**
- Reduce a general `f` to `t - g` with `nu_eq_or_neg`.
- In graph coordinates `ν = (N₁, N₂, (xN₂ - yN₁)/2)`; use `isBVOn_mul`, `isW11On_mul`.
- A chart `χ` through `p` factors as graph ∘ `(π∘χ)`, where `π∘χ` is a local `C¹`
  diffeomorphism. So `N∘π∘χ = Rᵀ Ñ∘(Φ∘π∘χ)` and one use of a composition axiom suffices.
  Noncharacteristic points are `C¹` and immediate.
- Length: `length_null_iff` for `v ↦ Γ(Ψ(0,v))` turns `μH[1](C(S) ∩ nbhd) = 0` into `|E| = 0`.
  A Lindelöf cover finishes.

## 5. Traps to avoid

- **Bochner integrals of non-integrable functions are 0.** State every upper bound with `∫⁻`,
  as the file does.
- `log(1 + r²/0²) = 0` in Lean. This is harmless in (4.3) only because `{h=0, h'≠0}` is null.
- `ℝ × ℝ` carries the sup norm. `enorm2` and `dnorm` are explicit Euclidean and Frobenius
  norms; balls in the ambient space use `EuclideanSpace`.
- `nu`, `N` and `curv` take junk values on the characteristic set. Every use must go through a
  null-set argument.
- Universally quantified definitions (charts, `σ`) can hold vacuously. Keep `exists_chart` and
  `exists_surfaceMeasure` as required proof obligations.

## 6. Done means

No `sorry`, and `#print axioms theorem_1_1_a theorem_1_1_b` shows only `propext`,
`Classical.choice`, `Quot.sound` and, at most, the three axioms of §2.
The examples of paper §8 are outside Theorem 1.1. Formalising Example 8.1 would still be a
cheap test of the definitions.
