# Formalisation plan: Theorem 1.1 (closedness of shallow ReLU networks)

Statements: `ReLUClosed.lean` (Lean 4 / Mathlib, v4.37.1 toolchain).

## Status

- The file type-checks. It has 15 `sorry`s.
- Proved: both forms of Theorem 1.1 *from the intermediate statements*, Proposition 4.1
  from Lemma 2.2 and formula (4.2), the neuron bounds `L ≤ N` and `|K| ≤ N`, and a test
  that a step function is not `W^{1,1}_loc` (from Lemma 2.2).
- All of these still depend on `sorry`. The intermediate statements have been checked
  only by type-checking and by reading them against the paper.
- One axiom: `rellich_kondrachov_ball`. It is used only for the weak / weak-* statement.

## Modelling decisions (please check these first)

| Paper | Lean | Comment |
|---|---|---|
| `ℝ^d`, `d ≥ 1` | `EuclideanSpace ℝ (Fin d)`, `[NeZero d]` | Euclidean norm matters for `‖w‖ = 1`. |
| `𝒜` and `θ = (w,b)` | both `Aff d = E d × ℝ` | So `-θ`, `A • θ`, `P_{k,n} = Σ a • θ` and convergence in `𝒜` come for free. |
| `𝒩_N` | `NN Ω N` | a.e. equality on `Ω`, exactly `N` neurons with `a_i = 0` allowed. |
| `L¹_loc` convergence | `TendstoL1loc` | Uses `eLpNorm`, so a non-integrable difference cannot give a junk value `0`. |
| `W^{1,1}_loc` | `MemW11loc` | Own definition through `C_c^∞` test functions. Mathlib has no Sobolev spaces on domains. |
| weak (`p<∞`), weak-* (`p=∞`) in `W^{1,p}` | `WeakTendstoSobolev` | One definition: test `u_n` and `∇u_n` against `L^q`. |

The last row is the main point of trust. It agrees with the usual notions because
`W^{1,p}` embeds isometrically in `(L^p)^{d+1}` (Hahn–Banach and `(L^p)* = L^q`; for
`p = ∞` it is the usual definition of weak-*). That equivalence is **not** formalised.

Small differences from the paper:
- `N ≥ 1` is not needed.
- Proposition 3.1 needs only that `Ω` is bounded and preconnected, and no convergence of `u_n`.
- Lemma 2.2 assumes only `W^{1,1}_loc(B)`.
- Proposition 5.1 needs `Ω.Nonempty` explicitly (for `Ω = ∅` the `ℓ_n` are unconstrained).

## The axiom

Rellich–Kondrachov, `W^{1,1}(B) ⊂⊂ L¹(B)` for a ball, in sequential form. It is classical
(e.g. Evans, *PDE*, §5.7) and I found no version in Mathlib. Nothing proved in the paper
is assumed. It could later be replaced by a proof (mollification and Arzelà–Ascoli).

## Dependency graph

```
lemma_2_2 ──────────────┐
exists_isolating_ball ──┼─> prop_4_1 ──┐
local_representation ───┘              │
   └ lemma_2_1          prop_3_1 ──────┤
v_tendstoUniformlyOn ──> prop_5_1 ─────┼─> theorem_1_1_L1loc ──┐
   v_eventually_zero, lemma_2_1        │                       ├─> theorem_1_1_weak
mem_NN_of_representation ──────────────┘                       │
rellich (axiom), weak_bounded ─> weak_tendsto_L1_ball ─> tendstoL1loc_of_balls
```

## Work packages

Line counts are rough guesses, not measurements.

### A. Weak gradients (~80 lines)
- `HasWeakGradient.congr_ae`: `integral_congr_ae`, plus transfer of local integrability.
- `HasWeakGradient.sub_affine`: integration by parts for an affine function, from
  `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`.
- `net_memSobolev`: networks are Lipschitz; use `LipschitzWith.integral_lineDeriv_mul_eq`
  (Rademacher). Not needed for Theorem 1.1. It shows the hypotheses are not vacuous.

### B. `lemma_2_1` (~40 lines)
`ℓ ↦ [ℓ.eval]` is a linear map `Aff d → L¹(K)`. It is injective because `interior K` is
non-empty. Then `LinearMap.isClosedEmbedding_of_injective` gives the limit and the
convergence of coefficients.

### C. `lemma_2_2` (~200 lines, the hardest analytic step)
The paper integrates over `H_θ` with the divergence theorem and `H^{d-1}`. I propose to
avoid both.

1. Take `x₀ ∈ H ∩ B`, a bump `β ≥ 0` at `x₀` supported in `B`, and put `ψ = q·β`. This is
   smooth because `q` is affine.
2. Test with `φ_m = ψ · χ(m z_θ)`, `χ` a `ContDiffBump` at `0`, in direction `w`. Since
   `∂_w z_θ = 1`, `∂_w φ_m = χ(m z) ∂_w ψ + m χ'(m z) ψ`.
3. By dominated convergence, `m ∫_{z>0} χ'(m z) ψ q → 0`.
4. Use coordinates `x = y + (t - b) w`, `y ∈ w^⊥`, so that `z_θ = t`. Substituting `s = mt`,
   the limit is also `-∫_{w^⊥} (ψ q)(y - b w) dy`.
5. So `∫ q²β = 0` over the hyperplane. The integrand is continuous and non-negative, hence
   `q(x₀) = 0`. No du Bois-Reymond argument is needed.
6. `q = 0` on `H ∩ B` implies `q = 0` on `H`, so `q = ⟪q.1, w⟫ • θ`.

The main technical cost is the measure-preserving splitting in step 4. Either extend `w`
to an orthonormal basis and use `volume_preserving_piFinSuccAbove`, or use the product
decomposition along `ℝ ∙ w` and its orthogonal complement. **Prototype this first.**

### D. `prop_3_1`, `v_eventually_zero` (~200 lines, mostly bookkeeping)
1. Extract a subsequence on which `Meets (θ_{i,n}) Ω` is constant in `n` for every `i`
   (finitely many patterns, so one occurs infinitely often).
2. For meeting neurons `|b| ≤ sup_Ω ‖x‖`, so they lie in a compact set in `Fin N → Aff d`.
   Use `IsCompact.tendsto_subseq`.
3. Non-meeting neurons have a constant sign (intermediate value theorem on a preconnected
   set), hence are affine on `Ω`. Put them in `ℓ`.
4. Quotient the meeting indices by `θ_i = ±θ_j` (a `Setoid`), and enumerate the classes by
   `Fin L`.
5. Choose the sign of each representative, then flip members using (2.1),
   `relu t = relu (-t) + t`.
6. For `const_of_full`: `L = N` forces singleton classes and no flips.

### E. `exists_isolating_ball`, `local_representation` (~180 lines)
- Isolating point: `H_j ∩ H_k` is a proper affine subspace of `H_k`, or empty. A finite
  union of these is null for the `(d-1)`-dimensional measure on `H_k`, or use Baire
  category inside `H_k`. So it cannot cover the non-empty open set `H_k ∩ Ω`.
- (4.2): for large `n` each `v_{j,n}` (`j ≠ k`) is affine on the ball, so
  `u_n = v_{k,n} + m_n` there. Apply `lemma_2_1` on a small closed ball inside `B⁻`, and
  then on one inside `B⁺`. The paper takes all compact `K ⊂ B^±`. Countably many closed
  balls covering `B^±` are enough, and the limits agree by uniqueness of limits in `Aff d`.

### F. `v_tendstoUniformlyOn`, `prop_5_1` (~140 lines)
As in the paper. The null set `⋃ H_k` uses `MeasureTheory.Measure.addHaar_affineSubspace`.
Cover `Ω` by countably many closed balls, and let `ε = 1/(j+1)`.

### G. `mem_NN_of_representation` (~80 lines)
Re-index `K` into `Fin N`. Pad with `a_i = 0` and a fixed unit vector (here `d ≥ 1` is used).
If `m.1 ≠ 0`, spend one neuron through (2.2) with `ρ = sup_Ω ‖x‖`.

### H. Weak convergence (~180 lines)
- `weak_bounded`: `banach_steinhaus` on the functionals `h ↦ ∫ f_n h` on `L^q`. Then test
  with `1_B · sign f_n` and `1_B · ∇f_n / ‖∇f_n‖`.
- `weak_tendsto_L1_ball`: apply the axiom to any subsequence. Identify the limit with `u` by
  testing against `C_c^∞(B)` and using `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
  Conclude with `tendsto_of_subseq_tendsto`.
- `tendstoL1loc_of_balls`: finite subcover.

## Order of work

1. **C** (`lemma_2_2`) and **A**. This is the mathematical core and the test of the definitions.
2. **D** (`prop_3_1`). It is independent of all the analysis and can be done in parallel.
3. **B, E, F, G**. This completes the first statement of Theorem 1.1.
4. **H**. This completes the second statement.

Total: about 1100 lines by the guesses above.

## Acceptance check

With all `sorry`s removed, `#print axioms` should give:
- `theorem_1_1_L1loc`: only `propext`, `Classical.choice`, `Quot.sound`;
- `theorem_1_1_weak`: those and `rellich_kondrachov_ball`.

## Notes on the paper

I found no gap in the argument on reading it. That is not a verification; the formalisation
is the test. Section 6 (Corollaries 6.1, 6.2 and the examples) is not part of Theorem 1.1
and is left out. Corollary 6.1 would also need weak (weak-*) sequential compactness of
bounded sets in `W^{1,p}`.
