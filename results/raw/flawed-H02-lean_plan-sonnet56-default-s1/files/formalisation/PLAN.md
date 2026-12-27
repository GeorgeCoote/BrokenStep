# Formalisation plan for Theorem 1.1

Files:
- `Theorem11.lean`: definitions, intermediate results and main theorems. It elaborates; proofs are mostly `sorry`.
- `Prop71Counterexample.lean`: complete proof that one step of the paper is false.

## 0. An error to fix before formalising

In the proof of Proposition 7.1, with `N_ε = V/(x²+b²+ε²)^{1/2}`, the paper claims
`|∂ₓN_ε| ≤ |∂ₓN|` and `|∂_yN_ε| ≤ |∂_yN|`. The ε² also appears in the numerators:

    ∂ₓN_ε = [(b − x bₓ)(b, −x) + ε²(1, bₓ)] / ρ_ε³
    ∂_yN_ε = b_y [x(−b, x) + ε²(0, 1)] / ρ_ε³        ρ_ε = (x²+b²+ε²)^{1/2}

For `b = x` (Example 8.1), `∂ₓN = 0` off the line but `∂ₓN_ε ≠ 0`.
`prop71_inequality_false` proves this.

**The proposition survives.** There are two repairs.

1. *Minimal patch to the paper.* Since `ρ_ε² ≥ x²+ε²`,
   `|∂ₓN_ε| ≤ |∂ₓN| + (1+L) ε²/(x²+ε²)^{3/2}` and
   `|∂_yN_ε| ≤ |∂_yN| + L ε²/(x²+ε²)^{3/2}`.
   Also `∫_ℝ ε²/(x²+ε²)^{3/2} dx = 2`, so `∫|DN_ε|` is still bounded uniformly in ε.
2. *Route used here.* Integrate by parts on `{|x| > δ}` and let δ → 0. Dominated convergence
   applies because `DN ∈ L¹` by (5.4) and `|N| ≤ 1`. This gives (7.1) directly
   (`weakDeriv_N1`, `weakDeriv_N2`), and BV follows. It needs no lower semicontinuity and no
   trace theory from Ambrosio–Fusco–Pallara §3.8.

I checked the other computations by hand (§§2–6 and the rest of §7) and found no further errors.

## 1. Gaps the formalisation must fill

| Gap in the paper | How to fill it |
|---|---|
| H is said to depend on f only up to sign. No proof is given, and H involves derivatives off S. | `exists_sign`. Let `w = ν₂ ∓ ν₁` (frame components). It vanishes on S, so `∇wᵢ = μᵢ∇f` there. Then `div_H w = μ·(Xf)`. Differentiating `\|ν₁\| = \|ν₂\| = 1` gives `μ·ν = 0`, so `div_H w = 0`. |
| Surface measure in charts | Existence, uniqueness and the area formula (`existsUnique_surfaceMeasure`) |
| BV and W^{1,1} "through C² coordinates" | Chart invariance, sums and C¹ multipliers (§3 of the Lean file) |
| Left translations | Transport of f, C(S), ν, H and σ (§§4 and 7) |

## 2. Design decisions

- **Bounds are stated with `∫⁻`.** Mathlib's Bochner integral of a non-integrable function is 0,
  so a bound `∫ |H| ≤ Cr` written with it could hold vacuously.
- **(a) is about `|H|`** (`absMeanCurv`). H itself has no global sign on a non-orientable surface.
- **`charSet` is intrinsic** (`T_pS = D_p`, using `tangentConeAt`). `mem_charSet_iff` connects it
  to `Xf = 0`.
- **σ is characterised by the area formula** in every C¹ chart, for any smooth metric G.
  Existence is a theorem to prove, so the hypothesis of (a) is not empty.
- **BV and W^{1,1} are defined here** by duality with C¹_c test functions. I found no
  several-variable BV in Mathlib, and its `Sobolev.lean` is not the space needed on domains.
- **Charts must exist** (`exists_C2_param`). Otherwise `OnSurface` could be vacuously true.
- **Ambient spaces.** ℍ is Euclidean ℝ³, so balls match the paper. The plane is `ℝ × ℝ`, which
  makes Fubini and partial derivatives easy.
- **Junk values.** `v/|v| = 0` at `v = 0`, and `log(1 + r²/0) = 0`. Both only affect null sets.

## 3. Axioms

Only two: `memBV_comp` and `memW11_comp`, invariance under C¹ bi-Lipschitz diffeomorphisms
(AFP Theorem 3.16; Ziemer Theorem 2.2.2). No result of the paper is assumed.
Change of variables, the inverse function theorem, Hölder's inequality and the Hausdorff measure
of Lipschitz images come from Mathlib.

## 4. Key statements

```lean
theorem theorem_1_1_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsC2αSurface α S)
    {G} (hG : IsRiemMetric G) {σ : Measure E3} (hσ : IsSurfaceMeasure G S σ) :
    σ (charSet S) = 0 ∧
    LocallyIntegrableOn (absMeanCurv α S) S σ ∧
    ∀ p ∈ S, ∃ C r_p : ℝ, 0 < r_p ∧ ∀ r ∈ Ioo 0 r_p,
      ∫⁻ q in S ∩ ball p r, ENNReal.ofReal (absMeanCurv α S q) ∂σ ≤ ENNReal.ofReal (C * r)

theorem theorem_1_1_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S U : Set E3}
    (hS : IsC2αSurface α S) {f : E3 → ℝ} (hf : IsDefiningFunction α S U f) :
    (∀ i : Fin 3, OnSurface MemBV (fun q => nu f q i) (S ∩ U)) ∧
    ((∀ i : Fin 3, OnSurface MemW11 (fun q => nu f q i) (S ∩ U)) ↔ μH[1] (charSet S ∩ U) = 0)
```

The analytic core, where `Model α` bundles the hypotheses of Section 4:

```lean
theorem Model.pointwise_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q M.r₀, M.V z ≠ 0 →          -- Lemma 4.1
    DNnorm M.N z ≤ C * (|M.h z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |M.h' z.2|)
      / (z.1 ^ 2 + M.h z.2 ^ 2)

theorem log_integral ... (h0 : h 0 = 0) :                                            -- Lemma 5.1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm h h' r y) ≤ ENNReal.ofReal (C * r)

theorem Model.main_estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 M.r₀,                    -- (5.4)
    ∫⁻ z in Q r, ENNReal.ofReal (DNnorm M.N z) ≤ ENNReal.ofReal (C * r)

theorem Model.memW11_N_iff {r : ℝ} (hr : r ∈ Ioc 0 M.r₀) :                          -- §7
    (MemW11 (fun z => (M.N z).1) (Q r) ∧ MemW11 (fun z => (M.N z).2) (Q r)) ↔
      volume (M.E ∩ Ioo (-r) r) = 0
```

`main_estimate` is already derived from (4.3) and Lemma 5.1. That derivation is a real proof,
resting on those `sorry`s, and checks that the two statements fit together.

## 5. Order of work

Suggested module names are in brackets. Sizes are rough guesses: S, M or L.

**Phase 1: analytic core** [`Estimates`, `LogIntegral`]. Needs only Mathlib. Do it first.

1. (S) `integral_poisson`, `integral_log`, `lintegral_rpow_sym`
2. (M) `fderiv_N_x`, `fderiv_N_y`, `pointwise_bound`, `h_regular`
3. (S) `Fr_one_memLp`, `Fr_scaling`
4. (M) `component_bound`, `whole_interval_bound`
5. (M) `log_integral`: split `{h' ≠ 0} ∩ (-r,r)` into countably many open intervals and sum
6. (M) `integral_bound`: Tonelli. Treat separately the countable set `{h = 0, h' ≠ 0}` and the
   set `{h = h' = 0}`.

**Phase 2: the jump** [`Jump`]

7. (M) `weakDeriv_N1`, `weakDeriv_N2`, then `memBV_N` (S)
8. (S/M) `line_measure_not_L1`, using test functions `η(x/δ)ψ(y)`; then `memW11_N_iff`

**Phase 3: normal form** [`NormalForm`]

9. (M) `exists_normalForm`. Mathlib gives a C¹ inverse. Show that `DΨ = (DΦ ∘ Ψ)⁻¹` is Hölder.
10. (S/M) `exists_model`, `N_eq`, `zero_iff`, `zeroSet_null`, `planar_estimate`, `length_charSet_iff`

**Phase 4: geometry and measure** [`Heisenberg`, `Surface`, `FunctionSpaces`]. Likely the largest.

11. (M) `mem_charSet_iff`, `exists_graph`, `exists_C2_param`, `curl_Vg`, `graph_formulas`
12. (M) `exists_sign`, `absMeanCurv_eq`
13. (L) `existsUnique_surfaceMeasure`: countable atlas, change of variables on overlaps
14. (M) `*_leftTrans`
15. (M) Closure properties of BV and W^{1,1}

**Phase 5: assembly** [`Main`]

16. (M) `estimate_noncharacteristic`, `estimate_char_origin`, then `theorem_1_1_a`
17. (L) `local_normal_regularity`, `local_length_zero_of_W11`. These pass between an arbitrary
    C² chart and the normal-form chart, using `ν = (N₁, N₂, (x N₂ − y N₁)/2)`.
18. (S) `theorem_1_1_b`: countable subcover of `C(S) ∩ U`

Phases 1–3 contain the paper's mathematics and can proceed independently of Phase 4.

## 6. Acceptance checks

- `#print axioms` on both main theorems shows only the standard three plus `memBV_comp` and
  `memW11_comp`.
- As a test of the definitions, instantiate `b(x,y) = x` (Example 8.1). The normal should be in
  BV and not in W^{1,1}.
- A `sorry`ed statement can still turn out to be wrong. Expect to adjust hypotheses, especially
  in Phase 4.

Section 8 (examples) is not needed for Theorem 1.1 and is left out.
