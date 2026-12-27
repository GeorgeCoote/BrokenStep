# Lean 4 formalisation plan: Theorem 1.1

Statements: `lean/HeisenbergPlan.lean` (Mathlib, Lean 4.37.1). It type-checks. It has
40 theorems, all `sorry`, and 2 axioms. **Nothing is proved yet**, so type-checking
says the statements are well formed, not that they are true.

## 1. Assessment of the paper

I found no error in the argument on a careful read. Lemmas 3.1, 4.1 and 5.1 and the
assembly go through as written. The points below are used but not argued, or cited,
and need their own lemmas:

| Point | Lean |
|---|---|
| `ν`, `H` depend on `f` only up to sign (asserted in §1). For `H` this needs that only tangential derivatives enter. | `nu_meanCurv_indep` |
| `C(S)` on a graph is `{V = 0}` | `charSet_graph` |
| "Both statements are local", and independence of the coordinates | `memBVloc_of_local`, `memW11loc_of_local`, `IsChart.transition` |
| Composition preserves BV and W^{1,1} (cited) | the 2 axioms |

## 2. Modelling decisions (please check these first)

**Surfaces** are locally regular zero sets of `C^{2,α}` functions.

```lean
structure IsDefiningFunction (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  regular : IsC2α α f U
  mem_iff : ∀ p ∈ U, p ∈ S ↔ f p = 0
  fderiv_ne : ∀ p ∈ S ∩ U, fderiv ℝ f p ≠ 0

def IsC2αSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

def charSet (S : Set E3) : Set E3 :=
  {p | p ∈ S ∧ tangentConeAt ℝ S p = (hDist p : Set E3)}

def meanCurv (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (nu1 f) p (X1 p) + fderiv ℝ (nu2 f) p (X2 p)
```

**Surface measure.** Mathlib has no Riemannian measure on submanifolds. We assume
only what the proof uses:

```lean
structure IsSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop where
  compl_null : σ Sᶜ = 0
  comparable : ∀ Ω Ψ, IsChart S Ω Ψ → ∀ K ⊆ Ω, IsCompact K →
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ A ⊆ K, MeasurableSet A →
      (c : ℝ≥0∞) * volume A ≤ σ (Ψ '' A) ∧ σ (Ψ '' A) ≤ C * volume A
```

Every Riemannian surface measure satisfies this, so the theorem is no weaker.
`isSurfaceMeasure_hausdorff` (not yet proved) is there to show that `μH[2]` on `S`
satisfies it, so that part (a) is not vacuous.

**Function spaces.** `MemBVloc` is a bound `|∫ u ∂ᵢφ| ≤ C_K · sup|φ|` over `C¹_c` tests.
`MemW11loc` is existence of `L¹_loc` weak partials. On `S` both are required in
every `C²` chart (`MemBVlocOn`, `MemW11locOn`).

**Junk values.** Integral bounds use `∫⁻`, because a Bochner integral of a
non-integrable function is `0` and the bound would hold vacuously. `ν` and `H` are
junk on `C(S)`, which is null. `Real.log (1 + r^2/0) = 0` differs from the paper's
convention only on a null set.

**Axioms.** `memBVloc_comp` (Ambrosio–Fusco–Pallara Thm 3.16) and `memW11loc_comp`
(Brezis Prop. 9.6), both for `C¹` diffeomorphisms. I quote these references from
memory, so check the numbering. Only part (b) uses them; part (a) is axiom-free.
Both could later be proved by mollification.

## 3. One change to the paper's proof

For Proposition 7.1 the paper regularises `N`, uses lower semicontinuity of total
variation, then BV trace theory. None of this is in Mathlib. It is not needed:

* In `x`: for a.e. `y`, integrate by parts on `(-r₀,0)` and `(0,r₀)`. The boundary
  terms at `0` give the jump when `h y = 0` and cancel otherwise.
* In `y`: for every `x ≠ 0`, `N(x,·)` is `C¹`, so there is no singular part.
* Fubini applies because `DN ∈ L¹` by (5.4).

This gives (7.1) tested against `φ` (`weak_derivative_formula`). BV follows at once.
If weak derivatives exist, test with `η(x/ε)ψ(y)` and let `ε → 0` to get
`∫_E jump₁ · ψ = 0`. Since `jump₁ > 0`, `E` is null.

## 4. Important intermediate results

```lean
-- §3, Lemma 3.1 (NormalForm bundles R, Φ, b, r₀ and their estimates)
theorem exists_normalForm {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {g Ω}
    (hΩ : IsOpen Ω) (h0 : (0 : P2) ∈ Ω) (hg : IsC2α α g Ω) (hdg : fderiv ℝ g 0 = 0) :
    Nonempty (NormalForm α (Vg g) Ω)

-- §4, Lemma 4.1
theorem pointwise_bound ... :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q r₀, Vb b z ≠ 0 →
      frob (Nb b) z ≤ C *
        (|trace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (trace b) z.2|)
          / (z.1 ^ 2 + trace b z.2 ^ 2)

-- §5, Lemma 5.1
theorem log_integral ... (hh : HolderC1 α h (Ioo (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (logTerm h r y) ≤ C * ENNReal.ofReal r

-- (5.4)
theorem main_estimate ... :
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Q r, ENNReal.ofReal (frob (Nb b) z) ≤ C * ENNReal.ofReal r

-- §7
theorem Nb_memW11loc_iff ... {r : ℝ} (hr' : r ∈ Ioc 0 r₀) :
    (∀ j : Fin 2, MemW11loc (fun z => comp2 j (Nb b z)) (Q r)) ↔
      volume (Eset b r) = 0

-- Theorem 1.1
theorem theorem_1_1_a_null ... : σ (charSet S) = 0
theorem theorem_1_1_a_bound ... :
    ∃ C : ℝ≥0, ∃ rp > 0, ∀ r ∈ Ioo 0 rp,
      ∫⁻ q in S ∩ ball p r, ‖meanCurv f q‖ₑ ∂σ ≤ C * ENNReal.ofReal r
theorem theorem_1_1_a_L1loc ... : LocallyIntegrableOn (meanCurv f) (S ∩ U) σ
theorem theorem_1_1_b ... :
    MemBVlocOn (S ∩ U) (nu f) ∧
      (MemW11locOn (S ∩ U) (nu f) ↔ μH[1] (charSet S ∩ U) = 0)
```

## 5. Work order

Sizes are rough guesses in lines of Lean.

| # | Milestone | Contents | Lines | Difficulty |
|---|---|---|---|---|
| 0 | Test the definitions | `mem_charSet_iff`, `exists_chart`, `isSurfaceMeasure_hausdorff`, `IsDefiningFunction` part of `example_8_1` | 250 | medium |
| 1 | Analytic core (§4–5) | `pointwise_bound`, the two `x`-integrals, `square_bound`, Lemma 5.1, `main_estimate` | 450 | medium |
| 2 | Normal form (§3) | `exists_normalForm`, `graph_estimate`, `charSet_projection_null` | 400 | medium to hard |
| 3 | Geometry (§1–2) | translations, graph at a characteristic point, `graph_nu_meanCurv`, sign independence, transitions | 500 | medium to hard |
| 4 | **Part (a)** | assembly | 150 | easy to medium |
| 5 | Jump formula (§7) | `weak_derivative_formula`, BV, W^{1,1} iff | 350 | medium |
| 6 | **Part (b)** | locality, products, charts, `charSet_length_iff`, assembly | 450 | hard |
| 7 | Optional | remaining `example_8_1`; prove the 2 axioms | 450 | medium |

Milestone 0 comes first so that a wrong definition shows up early. Milestones 1, 2,
3 and 5 are then largely independent, since their interfaces are fixed.

### Proof notes

* **Lemma 5.1.** Split `{h' ≠ 0} ∩ (-r,r)` into its countably many connected
  components. On each use `lintegral_image_eq_lintegral_abs_deriv_mul`, then Hölder.
  With no critical point there is one interval, bounded by the `L¹` norm.
* **Normal form.** Use the inverse function theorem. The work is in showing that the
  inverse is `C^{1,α}` with a uniform constant after shrinking. Split on `∂ₓV(0) ≠ 0`.
* **Part (a).** At `p ∈ C(S)` use the chart `leftTrans p ∘ gmap g`, then
  `ball_subset_graph`, `lintegral_le_of_chart` and `graph_estimate`. At other points
  `H` is continuous and the area is `O(r²)`.
* **Part (b).** `ν = (N₁, N₂, (xN₂ − yN₁)/2)` and `N = R⁻¹ (Ñ ∘ Φ)`. Pass to an
  arbitrary chart by transition maps, the composition axioms and locality.

### Main risks

1. `tangentConeAt` computations and chart transitions: Mathlib has little support
   for embedded surfaces given as subsets.
2. Hölder bookkeeping for inverse and implicit functions.
3. Some of the 40 statements may need small changes to hypotheses once proved.
