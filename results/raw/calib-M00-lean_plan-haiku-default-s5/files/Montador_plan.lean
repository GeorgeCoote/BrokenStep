import Mathlib

/-!
# Formalisation plan: Montador (1974), theorem on p. 1203

Setting. `E = [0,1]` is Mathlib's `unitInterval`; `f : E → E` is continuous and
`[f] : C(E,ℂ) → C(E,ℂ)`, `g ↦ g ∘ f`.

Hypotheses of the theorem: `f` ultimately surjective (threshold `n₀`, `J = f^{n₀}(E)`),
`f` ultimately injective (threshold `n`), and `f(E) ≠ E`. Conclusion, by the case
distinction on `J`:

* (i)   `f = id` on `J`                          ⟹ `σ([f]) = {0, 1}`
* (ii)  `f² = id` on `J`, `f ≠ id` on `J`         ⟹ `σ([f]) = {-1, 0, 1}`
* (iii) `f² ≠ id` at some point of `J`            ⟹ `σ([f]) = {0} ∪ S¹`

Status: this file contains statements only. Every proof is `sorry`; the proof plan for
each is in the comments. No `axiom` is used: every ingredient is in Mathlib (Urysohn,
Tietze, open mapping via `ContinuousLinearEquiv.ofBijective`, `spectrum.subset_closedBall_norm`).

Notation: the spectral parameter is `c` (`λ` is a keyword in Lean).
-/

open Set Function Filter Topology Metric
open scoped ContinuousMap

noncomputable section

namespace Montador

/-! ## 1. Definitions -/

/-- The interval `E = [0,1]`. -/
abbrev E := unitInterval

/-- `f^n(E)`. -/
def iterImage (f : E → E) (n : ℕ) : Set E := f^[n] '' univ

/-- Ultimately surjective with threshold `n₀`:
`f^{n₀+k}(E) = f^{n₀}(E)` for every `k` (the common value is `J`). -/
def UltimatelySurjectiveAt (f : E → E) (n₀ : ℕ) : Prop :=
  ∀ k : ℕ, iterImage f (n₀ + k) = iterImage f n₀

/-- Ultimately surjective. -/
def UltimatelySurjective (f : E → E) : Prop :=
  ∃ n₀ : ℕ, UltimatelySurjectiveAt f n₀

/-- Ultimately injective with threshold `n`:
`f^{n+k}(x) = f^{n+k}(y) ⟹ f^n(x) = f^n(y)` for all `k`, `x`, `y`. -/
def UltimatelyInjectiveAt (f : E → E) (n : ℕ) : Prop :=
  ∀ k : ℕ, ∀ x y : E, f^[n + k] x = f^[n + k] y → f^[n] x = f^[n] y

/-- Ultimately injective. -/
def UltimatelyInjective (f : E → E) : Prop :=
  ∃ n : ℕ, UltimatelyInjectiveAt f n

/-- The set `J = f^{n₀}(E)`. -/
def J (f : E → E) (n₀ : ℕ) : Set E := iterImage f n₀

/-- Composition operator `g ↦ g ∘ T` on `C(X,ℂ)`, as a bounded linear map of norm ≤ 1. -/
def compOpOn {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (hT : Continuous T) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp ⟨T, hT⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun g => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x =>
        ContinuousMap.norm_coe_le_norm g (T x))

/-- The composition operator `[f]` on `C(E,ℂ)`. -/
abbrev compOp (f : E → E) (hf : Continuous f) : C(E, ℂ) →L[ℂ] C(E, ℂ) :=
  compOpOn f hf

/-- The spectrum `σ([f])`. -/
abbrev specComp (f : E → E) (hf : Continuous f) : Set ℂ :=
  spectrum ℂ (compOp f hf)

/-- Orbit data used in the case (iii) argument: a sequence `u n = (f|_J)^{2n}(y₀)`
(written `f (f (u n)) = u (n+1)`) that is injective, converges to a fixed point `xbar` of
`f²`, and avoids the collisions `u n = f (u m)`, `u n = xbar`, `f xbar = u m`. -/
def OrbitData (f : E → E) (n₀ : ℕ) (u : ℕ → E) (xbar : E) : Prop :=
  (∀ n, u n ∈ J f n₀) ∧
  (∀ n, f (f (u n)) = u (n + 1)) ∧
  Tendsto u atTop (𝓝 xbar) ∧
  f (f xbar) = xbar ∧
  Injective u ∧
  (∀ n m, u n ≠ f (u m)) ∧
  (∀ n, u n ≠ xbar) ∧
  (∀ m, f xbar ≠ u m)

/-! ## 2. Elementary facts (paper p. 1199, Lemme) -/

lemma norm_compOp_le_one (f : E → E) (hf : Continuous f) : ‖compOp f hf‖ ≤ 1 := by
  -- Plan: `LinearMap.mkContinuous_norm_le` with the bound already built into `compOpOn`.
  sorry

/-- Paper's bound `σ([f]) ⊆ closed unit disc`. -/
lemma spectrum_subset_closedBall_one (f : E → E) (hf : Continuous f) :
    specComp f hf ⊆ closedBall (0 : ℂ) 1 := by
  -- Plan: `spectrum.subset_closedBall_norm` and `norm_compOp_le_one`.
  sorry

/-- An eigenvector with eigenvalue `μ` puts `μ` in the spectrum. Plan: if `μ - T` were a
unit, its inverse would kill `g`, forcing `g = 0`. -/
lemma mem_spectrum_of_eigenvector {T : C(E, ℂ) →L[ℂ] C(E, ℂ)} {μ : ℂ} {g : C(E, ℂ)}
    (hg : g ≠ 0) (hT : T g = μ • g) : μ ∈ spectrum ℂ T := by
  sorry

/-- The constant function `1` is an eigenvector with eigenvalue `1`. -/
lemma one_mem_spectrum (f : E → E) (hf : Continuous f) : (1 : ℂ) ∈ specComp f hf := by
  sorry

/-- Paper (a): if `f(E) ≠ E` then `0 ∈ σ([f])`. Plan: `f '' univ` is compact, hence closed;
take a point `p ∉ f '' univ` and Urysohn `u` with `u = 0` on `f '' univ` and `u p = 1`.
Then `[f] u = u ∘ f = 0` with `u ≠ 0`. -/
lemma zero_mem_spectrum (f : E → E) (hf : Continuous f) (hne : f '' univ ≠ univ) :
    (0 : ℂ) ∈ specComp f hf := by
  sorry

/-! ## 3. Structure of `J` (paper p. 1200, Remarque) -/

/-- `f(J) = J`. Plan: `iterImage f (n+1) = f '' iterImage f n`, then use `hs 1`. -/
lemma image_J (f : E → E) (n₀ : ℕ) (hs : UltimatelySurjectiveAt f n₀) :
    f '' J f n₀ = J f n₀ := by
  sorry

/-- `J` is compact. Plan: image of `univ` under the continuous map `f^[n₀]`. -/
lemma J_compact (f : E → E) (hf : Continuous f) (n₀ : ℕ) :
    IsCompact (J f n₀) := by
  sorry

/-- The `CompactSpace` instance on `J`, to be supplied from `J_compact`. -/
lemma J_compactSpace (f : E → E) (hf : Continuous f) (n₀ : ℕ) :
    CompactSpace (J f n₀) := by
  sorry

/-- `f` is injective on `J` (paper: "ultimately injective ⟺ bijective on `J`").
Plan: for `x = f^M a`, `y = f^M b` with `M ≥ max n n₀`, the hypothesis at `k = M+1-n`
gives `f^n a = f^n b`; apply `f^{M-n}`. -/
lemma J_injOn (f : E → E) (n₀ n : ℕ) (hs : UltimatelySurjectiveAt f n₀)
    (hi : UltimatelyInjectiveAt f n) : InjOn f (J f n₀) := by
  sorry

/-- `f` restricted to `J`, as a self-map of `J`. The membership proof uses `f(J) = J`. -/
def restrictJ (f : E → E) (n₀ : ℕ) (hs : UltimatelySurjectiveAt f n₀) :
    J f n₀ → J f n₀ :=
  fun y => ⟨f y, by
    have hmem : f (y : E) ∈ f '' J f n₀ := ⟨y, y.2, rfl⟩
    rw [image_J f n₀ hs] at hmem
    exact hmem⟩

/-- `restrictJ` is continuous (`Continuous.subtype_mk`). -/
lemma restrictJ_continuous (f : E → E) (hf : Continuous f) (n₀ : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) : Continuous (restrictJ f n₀ hs) := by
  sorry

/-- The `[f]`-operator on `C(J,ℂ)`. It needs `CompactSpace J` (an instance, supplied by
`J_compactSpace`), because `C(J,ℂ)` is normed only on a compact space. -/
def compJ (f : E → E) (hf : Continuous f) (n₀ : ℕ) (hs : UltimatelySurjectiveAt f n₀)
    [CompactSpace (J f n₀)] : C(J f n₀, ℂ) →L[ℂ] C(J f n₀, ℂ) :=
  compOpOn (restrictJ f n₀ hs) (restrictJ_continuous f hf n₀ hs)

/-- `restrictJ` is a homeomorphism of `J` (continuous bijection of a compact space). -/
lemma restrictJ_homeo (f : E → E) (hf : Continuous f) (n₀ n : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) (hi : UltimatelyInjectiveAt f n)
    [CompactSpace (J f n₀)] :
    ∃ T : J f n₀ ≃ₜ J f n₀, ⇑T = restrictJ f n₀ hs := by
  -- Plan: `Continuous.homeoOfEquivCompactToT2` applied to `Equiv.ofBijective`.
  sorry

/-! ## 4. Resolvent criteria on `J`, transferred to `E` -/

/-- Extension lemma (replaces the paper's step (b); the paper's formula is garbled in the scan).
If `c ≠ 0` and `c - [f|_J]` is bijective on `C(J,ℂ)`, then `c ∉ σ([f])`.

Proof plan.
* Surjective: given `h ∈ C(E)`, solve `c g₀ - g₀ ∘ f = h|_J` on `J`. Put
  `g := Σ_{k<n₀} c^{-(k+1)} • (h ∘ f^[k]) + c^{-n₀} • (g₀ ∘ f^[n₀])`.
  Telescoping with `f^[n₀] x ∈ J` gives `c g - g ∘ f = h`.
* Injective: `c g = g ∘ f` gives `g(f^[m] x) = c^m g x`; `g|_J` solves the homogeneous
  equation on `J`, so `g|_J = 0`; with `m = n₀`, `c^{n₀} g x = 0`, so `g = 0`.
* Bijective bounded operator is a unit (`ContinuousLinearEquiv.ofBijective`). -/
theorem not_mem_spectrum_of_J (f : E → E) (hf : Continuous f) (n₀ : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) [CompactSpace (J f n₀)]
    {c : ℂ} (hc : c ≠ 0)
    (hJ : Bijective (fun g : C(J f n₀, ℂ) => c • g - compJ f hf n₀ hs g)) :
    c ∉ specComp f hf := by
  sorry

/-- Case (i) on `J`: if `f = id` on `J` then `c - [id] = (c-1)·id` is bijective for `c ≠ 1`. -/
theorem J_bijective_identity (f : E → E) (hf : Continuous f) (n₀ : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) [CompactSpace (J f n₀)]
    (hid : ∀ y : J f n₀, restrictJ f n₀ hs y = y) {c : ℂ} (hc : c ≠ 1) :
    Bijective (fun g : C(J f n₀, ℂ) => c • g - compJ f hf n₀ hs g) := by
  sorry

/-- Case (ii) on `J`: if `T² = id` on `J` and `c² ≠ 1`, the explicit inverse is
`g₀ = (c·h + h∘T)/(c² - 1)`. Check: `c g₀ - g₀∘T = h`. -/
theorem J_bijective_involution (f : E → E) (hf : Continuous f) (n₀ : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) [CompactSpace (J f n₀)]
    (hT2 : ∀ y : J f n₀, restrictJ f n₀ hs (restrictJ f n₀ hs y) = y)
    {c : ℂ} (hc : c ^ 2 ≠ 1) :
    Bijective (fun g : C(J f n₀, ℂ) => c • g - compJ f hf n₀ hs g) := by
  sorry

/-- Case (iii) on `J`, `0 < |c| < 1`: `c - T = -T (1 - c T⁻¹)` with `‖T⁻¹‖ ≤ 1`, so
Neumann series gives invertibility. This avoids the paper's appeal to the bijection theorem. -/
theorem J_bijective_small (f : E → E) (hf : Continuous f) (n₀ : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) [CompactSpace (J f n₀)]
    (T : J f n₀ ≃ₜ J f n₀) (hT : ⇑T = restrictJ f n₀ hs)
    {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) :
    Bijective (fun g : C(J f n₀, ℂ) => c • g - compJ f hf n₀ hs g) := by
  sorry

/-! ## 5. Case (ii): the eigenvalue `-1` -/

/-- Paper's construction of the `-1`-eigenfunction is wrong as written: extending by `0`
outside `J` fails whenever `f(x) ∈ J` for some `x ∉ J`. The correct eigenfunction is
`g(x) = (-1)^{n₀} (ψ(f^{n₀}x) - ψ(f^{n₀+1}x))`, with `ψ` a Urysohn function
satisfying `ψ(y) = 1`, `ψ(f y) = 0` at some `y ∈ J` with `f y ≠ y`.
Check: `g ∘ f = -g` uses `f² = id` on `J`; `g ≠ 0` at any `x` with `f^{n₀} x = y`. -/
theorem neg_one_mem_spectrum (f : E → E) (hf : Continuous f) (n₀ : ℕ)
    (hs : UltimatelySurjectiveAt f n₀)
    (hT2 : ∀ y ∈ J f n₀, f (f y) = y) (hy : ∃ y ∈ J f n₀, f y ≠ y) :
    (-1 : ℂ) ∈ specComp f hf := by
  sorry

/-! ## 6. Case (iii): the whole circle is in the spectrum -/

/-- Existence of the test function. For `|c| = 1`, take `h ∈ C(E,ℂ)` with
`h(u n) = c^{2n+1}/(n+1)` and `h(f (u n)) = 0`, and `h(xbar) = 0` (forced by continuity).
Plan: Tietze extension (`Mathlib.Topology.TietzeExtension`) of a function on the closed set
`F = range u ∪ range (f ∘ u) ∪ {xbar, f xbar}`. Apply it to real and imaginary parts.
`OrbitData` gives well-definedness; continuity at `xbar`, `f xbar` uses `c^{2n+1}/(n+1) → 0`. -/
lemma exists_test_function (f : E → E) (hf : Continuous f) (n₀ : ℕ) {u : ℕ → E} {xbar : E}
    (hO : OrbitData f n₀ u xbar) {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ h : C(E, ℂ), ∀ n : ℕ, h (u n) = c ^ (2 * n + 1) / (n + 1) ∧ h (f (u n)) = 0 := by
  sorry

/-- Key computation. If `c g - g ∘ f = h` on `E`, `|c| = 1`, `h` as above, then
`g(u (n+1)) = c² g(u n) - c h(u n)`, hence
`g(u 0) = c^{-2m} g(u m) + Σ_{n<m} 1/(n+1)`, which is unbounded in `m`: contradiction. -/
lemma no_solution_of_test_function (f : E → E) (hf : Continuous f) (n₀ : ℕ)
    {u : ℕ → E} {xbar : E} (hO : OrbitData f n₀ u xbar) {c : ℂ} (hc : ‖c‖ = 1)
    (h : C(E, ℂ)) (hh : ∀ n : ℕ, h (u n) = c ^ (2 * n + 1) / (n + 1) ∧ h (f (u n)) = 0) :
    ¬ ∃ g : C(E, ℂ), ∀ x : E, c * g x - g (f x) = h x := by
  sorry

/-- Orbit lemma (the heart of case iii). If `f²(y₀) ≠ y₀` for some `y₀ ∈ J`, there is an
orbit `u n = f^{2n}(y₀)` satisfying `OrbitData`.
Plan. `S = (f|_J)²` is strictly monotone on the interval `J` (continuous injective map on
a connected set; Mathlib: `ContinuousOn.strictMonoOn_of_injOn_Icc'`-type lemmas), so
`u` is strictly monotone and converges to a fixed point `xbar` of `S`.
Non-collision `u n ≠ f (u m)`: otherwise `f^{2m+1} y₀ = f^{2n} y₀`, so `T^p y₀ = y₀`
for an odd `p ≠ 0`, so `S^{p} y₀ = y₀`, contradicting strict monotonicity of `S`-orbits.
`f xbar` is `S`-fixed, so `f xbar ≠ u m`. -/
lemma orbit_data_exists (f : E → E) (hf : Continuous f) (n₀ n : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) (hi : UltimatelyInjectiveAt f n)
    (hw : ∃ y ∈ J f n₀, f (f y) ≠ y) :
    ∃ u : ℕ → E, ∃ xbar : E, OrbitData f n₀ u xbar := by
  sorry

/-- Paper (iii), `|c| = 1` part: `c ∈ σ([f])` for every `|c| = 1`. The paper argues on
`J` and transfers by zero-extension, which is invalid (see `neg_one_mem_spectrum`). Here
the argument runs directly on `E`: the equation `c g - g∘f = h` holds on all of `E`. -/
theorem sphere_subset_spectrum (f : E → E) (hf : Continuous f) (n₀ n : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) (hi : UltimatelyInjectiveAt f n)
    (hw : ∃ y ∈ J f n₀, f (f y) ≠ y) {c : ℂ} (hc : ‖c‖ = 1) :
    c ∈ specComp f hf := by
  -- Plan: if `c ∉ σ`, `c - [f]` is surjective; take `h` from `exists_test_function`
  -- at an orbit from `orbit_data_exists`, and apply `no_solution_of_test_function`.
  sorry

/-! ## 7. The three cases and the main theorem -/

/-- Trichotomy on `J` (exhaustive). -/
lemma trichotomy_J (f : E → E) (n₀ : ℕ) :
    (∀ y ∈ J f n₀, f y = y) ∨
    ((∀ y ∈ J f n₀, f (f y) = y) ∧ ∃ y ∈ J f n₀, f y ≠ y) ∨
    (∃ y ∈ J f n₀, f (f y) ≠ y) := by
  sorry

/-- Case (i) of the theorem. -/
theorem case_identity (f : E → E) (hf : Continuous f) (n₀ n : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) (hi : UltimatelyInjectiveAt f n)
    (hne : f '' univ ≠ univ) (hid : ∀ y ∈ J f n₀, f y = y) :
    specComp f hf = ({0, 1} : Set ℂ) := by
  sorry

/-- Case (ii) of the theorem. -/
theorem case_involution (f : E → E) (hf : Continuous f) (n₀ n : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) (hi : UltimatelyInjectiveAt f n)
    (hne : f '' univ ≠ univ) (hT2 : ∀ y ∈ J f n₀, f (f y) = y)
    (hy : ∃ y ∈ J f n₀, f y ≠ y) :
    specComp f hf = ({-1, 0, 1} : Set ℂ) := by
  sorry

/-- Case (iii) of the theorem. -/
theorem case_wild (f : E → E) (hf : Continuous f) (n₀ n : ℕ)
    (hs : UltimatelySurjectiveAt f n₀) (hi : UltimatelyInjectiveAt f n)
    (hne : f '' univ ≠ univ) (hw : ∃ y ∈ J f n₀, f (f y) ≠ y) :
    specComp f hf = ({0} : Set ℂ) ∪ sphere (0 : ℂ) 1 := by
  sorry

/-- Main theorem of p. 1203, combining the three cases. -/
theorem montador_theorem (f : E → E) (hf : Continuous f)
    (hs : UltimatelySurjective f) (hi : UltimatelyInjective f)
    (hne : f '' univ ≠ univ) :
    ∃ n₀ : ℕ, ∃ n : ℕ,
      UltimatelySurjectiveAt f n₀ ∧ UltimatelyInjectiveAt f n ∧
      ((∀ y ∈ J f n₀, f y = y) → specComp f hf = ({0, 1} : Set ℂ)) ∧
      (((∀ y ∈ J f n₀, f (f y) = y) ∧ ∃ y ∈ J f n₀, f y ≠ y) →
        specComp f hf = ({-1, 0, 1} : Set ℂ)) ∧
      ((∃ y ∈ J f n₀, f (f y) ≠ y) → specComp f hf = ({0} : Set ℂ) ∪ sphere (0 : ℂ) 1) := by
  sorry

end Montador
