import Mathlib

/-!
# Formalisation plan: Montador, *Le spectre des opérateurs de composition sur C[0,1]*
# (Can. J. Math. 26 (1974), pp. 1199–1205), theorem on p. 1203

Setting: `E = [0,1]`, `f : E → E` continuous, `[f] g = g ∘ f` on `C(E, ℂ)`.

Main theorem (paper, p. 1203). Suppose `f` is ultimately surjective with data `(n₀, J)`,
ultimately injective, and `f(E) ≠ E`. Then `σ([f])` is
* `{0, 1}`                 if `f x = x` for all `x ∈ J`;
* `{0, 1, -1}`             if `f (f x) = x` on `J` and `f y ≠ y` for some `y ∈ J`;
* `{0} ∪ S¹`               if `f (f y) ≠ y` for some `y ∈ J`.

This file contains the definitions, the intermediate results, and the main statement.
Proofs are `sorry` placeholders, to be filled in. The only `axiom` is a standard fact from
interval dynamics that is not in Mathlib (Section 0). Everything else is either a Mathlib
object or a stated lemma with a proof sketch in the comments.
-/

open Set Function Filter Topology Metric
open scoped BigOperators

noncomputable section

namespace Montador

/-! ## 0. Standard input from the literature (not in Mathlib) -/

/-- **Monotone dynamics of interval homeomorphisms.** Let `φ` be a continuous bijection of
`[a,b]` (so `φ` is monotone). If `φ (φ y) ≠ y` then `y` is not an accumulation point of its own
forward orbit `{φ^k y : k ≥ 1}`.

Reason: an increasing `φ` has orbits that converge monotonically to fixed points. A decreasing
`φ` has `φ²` increasing, and the same applies to `φ²`. A limit point of an orbit is therefore a
fixed point of `φ` (or of `φ²`), which forces `φ²(y) = y`. -/
axiom interval_homeo_orbit_not_recurrent (a b : ℝ) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Icc a b)) (hφbij : BijOn φ (Icc a b) (Icc a b))
    (y : ℝ) (hy : y ∈ Icc a b) (h2 : φ (φ y) ≠ y) :
    y ∉ closure ((fun k : ℕ => φ^[k] y) '' {k : ℕ | 1 ≤ k})

/-! ## 1. Definitions -/

/-- The interval `E = [0,1]`, as a type. -/
abbrev E : Type := ↥(Icc (0:ℝ) 1)

/-- Définition 1 (ultimately surjective), with witness `n₀` and set `J`:
`fⁿ⁰⁺ᵏ(E) = fⁿ⁰(E) = J` for every `k ≥ 1`. -/
def UltSurjData (f : C(E, E)) (n₀ : ℕ) (J : Set E) : Prop :=
  (⇑f)^[n₀] '' univ = J ∧ ∀ k : ℕ, 1 ≤ k → (⇑f)^[n₀ + k] '' univ = J

/-- Ultimately surjective: some witness exists. -/
def UltSurj (f : C(E, E)) : Prop := ∃ (n₀ : ℕ) (J : Set E), UltSurjData f n₀ J

/-- Définition 2 (ultimately injective). -/
def UltInj (f : C(E, E)) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ x y : E,
    (⇑f)^[N + k] x = (⇑f)^[N + k] y → (⇑f)^[N] x = (⇑f)^[N] y

/-- The composition operator `g ↦ g ∘ φ` on `C(X, ℂ)` for compact `X`, as a bounded
operator. The norm bound is the sup-norm estimate `‖g ∘ φ‖ ≤ ‖g‖`. -/
@[irreducible] def compOpOn {X : Type*} [TopologicalSpace X] [CompactSpace X] (φ : C(X, X)) :
    C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp φ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun g => by sorry) -- TODO: ‖g.comp φ‖ ≤ 1 * ‖g‖ (sup norm)

/-- The operator `[f]` of the paper, on `C(E, ℂ)`. -/
def compOp (f : C(E, E)) : C(E, ℂ) →L[ℂ] C(E, ℂ) := compOpOn f

/-- Case predicates on `J`, for the three cases of the theorem. -/
def FixOn (f : C(E, E)) (J : Set E) : Prop := ∀ x ∈ J, f x = x
/-- `f² = id` on `J`. -/
def InvOn (f : C(E, E)) (J : Set E) : Prop := ∀ x ∈ J, f (f x) = x
/-- `f² ≠ id` at some point of `J`. -/
def NotInvOn (f : C(E, E)) (J : Set E) : Prop := ∃ y ∈ J, f (f y) ≠ y

/-- Restriction of `f` to `J`, as a continuous self-map of the subtype `J`. -/
def restrictMap (f : C(E, E)) (J : Set E) (h : MapsTo f J J) : C(J, J) where
  toFun x := ⟨f x, h x.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _

section Basic

variable {f : C(E, E)} {n₀ : ℕ} {J : Set E}

/-- `fⁿ⁰(x) ∈ J` for all `x ∈ E`. -/
lemma iter_mem_J (hJ : UltSurjData f n₀ J) (x : E) : (⇑f)^[n₀] x ∈ J := by
  rw [← hJ.1]; exact mem_image_of_mem _ (mem_univ x)

/-- `f(J) ⊆ J`. -/
lemma maps_J (hJ : UltSurjData f n₀ J) : MapsTo f J J := by
  sorry -- f(J) = f(fⁿ⁰(E)) = fⁿ⁰⁺¹(E) = J

/-! ## 2. Topology of `J`: `J` is a compact interval -/

/-- Step 1 of the proof: `J` is a nonempty compact connected subset of `E`, hence an
interval `[a,b]`. Proof: `fⁿ⁰(E)` is the continuous image of the connected compact `E`. -/
lemma J_is_Icc (hJ : UltSurjData f n₀ J) :
    ∃ a b : ℝ, a ≤ b ∧ Subtype.val '' J = Icc a b := by
  sorry

lemma J_isCompact (hJ : UltSurjData f n₀ J) : IsCompact J := by
  sorry

lemma J_compactSpace (hJ : UltSurjData f n₀ J) : CompactSpace J :=
  isCompact_iff_compactSpace.mp (J_isCompact hJ)

/-! ## 3. Restriction to `J` is a bijection (paper's Remarque) -/

/-- Ultimately surjective and ultimately injective ⇒ `f` is a bijection of `J`. -/
lemma bijOn_J (hJ : UltSurjData f n₀ J) (hI : UltInj f) : BijOn f J J := by
  sorry
  -- surj: y ∈ J = fⁿ⁰⁺¹(E) gives y = f(fⁿ⁰ x) with fⁿ⁰ x ∈ J.
  -- inj: take M ≥ max(N, n₀) with fᴹ(E) = J. If f x = f y with x, y ∈ J, write x = fᴹ u,
  --      y = fᴹ v. Then f^(M+1) u = f^(M+1) v, so fᴺ u = fᴺ v (ultimate injectivity with
  --      k = M + 1 - N ≥ 1), hence x = y.

/-- Ultimately surjective and ultimately injective ⇒ `J` is `f`-invariant with `n₀ ≥ 1`
whenever `f(E) ≠ E`. (Used to get `n₀ ≥ 1`: if `n₀ = 0` then `J = E` and `f(E) = E`.) -/
lemma n₀_pos (hJ : UltSurjData f n₀ J) (hne : Set.range (⇑f) ≠ univ) : 1 ≤ n₀ := by
  sorry

end Basic

/-! ## 4. Spectral facts for `[f]` on `C(E, ℂ)` -/

section Spectrum

variable {f : C(E, E)}

/-- `‖[f]‖ ≤ 1` (paper's Lemme 1), hence `σ([f]) ⊆ closed unit disc`. -/
lemma norm_compOp_le (f : C(E, E)) : ‖compOp f‖ ≤ 1 := by
  sorry

/-- Generic spectral bound in a complex Banach algebra: `‖T‖ ≤ 1 ⇒ σ(T) ⊆ closed unit disc`.
(Stated generically: applying `spectrum.norm_le_norm_of_mem` directly to `C(E,ℂ) →L C(E,ℂ)`
triggers a very slow instance unification in Lean/Mathlib.) -/
lemma spectrum_subset_closedBall_of_norm_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (T : A) (h : ‖T‖ ≤ 1) : spectrum ℂ T ⊆ closedBall 0 1 := by
  intro μ hμ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (spectrum.norm_le_norm_of_mem hμ).trans h

lemma spectrum_compOp_subset_closedBall (f : C(E, E)) :
    spectrum ℂ (compOp f) ⊆ closedBall 0 1 := by
  sorry
  -- Intended proof: `spectrum_subset_closedBall_of_norm_le _ (norm_compOp_le f)`.
  -- Note: in the current Mathlib, unifying the `Ring`/`NormedRing` instances on
  -- `C(E, ℂ) →L[ℂ] C(E, ℂ)` for the concrete `E` is very slow (heartbeat timeout). It works for
  -- an abstract compact `X`. Fix: state the operator lemmas for a generic compact `X` and
  -- instantiate, or use `set_option maxHeartbeats` with explicit `(A := ...)`.

/-- A nonzero eigenfunction gives an eigenvalue, hence a spectral value. -/
lemma mem_spectrum_of_eigenfunction {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, X)) {μ : ℂ} {g : C(X, ℂ)} (hg : g ≠ 0) (he : g.comp φ = μ • g) :
    μ ∈ spectrum ℂ (compOpOn φ) := by
  sorry
  -- If μ ∉ σ then μ•1 - [φ] is a unit, hence injective, but it kills g.

/-- Constants are eigenfunctions for `1`. -/
lemma one_mem_spectrum (f : C(E, E)) : (1 : ℂ) ∈ spectrum ℂ (compOp f) := by
  sorry

/-- `f(E) ≠ E` ⇒ `0 ∈ σ([f])`. Proof: `range f` is closed and misses some point `t`. Urysohn
gives `g ≠ 0` with `g = 0` on `range f`, so `g ∘ f = 0`. -/
lemma zero_mem_spectrum (hne : Set.range (⇑f) ≠ univ) : (0 : ℂ) ∈ spectrum ℂ (compOp f) := by
  sorry

/-- **Paper Part 2(b), made precise.** Let `μ ≠ 0`. If `μ ∉ σ(C_J)`, where `C_J g = g ∘ f|_J`
on `C(J, ℂ)`, then `μ ∉ σ([f])`.

Proof. Let `gJ = (μ - C_J)⁻¹ (h|_J)` and set
  `g(x) = Σ_{k<n₀} μ^{-(k+1)} h(fᵏ x) + μ^{-n₀} gJ(fⁿ⁰ x)`.
Then `μ g - g∘f = h` on `E`. The identity reduces to `μ gJ - gJ∘f = h` on `J`.
Injectivity: if `μ g = g∘f`, then `g|_J = 0` and `g(fⁿ⁰ x) = μ^{n₀} g(x)` gives `g = 0`.
Boundedness of the inverse follows from the open mapping theorem. -/
lemma not_mem_spectrum_compOp_of_not_mem_compJ (hJ : UltSurjData f n₀ J) [CompactSpace J]
    {μ : ℂ} (hμ : μ ≠ 0)
    (hnot : μ ∉ spectrum ℂ (compOpOn (restrictMap f J (maps_J hJ)))) :
    μ ∉ spectrum ℂ (compOp f) := by
  sorry

/-- The restricted operator `C_J` is an invertible isometry of `C(J, ℂ)` (its inverse is
composition with `(f|_J)⁻¹`). Hence `σ(C_J) ⊆ S¹`. This is what gives the bound in the paper's
(b) when `|μ| < 1`. -/
lemma spectrum_compJ_subset_sphere (hJ : UltSurjData f n₀ J) (hI : UltInj f) [CompactSpace J] :
    spectrum ℂ (compOpOn (restrictMap f J (maps_J hJ))) ⊆ sphere 0 1 := by
  sorry

/-- Case (i): if `f = id` on `J`, then `C_J = id` and `σ(C_J) ⊆ {1}`. -/
lemma spectrum_compJ_of_fix (hJ : UltSurjData f n₀ J) [CompactSpace J] (hFix : FixOn f J) :
    spectrum ℂ (compOpOn (restrictMap f J (maps_J hJ))) ⊆ {1} := by
  sorry

/-- Case (ii): if `f² = id` on `J`, then `C_J² = id` and `σ(C_J) ⊆ {1, -1}`
(since `(μ - C)(μ + C) = μ² - 1`). -/
lemma spectrum_compJ_of_inv (hJ : UltSurjData f n₀ J) [CompactSpace J] (hInv : InvOn f J) :
    spectrum ℂ (compOpOn (restrictMap f J (maps_J hJ))) ⊆ {1, -1} := by
  sorry

/-- Case (ii), eigenfunction. If `f² = id` on `J` and `f ≠ id` on `J`, there is a nonzero
`gJ ∈ C(J)` with `gJ ∘ f = -gJ`.

Proof. Such `f|_J` is a decreasing involution of `[a,b]`, with a unique fixed point `x₀` in the
interior. Take `ψ ≥ 0`, nonzero, continuous, with `ψ(x₀) = 0`, supported in `(x₀, b]`. Define
`gJ = ψ` on `[x₀, b]` and `gJ = -ψ ∘ f` on `[a, x₀)`. -/
lemma exists_odd_function (hJ : UltSurjData f n₀ J) [CompactSpace J] (hInv : InvOn f J)
    (hNot : ¬ FixOn f J) :
    ∃ g : C(J, ℂ), g ≠ 0 ∧ g.comp (restrictMap f J (maps_J hJ)) = -g := by
  sorry

/-- Lifting an eigenfunction from `J` to `E`: if `gJ ∘ f = μ gJ` on `J` with `μ² = 1`, then
`g(x) = μ^{n₀} gJ(fⁿ⁰ x)` is an eigenfunction on `E`.

(The paper's extension by zero on `E ∖ J` is incorrect: `f(x)` can lie in `J` for `x ∉ J`.) -/
lemma eigen_lift (hJ : UltSurjData f n₀ J) [CompactSpace J] {μ : ℂ} (hμ : μ ^ 2 = 1)
    (gJ : C(J, ℂ)) (hgJ : gJ ≠ 0) (he : gJ.comp (restrictMap f J (maps_J hJ)) = μ • gJ) :
    μ ∈ spectrum ℂ (compOp f) := by
  sorry

/-! ### Case (iii): the orbit argument

Let `y ∈ J` with `f²(y) ≠ y`, and write `y_k = fᵏ(y)`. The following lemmas give a sequence
`y_k` that is injective and isolated, and then the harmonic-series obstruction. -/

/-- The orbit of `y` is injective, since `f` is a bijection of `J` and `f²y ≠ y`. -/
lemma orbit_injective (hJ : UltSurjData f n₀ J) (hI : UltInj f) {y : E} (hy : y ∈ J)
    (h2 : f (f y) ≠ y) : Injective (fun k : ℕ => (⇑f)^[k] y) := by
  sorry
  -- Uses interval_homeo_orbit_not_recurrent (after transferring f|_J to ℝ).

/-- Each orbit point is isolated in the closure of the rest of the orbit. -/
lemma orbit_isolated (hJ : UltSurjData f n₀ J) (hI : UltInj f) {y : E} (hy : y ∈ J)
    (h2 : f (f y) ≠ y) (j : ℕ) :
    (⇑f)^[j] y ∉ closure ((fun k : ℕ => (⇑f)^[k] y) '' {k | k ≠ j}) := by
  sorry
  -- If y_j is in the closure of {y_k : k ≠ j}, then it is in the closure of {y_k : k > j}
  -- (the finitely many k < j contribute only the points themselves). Those points are
  -- f^m(y_j) for m ≥ 1, and f²(y_j) ≠ y_j since f^j is injective on J. Contradiction with
  -- interval_homeo_orbit_not_recurrent applied to y_j.

/-- **Prescribing values on an isolated sequence.** If `y` is injective, each `y_j` is isolated
in the closure of the orbit, and `v_k → 0`, then some continuous `h : E → ℂ` takes the values
`v_k` at `y_k`.

Proof. Let `S = closure (range y)`, which is closed. Define `φ(y_k) = v_k` and `φ = 0` on
`S ∖ range y`. Then `φ` is continuous on `S`, because each `y_k` is isolated in `S` and limit
points lie outside the orbit, where `v → 0`. Extend `φ` by Tietze
(`ContinuousMap.exists_restrict_eq`, valid since `ℂ` is a Tietze space). -/
lemma exists_prescribed_values {y : ℕ → E} {v : ℕ → ℂ} (hinj : Injective y)
    (hiso : ∀ j, y j ∉ closure (y '' {k | k ≠ j}))
    (hv : Tendsto v atTop (𝓝 0)) :
    ∃ h : C(E, ℂ), ∀ k, h (y k) = v k := by
  sorry

/-- **Harmonic-series obstruction (pure lemma).** Let `|μ| = 1` and suppose
`a_k = μ⁻¹ (a_{k+1} + b_k)` with `|a_k| ≤ M`. Then `Σ_{k<m} μ^{-(k+1)} b_k` is bounded in
`m`. Hence the partial sums cannot diverge. Proof: `a_0 = μ^{-m} a_m + Σ_{k<m} μ^{-(k+1)} b_k`. -/
lemma harmonic_obstruction {μ : ℂ} (hμ : ‖μ‖ = 1) (a b : ℕ → ℂ) (M : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ M) (hrec : ∀ k, a k = μ⁻¹ * (a (k + 1) + b k))
    (hdiv : ∀ B : ℝ, ∃ m, B < ‖∑ k ∈ Finset.range m, (μ⁻¹) ^ (k + 1) * b k‖) : False := by
  sorry

/-- **Case (iii) spectral lemma.** If `f² ≠ id` at some point of `J`, then every `μ` with
`|μ| = 1` lies in `σ([f])`.

Proof. Suppose `μ ∉ σ([f])`, so `μ - [f]` is surjective. Let `y_k = fᵏ(y)`, which is injective.
Pick `h` with `h(y_k) = μᵏ⁺¹/(k+1)` (`exists_prescribed_values`). Solve `μ g - g∘f = h`.
Along the orbit this gives `g(y_k) = μ⁻¹(g(y_{k+1}) + h(y_k))`. The sums
`μ^{-(k+1)} h(y_k) = 1/(k+1)` diverge, while `|g| ≤ ‖g‖`, contradicting
`harmonic_obstruction`. -/
lemma circle_mem_spectrum_of_notInv (hJ : UltSurjData f n₀ J) (hI : UltInj f)
    (hNot : NotInvOn f J) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    μ ∈ spectrum ℂ (compOp f) := by
  sorry

end Spectrum

/-! ## 5. Main theorem -/

/-- **Théorème (p. 1203).** Let `f : E → E` be continuous, ultimately surjective with data
`(n₀, J)`, and ultimately injective, with `f(E) ≠ E`. Then:
* (i)   if `f = id` on `J`, `σ([f]) = {0, 1}`;
* (ii)  if `f² = id` on `J` and `f ≠ id` on `J`, `σ([f]) = {0, 1, -1}`;
* (iii) if `f² ≠ id` at some point of `J`, `σ([f]) = {0} ∪ S¹`. -/
theorem montador_spectrum (f : C(E, E)) (n₀ : ℕ) (J : Set E) (hJ : UltSurjData f n₀ J)
    (hI : UltInj f) (hne : Set.range (⇑f) ≠ univ) :
    (FixOn f J → spectrum ℂ (compOp f) = {0, 1}) ∧
    (InvOn f J → ¬ FixOn f J → spectrum ℂ (compOp f) = {0, 1, -1}) ∧
    (NotInvOn f J → spectrum ℂ (compOp f) = {0} ∪ sphere (0 : ℂ) 1) := by
  have := J_compactSpace hJ
  refine ⟨fun hFix => ?_, fun hInv hNot => ?_, fun hNotInv => ?_⟩
  · -- (i). `⊆`: if μ ∉ {0,1}, μ ≠ 0 and μ ∈ ρ(C_J) by `spectrum_compJ_of_fix`, so μ ∉ σ([f]).
    -- `⊇`: `zero_mem_spectrum`, `one_mem_spectrum`.
    sorry
  · -- (ii). `⊆`: μ ∉ {0,±1} ⇒ μ ∈ ρ(C_J) by `spectrum_compJ_of_inv`.
    -- `⊇`: `zero_mem_spectrum`, `one_mem_spectrum`, `eigen_lift` with `exists_odd_function`.
    sorry
  · -- (iii). `⊆`: |μ| > 1 by `spectrum_compOp_subset_closedBall`. 0 < |μ| < 1 by
    -- `spectrum_compJ_subset_sphere` and `not_mem_spectrum_compOp_of_not_mem_compJ`.
    -- `⊇`: `zero_mem_spectrum`, `circle_mem_spectrum_of_notInv`.
    sorry

end Montador
