import Mathlib

/-!
# Spectrum of composition operators on `C[0,1]` (Montador, Can. J. Math. 1974, p. 1203)

Formalisation skeleton. Statements are complete; proofs are `sorry` unless marked `proved`.
No `axiom`s are used: every fact needed here is either in Mathlib or proved in this file.
See `PLAN.md` for the proof strategy and the dependency graph.

Notation of the paper:
* `E = [0,1]`, `C(E) = C(E, ℂ)` with the sup norm.
* `[f] g = g ∘ f`.
* `f^n(E)` is the image of `E` under the `n`-th iterate (`f^0 = id`).
* `J = f^{n₀}(E)` is the eventual image.
-/

open Set Metric Function
open scoped ContinuousMap

noncomputable section

namespace Montador

/-- The unit interval `E = [0,1]` as a type. -/
abbrev E : Type := ↥(unitInterval)

/-! ## Definitions -/

/-- The composition operator `[φ] : g ↦ g ∘ φ` on `C(X, ℂ)` (sup norm). -/
def compOpGen {X : Type*} [TopologicalSpace X] [CompactSpace X] (φ : C(X, X)) :
    C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp φ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun g => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg g)).2 fun x =>
        ContinuousMap.norm_coe_le_norm g (φ x))

/-- The iterate image `f^n(E)`; `iterImage f 0 = E`. -/
def iterImage (f : E → E) (n : ℕ) : Set E := Set.range (f^[n])

/-- Definition 1 (ultimately surjective): there are `n₀ ≥ 1` and `J` with
`f^{n₀+k}(E) = f^{n₀}(E) = J` for all `k ≥ 1`. -/
def UltSurj (f : E → E) : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ J : Set E, iterImage f n₀ = J ∧
    ∀ k : ℕ, 1 ≤ k → iterImage f (n₀ + k) = J

/-- Definition 2 (ultimately injective): there is `n ≥ 1` such that for all `k ≥ 1`,
`f^{n+k}(x) = f^{n+k}(y)` implies `f^n(x) = f^n(y)`. -/
def UltInj (f : E → E) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → ∀ x y : E,
    f^[n + k] x = f^[n + k] y → f^[n] x = f^[n] y

/-- The eventual image `J := ⋂ₙ f^n(E)`. Under `UltSurj` this equals `f^{n₀}(E)`. -/
def eventualImage (f : E → E) : Set E := ⋂ n : ℕ, iterImage f n

/-- Restriction of a self-map of `E` to an invariant set `J`, as a self-map of the subtype. -/
def restrictMap (f : C(E, E)) (J : Set E) (hJ : ∀ x ∈ J, f x ∈ J) : C(J, J) where
  toFun x := ⟨f x, hJ x x.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Explicit lift of a solution on `J` to `E` (the formula in the paper's part (b),
written with `λ⁻¹` so that it makes sense for every `λ ≠ 0`). -/
def liftFormula (f : C(E, E)) (J : Set E) (N : ℕ) (hN : ∀ x : E, f^[N] x ∈ J)
    (lam : ℂ) (h : C(E, ℂ)) (g0 : C(J, ℂ)) : E → ℂ :=
  fun x => (∑ i ∈ Finset.range N, (lam⁻¹) ^ (i + 1) * h (f^[i] x))
    + (lam⁻¹) ^ N * g0 ⟨f^[N] x, hN x⟩

/-! ## Basic facts about iterates and the eventual image -/

/-- proved: the iterate images decrease. -/
lemma iterImage_succ_subset (f : E → E) (n : ℕ) : iterImage f (n + 1) ⊆ iterImage f n := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, (Function.iterate_succ_apply f n x).symm⟩

/-- `J` is the stable value of the iterate images. -/
lemma eventualImage_eq_iterImage (f : C(E, E)) (hS : UltSurj f) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ eventualImage f = iterImage f n₀ := by
  sorry

/-- `J` is closed (hence compact). -/
lemma isClosed_eventualImage (f : C(E, E)) (hS : UltSurj f) :
    IsClosed (eventualImage f) := by
  sorry

/-- `f` maps `J` into `J`. -/
lemma mapsTo_eventualImage (f : C(E, E)) (hS : UltSurj f) :
    ∀ x ∈ eventualImage f, f x ∈ eventualImage f := by
  sorry

/-- `f` maps `J` onto `J`. -/
lemma surjOn_eventualImage (f : C(E, E)) (hS : UltSurj f) :
    ∀ x ∈ eventualImage f, ∃ y ∈ eventualImage f, f y = x := by
  sorry

/-- Remark of the paper: an ultimately surjective and ultimately injective map is injective on `J`. -/
lemma injOn_eventualImage (f : C(E, E)) (hS : UltSurj f) (hI : UltInj f) :
    InjOn f (eventualImage f) := by
  sorry

/-- `f^{n₀}` sends all of `E` into `J`. -/
lemma exists_mapsTo_eventualImage (f : C(E, E)) (hS : UltSurj f) :
    ∃ N : ℕ, ∀ x : E, f^[N] x ∈ eventualImage f := by
  sorry

/-- `J` is an interval `[a,b]` (continuous image of the connected set `E`). -/
lemma eventualImage_isInterval (f : C(E, E)) (hS : UltSurj f) :
    ∃ a b : ℝ, (fun x : E => (x : ℝ)) '' eventualImage f = Icc a b := by
  sorry

/-! ## Operator-theoretic facts -/

/-- `‖[φ]‖ ≤ 1` (the upper half of the paper's Lemma `σ([f]) ⊆ D`). -/
lemma norm_compOpGen_le {X : Type*} [TopologicalSpace X] [CompactSpace X] (φ : C(X, X)) :
    ‖compOpGen φ‖ ≤ 1 := by
  sorry

/-- The spectrum lies in the closed unit disc. -/
lemma spectrum_compOpGen_subset_closedBall {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, X)) : spectrum ℂ (compOpGen φ) ⊆ closedBall (0 : ℂ) 1 := by
  sorry

/-- The constant function is an eigenfunction for `1`. -/
lemma one_mem_spectrum_compOpGen {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (φ : C(X, X)) : (1 : ℂ) ∈ spectrum ℂ (compOpGen φ) := by
  sorry

/-- If `f(E) ≠ E`, then `0` is an eigenvalue: a bump function supported off `f(E)` is killed. -/
lemma zero_mem_spectrum_of_range_ne_univ (f : C(E, E)) (hne : Set.range f ≠ univ) :
    (0 : ℂ) ∈ spectrum ℂ (compOpGen f) := by
  sorry

/-- A homeomorphism gives an invertible composition operator, with inverse `[φ⁻¹]`. -/
lemma isUnit_compOpGen_of_homeomorph {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : X ≃ₜ X) : IsUnit (compOpGen φ.toContinuousMap) := by
  sorry

/-- Spectrum of a homeomorphism's composition operator is in the unit circle (Neumann series
for `|λ| < 1`, invertibility for `λ = 0`, norm bound for `|λ| > 1`). -/
lemma spectrum_compOpGen_homeomorph_subset_sphere {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (φ : X ≃ₜ X) :
    spectrum ℂ (compOpGen φ.toContinuousMap) ⊆ sphere (0 : ℂ) 1 := by
  sorry

/-- Conjugation invariance: spectra are unchanged under a homeomorphism of the underlying space. -/
lemma spectrum_compOpGen_conj {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ψ : X ≃ₜ Y) (φ : C(X, X)) :
    spectrum ℂ (compOpGen φ) =
      spectrum ℂ (compOpGen (ContinuousMap.comp (ψ.toContinuousMap)
        (φ.comp ψ.symm.toContinuousMap))) := by
  sorry

/-! ## Reduction from `E` to the eventual image `J` -/

section Reduction

variable (f : C(E, E)) (J : Set E) (N : ℕ) [CompactSpace J]

/-- Restriction `g ↦ g|_J` is surjective (Tietze extension). -/
lemma restrict_surjective (hJc : IsClosed J) :
    Function.Surjective (fun g : C(E, ℂ) => ContinuousMap.restrict J g) := by
  sorry

/-- Naturality: restriction intertwines `[f]` on `E` with `[f|_J]` on `J`. -/
lemma restrict_compOpGen (hJ : ∀ x ∈ J, f x ∈ J) (g : C(E, ℂ)) :
    compOpGen (restrictMap f J hJ) (ContinuousMap.restrict J g) =
      ContinuousMap.restrict J (compOpGen f g) := by
  sorry

/-- Lifting: for `λ ≠ 0`, a solution `g₀` of `(λ - [f|_J]) g₀ = h|_J` extends to a solution
of `(λ - [f]) g = h` on `E`, given by `liftFormula`. -/
lemma lift_solves (hJ : ∀ x ∈ J, f x ∈ J) (hN : ∀ x : E, f^[N] x ∈ J)
    (lam : ℂ) (hlam : lam ≠ 0) (h : C(E, ℂ)) (g0 : C(J, ℂ))
    (hg0 : lam • g0 - compOpGen (restrictMap f J hJ) g0 =
      ContinuousMap.restrict J h) :
    ∃ g : C(E, ℂ), lam • g - compOpGen f g = h := by
  sorry

/-- Injectivity: if `g` solves `(λ - [f]) g = 0` and vanishes on `J`, then `g = 0` (`λ ≠ 0`). -/
lemma eq_zero_of_restrict_eq_zero (hN : ∀ x : E, f^[N] x ∈ J) (lam : ℂ) (hlam : lam ≠ 0)
    (g : C(E, ℂ)) (hg : lam • g - compOpGen f g = 0)
    (hz : ContinuousMap.restrict J g = 0) : g = 0 := by
  sorry

/-- Main reduction: for `λ ≠ 0`, `λ ∈ σ([f])` iff `λ ∈ σ([f|_J])` on `C(J)`.
This is the step that gives `σ([f]) = {0} ∪ σ([f|_J])` on the nose. -/
lemma mem_spectrum_iff_mem_spectrum_restrict (hJc : IsClosed J)
    (hJ : ∀ x ∈ J, f x ∈ J) (hN : ∀ x : E, f^[N] x ∈ J) (hbij : BijOn f J J)
    (lam : ℂ) (hlam : lam ≠ 0) :
    lam ∈ spectrum ℂ (compOpGen f) ↔ lam ∈ spectrum ℂ (compOpGen (restrictMap f J hJ)) := by
  sorry

end Reduction

/-! ## Bijective case (paper's Lemma/Theorem on p. 1202) -/

/-- A continuous bijection of `[0,1]` is strictly monotone. -/
lemma strictMono_or_strictAnti_of_bijective (φ : C(E, E)) (hφ : Bijective φ) :
    StrictMono φ ∨ StrictAnti φ := by
  sorry

/-- Key new lemma (replaces the paper's sketchy argument for case (iii)).
If `φ` is a bijection of `E` and `φ²(y) ≠ y` for some `y`, then every `λ` with `|λ| = 1`
is in the spectrum of `[φ]`.

Proof idea: the orbit `y_j = φʲ(y)` is injective (otherwise `φ²(y) = y`, by monotonicity of `φ²`),
and each orbit point is isolated in the closure of the orbit. Choose `h ∈ C(E)` with
`h(y_j) = λʲ/(j+1)` and `h = 0` on the other limit points (Tietze). If `(λ - [φ]) g = h`, then
`g(y₀) = λ⁻ᵐ g(y_m) + λ⁻¹ H_m` with `H_m = ∑_{j<m} 1/(j+1)`, so `|g(y₀)| ≥ H_m - ‖g‖`
for all `m`, a contradiction. -/
lemma sphere_subset_spectrum_of_orbit (φ : C(E, E)) (hφ : Bijective φ) {y : E}
    (hy : φ (φ y) ≠ y) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    lam ∈ spectrum ℂ (compOpGen φ) := by
  sorry

/-- Case (i) of the bijective theorem: `φ = id` gives spectrum `{1}`. -/
lemma spectrum_bijective_case_id (φ : C(E, E)) (hφ : Bijective φ) (hid : ∀ x, φ x = x) :
    spectrum ℂ (compOpGen φ) = {1} := by
  sorry

/-- Case (ii): `φ² = id`, `φ ≠ id` (so `φ` is decreasing) gives spectrum `{1, -1}`.
Eigenfunction for `-1`: `g(x) = x - x₀` on `[x₀,1]`, `g(x) = x₀ - φ(x)` on `[0,x₀)`,
where `x₀` is the unique fixed point. -/
lemma spectrum_bijective_case_involution (φ : C(E, E)) (hφ : Bijective φ)
    (hinv : ∀ x, φ (φ x) = x) (hne : ∃ y, φ y ≠ y) :
    spectrum ℂ (compOpGen φ) = {-1, 1} := by
  sorry

/-- Case (iii): `φ²(y) ≠ y` for some `y` gives spectrum the whole circle. -/
lemma spectrum_bijective_case_generic (φ : C(E, E)) (hφ : Bijective φ)
    (hgen : ∃ y, φ (φ y) ≠ y) :
    spectrum ℂ (compOpGen φ) = sphere (0 : ℂ) 1 := by
  sorry

/-! ## Main theorem (paper, p. 1203) -/

/-- Theorem (p. 1203). Let `f : E → E` be continuous, ultimately surjective and ultimately
injective, with `f(E) ≠ E`. Let `J` be the eventual image. Then
(i)   `σ([f]) = {1, 0}` if `f(x) = x` for all `x ∈ J`;
(ii)  `σ([f]) = {1, -1, 0}` if `f²(x) = x` on `J` and `f(y) ≠ y` for some `y ∈ J`;
(iii) `σ([f]) = {0} ∪ S¹` if `f²(y) ≠ y` for some `y ∈ J`. -/
theorem main_theorem (f : C(E, E)) (hS : UltSurj f) (hI : UltInj f)
    (hne : Set.range f ≠ univ) :
    ((∀ x ∈ eventualImage f, f x = x) →
        spectrum ℂ (compOpGen f) = {0, 1}) ∧
    ((∀ x ∈ eventualImage f, f (f x) = x) → (∃ y ∈ eventualImage f, f y ≠ y) →
        spectrum ℂ (compOpGen f) = {-1, 0, 1}) ∧
    ((∃ y ∈ eventualImage f, f (f y) ≠ y) →
        spectrum ℂ (compOpGen f) = insert 0 (sphere (0 : ℂ) 1)) := by
  sorry

end Montador
