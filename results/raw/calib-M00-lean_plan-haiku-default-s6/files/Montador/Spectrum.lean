import Mathlib

/-!
# Spectrum of composition operators on C[0,1]: the case "ultimately surjective and
# ultimately injective, f(E) ≠ E" (Montador, Can. J. Math. 26 (1974), p. 1203)

This file contains the *statements* of the definitions and of the intermediate results
of the plan in `PLAN.md`. Proofs are marked `sorry` and are to be filled in.
No axioms are used: every standard fact that is needed is available in Mathlib
(Tietze extension, strict monotonicity of injective continuous maps on intervals,
spectrum basics, Neumann series).
-/

open Set Function Complex Topology

noncomputable section

namespace Montador

/-! ## 0. The setting -/

/-- The interval `E = [0,1]`. -/
abbrev E : Type := Set.Icc (0 : ℝ) 1

/-- Composition operator `g ↦ g ∘ φ` on `C(X, ℂ)` (underlying linear map). -/
def compOpLin {X : Type*} [TopologicalSpace X] (φ : C(X, X)) : C(X, ℂ) →ₗ[ℂ] C(X, ℂ) where
  toFun g := g.comp φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The composition operator `[φ] : C(X,ℂ) → C(X,ℂ)`, `[φ] g = g ∘ φ`, on the sup-norm
Banach space `C(X,ℂ)`. -/
def compOp {X : Type*} [TopologicalSpace X] [CompactSpace X] (φ : C(X, X)) :
    C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous (compOpLin φ) 1 (fun g => by sorry)

/-- `f^n(E)` (with `f^0 = id`). -/
def iterImage (f : C(E, E)) (n : ℕ) : Set E := (⇑f)^[n] '' univ

/-- `n₀` is a stabilisation index: `n₀ ≥ 1` and `f^{n₀+k}(E) = f^{n₀}(E) = J` for all `k ≥ 1`
(Définition 1 of the paper, with `J := f^{n₀}(E)`). -/
def IsStableAt (f : C(E, E)) (n₀ : ℕ) : Prop :=
  1 ≤ n₀ ∧ ∀ k : ℕ, 1 ≤ k → iterImage f (n₀ + k) = iterImage f n₀

/-- Definition 1 (ultimately surjective). -/
def UltimatelySurjective (f : C(E, E)) : Prop :=
  ∃ n₀ : ℕ, IsStableAt f n₀

/-- Definition 2 (ultimately injective): there is `n ≥ 1` such that for all `k ≥ 1` and all
`x, y`, `f^{n+k}(x) = f^{n+k}(y)` implies `f^n(x) = f^n(y)`. -/
def UltimatelyInjective (f : C(E, E)) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → ∀ x y : E,
    (⇑f)^[n + k] x = (⇑f)^[n + k] y → (⇑f)^[n] x = (⇑f)^[n] y

/-- The stable set `J = f^{n₀}(E)`. -/
abbrev stableSet (f : C(E, E)) (n₀ : ℕ) : Set E := iterImage f n₀

/-- `J` is compact and so is a `CompactSpace` (as a subtype). -/
instance stableSet_compactSpace (f : C(E, E)) (n₀ : ℕ) : CompactSpace (stableSet f n₀) := by
  sorry

/-- Restriction of `f` to an invariant set `K`, as a continuous self-map of `K`. -/
def restrictMap (f : C(E, E)) {K : Set E} (hK : MapsTo f K K) : C(K, K) where
  toFun x := ⟨f x, hK x.2⟩
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _

/-- `f` maps `J = f^{n₀}(E)` into itself. -/
lemma mapsTo_stableSet (f : C(E, E)) (n₀ : ℕ) : MapsTo f (stableSet f n₀) (stableSet f n₀) := by
  sorry

/-! ## 1. Basic facts about composition operators (paper p.1199, and standard facts) -/

section Basic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- `‖[φ]‖ ≤ 1`. (Paper p.1199, Lemme.) -/
lemma norm_compOp_le_one (φ : C(X, X)) : ‖compOp φ‖ ≤ 1 := by
  sorry

/-- The spectrum lies in the closed unit disc. (Paper p.1199, Lemme.) -/
lemma spectrum_subset_closedBall_one (φ : C(X, X)) :
    spectrum ℂ (compOp φ) ⊆ Metric.closedBall 0 1 := by
  sorry

/-- An eigenvalue of `[φ]` belongs to the spectrum. -/
lemma mem_spectrum_of_eigenvector (φ : C(X, X)) {μ : ℂ} {g : C(X, ℂ)} (hg : g ≠ 0)
    (h : compOp φ g = μ • g) : μ ∈ spectrum ℂ (compOp φ) := by
  sorry

/-- Resolvent for `|c| > 1`: a Neumann series argument (from `‖[φ]‖ ≤ 1`). -/
lemma resolvent_of_one_lt_norm (φ : C(X, X)) {c : ℂ} (h : 1 < ‖c‖) :
    c ∈ resolventSet ℂ (compOp φ) := by
  sorry

end Basic

/-- (Paper p.1203, case (a)) If `f(E) ≠ E` then `0 ∈ σ([f])`: take a nonzero continuous `g`
vanishing on the closed set `f(E)`; then `g ∘ f = 0`. -/
lemma zero_mem_spectrum_of_not_surjective (f : C(E, E)) (hfE : ¬ (⇑f '' univ = univ)) :
    (0 : ℂ) ∈ spectrum ℂ (compOp f) := by
  sorry

/-! ## 2. Structure of `J = f^{n₀}(E)` (paper p.1203: the remark; not proved in the paper) -/

section StableSet

variable {f : C(E, E)} {n₀ : ℕ}

/-- For `N ≥ n₀`, `f^N(E) = J`. -/
lemma iterImage_eq_stableSet (hst : IsStableAt f n₀) {N : ℕ} (hN : n₀ ≤ N) :
    iterImage f N = stableSet f n₀ := by
  sorry

/-- `f(J) = J`. -/
lemma image_stableSet (hst : IsStableAt f n₀) : ⇑f '' stableSet f n₀ = stableSet f n₀ := by
  sorry

/-- `J` is compact, connected and order-convex, hence a closed interval `[a,b]`
(possibly degenerate). This fills a gap of the paper: the bijection theorem, proved on
`E = [0,1]`, is applied to `J` without comment. -/
lemma stableSet_ordConnected (hst : IsStableAt f n₀) : (stableSet f n₀).OrdConnected := by
  sorry

/-- Ultimate injectivity gives injectivity of `f` on `J` (Remarque, p.1200). -/
lemma injOn_stableSet (hst : IsStableAt f n₀) (hui : UltimatelyInjective f) :
    InjOn f (stableSet f n₀) := by
  sorry

/-- Hence `f|_J` is a bijection of `J` (Remarque, p.1200). -/
lemma bijective_restrictMap (hst : IsStableAt f n₀) (hui : UltimatelyInjective f) :
    Bijective (restrictMap f (mapsTo_stableSet f n₀)) := by
  sorry

end StableSet

/-! ## 3. Reduction from `[f]` on `C(E)` to `[φ]` on `C(J)`, `φ = f|_J` (paper p.1203 (b)) -/

section Reduction

variable {f : C(E, E)} {n₀ : ℕ}

/-- If `c ≠ 0` lies in the resolvent of `[φ]` on `C(J)`, then `c` lies in the resolvent of
`[f]` on `C(E)`.
Surjectivity: `G = Σ_{k=1}^{n₀} c^{-k} h∘f^{k-1} + c^{-n₀} g₀∘f^{n₀}` solves `cG - G∘f = h`.
Injectivity: `cG = G∘f` forces `G|_J = 0` and then `G = c^{-n₀} G∘f^{n₀} = 0`.
Boundedness: `‖G‖ ≤ Σ|c|^{-k}‖h‖ + |c|^{-n₀}‖g₀‖`. -/
lemma resolvent_transfer (hst : IsStableAt f n₀) {c : ℂ} (hc0 : c ≠ 0)
    (hc : c ∈ resolventSet ℂ (compOp (restrictMap f (mapsTo_stableSet f n₀)))) :
    c ∈ resolventSet ℂ (compOp f) := by
  sorry

/-- Converse direction used to prove non-membership-of-resolvent: if `c ∈ ρ([f])` then
`g ↦ cg - [φ]g` is surjective on `C(J)` (extend `h ∈ C(J)` to `E` by Tietze, solve,
restrict to `J`). -/
lemma surjective_restriction (hst : IsStableAt f n₀) {c : ℂ}
    (hc : c ∈ resolventSet ℂ (compOp f)) :
    Surjective (fun g : C(stableSet f n₀, ℂ) =>
      c • g - compOp (restrictMap f (mapsTo_stableSet f n₀)) g) := by
  sorry

/-- Eigenvectors on `J` give eigenvectors on `E`:
if `g ∘ φ = c g` on `J` with `c ≠ 0`, then `G := c^{-n₀} · g∘f^{n₀}` satisfies `G∘f = c G`. -/
lemma eigen_transfer (hst : IsStableAt f n₀) {c : ℂ} (hc0 : c ≠ 0)
    {g : C(stableSet f n₀, ℂ)} (hg : g ≠ 0)
    (hgc : compOp (restrictMap f (mapsTo_stableSet f n₀)) g = c • g) :
    ∃ G : C(E, ℂ), G ≠ 0 ∧ compOp f G = c • G := by
  sorry

end Reduction

/-! ## 4. Facts about bijections of a compact interval (paper p.1202, bijection theorem) -/

section Bijections

variable {K : Set E} [CompactSpace K]

/-- For a bijective self-map `φ` of a compact space, `[φ]` is invertible with inverse `[φ⁻¹]`
and is an isometry, so `c ∈ ρ([φ])` whenever `c ≠ 0` and `‖c‖ ≠ 1`.
(Paper p.1203 (b) for `0<|c|<1`; the `|c| = 1` cases are said to be "analogous".) -/
lemma resolvent_of_ne_unit_circle (φ : C(K, K)) (hφ : Bijective φ) {c : ℂ} (hc0 : c ≠ 0)
    (hc : ‖c‖ ≠ 1) : c ∈ resolventSet ℂ (compOp φ) := by
  sorry

/-- If `φ ∘ φ = id` then `c ∈ ρ([φ])` whenever `c² ≠ 1`, with inverse `(c²-1)⁻¹(c + [φ])`.
(Paper p.1202, case (ii).) -/
lemma resolvent_of_sq_ne_one (φ : C(K, K)) (hinv : ∀ x, φ (φ x) = x) {c : ℂ}
    (hc : c ^ 2 ≠ 1) : c ∈ resolventSet ℂ (compOp φ) := by
  sorry

/-- If `φ = id` then `c ∈ ρ([φ])` for `c ≠ 1` (inverse `(c-1)⁻¹ · id`).
Needed for case (i) with `|c| = 1`. -/
lemma resolvent_of_identity (φ : C(K, K)) (hid : ∀ x, φ x = x) {c : ℂ} (hc : c ≠ 1) :
    c ∈ resolventSet ℂ (compOp φ) := by
  sorry

/-- A continuous injective map of a compact order-connected set is strictly monotone. -/
lemma strictMono_or_strictAnti_of_bijective (hKo : K.OrdConnected) (φ : C(K, K))
    (hφ : Bijective φ) : StrictMono φ ∨ StrictAnti φ := by
  sorry

/-- Case (ii) of the bijection theorem: if `φ² = id` and `φ ≠ id` then `[φ]` has eigenvalue `-1`.
Explicit eigenfunction (paper p.1202, construction, made explicit): with `x₀` the unique fixed
point of the decreasing map `φ`,
`g(x) = x - x₀` for `x ≥ x₀` and `g(x) = x₀ - φ(x)` for `x < x₀`; then `g∘φ = -g`. -/
lemma eigen_neg_one_of_involution (hKo : K.OrdConnected) (φ : C(K, K)) (hφ : Bijective φ)
    (hinv : ∀ x, φ (φ x) = x) (hne : ∃ y, φ y ≠ y) :
    ∃ g : C(K, ℂ), g ≠ 0 ∧ compOp φ g = (-1 : ℂ) • g := by
  sorry

/-- Case (iii) of the bijection theorem: if `φ²(y₀) ≠ y₀` for some `y₀`, then for every
`c` with `‖c‖ = 1`, the operator `g ↦ cg - [φ]g` is NOT surjective on `C(K)`.

Proof (paper p.1202, corrected): let `y_n = φ^n(y₀)`. The points `y_n` are pairwise distinct
(strict monotonicity of the orbit of `φ` or `φ²`, and the periodicity argument for the odd
points). Choose `h` continuous with `h(y_{n}) = c_n`, where
* increasing `φ`: `c_n = c^{n+1}/(n+1)`;
* decreasing `φ`: `c_{2n} = c^{2n+1}/(n+1)` and `c_{2n+1} = 0`.
If `c g - g∘φ = h` then `c^{-m} g(y_m)` telescopes to `g(y₀) - Σ c_n c^{-n-1}` (resp.
`c^{-2m} g(y_{2m}) = g(y₀) - Σ_{n<m} c^{-2n-1} c_n`), whose partial sums diverge
(harmonic series) while `|g| ≤ ‖g‖`: contradiction. -/
lemma not_surjective_of_orbit (hKo : K.OrdConnected) (φ : C(K, K)) (hφ : Bijective φ)
    (hne : ∃ y, φ (φ y) ≠ y) {c : ℂ} (hc : ‖c‖ = 1) :
    ¬ Surjective (fun g : C(K, ℂ) => c • g - compOp φ g) := by
  sorry

end Bijections

/-! ## 5. The main theorem (paper p.1203) -/

/-- **Theorem (p.1203).** Let `f : E → E` be continuous, ultimately surjective and ultimately
injective, with `f(E) ≠ E`, and let `n₀` be a stabilisation index, `J = f^{n₀}(E)`.
Then:
1. if `f(x) = x` on `J`, then `σ([f]) = {1, 0}`;
2. if `f² = id` on `J` and `f(y) ≠ y` for some `y ∈ J`, then `σ([f]) = {1, -1, 0}`;
3. if `f²(y) ≠ y` for some `y ∈ J`, then `σ([f]) = {0} ∪ S¹`.
The three hypotheses are exhaustive: `f = id` on `J`, or `f² = id` on `J` with `f ≠ id`
somewhere on `J`, or `f² ≠ id` somewhere on `J`. -/
theorem spectrum_ultimately_surjective_and_injective (f : C(E, E)) (n₀ : ℕ)
    (hst : IsStableAt f n₀) (hui : UltimatelyInjective f) (hfE : ¬ (⇑f '' univ = univ)) :
    ((∀ x ∈ stableSet f n₀, f x = x) →
        spectrum ℂ (compOp f) = ({1, 0} : Set ℂ)) ∧
    ((∀ x ∈ stableSet f n₀, f (f x) = x) → (∃ y ∈ stableSet f n₀, f y ≠ y) →
        spectrum ℂ (compOp f) = ({1, -1, 0} : Set ℂ)) ∧
    ((∃ y ∈ stableSet f n₀, f (f y) ≠ y) →
        spectrum ℂ (compOp f) = ({0} ∪ Metric.sphere (0 : ℂ) 1)) := by
  sorry

end Montador
