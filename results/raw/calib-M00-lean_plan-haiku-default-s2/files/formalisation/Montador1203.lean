import Mathlib

/-!
# Montador's spectrum theorem (Can. J. Math. 26 (1974), p. 1203)

Setting: `E = [0,1]`, `C(E) = C(E, ℂ)` with the sup norm, `[f] g = g ∘ f`.

Theorem (p. 1203). Let `f : E → E` be continuous, ultimately surjective and
ultimately injective, with `f(E) ≠ E`. Let `J = ⋂ₙ fⁿ(E)` (the stable image).
Then `σ([f])` is
  (i)   `{1, 0}`        if `f x = x` for all `x ∈ J`;
  (ii)  `{1, -1, 0}`    if `f² x = x` for all `x ∈ J` and `f y ≠ y` for some `y ∈ J`;
  (iii) `{0} ∪ S¹`      if `f² y ≠ y` for some `y ∈ J`.

Status: definitions and statements are checked by Lean. Proven here: the
elementary lemmas marked `PROVED`. Everything else is `sorry`, with the planned
proof recorded in the docstring. No axioms are used; every standard fact needed
(Tietze extension, open mapping theorem, Urysohn-type constructions, monotonicity
of injective continuous maps on intervals) is available in Mathlib.
-/

open Set Function Metric
open scoped ContinuousMap

namespace Montador

/-- The interval `E = [0,1]`. -/
abbrev E := unitInterval

/-! ## 1. Definitions -/

/-- Ultimately surjective (paper, Définition 1): there are a positive integer `n₀` and a set
`J` with `fⁿ⁰⁺ᵏ(E) = fⁿ⁰(E) = J` for every `k`. -/
def UltimatelySurjective (f : C(E, E)) : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ J : Set E,
    (∀ k : ℕ, range ((⇑f)^[n₀ + k]) = J) ∧ range ((⇑f)^[n₀]) = J

/-- Ultimately injective (paper, Définition 2): there is `n` such that for all `k` and all
`x, y`, `fⁿ⁺ᵏ x = fⁿ⁺ᵏ y` implies `fⁿ x = fⁿ y`. (The paper says "positive `k`"; `k = 0` is
trivially harmless, so we quantify over all `k : ℕ`.) -/
def UltimatelyInjective (f : C(E, E)) : Prop :=
  ∃ n : ℕ, ∀ k : ℕ, ∀ x y : E, (⇑f)^[n + k] x = (⇑f)^[n + k] y → (⇑f)^[n] x = (⇑f)^[n] y

/-- The stable image `J = ⋂ₙ fⁿ(E)`. Under `UltimatelySurjective` this is the eventual value
of `fⁿ(E)`; the sequence `fⁿ(E)` is decreasing since `f(E) ⊆ E`. -/
def stableImage (f : C(E, E)) : Set E := ⋂ n : ℕ, range ((⇑f)^[n])

/-- The composition operator `[f] : C(E,ℂ) → C(E,ℂ)`, `g ↦ g ∘ f`, as a bounded linear map.
PROVED (boundedness with norm `≤ 1`). -/
noncomputable def compOp (f : C(E, E)) : C(E, ℂ) →L[ℂ] C(E, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp f
      map_add' := fun g h => by ext x; simp
      map_smul' := fun c g => by ext x; simp }
    1
    (fun g => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x =>
        ContinuousMap.norm_coe_le_norm g (f x))

/-- Restriction of `f` to an invariant set, as a continuous self-map of the subtype. -/
def restrictMap (f : C(E, E)) (J : Set E) (hJ : MapsTo f J J) : C(J, J) :=
  ⟨fun x => ⟨f x, hJ x.2⟩, (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- The operator `T_J g = g ∘ f` on `C(J, ℂ)` (the restriction of `[f]` to `J`).
Needs `CompactSpace J`, which holds for `J = stableImage f` (see `stableImage_compactSpace`). -/
noncomputable def compOpOn (f : C(E, E)) (J : Set E) [CompactSpace J] (hJ : MapsTo f J J) :
    C(J, ℂ) →L[ℂ] C(J, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp (restrictMap f J hJ)
      map_add' := fun g h => by ext x; simp
      map_smul' := fun c g => by ext x; simp }
    1
    (fun g => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x =>
        ContinuousMap.norm_coe_le_norm g _)

/-! ## 2. Elementary facts about the stable image -/

/-- `J = stableImage f` is compact (a closed subset of `E`). -/
instance stableImage_compactSpace (f : C(E, E)) : CompactSpace (stableImage f) := by
  sorry -- PLAN: `isClosed_iInter` of `isCompact_range`, then `isCompact_iff_compactSpace`.

/-- `f` maps `J` into `J`, with no hypothesis (the decreasing-sequence argument). -/
theorem stableImage_mapsTo (f : C(E, E)) : MapsTo f (stableImage f) (stableImage f) := by
  sorry -- PLAN: `f '' (⋂ Aₙ) ⊆ ⋂ f '' Aₙ = ⋂ A_{n+1} ⊆ ⋂ Aₙ`, using `f '' range gⁿ = range gⁿ⁺¹`.

/-- Under ultimate surjectivity, `fⁿ(E) = J` for all large `n`. -/
theorem range_iterate_eq_stable (f : C(E, E)) (hS : UltimatelySurjective f) :
    ∃ n₀ : ℕ, ∀ m : ℕ, n₀ ≤ m → range ((⇑f)^[m]) = stableImage f := by
  sorry -- PLAN: take `n₀` from the definition; the sequence is decreasing and eventually constant.

/-- Under ultimate surjectivity, `f` maps `J` onto `J`. -/
theorem image_stableImage (f : C(E, E)) (hS : UltimatelySurjective f) :
    (⇑f) '' stableImage f = stableImage f := by
  sorry -- PLAN: `f '' fⁿ(E) = fⁿ⁺¹(E)`, and both equal `J` for `n ≥ n₀`.

/-- Under ultimate surjectivity, `J` is connected (image of the connected space `E`). -/
theorem isConnected_stableImage (f : C(E, E)) (hS : UltimatelySurjective f) :
    IsConnected (stableImage f) := by
  sorry -- PLAN: `J = range fⁿ⁰` and `isConnected_range`.

/-- Remark after Définition 2: ultimate surjectivity and injectivity give a bijection of `J`.
Proof: if `f x = f y` with `x = fᵐ a`, `y = fᵐ b`, `m = n + n₀`, apply ultimate injectivity. -/
theorem injOn_stableImage (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) : InjOn (⇑f) (stableImage f) := by
  sorry

/-! ## 3. Spectral tools -/

/-- PROVED. An eigenvector gives a spectral point. -/
theorem mem_spectrum_of_eigen (f : C(E, E)) {μ : ℂ} {g : C(E, ℂ)} (hg : g ≠ 0)
    (he : compOp f g = μ • g) : μ ∈ spectrum ℂ (compOp f) := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h0 : (algebraMap ℂ (C(E, ℂ) →L[ℂ] C(E, ℂ)) μ - compOp f) g = 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [he]
  have h0' : (↑u : C(E, ℂ) →L[ℂ] C(E, ℂ)) g = 0 := by rw [hu]; exact h0
  have h1 : (↑u⁻¹ * ↑u : C(E, ℂ) →L[ℂ] C(E, ℂ)) = 1 := u.inv_mul
  apply hg
  calc g = (↑u⁻¹ * ↑u : C(E, ℂ) →L[ℂ] C(E, ℂ)) g := by rw [h1]; rfl
    _ = (↑u⁻¹ : C(E, ℂ) →L[ℂ] C(E, ℂ)) ((↑u : C(E, ℂ) →L[ℂ] C(E, ℂ)) g) := rfl
    _ = 0 := by rw [h0']; exact map_zero _

/-- `1` is always in the spectrum (the constant function `1` is an eigenvector).
PROVED. -/
theorem one_mem_spectrum (f : C(E, E)) : (1 : ℂ) ∈ spectrum ℂ (compOp f) := by
  refine mem_spectrum_of_eigen f (μ := 1) (g := 1) one_ne_zero ?_
  ext x
  simp [compOp]

/-- `0` is in the spectrum when `f(E) ≠ E`: a nonzero `g` vanishing on `f(E)` is killed by `[f]`.
PLAN: pick `p ∉ f(E)` (closed) and `g(x) = dist(x, f(E))`; then `g ≠ 0` and `g ∘ f = 0`. -/
theorem zero_mem_spectrum (f : C(E, E)) (hne : range f ≠ univ) :
    (0 : ℂ) ∈ spectrum ℂ (compOp f) := by
  sorry

/-- Spectral points of `T_J` that are nonzero are spectral points of `[f]` once the
restriction is invertible: for `z ≠ 0`, `z ∉ σ(T_J)` implies `z ∉ σ([f])`.
PLAN:
* Surjectivity: given `h`, solve `(z - T_J) g₀ = h|J` and set
  `g(x) = ∑_{j<N} z^{-j-1} h(fʲ x) + z^{-N} g₀(fᴺ x)`, `N = n₀`. Check: `z g - g∘f = h`.
* Injectivity: `z g = g ∘ f` gives `g ∘ fᴺ = zᴺ g`; on `J` this makes `g|J` an eigenvector of
  `T_J` for `z`, hence `g|J = 0`; then `zᴺ g = g ∘ fᴺ = 0`, so `g = 0`.
* Open mapping theorem gives a bounded inverse. -/
theorem not_mem_spectrum_of_restricted (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) {z : ℂ} (hz : z ≠ 0)
    (hnot : z ∉ spectrum ℂ (compOpOn f (stableImage f) (stableImage_mapsTo f))) :
    z ∉ spectrum ℂ (compOp f) := by
  sorry

/-- Eigenvalues of `T_J` are eigenvalues of `[f]`: if `g₀ ∘ f = μ g₀` on `J`, then
`g = g₀ ∘ fᴺ` satisfies `g ∘ f = μ g` on all of `E`, and `g ≠ 0` since `fᴺ(E) = J`.
PLAN: `g ∘ f (x) = g₀ (f (fᴺ x)) = μ g₀ (fᴺ x)`, using `fᴺ x ∈ J`. -/
theorem mem_spectrum_of_restricted_eigen (f : C(E, E)) (hS : UltimatelySurjective f)
    {μ : ℂ} {g₀ : C(stableImage f, ℂ)} (hg₀ : g₀ ≠ 0)
    (he : compOpOn f (stableImage f) (stableImage_mapsTo f) g₀ = μ • g₀) :
    μ ∈ spectrum ℂ (compOp f) := by
  sorry

/-- The spectrum of an invertible isometry lies in the unit circle. (`T_J` is invertible
with `‖T_J‖ = ‖T_J⁻¹‖ = 1` when `f|J` is bijective.) -/
theorem spectrum_restricted_subset_circle (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) :
    spectrum ℂ (compOpOn f (stableImage f) (stableImage_mapsTo f)) ⊆ sphere (0 : ℂ) 1 := by
  sorry

/-! ## 4. The three cases -/

/-- Case (i): `f = id` on `J`. Then `T_J = 1`, so `σ(T_J) = {1}`, and `σ([f]) = {0, 1}`. -/
theorem case_i (f : C(E, E)) (hS : UltimatelySurjective f) (hI : UltimatelyInjective f)
    (hne : range f ≠ univ) (hid : ∀ x ∈ stableImage f, f x = x) :
    spectrum ℂ (compOp f) = {0, 1} := by
  sorry

/-- Case (ii): `f² = id` on `J` and `f y ≠ y` for some `y ∈ J`. Then `T_J² = 1`, so
`σ(T_J) ⊆ {±1}`, and `-1` is an eigenvalue of `T_J`.
PLAN for `-1`: pick `y` with `f y ≠ y` and `φ : J → ℝ` with `φ y = 1`, `φ (f y) = 0`
(Urysohn). Then `g₀ = φ - φ ∘ f` satisfies `g₀ ∘ f = -g₀` (since `f² = id`) and `g₀ y = 1`. -/
theorem case_ii (f : C(E, E)) (hS : UltimatelySurjective f) (hI : UltimatelyInjective f)
    (hne : range f ≠ univ) (hinv : ∀ x ∈ stableImage f, f (f x) = x)
    (hmove : ∃ y ∈ stableImage f, f y ≠ y) :
    spectrum ℂ (compOp f) = {0, 1, -1} := by
  sorry

/-! ### Case (iii): the orbit argument (replaces the paper's sketch) -/

/-- Monotonicity: `f|J` is continuous and injective on the interval `J`, hence strictly
monotone (Mathlib `Continuous.strictMono_of_inj` after identifying `J` with an interval). -/
theorem strictMono_or_strictAnti_on_stableImage (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) :
    StrictMonoOn (⇑f) (stableImage f) ∨ StrictAntiOn (⇑f) (stableImage f) := by
  sorry

/-- If `y ∈ J` and `f^k y = y` for some `k ≥ 1`, then `f² y = y`.
PLAN: `g = f²` is monotone on `J`; an orbit of a monotone map that returns to its start is
constant. -/
theorem periodic_implies_sq_fixed (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) {y : E} (hy : y ∈ stableImage f) {k : ℕ} (hk : 0 < k)
    (hper : (⇑f)^[k] y = y) : f (f y) = y := by
  sorry

/-- If `f² y ≠ y` for some `y ∈ J`, the forward orbit of `y` is injective.
PLAN: `f^a y = f^b y` (a<b) gives `y = f^{b-a} y` by injectivity of `fᵃ` on `J`,
then apply `periodic_implies_sq_fixed`. -/
theorem orbit_injective (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) {y : E} (hy : y ∈ stableImage f) (hsq : f (f y) ≠ y) :
    Injective (fun n : ℕ => (⇑f)^[n] y) := by
  sorry

/-- Accumulation points of the orbit of `y` are `f²`-fixed.
PLAN: `g = f²` is monotone on `J`, and `f² y ≠ y`, so the sequence `g^m y` is strictly monotone
and converges to a `g`-fixed point `p₀`. The odd terms `f (g^m y)` converge to `f p₀`, which is
also `f²`-fixed. Hence the only accumulation points are `p₀` and `f p₀`. -/
theorem orbit_derivedSet (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) {y : E} (hy : y ∈ stableImage f) (hsq : f (f y) ≠ y) :
    ∀ p ∈ derivedSet (range fun n : ℕ => (⇑f)^[n] y), f (f p) = p := by
  sorry

/-- No orbit point is `f²`-fixed: if `f²(fⁿ y) = fⁿ y` then `fⁿ (f² y) = fⁿ y`, so `f² y = y`
by injectivity of `fⁿ` on `J`. Hence orbit points are not accumulation points. -/
theorem orbit_sq_ne (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) {y : E} (hy : y ∈ stableImage f) (hsq : f (f y) ≠ y) (n : ℕ) :
    f (f ((⇑f)^[n] y)) ≠ (⇑f)^[n] y := by
  sorry

/-- Continuous function with prescribed values on the orbit: for `|z| = 1`, there is `h ∈ C(E,ℂ)`
with `h (fⁿ y) = z^(n+1)/(n+1)`. Exists by Tietze extension (`ContinuousMap.exists_extension`),
since the prescribed values tend to `0` and no orbit point is an accumulation point of the orbit (`orbit_sq_ne`, `orbit_derivedSet`). -/
theorem exists_test_function (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) {y : E} (hy : y ∈ stableImage f) (hsq : f (f y) ≠ y)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ h : C(E, ℂ), ∀ n : ℕ, h ((⇑f)^[n] y) = z ^ (n + 1) / (n + 1 : ℂ) := by
  sorry

/-- The key computation. If `(z - [f]) g = h` with `|z| = 1`, then `b_n = z^{-n} g(fⁿ y)`
satisfies `b_n = b_0 - ∑_{j<n} 1/(j+1)`, which is unbounded, contradicting `|b_n| ≤ ‖g‖`.
So `h` is not in the range of `z - [f]`, and `z ∈ σ([f])`. -/
theorem not_surjective_of_orbit (f : C(E, E)) (hS : UltimatelySurjective f)
    (hI : UltimatelyInjective f) {y : E} (hy : y ∈ stableImage f) (hsq : f (f y) ≠ y)
    {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ spectrum ℂ (compOp f) := by
  sorry

/-- Case (iii): `f² y ≠ y` for some `y ∈ J`. Then `σ([f]) = {0} ∪ S¹`. -/
theorem case_iii (f : C(E, E)) (hS : UltimatelySurjective f) (hI : UltimatelyInjective f)
    (hne : range f ≠ univ) (hmove : ∃ y ∈ stableImage f, f (f y) ≠ y) :
    spectrum ℂ (compOp f) = {0} ∪ sphere (0 : ℂ) 1 := by
  sorry

/-! ## 5. Main theorem (page 1203) -/

theorem main_theorem (f : C(E, E)) (hS : UltimatelySurjective f) (hI : UltimatelyInjective f)
    (hne : range f ≠ univ) :
    ((∀ x ∈ stableImage f, f x = x) → spectrum ℂ (compOp f) = {0, 1}) ∧
    ((∀ x ∈ stableImage f, f (f x) = x) → (∃ y ∈ stableImage f, f y ≠ y) →
        spectrum ℂ (compOp f) = {0, 1, -1}) ∧
    ((∃ y ∈ stableImage f, f (f y) ≠ y) → spectrum ℂ (compOp f) = {0} ∪ sphere (0 : ℂ) 1) := by
  refine ⟨fun h => case_i f hS hI hne h, fun h1 h2 => case_ii f hS hI hne h1 h2,
    fun h => case_iii f hS hI hne h⟩

end Montador
