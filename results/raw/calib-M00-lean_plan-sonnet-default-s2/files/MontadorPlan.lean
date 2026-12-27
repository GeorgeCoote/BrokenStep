import Mathlib

open Set Function

open Classical
noncomputable section
namespace CompOp

/-- The unit interval `E = [0,1]`. -/
abbrev E : Type := ↥unitInterval

/-! ### The composition operator on `C(X,ℂ)`, for a compact space `X` (used for `X = E` and `X = J`). -/

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- `[f] g = g ∘ f`. -/
def compOp (f : C(X, X)) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      exact ContinuousMap.norm_coe_le_norm g (f x))

@[simp] lemma compOp_apply (f : C(X, X)) (g : C(X, ℂ)) : compOp f g = g.comp f := rfl

/-- Lemma 0 (paper p.1199): `‖[f]‖ ≤ 1`, hence `σ([f]) ⊆ closed unit disc`. -/
lemma norm_compOp_le (f : C(X, X)) : ‖compOp f‖ ≤ 1 := sorry
lemma spectrum_compOp_subset_disc (f : C(X, X)) :
    spectrum ℂ (compOp f) ⊆ Metric.closedBall 0 1 := sorry

lemma compOp_pow_apply (f : C(X, X)) (n : ℕ) (g : C(X, ℂ)) (x : X) :
    ((compOp f) ^ n) g x = g (f^[n] x) := sorry

/-! ### Definitions 1 and 2 of the paper -/

/-- Ultimately surjective: ∃ n₀ ≥ 1 and `J` with `fⁿ(E) = J` for all `n ≥ n₀`. -/
def UltSurj (f : C(E, E)) (n₀ : ℕ) (J : Set E) : Prop :=
  0 < n₀ ∧ ∀ k, range (f^[n₀ + k]) = J

/-- Ultimately injective. -/
def UltInj (f : C(E, E)) : Prop :=
  ∃ n, 0 < n ∧ ∀ k, 0 < k → ∀ x y, f^[n + k] x = f^[n + k] y → f^[n] x = f^[n] y

/-! ### The set `J` and the restriction `f|J` -/

variable (f : C(E, E)) {n₀ : ℕ} {J : Set E} [CompactSpace J]  -- (automatic from `UltSurj.isCompact`)

/-- Structure lemmas about `J`: closed (compact), a nonempty interval (`OrdConnected`),
`f '' J = J`. -/
lemma UltSurj.isCompact (h : UltSurj f n₀ J) : IsCompact J := sorry
lemma UltSurj.ordConnected (h : UltSurj f n₀ J) : J.OrdConnected := sorry   -- image of connected set
lemma UltSurj.image_eq (h : UltSurj f n₀ J) : f '' J = J := sorry
lemma UltSurj.mapsTo (h : UltSurj f n₀ J) : MapsTo f J J := sorry
lemma UltSurj.nonempty (h : UltSurj f n₀ J) : J.Nonempty := sorry

/-- Remark after Def. 2: `f` is ultimately injective iff `f` is injective on `J`. -/
lemma ultInj_iff_injOn (h : UltSurj f n₀ J) : UltInj f ↔ InjOn f J := sorry

/-- `f|J : J → J` as a continuous self-map. -/
def restr (h : UltSurj f n₀ J) : C(J, J) :=
  ⟨(h.mapsTo f).restrict f J J, (f.continuous).restrict (h.mapsTo f)⟩

/-- Restriction `C(E,ℂ) → C(J,ℂ)`. -/
def resJ (J : Set E) [CompactSpace J] : C(E, ℂ) →L[ℂ] C(J, ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := (fun g : C(E, ℂ) => g.comp ⟨((↑) : J → E), continuous_subtypeVal⟩)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : C(E, ℂ) →ₗ[ℂ] C(J, ℂ)) 1 (fun g => sorry)

/-- Intertwining: `res ∘ [f] = [f|J] ∘ res`. -/
lemma resJ_compOp (h : UltSurj f n₀ J) :
    (resJ J).comp (compOp f) = (compOp (restr f h)).comp (resJ J) := sorry

/-! ### Part A: the interval lemma (for a homeomorphism of a compact interval) -/

section Interval
variable (φ : C(E, E))  -- stated on `E` for simplicity; apply to `J ≃ₜ Icc a b` via `OrderIso`

/-- A continuous bijection of an interval is strictly monotone. (Mathlib: `Continuous.strictMono_of_inj`.) -/
lemma strictMono_or_strictAnti_of_bijective (hφ : Bijective φ) :
    StrictMono φ ∨ StrictAnti φ := sorry

/-- Case (i)/(ii) inverse: if `φ = id` then `(λ-[φ])⁻¹ = (λ-1)⁻¹`; if `φ²=id`, `λ²≠1`,
then `(λ-[φ])⁻¹ = (λ²-1)⁻¹ (λ+[φ])`. Stated as spectrum inclusions. -/
lemma spectrum_id (hφ : φ = ContinuousMap.id E) : spectrum ℂ (compOp φ) = {1} := sorry
lemma spectrum_invol (hφ : φ.comp φ = ContinuousMap.id E) (hne : φ ≠ ContinuousMap.id E) :
    spectrum ℂ (compOp φ) = {1, -1} := sorry

/-- Bijection ⇒ spectrum in the unit circle (via `‖[φ⁻¹]‖ ≤ 1` and `spectrum.map_inv`). -/
lemma spectrum_subset_circle (hφ : Bijective φ) :
    spectrum ℂ (compOp φ) ⊆ Metric.sphere 0 1 := sorry

/-- Key Tietze/prescribed-values lemma: `y : ℕ → E` injective, all cluster points not in the range,
`c n → 0`; then ∃ continuous `h : C(E,ℂ)` with `h (y n) = c n`. (Tietze on the closed set
`range y ∪ cluster points`, which is `TietzeExtension ℂ`.) -/
lemma exists_continuous_prescribed (y : ℕ → E) (hy : Injective y)
    (hcl : ∀ z, MapClusterPt z Filter.atTop y → z ∉ range y)
    (c : ℕ → ℂ) (hc : Filter.Tendsto c Filter.atTop (nhds 0)) :
    ∃ h : C(E, ℂ), ∀ n, h (y n) = c n := sorry

/-- Orbit of a point that is not `φ²`-fixed is injective and has no cluster point in its range. -/
lemma orbit_injective (hφ : Bijective φ) {y₀ : E} (hy : φ (φ y₀) ≠ y₀) :
    Injective (fun n => φ^[n] y₀) := sorry
lemma orbit_cluster (hφ : Bijective φ) {y₀ : E} (hy : φ (φ y₀) ≠ y₀) (z : E)
    (hz : MapClusterPt z Filter.atTop (fun n => φ^[n] y₀)) : ∀ n, φ^[n] y₀ ≠ z := sorry

/-- **Main interval lemma** (case (iii) of the bijection theorem, both monotonicity cases;
the harmonic-series argument): if `φ² ≠ id` and `|λ| = 1`, then `λ - [φ]` is not surjective. -/
lemma not_surjective_of_circle (hφ : Bijective φ) (hne : ∃ y, φ (φ y) ≠ y)
    {l : ℂ} (hl : ‖l‖ = 1) :
    ¬ Surjective (algebraMap ℂ _ l - compOp φ : C(E, ℂ) →L[ℂ] C(E, ℂ)) := sorry

lemma spectrum_circle (hφ : Bijective φ) (hne : ∃ y, φ (φ y) ≠ y) :
    spectrum ℂ (compOp φ) = Metric.sphere 0 1 := sorry
end Interval

/-! ### Part B: transfer from `J` to `E` -/

/-- Explicit right inverse of `λ - [f]` on `C(E,ℂ)`:
`g = Σ_{i<n₀} λ^{-(i+1)} h∘f^i + λ^{-n₀} g₀∘f^{n₀}`, `g₀ = (λ - [f|J])⁻¹ (h|J)`. -/
def lift (l : ℂ) (n₀ : ℕ) (g₀ : C(J, ℂ)) (hJ : ∀ x, f^[n₀] x ∈ J) (h : C(E, ℂ)) : C(E, ℂ) :=
  ∑ i ∈ Finset.range n₀, (l ^ (i + 1))⁻¹ • h.comp ⟨f^[i], f.continuous.iterate i⟩ +
    (l ^ n₀)⁻¹ • g₀.comp ⟨fun x => ⟨f^[n₀] x, hJ x⟩, sorry⟩

/-- Bounded invertibility transfers: if `l ≠ 0` and `l ∉ σ([f|J])` then `l ∉ σ([f])`.
Proof: surjectivity via `lift` (formula `(λ-[f]) g = h`, uses `f^{n₀}x ∈ J`);
injectivity (omitted in the paper): `λ g = g∘f ⇒ g = λ^{-n₀} g∘f^{n₀}`, so `g|J ∈ ker(λ-[f|J]) = 0`
and `g = 0`; conclude with `ContinuousLinearEquiv.ofBijective` (open mapping). -/
theorem notMem_spectrum_of_restrict (h : UltSurj f n₀ J) {l : ℂ} (hl : l ≠ 0)
    (hres : l ∉ spectrum ℂ (compOp (restr f h))) : l ∉ spectrum ℂ (compOp f) := sorry

/-- `0 ∈ σ([f])` when `f(E) ≠ E`: bump function `g ≠ 0` supported off the closed set `f(E)`
(`exists_continuous_zero_one_of_isClosed`) gives `[f] g = 0`. -/
theorem zero_mem_spectrum (hf : range f ≠ univ) : (0 : ℂ) ∈ spectrum ℂ (compOp f) := sorry

/-- `1 ∈ σ` always: constants. -/
theorem one_mem_spectrum (f : C(E, E)) : (1 : ℂ) ∈ spectrum ℂ (compOp f) := sorry

-- `|λ|>1` is in the resolvent (Neumann series): `spectrum.subset_closedBall_norm`.

/-- `-1 ∈ σ` in case (ii): *the paper's zero-extension of an eigenfunction is wrong* (`g∘f ≠ -g` off `J`).
Fix: pull back along `f^{n₀}`: `g(x) = (-1)^{n₀} g₀(f^{n₀} x)` where `g₀∘f|J = -g₀`. -/
theorem neg_one_mem_spectrum (h : UltSurj f n₀ J)
    (hinv : ∀ x ∈ J, f (f x) = x) (hne : ∃ y ∈ J, f y ≠ y) :
    (-1 : ℂ) ∈ spectrum ℂ (compOp f) := sorry

/-- Case (iii) circle: if `λ ∈ S¹` and `λ - [f|J]` not surjective on `C(J)` then `λ - [f]`
is not surjective on `C(E)`: extend `h₀ ∈ C(J)∖range` to `H = h₀ ∘ (projection onto J)` (J is an interval,
or Tietze); if `(λ-[f])G = H` restrict to `J`. -/
theorem mem_spectrum_of_restrict (h : UltSurj f n₀ J) {l : ℂ}
    (hres : l ∈ spectrum ℂ (compOp (restr f h))) : l ∈ spectrum ℂ (compOp f) := sorry

/-! ### Main theorem -/

/-- `J ≃ₒ Icc a b`; `f|J` is `id`, an involution, or has a non-2-periodic point.  -/
theorem spectrum_ultSurj_ultInj (hs : UltSurj f n₀ J) (hi : UltInj f) (hne : range f ≠ univ) :
    (spectrum ℂ (compOp f) =
      if (∀ x ∈ J, f x = x) then {1, 0}
      else if (∀ x ∈ J, f (f x) = x) then {1, -1, 0}
      else insert 0 (Metric.sphere (0:ℂ) 1)) := sorry

end CompOp
