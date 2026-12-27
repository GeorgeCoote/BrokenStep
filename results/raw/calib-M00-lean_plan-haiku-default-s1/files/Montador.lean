import Mathlib

/-!
# Lean skeleton for the spectrum of composition operators on C[0,1]

Source: B. Montador, "Le spectre des opérateurs de composition sur C[0,1]",
Can. J. Math. 26 (1974), 1199–1205.
Target: the theorem on p. 1203 (f ultimately surjective and ultimately injective, f(E) ≠ E).

Status: statements only. Every `sorry` is a proof obligation; PLAN.md explains the proof
strategy for each one. No axioms are used. Nothing here is a result of the paper taken
as an axiom: the paper's Lemma 1 and the case analysis are re-proved below.
-/

open Set Function Metric Filter Topology
open scoped unitInterval

noncomputable section

namespace Montador

/-- The interval E = [0,1]. -/
abbrev E := unitInterval

/-- The set f^n(E). -/
def iterImage (f : E → E) (n : ℕ) : Set E := f^[n] '' univ

/-- Définition 1 (ultimately surjective): there is n₀ ≥ 1 with f^{n₀+k}(E) = f^{n₀}(E) = J for all k ≥ 1. -/
def UltSurj (f : E → E) : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ k : ℕ, 1 ≤ k → iterImage f (n₀ + k) = iterImage f n₀

/-- Définition 2 (ultimately injective): there is n ≥ 1 such that for all k ≥ 1 and all x, y,
f^{n+k}(x) = f^{n+k}(y) implies f^n(x) = f^n(y). -/
def UltInj (f : E → E) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → ∀ x y : E,
    f^[n + k] x = f^[n + k] y → f^[n] x = f^[n] y

/-- The composition operator g ↦ g ∘ φ on C(X, ℂ) (the paper's [φ]). -/
def compOp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : X → X) (hφ : Continuous φ) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp ⟨φ, hφ⟩
      map_add' := fun g h => by ext x; simp
      map_smul' := fun c g => by ext x; simp }
    1 (fun g => by sorry)

/-- The three cases of the theorem, with J = f^{n₀}(E). -/
def CaseI (f : E → E) (n₀ : ℕ) : Prop :=
  ∀ x ∈ iterImage f n₀, f x = x

def CaseII (f : E → E) (n₀ : ℕ) : Prop :=
  (∀ x ∈ iterImage f n₀, f (f x) = x) ∧ ∃ y ∈ iterImage f n₀, f y ≠ y

def CaseIII (f : E → E) (n₀ : ℕ) : Prop :=
  ∃ y ∈ iterImage f n₀, f (f y) ≠ y

/-- f restricted to an invariant set J, as a self-map of the subtype J. -/
def restrictSelf (f : E → E) (J : Set E) (hJ : MapsTo f J J) : J → J :=
  fun x => ⟨f x.1, hJ x.2⟩

/-- The composition operator on C(J, ℂ) induced by f|_J (the paper's [f|J]). -/
def compOpJ (f : E → E) (hf : Continuous f) (J : Set E) (hJ : MapsTo f J J)
    [CompactSpace J] : C(J, ℂ) →L[ℂ] C(J, ℂ) :=
  compOp (restrictSelf f J hJ) (Continuous.subtype_mk (hf.comp continuous_subtypeVal) (fun x : J => hJ x.2))

/-! ## 1. Generic facts about composition operators -/

section Generic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem compOp_apply (φ : X → X) (hφ : Continuous φ) (g : C(X, ℂ)) (x : X) :
    compOp φ hφ g x = g (φ x) := rfl

/-- Paper, Lemme 1 (first half): ‖[φ]‖ ≤ 1. -/
theorem norm_compOp_le (φ : X → X) (hφ : Continuous φ) : ‖compOp φ hφ‖ ≤ 1 := by
  sorry

/-- Paper, Lemme 1: σ([φ]) ⊆ closed unit disc. Mathlib: `spectrum.subset_closedBall_norm`. -/
theorem spectrum_compOp_subset_closedBall (φ : X → X) (hφ : Continuous φ) :
    spectrum ℂ (compOp φ hφ) ⊆ closedBall 0 1 := by
  sorry

/-- An eigenvalue μ with a nonzero eigenfunction g (g ∘ φ = μ g) lies in the spectrum. -/
theorem mem_spectrum_of_eigen (φ : X → X) (hφ : Continuous φ) {μ : ℂ} {g : C(X, ℂ)}
    (hg : g ≠ 0) (heq : ∀ x, g (φ x) = μ * g x) :
    μ ∈ spectrum ℂ (compOp φ hφ) := by
  sorry

end Generic

/-- 1 ∈ σ([f]): constant eigenfunction. -/
theorem one_mem_spectrum (f : E → E) (hf : Continuous f) :
    (1 : ℂ) ∈ spectrum ℂ (compOp f hf) :=
  mem_spectrum_of_eigen f hf (μ := 1) one_ne_zero (fun x => by simp)

/-- 0 ∈ σ([f]) when f(E) ≠ E (paper, proof of case (a)). -/
theorem zero_mem_spectrum (f : E → E) (hf : Continuous f) (hfE : f '' univ ≠ univ) :
    (0 : ℂ) ∈ spectrum ℂ (compOp f hf) := by
  sorry

/-! ## 2. The ultimate image J = f^{n₀}(E) -/

section Ultimate

variable (f : E → E) (hf : Continuous f) (n₀ : ℕ)

theorem iterImage_succ (n : ℕ) : iterImage f (n + 1) = f '' iterImage f n := by
  simp only [iterImage, Set.image_image, Function.iterate_succ_apply']

include hf in
theorem isCompact_iterImage (n : ℕ) : IsCompact (iterImage f n) :=
  isCompact_univ.image (Continuous.iterate hf n)

/-- J is f-invariant (uses ultimate surjectivity). -/
theorem mapsTo_J
    (hstab : ∀ k : ℕ, 1 ≤ k → iterImage f (n₀ + k) = iterImage f n₀) :
    MapsTo f (iterImage f n₀) (iterImage f n₀) := by
  sorry

/-- J is a closed interval [a,b] of E (compact and connected). -/
theorem iterImage_isInterval : ∃ a b : E, iterImage f n₀ = Icc a b := by
  sorry

/-- f|_J is a bijection of J (paper, remark after Définition 2; uses ultimate injectivity). -/
theorem bijOn_J
    (hstab : ∀ k : ℕ, 1 ≤ k → iterImage f (n₀ + k) = iterImage f n₀)
    (hinj : UltInj f) :
    BijOn f (iterImage f n₀) (iterImage f n₀) := by
  sorry

/-- Every point is sent into J by f^{n₀}. -/
theorem pow_mem_J (x : E) : f^[n₀] x ∈ iterImage f n₀ :=
  ⟨x, mem_univ _, rfl⟩

end Ultimate

/-! ## 3. Passing from C(J) to C(E) (paper, proof of case (b)) -/

section Lift

variable (f : E → E) (hf : Continuous f) (n : ℕ) (J : Set E) (hJ : MapsTo f J J)
  [CompactSpace J]

/-- If f^n maps E into J and μ ≠ 0 is not in σ([f|_J]), then μ is not in σ([f]).
The inverse is g(x) = Σ_{i<n} μ^{-(i+1)} h(f^i x) + μ^{-n} g₀(f^n x), where g₀ is the
inverse on C(J) (the paper's formula). -/
theorem not_mem_spectrum_of_not_mem_J {μ : ℂ} (hμ0 : μ ≠ 0)
    (hmem : ∀ x, f^[n] x ∈ J) (hμJ : μ ∉ spectrum ℂ (compOpJ f hf J hJ)) :
    μ ∉ spectrum ℂ (compOp f hf) := by
  sorry

/-- Combining with `zero_mem_spectrum`-style bookkeeping: σ([f]) ⊆ {0} ∪ σ([f|_J]). -/
theorem spectrum_subset_zero_union_J
    (hmem : ∀ x, f^[n] x ∈ J) :
    spectrum ℂ (compOp f hf) ⊆ {0} ∪ spectrum ℂ (compOpJ f hf J hJ) := by
  intro ν hν
  by_cases h0 : ν = 0
  · exact Or.inl h0
  · exact Or.inr (by_contra fun hc => not_mem_spectrum_of_not_mem_J f hf n J hJ h0 hmem hc hν)

/-- For a bijection of J, σ([f|_J]) lies on the unit circle (Neumann series for |μ| < 1,
norm bound for |μ| > 1). -/
theorem spectrum_compOpJ_subset_sphere
    (hbij : BijOn f J J) :
    spectrum ℂ (compOpJ f hf J hJ) ⊆ sphere 0 1 := by
  sorry

/-- Case (i): f = id on J gives σ([f|_J]) ⊆ {1}. -/
theorem spectrum_compOpJ_caseI (hI : ∀ x ∈ J, f x = x) :
    spectrum ℂ (compOpJ f hf J hJ) ⊆ {1} := by
  sorry

/-- Case (ii): f² = id on J gives σ([f|_J]) ⊆ {1, -1}, via (μ - T)(μ + T) = μ² - 1. -/
theorem spectrum_compOpJ_caseII (hII : ∀ x ∈ J, f (f x) = x) :
    spectrum ℂ (compOpJ f hf J hJ) ⊆ {1, -1} := by
  sorry

end Lift

/-! ## 4. Eigenvalues coming from J -/

section Eigen

variable (f : E → E) (hf : Continuous f) (n : ℕ) (J : Set E) (hJ : MapsTo f J J)
  [CompactSpace J]

/-- If g₀ ∈ C(J) is a nonzero eigenfunction of f|_J with eigenvalue μ ≠ 0, then μ is an
eigenvalue of [f] on C(E), with eigenfunction x ↦ μ^{-n} g₀(f^n x). -/
theorem eigen_lift {μ : ℂ} (hμ : μ ≠ 0) (hmem : ∀ x, f^[n] x ∈ J)
    (g0 : C(J, ℂ)) (hg0 : g0 ≠ 0)
    (heq : ∀ y : J, g0 (restrictSelf f J hJ y) = μ * g0 y) :
    μ ∈ spectrum ℂ (compOp f hf) := by
  sorry

/-- Case (ii): -1 ∈ σ([f]), with eigenfunction built from g₀(x) = x - f(x) on J. -/
theorem neg_one_mem_spectrum_caseII (n₀ : ℕ)
    (hmem : ∀ x, f^[n₀] x ∈ iterImage f n₀)
    (hII : ∀ x ∈ iterImage f n₀, f (f x) = x)
    (hne : ∃ y ∈ iterImage f n₀, f y ≠ y) :
    (-1 : ℂ) ∈ spectrum ℂ (compOp f hf) := by
  sorry

end Eigen

/-! ## 5. Case (iii): the whole circle lies in σ([f]) -/

section CaseIII

variable (f : E → E) (hf : Continuous f)

/-- f² is strictly monotone on the interval J (f|_J is a continuous injection of an interval). -/
theorem strictMonoOn_f_comp_f (J : Set E) (hJI : ∃ a b : E, J = Icc a b)
    (hJ : MapsTo f J J) (hinj : InjOn f J) :
    StrictMonoOn (fun x => f (f x)) J := by
  sorry

/-- A non-periodic point of an increasing-type interval map has an injective orbit. -/
theorem orbit_injective (J : Set E) (hJ : MapsTo f J J)
    (hmono : StrictMonoOn (fun x => f (f x)) J)
    {y0 : E} (hy0 : y0 ∈ J) (hp : f (f y0) ≠ y0) :
    Injective (fun j : ℕ => f^[j] y0) := by
  sorry

/-- The orbit of y0 accumulates only at points not on the orbit. -/
theorem orbit_derived_disjoint (J : Set E) (hJ : MapsTo f J J)
    (hmono : StrictMonoOn (fun x => f (f x)) J)
    {y0 : E} (hy0 : y0 ∈ J) (hp : f (f y0) ≠ y0)
    (hinj : Injective (fun j : ℕ => f^[j] y0)) :
    Disjoint (range fun j : ℕ => f^[j] y0)
      (derivedSet (range fun j : ℕ => f^[j] y0)) := by
  sorry

/-- Witness: a continuous h on E with prescribed values c_j → 0 on a discrete orbit whose
accumulation points lie off the orbit. Proof: Tietze extension of the function equal to c_j
on the orbit and 0 on its accumulation points (`ContinuousMap.exists_restrict_eq`). -/
theorem witness_exists (y0 : E)
    (hinj : Injective (fun j : ℕ => f^[j] y0))
    (hdisj : Disjoint (range fun j : ℕ => f^[j] y0)
      (derivedSet (range fun j : ℕ => f^[j] y0)))
    (c : ℕ → ℂ) (hc : Tendsto c atTop (𝓝 0)) :
    ∃ h : C(E, ℂ), ∀ j : ℕ, h (f^[j] y0) = c j := by
  sorry

/-- Key obstruction: if μ g(y_j) − g(y_{j+1}) = μ^j/(j+1) along an orbit with |μ| = 1 and g
bounded, we get a contradiction (the normalised partial sums grow like the harmonic series). -/
theorem no_bounded_solution {μ : ℂ} (hμ : ‖μ‖ = 1) (y : ℕ → E)
    (hy : ∀ j, y (j + 1) = f (y j))
    (g : E → ℂ) (M : ℝ) (hM : ∀ x, ‖g x‖ ≤ M)
    (hg : ∀ j : ℕ, μ * g (y j) - g (f (y j)) = μ ^ j / (j + 1)) : False := by
  sorry

/-- Paper, Theorem (iii): in case (iii), the whole circle lies in σ([f]). -/
theorem sphere_subset_spectrum_caseIII (n₀ : ℕ)
    (hstab : ∀ k : ℕ, 1 ≤ k → iterImage f (n₀ + k) = iterImage f n₀)
    (hinj : UltInj f) (hIII : CaseIII f n₀) :
    sphere (0 : ℂ) 1 ⊆ spectrum ℂ (compOp f hf) := by
  sorry

end CaseIII

/-! ## 6. Main theorem (paper, p. 1203) -/

/-- Let f : [0,1] → [0,1] be continuous, ultimately surjective with stabilised image
J = f^{n₀}(E) (witness n₀), ultimately injective, and f(E) ≠ E. Then
(i)   if f = id on J, σ([f]) = {1, 0};
(ii)  if f² = id on J and f ≠ id somewhere on J, σ([f]) = {1, -1, 0};
(iii) if f² ≠ id somewhere on J, σ([f]) = {0} ∪ S¹. -/
theorem main_theorem (f : E → E) (hf : Continuous f) (hfE : f '' univ ≠ univ)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hstab : ∀ k : ℕ, 1 ≤ k → iterImage f (n₀ + k) = iterImage f n₀)
    (hinj : UltInj f) :
    (CaseI f n₀ → spectrum ℂ (compOp f hf) = ({0, 1} : Set ℂ)) ∧
    (CaseII f n₀ → spectrum ℂ (compOp f hf) = ({1, -1, 0} : Set ℂ)) ∧
    (CaseIII f n₀ → spectrum ℂ (compOp f hf) = ({0} : Set ℂ) ∪ sphere (0 : ℂ) 1) := by
  sorry

end Montador
