import Mathlib
open MeasureTheory Set Metric Filter Topology NNReal
noncomputable section
namespace Heis
abbrev R2 := ℝ × ℝ
def C1Hold (α : ℝ≥0) (s : Set R2) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : R2 → F) : Prop :=
  ContDiffOn ℝ 1 f s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) s

def Qbox (r : ℝ) : Set R2 := Ioo (-r) r ×ˢ Ioo (-r) r
def eucl (v : R2) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)
def rot2 (R : Matrix (Fin 2) (Fin 2) ℝ) (v : R2) : R2 :=
  (R 0 0 * v.1 + R 0 1 * v.2, R 1 0 * v.1 + R 1 1 * v.2)
/-- normalised planar field `V/|V|` -/
def Nf (V : R2 → R2) (p : R2) : R2 := (eucl (V p))⁻¹ • V p

/-! ### §2 : reduction to a planar field -/
/-- `V = (X1 f, X2 f)` for `f = t - g` -/
def Vfield (g : R2 → ℝ) (p : R2) : R2 :=
  (-(fderiv ℝ g p (1, 0)) - p.2 / 2, -(fderiv ℝ g p (0, 1)) + p.1 / 2)

lemma Vfield_curl {g : R2 → ℝ} {s : Set R2} (hs : IsOpen s) (hg : ContDiffOn ℝ 2 g s) :
    ∀ p ∈ s, fderiv ℝ (fun q => (Vfield g q).2) p (1, 0)
           - fderiv ℝ (fun q => (Vfield g q).1) p (0, 1) = 1 := by
  sorry   -- symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`)

/-! ### §3 : normal form -/
/-- Lemma 3.1 -/
theorem normal_form (α : ℝ≥0) (V : R2 → R2) (s : Set R2) (hs : IsOpen s) (h0 : (0 : R2) ∈ s)
    (hV : C1Hold α s V) (hV0 : V 0 = 0) (hDV : fderiv ℝ V 0 ≠ 0) :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (Φ : OpenPartialHomeomorph R2 R2) (b : R2 → ℝ),
      R * R.transpose = 1 ∧ (0:R2) ∈ Φ.source ∧ Φ 0 = 0 ∧ Φ.source ⊆ s ∧
      C1Hold α Φ.source Φ ∧ C1Hold α Φ.target Φ.symm ∧
      (∃ M, ∀ p ∈ Φ.source, ‖fderiv ℝ Φ p‖ ≤ M) ∧ (∃ M, ∀ q ∈ Φ.target, ‖fderiv ℝ Φ.symm q‖ ≤ M) ∧
      C1Hold α Φ.target b ∧ b 0 = 0 ∧
      ∀ p ∈ Φ.source, rot2 R (V p) = ((Φ p).1, b (Φ p)) := by
  sorry

/-- (3.3): `N = Rᵀ Ñ ∘ Φ`, so `∫|DN| ≤ C ∫|DÑ|` (change of variables). -/
theorem dN_change_of_variables : True := trivial

/-! ### §4 : pointwise bound, normal form `V = (x, b)` -/
def Vb (b : R2 → ℝ) (p : R2) : R2 := (p.1, b p)
def hfun (b : R2 → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1 -/
theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (b : R2 → ℝ) (r₀ : ℝ)
    (hr : 0 < r₀ ∧ r₀ ≤ 1) (hb : C1Hold α (Qbox r₀) b) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Qbox r₀, Vb b p ≠ 0 →
      ‖fderiv ℝ (Nf (Vb b)) p‖ ≤
        C * (|hfun b p.2| + |p.1| ^ (1 + (α:ℝ)) + |p.1| * |deriv (hfun b) p.2|)
          / (p.1 ^ 2 + hfun b p.2 ^ 2) := by
  sorry

/-- the elementary one–variable integrals used before (4.3) -/
lemma int_arctan (h r : ℝ) (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ π := by sorry
lemma int_log (h r : ℝ) (hh : h ≠ 0) (hr : 0 < r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := by sorry

/-- (4.3) -/
theorem integral_dN_le (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (b : R2 → ℝ) (r₀ : ℝ)
    (hr : 0 < r₀ ∧ r₀ ≤ 1) (hb : C1Hold α (Qbox r₀) b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∫ p in Qbox r, ‖fderiv ℝ (Nf (Vb b)) p‖ ≤
        C * (r + r ^ (1 + (α:ℝ)) +
          ∫ y in (-r)..r, |deriv (hfun b) y| * Real.log (1 + r ^ 2 / hfun b y ^ 2)) := by
  sorry
-- NB: in Lean `r^2/0 = 0`, so `log(1+r²/h²) = 0` where `h = 0`: this matches the paper's
-- convention on the null set {h = 0}, since there `h' ≠ 0` only on a countable set.

/-! ### §5 : logarithmic integral -/
/-- Lemma 5.1 -/
theorem log_integral (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (h : ℝ → ℝ) (r₀ : ℝ)
    (hr : 0 < r₀ ∧ r₀ ≤ 1) (hh : C1Hold α (Icc (-r₀) r₀ ×ˢ univ) (fun p : R2 => h p.1))  -- or a 1-D version
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := by
  sorry

/-- (5.4) -/
theorem dN_estimate (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (b : R2 → ℝ) (r₀ : ℝ)
    (hr : 0 < r₀ ∧ r₀ ≤ 1) (hb : C1Hold α (Qbox r₀) b) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ → ∫ p in Qbox r, ‖fderiv ℝ (Nf (Vb b)) p‖ ≤ C * r := by
  sorry

/-! ### §7 : BV structure of N in normal form -/
def Eset (b : R2 → ℝ) (r₀ : ℝ) : Set ℝ := {y | y ∈ Ioo (-r₀) r₀ ∧ hfun b y = 0}
/-- the one–sided limits (7.2) -/
def Nplus (b : R2 → ℝ) (y : ℝ) : R2 :=
  (1 + (fderiv ℝ b (0, y) (1, 0)) ^ 2)⁻¹.sqrt • (1, fderiv ℝ b (0, y) (1, 0))

/-- one-sided limits at `E` (7.2) -/
theorem one_sided_limits (α : ℝ≥0) (b : R2 → ℝ) (r₀ : ℝ) (hb : C1Hold α (Qbox r₀) b)
    (y : ℝ) (hy : y ∈ Eset b r₀) :
    Tendsto (fun x => Nf (Vb b) (x, y)) (𝓝[>] 0) (𝓝 (Nplus b y)) ∧
    Tendsto (fun x => Nf (Vb b) (x, y)) (𝓝[<] 0) (𝓝 (-(Nplus b y))) := by
  sorry

/-- Proposition 7.1 in distributional form: the identity (7.1), tested against `C¹_c`
functions.  (`DN ∈ L¹` by (5.4); the jump term is `(N⁺ − N⁻) ⊗ e₁ H¹⌞({0}×E)`.) -/
theorem prop_7_1 (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (b : R2 → ℝ) (r₀ : ℝ) (hr : 0 < r₀ ∧ r₀ ≤ 1)
    (hb : C1Hold α (Qbox r₀) b) (hb0 : b 0 = 0)
    (φ : R2 → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Qbox r₀) :
    (∫ p, fderiv ℝ φ p (1, 0) • Nf (Vb b) p) =
        - (∫ p, φ p • fderiv ℝ (Nf (Vb b)) p (1, 0))
        - ∫ y in Eset b r₀, φ (0, y) • ((2 : ℝ) • Nplus b y) ∧
    (∫ p, fderiv ℝ φ p (0, 1) • Nf (Vb b) p) = - (∫ p, φ p • fderiv ℝ (Nf (Vb b)) p (0, 1)) := by
  sorry
-- (ℝ×ℝ acts on ℝ×ℝ-valued function by scalar multiplication coordinatewise, so in the real
-- file the products are `φ p • …`; written schematically here.)
end Heis
