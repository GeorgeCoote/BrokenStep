import Mathlib
open MeasureTheory Polynomial Set
noncomputable section
namespace Mirror

/-- monic polynomial with prescribed roots -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- admissible root vectors -/
def Roots (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) := {x | StrictMono x ∧ (∀ i, x i ∈ Ioo (-T) T)}

/-- `I s f x = ∫_{-T}^x (x-y)^(s-1)/(s-1)! f y dy`; if `f = Ω^(n)` then `I s f = Ω^(n-s)`. -/
def I (T : ℝ) (s : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-T)..x, (x - y) ^ (s - 1) / ((s - 1).factorial : ℝ) * f y

/-- `f` is the n-th derivative of a mirror Ω on [-T,T] (Ω ∈ W^{n,1} is recovered as `I n f`). -/
structure IsMirror (n : ℕ) (T : ℝ) (x : Fin n → ℝ) (f : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable f volume (-T) T
  vanish : ∀ s ∈ Finset.Icc 1 n, I T s f T = 0                       -- (1.1)
  ae_top : ∀ᵐ y ∂volume.restrict (Icc (-T) T), 0 ≤ (-1 : ℝ) ^ n * f y * (omega x).eval y   -- (1.2), s = 0
  pointwise : ∀ s ∈ Finset.Icc 1 n, ∀ y ∈ Icc (-T) T,
      0 ≤ (-1 : ℝ) ^ (n - s) * I T s f y * ((derivative^[s]) (omega x)).eval y  -- (1.2), s ≥ 1

def HasNonzeroMirror (n : ℕ) (T : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ f, IsMirror n T x f ∧ ¬ (f =ᵐ[volume.restrict (Icc (-T) T)] 0)

/-- Bridge to the paper's definition (optional): Ω ∈ W^{n,1} iff Ω = I n f on [-T,T] for integrable f;
then Ω^(n-s) = I s f and (1.1),(1.2) become `IsMirror`. -/
def IsMirrorW (n : ℕ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc (-1) 1) ∧
  (∃ g : ℝ → ℝ, IntervalIntegrable g volume (-1) 1 ∧ ∀ y ∈ Icc (-1:ℝ) 1,
      iteratedDerivWithin (n-1) Ω (Icc (-1) 1) y =
        iteratedDerivWithin (n-1) Ω (Icc (-1) 1) (-1) + ∫ t in (-1)..y, g t) ∧
  (∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧ iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) ∧
  (∀ s ∈ Finset.Icc 1 n, ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ (-1:ℝ)^(n-s) *
      iteratedDerivWithin (n-s) Ω (Icc (-1) 1) y * ((derivative^[s]) (omega x)).eval y)
  -- (s = 0 case is a.e. and involves the a.e. derivative g; add as a conjunct)

/-! ### Section 2 -/

/-- the truncated power `u_+^k` with the convention `u_+^0 = 1_{u>0}` -/
def tpow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- the space `S_ω` of (2.1) -/
def S (n : ℕ) (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({φ | ∃ p : ℝ[X], p.degree < n ∧ φ = fun t => p.eval t} ∪
    {φ | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ ((derivative^[s]) (omega x)).eval c = 0 ∧ φ = fun t => tpow (s-1) (c - t)})

theorem prop_2_1 (n : ℕ) (T : ℝ) (x : Fin n → ℝ) (hx : x ∈ Roots n T) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume (-T) T) (h1 : ∀ s ∈ Finset.Icc 1 n, I T s f T = 0) :
    IsMirror n T x f ↔
      (∀ᵐ y ∂volume.restrict (Icc (-T) T), 0 ≤ (-1 : ℝ) ^ n * f y * (omega x).eval y) ∧
      ∀ s ∈ Finset.Icc 1 (n-1), ∀ c ∈ Icc (-T) T, ((derivative^[s]) (omega x)).eval c = 0 → I T s f c = 0 := by
  sorry

theorem lemma_2_2 (n : ℕ) (T : ℝ) (x : Fin n → ℝ) (hx : x ∈ Roots n T) (f : ℝ → ℝ)
    (hf : IsMirror n T x f) (Φ : ℝ → ℝ) (hΦ : Φ ∈ S n x) :
    ∫ y in (-T)..T, Φ y * f y = 0 := by
  sorry

/-- certificate -/
def IsCertificate (n : ℕ) (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n x ∧ ∃ F : Finset ℝ, ∀ y ∈ Icc (-T) T, y ∉ F → 0 < Φ y * (omega x).eval y

theorem cor_2_3 (n : ℕ) (T : ℝ) (x : Fin n → ℝ) (hx : x ∈ Roots n T) (Φ : ℝ → ℝ)
    (hΦ : IsCertificate n T x Φ) : ¬ HasNonzeroMirror n T x := by
  sorry

/-- scaling: mirrors on [-T,T] of `T^n ω(t/T)` ↔ mirrors on [-1,1] of ω -/
theorem scaling (n : ℕ) (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) :
    HasNonzeroMirror n T (fun i => T * x i) ↔ HasNonzeroMirror n 1 x := by
  sorry

/-- reflection: `x ↦ -x` -/
theorem reflection (n : ℕ) (x : Fin n → ℝ) :
    HasNonzeroMirror n 1 x ↔ HasNonzeroMirror n 1 (fun i => - x (Fin.rev i)) := by
  sorry

/-! ### Section 3: n ≤ 3 -/

/-- hat function -/
def hat (a b c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a ∨ c ≤ t then 0 else if t ≤ b then (t - a) / (b - a) else (c - t) / (c - b)

theorem integral_hat {a b c} (h1 : a < b) (h2 : b < c) : ∫ t, hat a b c t = (c - a) / 2 := by sorry
theorem integral_x_hat {a b c} (h1 : a < b) (h2 : b < c) :
    ∫ t, t * hat a b c t = (a + b + c) * (c - a) / 6 := by sorry

theorem deg1 (x : Fin 1 → ℝ) (hx : x ∈ Roots 1 1) : HasNonzeroMirror 1 1 x := by sorry
theorem deg2 (x : Fin 2 → ℝ) (hx : x ∈ Roots 2 1) : HasNonzeroMirror 2 1 x := by sorry
/-- degree 3 key step: existence of `v = Ω''` (conditions (3.3),(3.4), monotonicity) -/
theorem deg3_exists_v (x : Fin 3 → ℝ) (hx : x ∈ Roots 3 1) (hμ : (x 0 + x 1 + x 2)/3 ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ y, v y ≠ 0) ∧ (∃ K, LipschitzWith K v) ∧ True := by sorry  -- fill in: (3.3),(3.4),monotone pieces
theorem deg3 (x : Fin 3 → ℝ) (hx : x ∈ Roots 3 1) : HasNonzeroMirror 3 1 x := by sorry

theorem part_a (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℝ) (hx : x ∈ Roots n 1) :
    HasNonzeroMirror n 1 x := by sorry

/-! ### Sections 4–5: n = 4 -/

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
def κ : ℝ := 171393 / 40
def q (t : ℝ) : ℝ := (t - 35) * ((t - 34) ^ 2 + 71)
def Φ0 (t : ℝ) : ℝ := q t + 1440 * tpow 1 (21 - t) - κ * tpow 1 (-21 - t) + 249 * tpow 2 (-t)

/-- (4.1) mean and spread of the roots -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)

theorem deriv_formulas (y : Fin 4 → ℝ) :
    (∀ t, (derivative (derivative (derivative (omega y)))).eval t = 24 * (t - mu y)) ∧
    (∀ t, (derivative (derivative (omega y))).eval t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2)) := by sorry
-- (needs Vieta: Polynomial.coeff_eq_esymm_roots_of_card or Multiset.prod_X_sub_C_coeff)

theorem sigma_tau : mu τ = 0 ∧ sigma τ = 21 := by sorry

/-- Prop 4.1: explicit; proof by splitting into four intervals, `nlinarith`/`positivity`/convexity.  -/
theorem prop_4_1 : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ0 t * (omega τ).eval t := by sorry
theorem Φ0_mem : Φ0 ∈ S 4 τ := by sorry
theorem counterexample : ¬ HasNonzeroMirror 4 64 τ := by sorry

/-- (5.1) -/
def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q t + 1440 * tpow 1 (mu y + sigma y - t) - κ * tpow 1 (mu y - sigma y - t) + 249 * tpow 2 (mu y - t)

theorem Ψ_mem (y) (hy : y ∈ Roots 4 64) : Ψ y ∈ S 4 y := by sorry

/-- correcting cubic: Lagrange interpolation of `Ψ y` at the four roots (`Lagrange.interpolate`) -/
def Φy (y : Fin 4 → ℝ) : ℝ → ℝ := fun t =>
  Ψ y t - (Lagrange.interpolate Finset.univ y (Ψ y ∘ y)).eval t

theorem Φy_certificate : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    y ∈ Roots 4 64 ∧ IsCertificate 4 64 y (Φy y) := by
  sorry
/- sub-steps (each its own lemma):
 1. continuity: mu, sigma continuous at τ (sigma = sqrt∘poly; positivity of radicand)
 2. Ψ y → Φ0 uniformly on I; ω_y → ω_0 uniformly on I (polynomial coefficients continuous in y)
 3. Lagrange correction → 0, so Φy → Φ0 uniformly, and Φy' → Φ0' uniformly on J_i
 4. local step: near t_i, Φy, ω_y strictly monotone in same sense, vanishing at y_i ⇒ same sign
 5. compactness: Φ0 ω0 ≥ m > 0 on I' (IsCompact.exists_isMinOn), uniform perturbation. -/

theorem part_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ Roots 4 1 ∧
    (fun i => ![-61/64, 11/64, 15/64, 35/64] i) ∈ U ∧ ∀ x ∈ U, ¬ HasNonzeroMirror 4 1 x := by
  sorry -- U = {y/64 : |y_i - τ_i|<ε}, via `scaling` and `Φy_certificate`

end Mirror
