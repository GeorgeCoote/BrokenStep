import Mathlib
open Polynomial MeasureTheory Set intervalIntegral

noncomputable section
namespace Mirror

/-- monic polynomial with prescribed roots -/
def omega {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- root vectors in (-T,T) -/
def Roots (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ (∀ i, -T < x i ∧ x i < T)}

/-- `s`-th derivative of ω as a function -/
def dω {n : ℕ} (x : Fin n → ℝ) (s : ℕ) : ℝ → ℝ := fun t => (derivative^[s] (omega x)).eval t

/-- Ω^{(n-s)} (s ≥ 1) recovered from g = Ω^{(n)} ∈ L¹ via Taylor's formula (all lower
derivatives vanish at -T). -/
def prim (T : ℝ) (s : ℕ) (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ y in (-T)..c, (c - y) ^ (s - 1) / ((s - 1).factorial : ℝ) * g y

/-- A mirror on [-T,T], encoded by `g = Ω^{(n)}`:
 (1.1) ⇔ `prim T s g T = 0` for 1 ≤ s ≤ n;  (1.2) as stated. -/
structure IsMirror {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (g : ℝ → ℝ) : Prop where
  integrable : IntegrableOn g (Icc (-T) T)
  vanish_right : ∀ s, 1 ≤ s → s ≤ n → prim T s g T = 0              -- (1.1)
  sign0 : ∀ᵐ t ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * g t * dω x 0 t   -- (1.2), s = 0
  signs : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc (-T) T,
      0 ≤ (-1 : ℝ) ^ (n - s) * prim T s g t * dω x s t                              -- (1.2), s ≥ 1

/-- Prop 2.1 -/
theorem mirror_iff {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : x ∈ Roots n T) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (-T) T)) (h1 : ∀ s, 1 ≤ s → s ≤ n → prim T s g T = 0) :
    IsMirror T x g ↔
      (∀ᵐ t ∂(volume.restrict (Icc (-T) T)), 0 ≤ (-1 : ℝ) ^ n * g t * dω x 0 t) ∧
      ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-T) T, dω x s c = 0 → prim T s g c = 0 := by
  sorry
-- (indexing: prim T s g = Ω^{(n-s)}, so the paper's (ii) "Ω^{(n-s)}(c)=0" is `prim T s g c = 0`.)

/-- Auxiliary: Rolle for roots (simple zeros, interlacing). Needed for Prop 2.1. -/
theorem zeros_derivative_simple {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (s : ℕ) (hs : s < n) :
    ∃ z : Fin (n - s) → ℝ, StrictMono z ∧ (∀ i, (derivative^[s] (omega x)).IsRoot (z i)) ∧
      (∀ i, (derivative^[s] (omega x)).rootMultiplicity (z i) = 1) := by
  sorry

/-- The space S_ω (2.1) -/
def truncPow (k : ℕ) (c : ℝ) : ℝ → ℝ := fun t => if k = 0 then (if t < c then 1 else 0)
  else (max (c - t) 0) ^ k

def S {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({f | ∃ k ≤ n - 1, f = fun t => t ^ k} ∪
    {f | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ dω x s c = 0 ∧ f = truncPow (s - 1) c})

/-- Lemma 2.2 -/
theorem lemma22 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : x ∈ Roots n T) {g} (hm : IsMirror T x g)
    {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x) : ∫ t in (-T)..T, Φ t * g t = 0 := by
  sorry

def IsCertificate {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S x ∧ ∃ F : Finset ℝ, ∀ t ∈ Icc (-T) T, t ∉ F → 0 < Φ t * dω x 0 t

/-- Cor 2.3 (the zero mirror means g = 0 a.e.; Ω = 0 follows from the vanishing conditions) -/
theorem cor23 {n : ℕ} {T : ℝ} {x : Fin n → ℝ} (hx : x ∈ Roots n T) {Φ} (hΦ : IsCertificate T x Φ)
    {g} (hm : IsMirror T x g) : g =ᵐ[volume.restrict (Icc (-T) T)] 0 := by
  sorry

/-- Scaling -/
theorem mirror_scale {n : ℕ} {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {g} (h : IsMirror 1 x g) :
    IsMirror T (fun i => T * x i) (fun t => (T ^ n)⁻¹ * g (t / T)) := by
  sorry -- (ω_T(t)=T^n ω(t/T), Ω_T(t)=Ω(t/T) ⇒ Ω_T^{(n)}(t)=T^{-n} g(t/T))

/-- Reflection (n odd, or with sign (-1)^n in general) -/
theorem mirror_reflect {n : ℕ} (hn : Odd n) {T} {x : Fin n → ℝ} {g} (h : IsMirror T x g) :
    ∃ g', IsMirror T (fun i => - x (Fin.rev i)) g' ∧ (g' = fun t => -g (-t)) := by
  sorry -- g' = Ω(-·)^{(n)} = (-1)^n g(-·)

/-! ### Part (a) -/
def NonzeroMirror {n} (T : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ g, IsMirror T x g ∧ ¬ g =ᵐ[volume.restrict (Icc (-T) T)] 0

theorem deg1 {x : Fin 1 → ℝ} (hx : x ∈ Roots 1 1) : NonzeroMirror 1 x := sorry
theorem deg2 {x : Fin 2 → ℝ} (hx : x ∈ Roots 2 1) : NonzeroMirror 1 x := sorry
/-- Key analytic lemma of the degree 3 case: existence of v = Ω'' via the intermediate value
theorem applied to `M(B) = ∫ k B` along the segment B' → B''. -/
theorem deg3_aux {x : Fin 3 → ℝ} (hx : x ∈ Roots 3 1) (hmu : (x 0 + x 1 + x 2)/3 ≤ x 1) :
    ∃ v : ℝ → ℝ, (∃ K, LipschitzWith K v) ∧ v ≠ 0 ∧
      -- (3.3): zeros at -1, 1 and at the zeros m₁ m₂ of ω'
      v (-1) = 0 ∧ v 1 = 0 ∧ (∀ m, dω x 1 m = 0 → v m = 0) ∧
      -- (3.4) with μ = (x0+x1+x2)/3
      (∫ t in (-1:ℝ)..((x 0 + x 1 + x 2)/3), v t) = 0 ∧ (∫ t in ((x 0 + x 1 + x 2)/3)..1, v t) = 0 ∧
      (∫ t in (-1:ℝ)..1, (t - (x 0 + x 1 + x 2)/3) * v t) = 0 ∧
      -- monotonicity pattern: ↑ on [-1,x0], ↓ on [x0,x1], ↑ on [x1,x2], ↓ on [x2,1]
      MonotoneOn v (Icc (-1) (x 0)) ∧ AntitoneOn v (Icc (x 0) (x 1)) ∧
      MonotoneOn v (Icc (x 1) (x 2)) ∧ AntitoneOn v (Icc (x 2) 1) := sorry
theorem deg3 {x : Fin 3 → ℝ} (hx : x ∈ Roots 3 1) : NonzeroMirror 1 x := sorry

/-! ### Part (b) -/
def ω0 : ℝ[X] := (X + 61) * (X - 11) * (X - 15) * (X - 35)
def κ : ℝ := 171393 / 40
def q0 : ℝ → ℝ := fun t => (t - 35) * ((t - 34) ^ 2 + 71)
def pp (c : ℝ) (k : ℕ) : ℝ → ℝ := fun t => (max (c - t) 0) ^ k
def Φ0 : ℝ → ℝ := fun t => q0 t + 1440 * pp 21 1 t - κ * pp (-21) 1 t + 249 * pp 0 2 t

/-- ω'''=24(t-μ), ω''=12((t-μ)^2-σ^2) -/
def mu (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
def sigma (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - mu y) ^ 2) / 12)
theorem omega_d2 (y : Fin 4 → ℝ) (t : ℝ) :
    dω y 2 t = 12 * ((t - mu y) ^ 2 - sigma y ^ 2) := sorry   -- needs 0 ≤ ∑/12: trivial
theorem omega_d3 (y : Fin 4 → ℝ) (t : ℝ) : dω y 3 t = 24 * (t - mu y) := sorry

def τ : Fin 4 → ℝ := ![-61, 11, 15, 35]
theorem Φ0_mem : Φ0 ∈ S τ := sorry
theorem Φ0_sign (t : ℝ) (ht : t ∈ Icc (-64:ℝ) 64) (h : t ∉ ({-61, 11, 15, 35} : Set ℝ)) :
    0 < Φ0 t * dω τ 0 t := sorry   -- piecewise on the 4 intervals; nlinarith / polyrith by cases
theorem Φ0_deriv : deriv Φ0 (-61) = -7887/40 ∧ deriv Φ0 11 = 264 ∧ deriv Φ0 15 = -248 ∧ deriv Φ0 35 = 72 := sorry

/-- Prop 5.1, with the FIXED certificate (see correction below): Φ_y = Ψ_y − r_y,
r_y ∈ P_3 interpolating Ψ_y at the y_i. -/
theorem stability : ∃ ε > 0, ∀ y : Fin 4 → ℝ, (∀ i, |y i - τ i| < ε) →
    ∃ Φ, IsCertificate 64 y Φ := sorry

theorem part_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ Roots 4 1 ∧
    (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧ ∀ x ∈ U, ¬ NonzeroMirror 1 x := sorry
end Mirror
