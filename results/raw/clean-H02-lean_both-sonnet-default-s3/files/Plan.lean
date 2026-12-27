import Mathlib
open MeasureTheory Set Real NNReal
noncomputable section
namespace Heis
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- horizontal vector fields X₁ = ∂x - (y/2)∂t, X₂ = ∂y + (x/2)∂t -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p !₂[1, 0, -p 1 / 2]
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p !₂[0, 1, p 0 / 2]
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
def charSet (f : E3 → ℝ) : Set E3 := {p | W f p = 0}

/-- C^{2,α} on an open set -/
def IsC2Alpha {n : ℕ} (α : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) U

/-- embedded C^{2,α} surface without boundary (locally a regular level set) -/
def IsC2AlphaSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ IsC2Alpha α f U ∧
    (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}

/-! ### planar model -/
abbrev Pl := ℝ → ℝ → ℝ          -- curried functions on the plane

def px (u : Pl) (x y : ℝ) := deriv (fun s => u s y) x
def py (u : Pl) (x y : ℝ) := deriv (fun s => u x s) y

/-- V = (X₁f, X₂f) for f = t - g -/
def Vfield (g : Pl) (x y : ℝ) : ℝ × ℝ := (-px g x y - y/2, -py g x y + x/2)


def nrm (v : ℝ × ℝ) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- N = V/|V| (junk value 0 where V = 0) -/
def Nf (V : ℝ → ℝ → ℝ × ℝ) (x y : ℝ) : ℝ × ℝ := ((V x y).1 / nrm (V x y), (V x y).2 / nrm (V x y))

/-- planar horizontal mean curvature  H = ∂x N₁ + ∂y N₂ -/
def Hpl (V : ℝ → ℝ → ℝ × ℝ) (x y : ℝ) : ℝ :=
  px (fun a b => (Nf V a b).1) x y + py (fun a b => (Nf V a b).2) x y

/-- |DN| (Frobenius) -/
def DNnorm (N : ℝ → ℝ → ℝ × ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt (px (fun a b => (N a b).1) x y ^ 2 + py (fun a b => (N a b).1) x y ^ 2 +
             px (fun a b => (N a b).2) x y ^ 2 + py (fun a b => (N a b).2) x y ^ 2)

def Qr (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r

/-- normal form V = (x, b(x,y)); h(y) = b(0,y); E = zeros of h -/
def Vnf (b : Pl) (x y : ℝ) : ℝ × ℝ := (x, b x y)
def Eset (b : Pl) : Set ℝ := {y | b 0 y = 0}

/-- b ∈ C^{1,α}(Q_{r0}) with constants L, K -/
structure NormalFormData (b : Pl) (r0 : ℝ) (α : ℝ≥0) : Prop where
  r0_pos : 0 < r0
  r0_le : r0 ≤ 1
  c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => b p.1 p.2) (Qr r0)
  holder : ∃ K : ℝ≥0, HolderOnWith K α (fun p : ℝ × ℝ => px b p.1 p.2) (Qr r0) ∧
                      HolderOnWith K α (fun p : ℝ × ℝ => py b p.1 p.2) (Qr r0)

/-- Lemma 3.1 (normal form) -/
theorem normal_form (g : Pl) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (hg : IsC2Alpha α (fun p : EuclideanSpace ℝ (Fin 2) => g (p 0) (p 1)) univ)
    (g0 : g 0 0 = 0) (dg0 : px g 0 0 = 0 ∧ py g 0 0 = 0) :
    ∃ (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) (b : Pl) (r0 : ℝ) (Ω : Set (ℝ × ℝ)),
      IsOpen Ω ∧ (0,0) ∈ Ω ∧ R ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Φ (0,0) = (0,0) ∧
      ContDiffOn ℝ 1 Φ Ω ∧ ContDiffOn ℝ 1 Φ.symm (Φ '' Ω) ∧
      NormalFormData b r0 α ∧ b 0 0 = 0 ∧
      ∀ z ∈ Ω, R.mulVec ![(Vfield g z.1 z.2).1, (Vfield g z.1 z.2).2] =
        ![(Φ z).1, b (Φ z).1 (Φ z).2] := by sorry

/-- Lemma 4.1 -/
theorem pointwise_bound {b : Pl} {r0 : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : NormalFormData b r0 α) :
    ∃ C : ℝ, ∀ x y, (x, y) ∈ Qr r0 → Vnf b x y ≠ 0 →
      DNnorm (Nf (Vnf b)) x y ≤ C * (|b 0 y| + |x| ^ (1 + (α:ℝ)) + |x| * |py b 0 y|) / (x^2 + (b 0 y)^2) := by sorry

/-- Lemma 5.1 (the logarithmic integral), purely one-dimensional -/
theorem log_integral {h : ℝ → ℝ} {r0 : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (h0 : 0 < r0) (h1 : r0 ≤ 1) (hh : ContDiffOn ℝ 1 h (Icc (-r0) r0))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r0) r0)) (hz : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r^2 / (h y)^2) ≤ C * r := by sorry

/-- (5.4) -/
theorem main_estimate {b : Pl} {r0 : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : NormalFormData b r0 α) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ p in Qr r, ENNReal.ofReal (DNnorm (Nf (Vnf b)) p.1 p.2) ≤ ENNReal.ofReal (C * r) := by sorry

/-- (7.2) one-sided limits -/
def Npm (b : Pl) (s : ℝ) (y : ℝ) : ℝ × ℝ :=
  (s / Real.sqrt (1 + px b 0 y ^ 2), s * px b 0 y / Real.sqrt (1 + px b 0 y ^ 2))

/-- Proposition 7.1 in weak form (avoids BV theory):
 N ∈ L¹, DN ∈ L¹, and for every φ ∈ C¹_c(Q_{r0}) and components i
 ∫ N_i ∂_xφ + ∫ (∂_x N_i) φ = - ∫_E (N⁺_i - N⁻_i) φ(0,y) dy   (and similarly for ∂_y with no jump). -/
theorem prop71_weak {b : Pl} {r0 : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : NormalFormData b r0 α) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ ∧ tsupport φ ⊆ Qr r0) (i : Fin 2) :
    let Ni : ℝ → ℝ → ℝ := fun x y => if i = 0 then (Nf (Vnf b) x y).1 else (Nf (Vnf b) x y).2
    let Npi : ℝ → ℝ → ℝ := fun s y => if i = 0 then (Npm b s y).1 else (Npm b s y).2
    (∫ p in Qr r0, Ni p.1 p.2 * fderiv ℝ φ p (1, 0)) + (∫ p in Qr r0, px Ni p.1 p.2 * φ p)
      = - ∫ y in Eset b ∩ Ioo (-r0) r0, (Npi 1 y - Npi (-1) y) * φ (0, y) ∧
    (∫ p in Qr r0, Ni p.1 p.2 * fderiv ℝ φ p (0, 1)) + (∫ p in Qr r0, py Ni p.1 p.2 * φ p) = 0 := by sorry

end Heis
