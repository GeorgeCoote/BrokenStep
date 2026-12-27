import Mathlib
open MeasureTheory Set Metric Filter Topology NNReal
noncomputable section
namespace Heis

/-! ## 0. Basic objects -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := ℝ × ℝ            -- planar coordinates (Lebesgue = `volume`)

/-- `C^{1,α}` on a set: `C^1` and `D f` is `α`-Hölder. -/
def C1Hold (α : ℝ≥0) (s : Set R2) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : R2 → F) : Prop :=
  ContDiffOn ℝ 1 f s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ f) s

/-- `C^{2,α}` on a set of `R3`. -/
def C2Hold (α : ℝ≥0) (s : Set R3) (f : R3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 f s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) s

/-- The frame (1.1). -/
def e1 (p : R3) : R3 := !₂[1, 0, -(p 1) / 2]
def e2 (p : R3) : R3 := !₂[0, 1, (p 0) / 2]
def X1 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (e1 p)
def X2 (f : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ f p (e2 p)
def W (f : R3 → ℝ) (p : R3) : ℝ := √((X1 f p)^2 + (X2 f p)^2)
/-- horizontal unit normal (1.2), as a vector of `R3` -/
def hnormal (f : R3 → ℝ) (p : R3) : R3 :=
  (W f p)⁻¹ • (X1 f p • e1 p + X2 f p • e2 p)
/-- horizontal mean curvature (1.2) -/
def hmc (f : R3 → ℝ) (p : R3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- `f` is a `C^{2,α}` defining function of `S` on the open set `U`. -/
structure DefFn (α : ℝ≥0) (S : Set R3) (U : Set R3) (f : R3 → ℝ) : Prop where
  open_U : IsOpen U
  reg : C2Hold α U f
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero_set : S ∩ U = {q ∈ U | f q = 0}

/-- embedded `C^{2,α}` surface without boundary -/
def IsC2Surface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ DefFn α S U f

/-- characteristic set -/
def charSet (α : ℝ≥0) (S : Set R3) : Set R3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ DefFn α S U f ∧ W f p = 0}

/-- Only the inequality `σ ≤ C·H²` locally is used from "σ is induced by a smooth
Riemannian metric" (any such σ satisfies it, with equality up to a bounded density). -/
def IsSurfaceMeasure (S : Set R3) (σ : Measure R3) : Prop :=
  σ = σ.restrict S ∧ ∀ p ∈ S, ∃ (C : ℝ≥0) (r : ℝ), 0 < r ∧
    σ.restrict (ball p r) ≤ C • (μH[2]).restrict (S ∩ ball p r)

/-! ### Function spaces (Mathlib has no multidimensional BV / Sobolev) -/
def pd (i : Fin 2) : R2 := ![((1:ℝ), (0:ℝ)), (0, 1)] i

def LocBV1 (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ φ : R2 → ℝ, ContDiff ℝ 1 φ →
    tsupport φ ⊆ K → ∀ i, |∫ p, u p * fderiv ℝ φ p (pd i)| ≤ C * ⨆ p, |φ p|

def LocW11_1 (Ω : Set R2) (u : R2 → ℝ) : Prop :=
  ∃ g : Fin 2 → R2 → ℝ, (∀ i, LocallyIntegrableOn (g i) Ω) ∧
    ∀ φ : R2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i, ∫ p, u p * fderiv ℝ φ p (pd i) = - ∫ p, g i p * φ p

def LocBV (Ω : Set R2) (u : R2 → R3) : Prop := ∀ k, LocBV1 Ω fun p => u p k
def LocW11 (Ω : Set R2) (u : R2 → R3) : Prop := ∀ k, LocW11_1 Ω fun p => u p k

/-- a `C²` chart of `S` -/
structure IsC2Chart (S : Set R3) (ψ : R2 → R3) (Ω : Set R2) : Prop where
  open_Ω : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  immersion : ∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)
  inj : InjOn ψ Ω
  inducing : Topology.IsInducing (fun x : Ω => ψ x)
  image : ∃ O, IsOpen O ∧ ψ '' Ω = S ∩ O

/-- `u ∈ BV_loc(S ∩ U)` / `W^{1,1}_loc(S ∩ U)` via `C²` charts. -/
def SurfBVloc (S U : Set R3) (u : R3 → R3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ ψ Ω, IsC2Chart S ψ Ω ∧ ψ '' Ω ⊆ U ∧ p ∈ ψ '' Ω ∧ LocBV Ω (u ∘ ψ)
def SurfW11loc (S U : Set R3) (u : R3 → R3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ ψ Ω, IsC2Chart S ψ Ω ∧ ψ '' Ω ⊆ U ∧ p ∈ ψ '' Ω ∧ LocW11 Ω (u ∘ ψ)

/-! ## Main theorem -/
theorem main_a (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (S : Set R3) (hS : IsC2Surface α S)
    (σ : Measure R3) (hσ : IsSurfaceMeasure S σ) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∀ U f, p ∈ U → DefFn α S U f → ∃ (C : ℝ) (r : ℝ), 0 < C ∧ 0 < r ∧
      ∀ ρ, 0 < ρ → ρ < r → ball p ρ ⊆ U →
        ∫⁻ q in S ∩ ball p ρ, ENNReal.ofReal |hmc f q| ∂σ ≤ ENNReal.ofReal (C * ρ) := by
  sorry

theorem main_b (α : ℝ≥0) (hα : 0 < α ∧ α ≤ 1) (S U : Set R3) (f : R3 → ℝ)
    (hS : IsC2Surface α S) (hf : DefFn α S U f) :
    SurfBVloc S U (hnormal f) ∧
    (SurfW11loc S U (hnormal f) ↔ μH[1] (charSet α S ∩ U) = 0) := by
  sorry

end Heis
