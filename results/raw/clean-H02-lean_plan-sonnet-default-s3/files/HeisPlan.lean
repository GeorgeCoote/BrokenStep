import Mathlib
open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Heis

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev P  := ℝ × ℝ

def e (i : Fin 3) : R3 := EuclideanSpace.single i 1
def ex : P := (1, 0)
def ey : P := (0, 1)

def hd1 (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (e 0) - (p 1 / 2) * fderiv ℝ u p (e 2)
def hd2 (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (e 1) + (p 0 / 2) * fderiv ℝ u p (e 2)
def vecX1 (p : R3) : R3 := !₂[1, 0, -(p 1) / 2]
def vecX2 (p : R3) : R3 := !₂[0, 1, p 0 / 2]

def W (f : R3 → ℝ) (p : R3) : ℝ := Real.sqrt (hd1 f p ^ 2 + hd2 f p ^ 2)
def nuH (f : R3 → ℝ) (p : R3) : R3 := (hd1 f p / W f p) • vecX1 p + (hd2 f p / W f p) • vecX2 p
def Hcurv (f : R3 → ℝ) (p : R3) : ℝ :=
  hd1 (fun q => hd1 f q / W f q) p + hd2 (fun q => hd2 f q / W f q) p

def IsC2α (α : ℝ≥0) (U : Set R3) (f : R3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ x ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x,
    HolderOnWith K α (iteratedFDeriv ℝ 2 f) V
def IsC1α (α : ℝ≥0) (Ω : Set P) (b : P → ℝ) : Prop :=
  ContDiffOn ℝ 1 b Ω ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ b) Ω

structure IsDefining (α : ℝ≥0) (S : Set R3) (U : Set R3) (f : R3 → ℝ) : Prop where
  open_U : IsOpen U
  reg : IsC2α α U f
  nondeg : ∀ q ∈ U, fderiv ℝ f q ≠ 0
  zero : S ∩ U = {q ∈ U | f q = 0}

def IsSurface (α : ℝ≥0) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining α S U f

def charSet (α : ℝ≥0) (S : Set R3) : Set R3 :=
  {p ∈ S | ∀ U f, IsDefining α S U f → p ∈ U → W f p = 0}

def divP (φ : P → P) (z : P) : ℝ :=
  fderiv ℝ (fun w => (φ w).1) z ex + fderiv ℝ (fun w => (φ w).2) z ey
def BVloc (Ω : Set P) (u : P → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ φ : P → P,
    ContDiff ℝ 1 φ → tsupport φ ⊆ K → (∀ z, |(φ z).1| ≤ 1 ∧ |(φ z).2| ≤ 1) →
      |∫ z, u z * divP φ z| ≤ C
def HasWeakGrad (Ω : Set P) (u : P → ℝ) (g : P → P) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn (fun z => (g z).1) Ω ∧
  LocallyIntegrableOn (fun z => (g z).2) Ω ∧
  ∀ φ : P → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z, u z * fderiv ℝ φ z ex = -∫ z, (g z).1 * φ z) ∧
    (∫ z, u z * fderiv ℝ φ z ey = -∫ z, (g z).2 * φ z)
def W11loc (Ω : Set P) (u : P → ℝ) : Prop := IsOpen Ω ∧ ∃ g, HasWeakGrad Ω u g

def IsChart (S : Set R3) (Ω : Set P) (ψ : P → R3) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)) ∧
  Topology.IsEmbedding (Ω.domRestrict ψ) ∧ ψ '' Ω ⊆ S ∧ ∃ O, IsOpen O ∧ ψ '' Ω = S ∩ O
def SurfBVloc (S U : Set R3) (u : R3 → R3) : Prop :=
  ∀ Ω ψ, IsChart S Ω ψ → ψ '' Ω ⊆ U → ∀ i, BVloc Ω (fun z => u (ψ z) i)
def SurfW11loc (S U : Set R3) (u : R3 → R3) : Prop :=
  ∀ Ω ψ, IsChart S Ω ψ → ψ '' Ω ⊆ U → ∀ i, W11loc Ω (fun z => u (ψ z) i)

def px (F : P → ℝ) (z : P) : ℝ := fderiv ℝ F z ex
def py (F : P → ℝ) (z : P) : ℝ := fderiv ℝ F z ey
def Q (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r
def nrm (v : P) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
def normalize (V : P → P) (z : P) : P := ((V z).1 / nrm (V z), (V z).2 / nrm (V z))
def DN (N : P → P) (z : P) : ℝ :=
  Real.sqrt (px (fun w => (N w).1) z ^ 2 + py (fun w => (N w).1) z ^ 2 +
             px (fun w => (N w).2) z ^ 2 + py (fun w => (N w).2) z ^ 2)
def Vg (g : P → ℝ) (z : P) : P := (-(px g z) - z.2 / 2, -(py g z) + z.1 / 2)
def Vb (b : P → ℝ) (z : P) : P := (z.1, b z)
def trace (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)
def lt (q p : R3) : R3 := !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

axiom graph_representation (α : ℝ≥0) (S U : Set R3) (f : R3 → ℝ) (p : R3)
  (hf : IsDefining α S U f) (hp : p ∈ U) (hp0 : f p = 0) (hW : W f p = 0) :
  ∃ (Ω : Set P) (g : P → ℝ) (U' : Set R3), IsOpen Ω ∧ (p 0, p 1) ∈ Ω ∧ IsOpen U' ∧ p ∈ U' ∧
    ContDiffOn ℝ 2 g Ω ∧ (∃ K : ℝ≥0, HolderOnWith K α (fun z => iteratedFDeriv ℝ 2 g z) Ω) ∧
    S ∩ U' = {q ∈ U' | (q 0, q 1) ∈ Ω ∧ q 2 = g (q 0, q 1)}
axiom bvloc_comp (Ω Ω' : Set P) (Φ : P → P) (u : P → ℝ)
  (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : Set.InjOn Φ Ω) (hΩ : IsOpen Ω) (himg : Φ '' Ω = Ω')
  (hbl : ∃ L : ℝ≥0, LipschitzOnWith L Φ Ω ∧ ∃ L' : ℝ≥0, LipschitzOnWith L' (Function.invFunOn Φ Ω) Ω') :
  BVloc Ω' u → BVloc Ω (u ∘ Φ)
axiom w11loc_comp (Ω Ω' : Set P) (Φ : P → P) (u : P → ℝ)
  (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : Set.InjOn Φ Ω) (hΩ : IsOpen Ω) (himg : Φ '' Ω = Ω')
  (hbl : ∃ L : ℝ≥0, LipschitzOnWith L Φ Ω ∧ ∃ L' : ℝ≥0, LipschitzOnWith L' (Function.invFunOn Φ Ω) Ω') :
  W11loc Ω' u → W11loc Ω (u ∘ Φ)
def LocallyDomBy (σ : Measure R3) (S : Set R3) : Prop :=
  ∀ p ∈ S, ∃ C : ℝ≥0, ∃ r > 0, ∀ A ⊆ ball p r, MeasurableSet A → σ A ≤ C * μH[2] (A ∩ S)

theorem W_zero_iff_of_two_defining {α S U U'} {f f' : R3 → ℝ} (h : IsDefining α S U f)
    (h' : IsDefining α S U' f') {p} (hp : p ∈ S) (hpU : p ∈ U) (hpU' : p ∈ U') :
    W f p = 0 ↔ W f' p = 0 := sorry
theorem nuH_eq_sign {α S U U'} {f f' : R3 → ℝ} (h : IsDefining α S U f)
    (h' : IsDefining α S U' f') {p} (hp : p ∈ S) (hpU : p ∈ U) (hpU' : p ∈ U') (hW : W f p ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ q in 𝓝[S] p, nuH f' q = s • nuH f q := sorry
theorem hd_comp_lt (q : R3) (u : R3 → ℝ) (p : R3) :
    hd1 (u ∘ lt q) p = hd1 u (lt q p) ∧ hd2 (u ∘ lt q) p = hd2 u (lt q p) := sorry
theorem Hcurv_graph (g : P → ℝ) (hg : ContDiff ℝ 2 g) (z : P) (hz : Vg g z ≠ 0) (t : ℝ) :
    Hcurv (fun q => q 2 - g (q 0, q 1)) !₂[z.1, z.2, t]
      = px (fun w => (normalize (Vg g) w).1) z + py (fun w => (normalize (Vg g) w).2) z := sorry
theorem Hcurv_sq_le (N : P → P) (z : P) :
    (px (fun w => (N w).1) z + py (fun w => (N w).2) z) ^ 2 ≤ 2 * DN N z ^ 2 := sorry
theorem curl_Vg (g : P → ℝ) (hg : ContDiff ℝ 2 g) (z : P) :
    px (fun w => (Vg g w).2) z - py (fun w => (Vg g w).1) z = 1 := sorry

theorem normal_form (α : ℝ≥0) (hα : 0 < α) (V : P → P) (Ω₀ : Set P) (hΩ₀ : IsOpen Ω₀)
    (h0 : (0:P) ∈ Ω₀)
    (hV : IsC1α α Ω₀ (fun z => (V z).1) ∧ IsC1α α Ω₀ (fun z => (V z).2)) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, px (fun w => (V w).2) z - py (fun w => (V w).1) z = 1) :
    ∃ (Ω : Set P) (R : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ : P → P) (b : P → ℝ),
      IsOpen Ω ∧ (0:P) ∈ Ω ∧ Ω ⊆ Ω₀ ∧ R ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      IsC1α α (Φ '' Ω) b ∧ b 0 = 0 ∧ IsOpen (Φ '' Ω) ∧
      IsC1α α Ω (fun z => (Φ z).1) ∧ IsC1α α Ω (fun z => (Φ z).2) ∧
      Set.InjOn Φ Ω ∧ (∀ z ∈ Ω, Ψ (Φ z) = z) ∧ Φ 0 = 0 ∧
      (∃ L : ℝ≥0, LipschitzOnWith L Φ Ω ∧ LipschitzOnWith L Ψ (Φ '' Ω)) ∧
      ∀ w ∈ Φ '' Ω, (R.mulVec ![(V (Ψ w)).1, (V (Ψ w)).2]) 0 = w.1 ∧
                    (R.mulVec ![(V (Ψ w)).1, (V (Ψ w)).2]) 1 = b w := sorry

theorem pointwise_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (b : P → ℝ) (hb : IsC1α α (Q r₀) b) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, Vb b z ≠ 0 →
      DN (normalize (Vb b)) z ≤
        C * (|trace b z.2| + |z.1| ^ (1 + (α:ℝ)) + |z.1| * |deriv (trace b) z.2|)
          / (z.1 ^ 2 + trace b z.2 ^ 2) := sorry

theorem x_integrals (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in -r..r, |h| / (x^2 + h^2) ≤ Real.pi ∧
    ∫ x in -r..r, |x| / (x^2 + h^2) = Real.log (1 + r^2 / h^2) := sorry

theorem integral_DN_le (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (b : P → ℝ) (hb : IsC1α α (Q r₀) b) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Q r, ENNReal.ofReal (DN (normalize (Vb b)) z) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + (α:ℝ)) +
          ∫ y in -r..r, |deriv (trace b) y| * Real.log (1 + r ^ 2 / trace b y ^ 2))) := sorry

theorem log_integral (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀,
      ∫ y in -r..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry

theorem DN_le_linear (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (b : P → ℝ) (hb : IsC1α α (Q r₀) b) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫⁻ z in Q r, ENNReal.ofReal (DN (normalize (Vb b)) z)
      ≤ ENNReal.ofReal (C * r) := sorry

theorem Vb_zero_null (b : P → ℝ) : volume {z : P | Vb b z = 0} = 0 := sorry

def Eset (b : P → ℝ) (r₀ : ℝ) : Set ℝ := {y ∈ Ioo (-r₀) r₀ | trace b y = 0}
def Nplus (b : P → ℝ) (y : ℝ) : P :=
  (1 / Real.sqrt (1 + px b (0, y) ^ 2), px b (0, y) / Real.sqrt (1 + px b (0, y) ^ 2))

theorem N_limits (α : ℝ≥0) (r₀ : ℝ) (b : P → ℝ) (hb : IsC1α α (Q r₀) b) (hb0 : b 0 = 0)
    {y} (hy : y ∈ Eset b r₀) :
    Tendsto (fun x => normalize (Vb b) (x, y)) (𝓝[>] 0) (𝓝 (Nplus b y)) ∧
    Tendsto (fun x => normalize (Vb b) (x, y)) (𝓝[<] 0)
      (𝓝 ((-(Nplus b y).1, -(Nplus b y).2))) := sorry

theorem N_integration_by_parts (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (b : P → ℝ) (hb : IsC1α α (Q r₀) b) (hb0 : b 0 = 0)
    (φ : P → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Q r₀) :
    let N := normalize (Vb b)
    ∀ i : Fin 2,
      let Ni : P → ℝ := fun z => if i = 0 then (N z).1 else (N z).2
      let Np : ℝ → ℝ := fun y => if i = 0 then (Nplus b y).1 else (Nplus b y).2
      (∫ z, Ni z * px φ z = -(∫ z, px Ni z * φ z) - ∫ y in Eset b r₀, 2 * Np y * φ (0, y)) ∧
      (∫ z, Ni z * py φ z = -(∫ z, py Ni z * φ z)) := sorry

theorem N_bv (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (b : P → ℝ) (hb : IsC1α α (Q r₀) b) (hb0 : b 0 = 0) :
    BVloc (Q r₀) (fun z => (normalize (Vb b) z).1) ∧ BVloc (Q r₀) (fun z => (normalize (Vb b) z).2) := sorry

theorem N_w11_iff (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (b : P → ℝ) (hb : IsC1α α (Q r₀) b) (hb0 : b 0 = 0) :
    (W11loc (Q r₀) (fun z => (normalize (Vb b) z).1) ∧ W11loc (Q r₀) (fun z => (normalize (Vb b) z).2))
      ↔ volume (Eset b r₀) = 0 := sorry

theorem main_a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set R3) (hS : IsSurface α S)
    (σ : Measure R3) (hσ : LocallyDomBy σ S) :
    σ (charSet α S) = 0 ∧
    ∀ p ∈ S, ∀ U f, IsDefining α S U f → p ∈ U →
      ∃ C : ℝ, ∃ rp > 0, ball p rp ⊆ U ∧ ∀ r ∈ Ioo 0 rp,
        ∫⁻ q in S ∩ ball p r, ENNReal.ofReal |Hcurv f q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry

theorem main_b (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set R3) (U : Set R3) (f : R3 → ℝ)
    (hf : IsDefining α S U f) :
    SurfBVloc S U (nuH f) ∧ (SurfW11loc S U (nuH f) ↔ μH[1] (charSet α S ∩ U) = 0) := sorry

end Heis
