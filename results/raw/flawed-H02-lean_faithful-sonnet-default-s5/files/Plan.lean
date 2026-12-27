import Mathlib

open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal

noncomputable section
namespace HeisenbergCurvature

/-! ## 0. Definitions -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- planar coordinates `(x,y)`; planar vector fields take values in `Fin 2 → ℝ`. -/
abbrev P := ℝ × ℝ

/-- the vector fields `X₁ = ∂x − (y/2)∂t`, `X₂ = ∂y + (x/2)∂t` at the point `p` -/
def X1vec (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2vec (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X1vec p)
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p (X2vec p)
/-- `W = ((X₁f)² + (X₂f)²)^{1/2}` -/
def W (f : E3 → ℝ) (p : E3) : ℝ := √((X1 f p) ^ 2 + (X2 f p) ^ 2)
/-- horizontal unit normal (1.2), as a vector of `ℝ³` -/
def hnormal (f : E3 → ℝ) (p : E3) : E3 :=
  (X1 f p / W f p) • X1vec p + (X2 f p / W f p) • X2vec p
/-- horizontal mean curvature (1.2) -/
def hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p
/-- horizontal plane `D_p` -/
def Dplane (p : E3) : Submodule ℝ E3 := Submodule.span ℝ {X1vec p, X2vec p}

/-- `C^{1,α}` on a set: `C¹` with `α`-Hölder derivative (planar domain). -/
def IsC1α {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0)
    (u : P → F) (s : Set P) : Prop :=
  ContDiffOn ℝ 1 u s ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ u) s

/-- `C^{2,α}` on a subset of `ℝ³` (locally Hölder second derivative). -/
def IsC2α (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ K : ℝ≥0,
    HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) V

/-- `f` is a local `C^{2,α}` defining function of `S` on the open set `U`. -/
structure IsDefiningFunction (α : ℝ≥0) (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop where
  open_U : IsOpen U
  smooth : IsC2α α f U
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zero_set : S ∩ U = {p ∈ U | f p = 0}

/-- embedded surface without boundary of class `C^{2,α}` -/
def IsEmbeddedSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFunction α S U f

/-- characteristic set `C(S) = {p ∈ S : T_pS = D_p}` -/
def charSet (S : Set E3) : Set E3 :=
  {p ∈ S | Submodule.span ℝ (tangentConeAt ℝ S p) = Dplane p}

/-- What is used about the Riemannian surface measure `σ`: it lives on `S` and has locally a
bounded density w.r.t. the 2‑dim. Hausdorff measure.  (Any smooth Riemannian metric gives such
a `σ`; the proof only uses this upper bound.) -/
def IsSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ p ∈ S, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, σ.restrict U ≤ C • (μH[2]).restrict S

/-! ### Planar BV / Sobolev (Mathlib has neither) -/

/-- partial derivatives -/
def px (u : P → ℝ) (z : P) : ℝ := deriv (fun s => u (s, z.2)) z.1
def py (u : P → ℝ) (z : P) : ℝ := deriv (fun s => u (z.1, s)) z.2
def pd (j : Fin 2) (u : P → ℝ) : P → ℝ := if j = 0 then px u else py u

def TestFn (Ω : Set P) (φ : P → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `u ∈ BV(Ω; ℝⁿ)`: `L¹` and bounded variation, tested against `C¹_c` matrix fields `φ`, `|φ| ≤ 1` -/
def IsBVOn {n : ℕ} (u : P → Fin n → ℝ) (Ω : Set P) : Prop :=
  IsOpen Ω ∧ (∀ i, IntegrableOn (fun z => u z i) Ω) ∧ ∃ M : ℝ,
    ∀ φ : Fin n → Fin 2 → P → ℝ, (∀ i j, TestFn Ω (φ i j)) →
      (∀ z, ∑ i, ∑ j, φ i j z ^ 2 ≤ 1) →
      ∫ z in Ω, ∑ i, ∑ j, u z i * pd j (φ i j) z ≤ M

/-- `u ∈ W^{1,1}(Ω; ℝⁿ)` (weak derivative `G ∈ L¹`) -/
def IsW11On {n : ℕ} (u : P → Fin n → ℝ) (Ω : Set P) : Prop :=
  IsOpen Ω ∧ (∀ i, IntegrableOn (fun z => u z i) Ω) ∧
  ∃ G : P → Fin n → Fin 2 → ℝ, (∀ i j, IntegrableOn (fun z => G z i j) Ω) ∧
    ∀ i j φ, TestFn Ω φ → ∫ z in Ω, u z i * pd j φ z = -∫ z in Ω, G z i j * φ z

def IsBVLoc {n : ℕ} (u : P → Fin n → ℝ) (Ω : Set P) : Prop :=
  ∀ z ∈ Ω, ∃ V ⊆ Ω, z ∈ V ∧ IsBVOn u V
def IsW11Loc {n : ℕ} (u : P → Fin n → ℝ) (Ω : Set P) : Prop :=
  ∀ z ∈ Ω, ∃ V ⊆ Ω, z ∈ V ∧ IsW11On u V

/-- `C²` chart of `S`: `ψ : Ω → S` an embedding onto a relatively open set, immersion. -/
structure IsC2Chart (S : Set E3) (ψ : P → E3) (Ω : Set P) : Prop where
  open_Ω : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  embedding : Topology.IsEmbedding (Ω.domRestrict ψ)
  open_in_S : ∃ O : Set E3, IsOpen O ∧ O ∩ S = ψ '' Ω

/-- `ν ∈ BV_loc(S)`, `W^{1,1}_loc(S)` through `C²` charts -/
def IsBVLocSurface (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ ψ Ω, IsC2Chart S ψ Ω → IsBVLoc (fun z => fun i : Fin 3 => ν (ψ z) i) Ω
def IsW11LocSurface (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ ψ Ω, IsC2Chart S ψ Ω → IsW11Loc (fun z => fun i : Fin 3 => ν (ψ z) i) Ω

/-! ## Main theorem -/

theorem theorem_1_1a (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsEmbeddedSurface α S) (σ : Measure E3) (hσ : IsSurfaceMeasure S σ) :
    σ (charSet S) = 0 ∧
    ∀ p ∈ S, ∀ U f, IsDefiningFunction α S U f → p ∈ U →
      ∃ C > 0, ∃ rp > 0, ∀ r, 0 < r → r < rp →
        ∫⁻ x in S ∩ Metric.ball p r, ENNReal.ofReal |hmc f x| ∂σ ≤ ENNReal.ofReal (C * r) := by
  sorry

theorem theorem_1_1a_locInt (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsEmbeddedSurface α S) (σ : Measure E3) (hσ : IsSurfaceMeasure S σ)
    (U : Set E3) (f : E3 → ℝ) (hf : IsDefiningFunction α S U f) :
    LocallyIntegrableOn (hmc f) (S ∩ U) (σ.restrict S) := by
  sorry

theorem theorem_1_1b (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set E3)
    (hS : IsEmbeddedSurface α S) (U : Set E3) (f : E3 → ℝ) (hf : IsDefiningFunction α S U f) :
    IsBVLocSurface (S ∩ U) (hnormal f) ∧
    (IsW11LocSurface (S ∩ U) (hnormal f) ↔ μH[1] (charSet S ∩ U) = 0) := by
  sorry

/-! ## 1. Preliminaries (Section 2) -/

/-- left translation: affine, determinant 1 -/
def leftTrans (a p : E3) : E3 :=
  !₂[a 0 + p 0, a 1 + p 1, a 2 + p 2 + (a 0 * p 1 - a 1 * p 0) / 2]

/-- left translations preserve `X₁,X₂`, hence `C(S)`, `ν`, `H` -/
lemma X1_leftTrans (a : E3) (f : E3 → ℝ) (p : E3) :
    X1 (f ∘ leftTrans a) p = X1 f (leftTrans a p) := sorry
lemma X2_leftTrans (a : E3) (f : E3 → ℝ) (p : E3) :
    X2 (f ∘ leftTrans a) p = X2 f (leftTrans a p) := sorry
lemma charSet_leftTrans (a : E3) (S : Set E3) :
    charSet (leftTrans a ⁻¹' S) = leftTrans a ⁻¹' charSet S := sorry
lemma hmc_leftTrans (a : E3) (f : E3 → ℝ) (p : E3) :
    hmc (f ∘ leftTrans a) p = hmc f (leftTrans a p) := sorry

/-- `p ∈ C(S)` iff `X₁f = X₂f = 0` at `p`, for any defining function (tangent cone = `ker df`) -/
lemma mem_charSet_iff (α : ℝ≥0) {S U f} (hf : IsDefiningFunction α S U f) {p} (hp : p ∈ S ∩ U) :
    p ∈ charSet S ↔ X1 f p = 0 ∧ X2 f p = 0 := sorry

/-- `|H|` does not depend on the defining function: two defining functions differ by a factor
`λ ≠ 0`, and `H` changes at most by a sign on `S \ C(S)` (`|ν|=1`, so the radial term vanishes) -/
lemma abs_hmc_indep (α : ℝ≥0) {S U₁ U₂ f₁ f₂} (h₁ : IsDefiningFunction α S U₁ f₁)
    (h₂ : IsDefiningFunction α S U₂ f₂) {p} (hp : p ∈ S ∩ U₁ ∩ U₂) (hc : p ∉ charSet S) :
    |hmc f₁ p| = |hmc f₂ p| := sorry

/-- the planar field `V = (X₁f, X₂f)` for `f = t - g(x,y)`, formula (2.1) -/
def Vg (g : P → ℝ) (z : P) : Fin 2 → ℝ := ![-px g z - z.2 / 2, -py g z + z.1 / 2]
def graphDef (g : P → ℝ) (p : E3) : ℝ := p 2 - g (p 0, p 1)

lemma X_graphDef (g : P → ℝ) (p : E3) (hg : DifferentiableAt ℝ g (p 0, p 1)) :
    X1 (graphDef g) p = Vg g (p 0, p 1) 0 ∧ X2 (graphDef g) p = Vg g (p 0, p 1) 1 := sorry

/-- (2.3): `∂x V₂ − ∂y V₁ = 1` (symmetry of the second derivative of `g`) -/
lemma curl_Vg (g : P → ℝ) (Ω : Set P) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ z ∈ Ω, px (fun w => Vg g w 1) z - py (fun w => Vg g w 0) z = 1 := sorry

/-- Euclidean norm of the planar derivative (Frobenius norm of the Jacobian) -/
def Dnorm (N : P → Fin 2 → ℝ) (z : P) : ℝ :=
  √(∑ i, ((px (fun w => N w i) z) ^ 2 + (py (fun w => N w i) z) ^ 2))

/-- normalised field `N = V/|V|` -/
def Nof (V : P → Fin 2 → ℝ) (z : P) : Fin 2 → ℝ :=
  (√((V z 0) ^ 2 + (V z 1) ^ 2))⁻¹ • V z

/-- (2.2): `H = ∂xN₁+∂yN₂` on `V ≠ 0` -/
lemma hmc_graph (g : P → ℝ) (p : E3) (hV : Vg g (p 0, p 1) ≠ 0) :
    hmc (graphDef g) p =
      px (fun w => Nof (Vg g) w 0) (p 0, p 1) + py (fun w => Nof (Vg g) w 1) (p 0, p 1) := sorry

/-- and `ν = (N₁, N₂, (xN₂ − yN₁)/2)` in `ℝ³` -/
lemma hnormal_graph (g : P → ℝ) (p : E3) (hV : Vg g (p 0, p 1) ≠ 0) :
    hnormal (graphDef g) p =
      !₂[Nof (Vg g) (p 0, p 1) 0, Nof (Vg g) (p 0, p 1) 1,
        (p 0 * Nof (Vg g) (p 0, p 1) 1 - p 1 * Nof (Vg g) (p 0, p 1) 0) / 2] := sorry

/-- `|H|² ≤ 2|DN|²` -/
lemma hmc_sq_le (N : P → Fin 2 → ℝ) (z : P) :
    (px (fun w => N w 0) z + py (fun w => N w 1) z) ^ 2 ≤ 2 * Dnorm N z ^ 2 := sorry

/-- near a characteristic point (translated to `0`), the surface is a `C^{2,α}` graph over
`{t=0}` with `g 0 = 0`, `∇g 0 = 0` (implicit function theorem) and the projection of `C(S)` is
`{V = 0}`. -/
lemma graph_chart (α : ℝ≥0) {S U f} (hf : IsDefiningFunction α S U f)
    (hp : (0 : E3) ∈ charSet S ∩ U) :
    ∃ (Ω : Set P) (g : P → ℝ), IsOpen Ω ∧ (0 : P) ∈ Ω ∧ ContDiffOn ℝ 2 g Ω ∧
      (∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ g)) Ω) ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      ∃ O : Set E3, IsOpen O ∧ (0 : E3) ∈ O ∧
        S ∩ O = {p ∈ O | p 2 = g (p 0, p 1)} ∧
        (charSet S ∩ O) = {p ∈ O | p 2 = g (p 0, p 1) ∧ Vg g (p 0, p 1) = 0} := sorry

/-! ## 2. Normal form (Section 3) -/

def orthM (R : Matrix (Fin 2) (Fin 2) ℝ) : Prop := R ∈ Matrix.orthogonalGroup (Fin 2) ℝ

/-- Lemma 3.1.  Only uses `V ∈ C^{1,α}`, `V(0)=0`, `∂xV₂−∂yV₁=1` at `0`. Proof: some column of
`DV(0)` is non-zero; rotate so that `∂₁Z₁(0)>0`, take `Φ = (Z₁, y)` (or `(Z₁, x)`), inverse
function theorem in `C^{1,α}`. -/
lemma normal_form (α : ℝ≥0) (V : P → Fin 2 → ℝ) (Ω₀ : Set P) (hΩ₀ : IsOpen Ω₀)
    (h0 : (0:P) ∈ Ω₀) (hV : IsC1α α V Ω₀) (hV0 : V 0 = 0)
    (hcurl : px (fun w => V w 1) 0 - py (fun w => V w 0) 0 = 1) :
    ∃ (Ω : Set P) (R : Matrix (Fin 2) (Fin 2) ℝ) (Φ : PartialHomeomorph P P) (b : P → ℝ),
      orthM R ∧ IsOpen Ω ∧ (0:P) ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ Φ.source ∧ Φ 0 = 0 ∧
      IsOpen (Φ '' Ω) ∧
      IsC1α α Φ Ω ∧ IsC1α α Φ.symm (Φ '' Ω) ∧
      (∃ M, ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ w ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm w‖ ≤ M) ∧
      IsC1α α b (Φ '' Ω) ∧ b 0 = 0 ∧
      ∀ w ∈ Φ '' Ω, R.mulVec (V (Φ.symm w)) = ![w.1, b w] := sorry

/-- the normal form field `Ṽ = (x, b)` and `Ñ = Ṽ/|Ṽ|` -/
def Vb (b : P → ℝ) (z : P) : Fin 2 → ℝ := ![z.1, b z]
def Nb (b : P → ℝ) (z : P) : Fin 2 → ℝ := Nof (Vb b) z
/-- the trace `h(y) = b(0,y)` -/
def trace_h (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)
/-- zero set of the trace -/
def Eset (b : P → ℝ) : Set ℝ := {y | b (0, y) = 0}

def Qr (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r
def disc (r : ℝ) : Set P := {z | z.1 ^ 2 + z.2 ^ 2 < r ^ 2}

/-- zero set of `Ṽ` is `{0} × E`, contained in a `C¹` curve (null) -/
lemma zero_set_Vb (b : P → ℝ) : {z | Vb b z = 0} = {0} ×ˢ Eset b := sorry
lemma volume_zero_set_Vb (b : P → ℝ) (hb : Continuous b) :
    volume ({z | Vb b z = 0} : Set P) = 0 := sorry

/-- chain rule bound: `|D(RᵀÑ∘Φ)| ≤ C |DÑ|∘Φ` -/
lemma dnorm_comp_le (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : orthM R) (Φ : P → P)
    (Ñ : P → Fin 2 → ℝ) (M : ℝ) (z : P) (hΦ : DifferentiableAt ℝ Φ z)
    (hM : ‖fderiv ℝ Φ z‖ ≤ M) (hÑ : DifferentiableAt ℝ Ñ (Φ z)) :
    Dnorm (fun w => R.transpose.mulVec (Ñ (Φ w))) z ≤ 2 * M * Dnorm Ñ (Φ z) := sorry

/-- (3.3), via `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` for `Φ`. -/
lemma change_of_variables_bound {Φ : PartialHomeomorph P P} {Ω : Set P}
    (hΩ : Ω ⊆ Φ.source) (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΦinv : ContDiffOn ℝ 1 Φ.symm (Φ '' Ω))
    (Φ0 : Φ 0 = 0) (hΩo : IsOpen Ω) (h0 : (0:P) ∈ Ω)
    (M : ℝ) (hM : ∀ w ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm w‖ ≤ M) (F : P → ℝ≥0∞) :
    ∃ Λ r₁ : ℝ, 0 < Λ ∧ 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ →
      disc r ⊆ Ω ∧ Φ '' disc r ⊆ Qr (Λ * r) ∧
      ∫⁻ z in disc r, F z ≤ ENNReal.ofReal (M ^ 2) * ∫⁻ w in Qr (Λ * r), F (Φ.symm w) := sorry

/-! ## 3. Pointwise bound (Section 4) -/

/-- (4.2) -/
lemma Dnorm_Nb_eq (b : P → ℝ) (z : P) (hz : Vb b z ≠ 0) (hb : DifferentiableAt ℝ b z) :
    Dnorm (Nb b) z = √((b z - z.1 * px b z) ^ 2 / (z.1 ^ 2 + b z ^ 2) ^ 2 +
                      (z.1 * py b z) ^ 2 / (z.1 ^ 2 + b z ^ 2) ^ 2) := sorry

/-- Lemma 4.1 -/
lemma pointwise_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : P → ℝ) (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (hb : IsC1α α b (Qr r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ z ∈ Qr r₀, Vb b z ≠ 0 →
      Dnorm (Nb b) z ≤ C * (|trace_h b z.2| + |z.1| ^ (1 + (α:ℝ)) +
          |z.1| * |deriv (trace_h b) z.2|) / (z.1 ^ 2 + trace_h b z.2 ^ 2) := sorry

/-- one-variable integrals used right after (4.1) -/
lemma integral_h_over (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ π := sorry
lemma integral_x_over (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := sorry
lemma holder_term_le (α : ℝ≥0) (x h : ℝ) (hx : x ≠ 0) :
    |x| ^ (1 + (α:ℝ)) / (x ^ 2 + h ^ 2) ≤ |x| ^ ((α:ℝ) - 1) := sorry

/-- (4.3).  In Lean, `log (1 + r²/0) = log 1 = 0`, matching the paper's convention. -/
lemma lintegral_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : P → ℝ) (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (hb : IsC1α α b (Qr r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Qr r, ENNReal.ofReal (Dnorm (Nb b) z) ≤
        ENNReal.ofReal (C * (r + r ^ (1 + (α:ℝ)) +
          ∫ y in (-r)..r, |deriv (trace_h b) y| * Real.log (1 + r ^ 2 / (trace_h b y) ^ 2))) :=
  sorry

/-! ## 4. The logarithmic integral (Section 5) -/

def Fr (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)

/-- (5.2) scaling: `∫_{-Lr}^{Lr} F_r^p = c_p^p r`, finite for `1 ≤ p < ∞`. -/
lemma Fr_scaling (L p : ℝ) (hp : 1 ≤ p) (hL : 0 < L) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r, 0 < r → ∫ τ in (-(L*r))..(L*r), Fr r τ ^ p = c ^ p * r := sorry
lemma Fr_integrable (L : ℝ) (hL : 0 < L) (r : ℝ) (hr : 0 < r) :
    IntervalIntegrable (Fr r) volume (-(L*r)) (L*r) := sorry

/-- (5.3) substitution on an interval of strict monotonicity
(`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`) -/
lemma subst_monotone (h : ℝ → ℝ) (I : Set ℝ) (hI : IsOpen I)
    (hmono : StrictMonoOn h I ∨ StrictAntiOn h I)
    (hd : ∀ y ∈ I, HasDerivAt h (deriv h y) y) (F : ℝ → ℝ) :
    ∫⁻ y in I, ENNReal.ofReal (|deriv h y| * F (h y)) =
      ∫⁻ τ in h '' I, ENNReal.ofReal (F τ) := sorry

/-- an open subset of `ℝ` is a countable disjoint union of open intervals -/
lemma open_set_intervals (s : Set ℝ) (hs : IsOpen s) :
    ∃ (a b : ℕ → ℝ), (∀ j, a j < b j) ∧ s = ⋃ j, Ioo (a j) (b j) ∧
      Pairwise (Function.onFun Disjoint fun j => Ioo (a j) (b j)) := sorry

/-- Lemma 5.1 -/
lemma log_integral_bound (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (h : ℝ → ℝ) (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀))
    (hK : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / (h y) ^ 2) ≤ C * r := sorry

/-- (5.4) -/
lemma main_estimate (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : P → ℝ) (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (hb : IsC1α α b (Qr r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ z in Qr r, ENNReal.ofReal (Dnorm (Nb b) z) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 5. Proof of (a) (Section 6) -/

/-- local density: Hausdorff measure of a `C¹` graph is bounded by `Lip²·Lebesgue`
(`LipschitzOnWith.hausdorffMeasure_image_le`, plus `μH[2] = c • volume` on `ℝ²`) -/
lemma graph_integral_le (g : P → ℝ) (Ω : Set P) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (A : Set P) (hA : A ⊆ Ω) (hAc : IsCompact (closure A)) (hAΩ : closure A ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ F : E3 → ℝ≥0∞,
      ∫⁻ p in {p : E3 | (p 0, p 1) ∈ A ∧ p 2 = g (p 0, p 1)}, F p ∂μH[2] ≤
        C * ∫⁻ z in A, F !₂[z.1, z.2, g z] := sorry

lemma graph_null (g : P → ℝ) (Ω : Set P) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (A : Set P) (hA : A ⊆ Ω) (hvol : volume A = 0) :
    μH[2] {p : E3 | (p 0, p 1) ∈ A ∧ p 2 = g (p 0, p 1)} = 0 := sorry

/-- noncharacteristic case: `H` is continuous, `σ(S∩B(p,r)) ≤ C r²` -/
lemma noncharacteristic_case (α : ℝ≥0) {S U f} (hf : IsDefiningFunction α S U f)
    (σ : Measure E3) (hσ : IsSurfaceMeasure S σ) {p} (hp : p ∈ S ∩ U) (hc : p ∉ charSet S) :
    ∃ C > 0, ∃ rp > 0, ∀ r, 0 < r → r < rp →
      ∫⁻ x in S ∩ Metric.ball p r, ENNReal.ofReal |hmc f x| ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- Characteristic case at `0` (after a left translation): chain
`(2.2) → (3.3) → (5.4)`. -/
lemma characteristic_case_at_zero (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) {S U f}
    (hf : IsDefiningFunction α S U f) (σ : Measure E3) (hσ : IsSurfaceMeasure S σ)
    (hp : (0:E3) ∈ charSet S ∩ U) :
    (∃ ε > 0, σ (charSet S ∩ Metric.ball 0 ε) = 0) ∧ ∃ C > 0, ∃ rp > 0, ∀ r, 0 < r → r < rp →
      ∫⁻ x in S ∩ Metric.ball 0 r, ENNReal.ofReal |hmc f x| ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 6. The horizontal normal (Section 7) -/

/- Standard BV facts (Ambrosio–Fusco–Pallara).  Axioms. -/

/-- Trace + Gauss–Green on the half square `Q⁺ = (0,r)×(-r,r)` (AFP Thm 3.87) for
`u ∈ BV(Q⁺) ∩ C¹(Q⁺)`: there is `T ∈ L¹(-r,r)` with
`∫_{Q⁺} u ∂_xφ = -∫_{Q⁺} ∂_xu φ - ∫ T φ(0,y) dy` for `φ ∈ C¹_c((-r,r)²)`, and if `u(x,·) → w`
in `L¹` as `x↓0` then `T = w`.  (Here `Du = ∇u dxdy` as `u ∈ C¹`, with `∇u ∈ L¹`.) -/
axiom bv_trace_right (r : ℝ) (hr : 0 < r) (u : P → ℝ)
    (hu : IsBVOn (fun z (_ : Fin 1) => u z) (Ioo 0 r ×ˢ Ioo (-r) r))
    (hC1 : ContDiffOn ℝ 1 u (Ioo 0 r ×ˢ Ioo (-r) r)) :
    ∃ T : ℝ → ℝ, IntegrableOn T (Ioo (-r) r) ∧
      (∀ φ, TestFn (Ioo (-r) r ×ˢ Ioo (-r) r) φ →
        ∫ z in Ioo 0 r ×ˢ Ioo (-r) r, u z * px φ z =
          -(∫ z in Ioo 0 r ×ˢ Ioo (-r) r, px u z * φ z) - ∫ y in Ioo (-r) r, T y * φ (0, y)) ∧
      ∀ w : ℝ → ℝ, Tendsto (fun x => ∫ y in Ioo (-r) r, |u (x, y) - w y|) (𝓝[>] 0) (𝓝 0) →
        T =ᵐ[volume.restrict (Ioo (-r) r)] w

/-- the mirror statement on `Q⁻ = (-r,0)×(-r,r)` -/
axiom bv_trace_left (r : ℝ) (hr : 0 < r) (u : P → ℝ)
    (hu : IsBVOn (fun z (_ : Fin 1) => u z) (Ioo (-r) 0 ×ˢ Ioo (-r) r))
    (hC1 : ContDiffOn ℝ 1 u (Ioo (-r) 0 ×ˢ Ioo (-r) r)) :
    ∃ T : ℝ → ℝ, IntegrableOn T (Ioo (-r) r) ∧
      (∀ φ, TestFn (Ioo (-r) r ×ˢ Ioo (-r) r) φ →
        ∫ z in Ioo (-r) 0 ×ˢ Ioo (-r) r, u z * px φ z =
          -(∫ z in Ioo (-r) 0 ×ˢ Ioo (-r) r, px u z * φ z) + ∫ y in Ioo (-r) r, T y * φ (0, y)) ∧
      ∀ w : ℝ → ℝ, Tendsto (fun x => ∫ y in Ioo (-r) r, |u (x, y) - w y|) (𝓝[<] 0) (𝓝 0) →
        T =ᵐ[volume.restrict (Ioo (-r) r)] w

/-- BV and `W^{1,1}` are stable under `C¹` diffeomorphisms with bounded derivatives
(AFP Thm 3.16 and its `W^{1,1}` analogue) -/
axiom bv_comp_diffeo {n : ℕ} (u : P → Fin n → ℝ) (Φ : PartialHomeomorph P P) (Ω : Set P)
    (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΦ' : ContDiffOn ℝ 1 Φ.symm (Φ '' Ω))
    (hsrc : Ω ⊆ Φ.source) (M : ℝ) (h1 : ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M)
    (h2 : ∀ w ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm w‖ ≤ M) :
    IsBVOn u (Φ '' Ω) ↔ IsBVOn (fun z => u (Φ z)) Ω
axiom w11_comp_diffeo {n : ℕ} (u : P → Fin n → ℝ) (Φ : PartialHomeomorph P P) (Ω : Set P)
    (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΦ' : ContDiffOn ℝ 1 Φ.symm (Φ '' Ω))
    (hsrc : Ω ⊆ Φ.source) (M : ℝ) (h1 : ∀ z ∈ Ω, ‖fderiv ℝ Φ z‖ ≤ M)
    (h2 : ∀ w ∈ Φ '' Ω, ‖fderiv ℝ Φ.symm w‖ ≤ M) :
    IsW11On u (Φ '' Ω) ↔ IsW11On (fun z => u (Φ z)) Ω
/-- Leibniz rule: products with `C¹` functions with bounded derivative, sums, components -/
axiom bv_mul_C1 {n : ℕ} (u : P → Fin n → ℝ) (a : P → ℝ) (Ω : Set P) (ha : ContDiff ℝ 1 a)
    (hu : IsBVOn u Ω) (hb : ∃ M, ∀ z ∈ Ω, |a z| ≤ M ∧ ‖fderiv ℝ a z‖ ≤ M) :
    IsBVOn (fun z i => a z * u z i) Ω
axiom w11_mul_C1 {n : ℕ} (u : P → Fin n → ℝ) (a : P → ℝ) (Ω : Set P) (ha : ContDiff ℝ 1 a)
    (hu : IsW11On u Ω) (hb : ∃ M, ∀ z ∈ Ω, |a z| ≤ M ∧ ‖fderiv ℝ a z‖ ≤ M) :
    IsW11On (fun z i => a z * u z i) Ω
axiom bv_add {n : ℕ} (u v : P → Fin n → ℝ) (Ω : Set P) (hu : IsBVOn u Ω) (hv : IsBVOn v Ω) :
    IsBVOn (fun z => u z + v z) Ω
axiom w11_add {n : ℕ} (u v : P → Fin n → ℝ) (Ω : Set P) (hu : IsW11On u Ω)
    (hv : IsW11On v Ω) : IsW11On (fun z => u z + v z) Ω

/-- lower semicontinuity (provable: pass to the limit in the integration by parts) -/
lemma bv_of_approx {n : ℕ} (u : P → Fin n → ℝ) (Ω : Set P) (hΩ : IsOpen Ω)
    (hfin : volume Ω < ⊤)
    (uε : ℕ → P → Fin n → ℝ) (hC1 : ∀ k i, ContDiffOn ℝ 1 (fun z => uε k z i) Ω)
    (hbd : ∀ k z i, |uε k z i| ≤ 1)
    (hconv : ∀ z ∈ Ω, Tendsto (fun k => uε k z) atTop (𝓝 (u z)))
    (M : ℝ) (hM : ∀ k, ∫⁻ z in Ω, ENNReal.ofReal
      (√(∑ i, ((px (fun w => uε k w i) z)^2 + (py (fun w => uε k w i) z)^2))) ≤
        ENNReal.ofReal M) : IsBVOn u Ω := sorry

/-- Proposition 7.1, first half: `Ñ ∈ BV(Q_{r₀})` (via `Nε = V/(x²+b²+ε²)^{1/2}`; uses (5.4)) -/
lemma Nb_BV (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : P → ℝ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₁ : r₀ ≤ 1) (hb : IsC1α α b (Qr r₀)) (hb0 : b 0 = 0) : IsBVOn (Nb b) (Qr r₀) := sorry

/-- the one-sided traces `N^±` of (7.2) (`s = ±1`) -/
def Npm (b : P → ℝ) (s : ℝ) (y : ℝ) : Fin 2 → ℝ :=
  (s * (√(1 + (px b (0, y)) ^ 2))⁻¹) • ![1, px b (0, y)]

lemma Nb_limit_right (b : P → ℝ) (y : ℝ) (hy : y ∈ Eset b)
    (hdiff : DifferentiableAt ℝ b (0, y)) :
    Tendsto (fun x => Nb b (x, y)) (𝓝[>] 0) (𝓝 (Npm b 1 y)) := sorry
lemma Nb_limit_left (b : P → ℝ) (y : ℝ) (hy : y ∈ Eset b)
    (hdiff : DifferentiableAt ℝ b (0, y)) :
    Tendsto (fun x => Nb b (x, y)) (𝓝[<] 0) (𝓝 (Npm b (-1) y)) := sorry
lemma Nb_limit_off (b : P → ℝ) (y : ℝ) (hy : y ∉ Eset b) (hc : ContinuousAt b (0, y)) :
    Tendsto (fun x => Nb b (x, y)) (𝓝 0) (𝓝 (Nb b (0, y))) := sorry

/-- Proposition 7.1, formula (7.1) in integrated form: for `φ ∈ C¹_c(Q_{r₀})`,
`∫ N_i ∂_xφ = -∫ ∂xN_i φ - ∫_E (N⁺_i-N⁻_i) φ(0,y) dy`, `∫ N_i ∂_yφ = -∫ ∂yN_i φ`.
Proof: apply the trace axioms on `Q^±` (where `N` is `C¹`), identify traces by `Nb_limit_*`
and dominated convergence. -/
lemma Nb_derivative_formula (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : P → ℝ) (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (hb : IsC1α α b (Qr r₀)) (hb0 : b 0 = 0) :
    ∀ (φ : P → ℝ), TestFn (Qr r₀) φ → ∀ i : Fin 2,
      (∫ z in Qr r₀, Nb b z i * px φ z =
        -(∫ z in Qr r₀, px (fun w => Nb b w i) z * φ z)
          - ∫ y in Eset b ∩ Ioo (-r₀) r₀, (Npm b 1 y i - Npm b (-1) y i) * φ (0, y)) ∧
      (∫ z in Qr r₀, Nb b z i * py φ z = -(∫ z in Qr r₀, py (fun w => Nb b w i) z * φ z)) :=
  sorry

/-- `|N⁺ − N⁻| = 2` -/
lemma norm_jump (b : P → ℝ) (y : ℝ) :
    √(∑ i, (Npm b 1 y i - Npm b (-1) y i) ^ 2) = 2 := sorry

/-- `Ñ ∈ W^{1,1}(Q_r)` iff `E ∩ (-r,r)` is Lebesgue-null -/
lemma Nb_W11_iff (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1) (b : P → ℝ) (r₀ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (hb : IsC1α α b (Qr r₀)) (hb0 : b 0 = 0) (r : ℝ) (hr : 0 < r)
    (hrr : r ≤ r₀) :
    IsW11On (Nb b) (Qr r) ↔ volume (Eset b ∩ Ioo (-r) r) = 0 := sorry

/-- `H¹` null iff Lebesgue null for `E`, via the bi-Lipschitz map `v ↦ (z, g z)`, `z = Φ⁻¹(0,v)`;
uses `LipschitzWith.hausdorffMeasure_image_le` and `hausdorffMeasure_real` -/
lemma H1_null_iff (Φ : PartialHomeomorph P P) (g : P → ℝ) (E : Set ℝ) :
    volume E = 0 ↔ μH[1] ((fun v : ℝ => (!₂[(Φ.symm (0, v)).1, (Φ.symm (0, v)).2,
      g (Φ.symm (0, v))] : E3)) '' E) = 0 := sorry

end HeisenbergCurvature
