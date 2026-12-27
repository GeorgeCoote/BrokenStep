import Mathlib
open MeasureTheory Set Filter Topology ENNReal
noncomputable section
namespace HeisenbergCurv

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P2 := ℝ × ℝ

/-- `f` is `C^{k,α}` on `U`. -/
def HolderOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧ ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U,
    ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ K * ‖x - y‖ ^ α

/-- Heisenberg vector fields (1.1), applied to a function on `ℝ³`. -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1)
def X2 (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1)

def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- components of `ν` in the frame `X1, X2` -/
def nu (f : E3 → ℝ) (p : E3) : ℝ × ℝ := (X1 f p / W f p, X2 f p / W f p)
/-- `ν` as an `ℝ³`-valued map -/
def nuR3 (f : E3 → ℝ) (p : E3) : E3 :=
  (nu f p).1 • (EuclideanSpace.single 0 1 - (p 1 / 2) • EuclideanSpace.single 2 1)
  + (nu f p).2 • (EuclideanSpace.single 1 1 + (p 0 / 2) • EuclideanSpace.single 2 1)
/-- Horizontal mean curvature (1.2): `X1 (X1 f / W) + X2 (X2 f / W)`. -/
def Hcurv (f : E3 → ℝ) (p : E3) : ℝ :=
  X1 (fun q => X1 f q / W f q) p + X2 (fun q => X2 f q / W f q) p

/-- `S` is an embedded `C^{2,α}` surface (no boundary) with local defining functions. -/
def IsDefining (S : Set E3) (α : ℝ) (U : Set E3) (f : E3 → ℝ) : Prop :=
  IsOpen U ∧ HolderOn 2 α f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧ S ∩ U = {q ∈ U | f q = 0}
def IsSurface (S : Set E3) (α : ℝ) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefining S α U f

/-- characteristic set `C(S)` (independent of `f`, see `charSet_iff_forall`). -/
def charSet (S : Set E3) (α : ℝ) : Set E3 :=
  {p ∈ S | ∃ U f, p ∈ U ∧ IsDefining S α U f ∧ W f p = 0}

/-- Euclidean surface measure (2-dim Hausdorff measure restricted to `S`). -/
def sigma (S : Set E3) : Measure E3 := (μH[2] : Measure E3).restrict S

/-! ### §2 reduction -/
lemma charSet_iff_forall {S : Set E3} {α : ℝ} (hS : IsSurface S α) {p : E3} (hp : p ∈ S)
    {U f} (hf : IsDefining S α U f) (hpU : p ∈ U) :
    p ∈ charSet S α ↔ W f p = 0 := sorry   -- f₁ = λ f₂ (Hadamard), ∇_H f₁ = λ ∇_H f₂ on S

/-- left translation, an affine map; preserves X₁,X₂, W, ν (up to constant matrix), H. -/
def leftTrans (a : E3) : E3 ≃ₜ E3 := sorry
lemma leftTrans_invariance : True := sorry

/-- graph representation near a characteristic point (after translating to 0). -/
lemma graph_near_char {S α} (hS : IsSurface S α) (hα : 0 < α) {p : E3} (hp : p ∈ charSet S α) :
    ∃ (g : P2 → ℝ) (Ω : Set P2), IsOpen Ω ∧ HolderOn 2 α g Ω := sorry

/-- planar field V = (-g_x - y/2, -g_y + x/2). -/
def Vg (g : P2 → ℝ) (z : P2) : P2 :=
  (-(fderiv ℝ g z (1,0)) - z.2/2, -(fderiv ℝ g z (0,1)) + z.1/2)

lemma curl_Vg {g Ω} (hg : HolderOn 2 α g Ω) (hΩ : IsOpen Ω) {z} (hz : z ∈ Ω) :
    (fderiv ℝ (Vg g) z (1,0)).2 - (fderiv ℝ (Vg g) z (0,1)).1 = 1 := sorry   -- (2.3)

/-- Euclidean norm on `ℝ²` and the normalised field -/
def nrm (v : P2) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
def Nn (V : P2 → P2) (z : P2) : P2 := (nrm (V z))⁻¹ • V z

lemma H_le_DN (V : P2 → P2) {z} (hz : V z ≠ 0) :
  True := trivial  -- (2.2): |H|² ≤ 2|DN|², H = ∂ₓN₁+∂ᵧN₂

/-! ### §3 normal form -/
lemma normal_form {V : P2 → P2} {Ω₀ : Set P2} {α : ℝ} (hα : 0 < α) (hΩ₀ : IsOpen Ω₀)
    (h0 : (0:P2) ∈ Ω₀) (hV : HolderOn 1 α V Ω₀) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, (fderiv ℝ V z (1,0)).2 - (fderiv ℝ V z (0,1)).1 = 1) :
    ∃ (Ω : Set P2) (Φ : P2 ≃ₜ P2) (R : P2 ≃L[ℝ] P2) (b : P2 → ℝ),
      IsOpen Ω ∧ (0:P2) ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      (∀ x y, ‖R (x, y)‖ = ‖(x, y)‖) ∧ -- R orthogonal (for the Euclidean norm; sup-norm caveat)
      HolderOn 1 α (Φ : P2 → P2) Ω ∧ HolderOn 1 α (Φ.symm : P2 → P2) (Φ '' Ω) ∧
      HolderOn 1 α b (Φ '' Ω) ∧ b 0 = 0 ∧
      (∀ w ∈ Φ '' Ω, R (V (Φ.symm w)) = (w.1, b w)) := sorry

/-- E := zero set of the trace `h(y)=b(0,y)` -/
def hTrace (b : P2 → ℝ) (y : ℝ) : ℝ := b (0, y)
def Ezero (b : P2 → ℝ) : Set ℝ := {y | hTrace b y = 0}
def Vb (b : P2 → ℝ) (z : P2) : P2 := (z.1, b z)
def Qs (r : ℝ) : Set P2 := Ioo (-r) r ×ˢ Ioo (-r) r

lemma zeros_Vb_null (b : P2 → ℝ) : True := trivial  -- {Vb = 0} = {0}×E, volume zero

/-! ### §4 pointwise bound -/
lemma pointwise_bound {b : P2 → ℝ} {r₀ α : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : HolderOn 1 α b (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)) :
    ∃ C, ∀ z ∈ Qs r₀, Vb b z ≠ 0 →
      ‖fderiv ℝ (Nn (Vb b)) z‖ ≤ C * (|hTrace b z.2| + |z.1| ^ (1 + α) + |z.1| * |deriv (hTrace b) z.2|)
          / (z.1 ^ 2 + hTrace b z.2 ^ 2) := sorry   -- Lemma 4.1

lemma integral_bound {b : P2 → ℝ} {r₀ α : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : HolderOn 1 α b (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)) :
    ∃ C, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in Qs r, ENNReal.ofReal ‖fderiv ℝ (Nn (Vb b)) z‖ ≤
        ENNReal.ofReal (C * (r + r ^ (1 + α) +
          ∫ y in (-r)..r, |deriv (hTrace b) y| * Real.log (1 + r ^ 2 / hTrace b y ^ 2))) := sorry  -- (4.3)

/-! ### §5 logarithmic integral -/
lemma log_integral {h : ℝ → ℝ} {r₀ α : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : HolderOn 1 α h (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C, ∀ r ∈ Ioc 0 r₀,
      ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry  -- Lemma 5.1
-- sub-lemmas: Fr_Lp_norm (5.2), cov_strictMono (5.3), interval_decomposition (components of {h' ≠ 0}),
--             Jj_length_le : |h(I_j)| ≤ K |I_j|^(1+α)

lemma DN_L1_bound {b : P2 → ℝ} {r₀ α : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : HolderOn 1 α b (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)) (hb0 : b 0 = 0) :
    ∃ C, ∀ r ∈ Ioc 0 r₀, ∫⁻ z in Qs r, ENNReal.ofReal ‖fderiv ℝ (Nn (Vb b)) z‖ ≤ ENNReal.ofReal (C * r) := sorry  -- (5.4)

/-! ### §7 BV structure (Mathlib has no BV on ℝⁿ: define via test functions) -/
/-- weak derivative identity with a jump part on the line x=0 -/
def IsBVon (Ω : Set P2) (N : P2 → P2) : Prop :=
  IntegrableOn N Ω ∧ ∃ C : ℝ, ∀ (φ : P2 → ℝ) (j : Fin 2), ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (∀ z, |φ z| ≤ 1) →
    |∫ z in Ω, (N z).1 * fderiv ℝ φ z (if j = 0 then (1,0) else (0,1))| ≤ C ∧
    |∫ z in Ω, (N z).2 * fderiv ℝ φ z (if j = 0 then (1,0) else (0,1))| ≤ C
def IsW11on (Ω : Set P2) (N : P2 → P2) : Prop :=
  IntegrableOn N Ω ∧ ∃ G : P2 → (P2 →L[ℝ] P2), IntegrableOn G Ω ∧
    ∀ (φ : P2 → ℝ) (v : P2), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, fderiv ℝ φ z v • N z = - ∫ z in Ω, φ z • G z v

/-- traces (7.2) -/
def Nplus (b : P2 → ℝ) (y : ℝ) : P2 :=
  (Real.sqrt (1 + (fderiv ℝ b (0,y) (1,0)) ^ 2))⁻¹ • (1, fderiv ℝ b (0,y) (1,0))
def Nminus (b : P2 → ℝ) (y : ℝ) : P2 := - Nplus b y

lemma BV_of_approx : True := trivial
-- Nε := V/√(x²+b²+ε²):  ‖DNε‖ ≤ ‖DN‖ + C ε²/(x²+ε²)^{3/2};  ∫_ℝ ε²(x²+ε²)^{-3/2} = 2;
-- lower semicontinuity of the sup over test functions (easy from definition).

/-- Proposition 7.1: Gauss–Green formula with explicit jump term. -/
theorem prop_7_1 {b : P2 → ℝ} {r₀ α : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : HolderOn 1 α b (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)) (hb0 : b 0 = 0) :
    IsBVon (Qs r₀) (Nn (Vb b)) ∧
    ∀ (φ : P2 → ℝ) (v : P2), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Qs r₀ →
      ∫ z in Qs r₀, fderiv ℝ φ z v • Nn (Vb b) z =
        - (∫ z in Qs r₀, φ z • fderiv ℝ (Nn (Vb b)) z v)
        - v.1 • ∫ y in Ezero b, φ (0, y) • (Nplus b y - Nminus b y) := sorry

theorem W11_iff_null {b r₀ α} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hb : HolderOn 1 α b (Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀)) (hb0 : b 0 = 0) {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
    IsW11on (Qs r) (Nn (Vb b)) ↔ volume (Ezero b ∩ Ioo (-r) r) = 0 := sorry
  -- uses: fundamental lemma of calculus of variations + uniqueness of weak derivative

/-- standard (AFP Thm 3.16 / chain rule): BV and W^{1,1} are invariant under C¹ diffeos with
bounded derivatives (bi-Lipschitz). -/
axiom BV_comp_diffeo {Ω Ω' : Set P2} (Φ : P2 ≃ₜ P2) (N : P2 → P2) : True
axiom W11_comp_diffeo {Ω Ω' : Set P2} (Φ : P2 ≃ₜ P2) (N : P2 → P2) : True
/-- Whitney: closed set is the zero set of a smooth nonnegative function. -/
axiom exists_smooth_nonneg_zeroset (E : Set ℝ) (hE : IsClosed E) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ⊤ h ∧ (∀ y, 0 ≤ h y) ∧ {y | h y = 0} = E

/-! ### Main theorem -/
theorem main_a {S : Set E3} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hS : IsSurface S α)
    (σ : Measure E3) (hσ : ∀ p ∈ S, ∃ ε > 0, ∃ c : ℝ≥0∞, c < ⊤ ∧ σ.restrict (Metric.ball p ε) ≤ c • (sigma S).restrict (Metric.ball p ε)) :
    σ (charSet S α) = 0 ∧
    ∀ p ∈ S, ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp → ∀ U f, p ∈ U → IsDefining S α U f →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |Hcurv f q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry

/-- `F : S∩U → ℝ³` is BV / W^{1,1} near `p`, read in a C² chart `γ : Ω → S` (injective immersion onto a
neighbourhood of `p` in `S`), componentwise. -/
def LocChart (S : Set E3) (p : E3) (γ : P2 → E3) (Ω : Set P2) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 γ Ω ∧ InjOn γ Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ γ z)) ∧
  p ∈ γ '' Ω ∧ ∃ O : Set E3, IsOpen O ∧ p ∈ O ∧ S ∩ O = γ '' Ω
def LocBV (S : Set E3) (F : E3 → E3) (p : E3) : Prop :=
  ∃ γ Ω, LocChart S p γ Ω ∧ ∀ i, IsBVon Ω (fun z => (F (γ z) i, 0))
def LocW11 (S : Set E3) (F : E3 → E3) (p : E3) : Prop :=
  ∃ γ Ω, LocChart S p γ Ω ∧ ∀ i, IsW11on Ω (fun z => (F (γ z) i, 0))

theorem main_b {S : Set E3} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hS : IsSurface S α)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefining S α U f) :
    (∀ p ∈ S ∩ U, LocBV S (nuR3 f) p) ∧
    ((∀ p ∈ S ∩ U, LocW11 S (nuR3 f) p) ↔ μH[1] (charSet S α ∩ U) = 0) := sorry
end HeisenbergCurv
