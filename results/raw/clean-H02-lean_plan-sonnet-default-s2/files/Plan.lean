import Mathlib
open MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace HeisHMC

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ## 0. Hölder classes -/
/-- `f ∈ C^{k,α}_loc(U)` -/
def IsCkAlphaOn (k : ℕ) (α : ℝ≥0) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧ ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0,
    HolderOnWith K α (iteratedFDeriv ℝ k f) V

/-! ## 1. Heisenberg group, horizontal frame -/
def X1 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p !₂[1, 0, -(p 1) / 2]
def X2 (f : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ f p !₂[0, 1, (p 0) / 2]
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (X1 f p ^ 2 + X2 f p ^ 2)
/-- horizontal mean curvature `H = X1 (X1 f / W) + X2 (X2 f / W)` (junk value where `W = 0`) -/
def hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ (fun q => X1 f q / W f q) p !₂[1, 0, -(p 1) / 2]
  + fderiv ℝ (fun q => X2 f q / W f q) p !₂[0, 1, (p 0) / 2]
/-- horizontal unit normal, as a map into `ℝ³` (`ν = N₁X₁ + N₂X₂`) -/
def hnormal (f : E3 → ℝ) (p : E3) : E3 :=
  let N1 := X1 f p / W f p; let N2 := X2 f p / W f p
  !₂[N1, N2, (p 0 * N2 - p 1 * N1) / 2]
/-- left translation -/
def lt (q : E3) (p : E3) : E3 :=
  !₂[q 0 + p 0, q 1 + p 1, q 2 + p 2 + (q 0 * p 1 - q 1 * p 0) / 2]

/-! ## 2. Surfaces -/
/-- `f` is a `C^{2,α}` defining function of `S` on open `U` -/
structure IsDefFn (α : ℝ≥0) (S : Set E3) (f : E3 → ℝ) (U : Set E3) : Prop where
  open_U : IsOpen U
  reg : IsCkAlphaOn 2 α f U
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0
  zero : S ∩ U = {p ∈ U | f p = 0}
/-- embedded `C^{2,α}` surface without boundary: locally a regular level set
(`S` closed in the ambient `E3`, or at least locally closed) -/
def IsSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ f U, p ∈ U ∧ IsDefFn α S f U
/-- characteristic set -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 :=
  {p ∈ S | ∃ f U, p ∈ U ∧ IsDefFn α S f U ∧ W f p = 0}

/-- Riemannian surface measure of a metric `G : E3 → matrix` (continuous, pos. def.),
via the area formula: density `√(det G · nᵀG⁻¹n)/|n|` w.r.t. `ℋ²`, `n = ∇f`. -/
def areaDensity (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (n : E3) (p : E3) : ℝ :=
  Real.sqrt ((G p).det * (dotProduct n.ofLp ((G p)⁻¹.mulVec n.ofLp))) / ‖n‖
-- σ := (μH[2]).restrict S |>.withDensity (areaDensity G (∇f) ..)  (indep. of f);
-- in the theorem we only use the consequence  (σ_loc_bound) below.
/-- the only property of σ used: locally dominated by `ℋ²⌞S` -/
def LocallyDominated (σ : Measure E3) (S : Set E3) : Prop :=
  ∀ p, ∃ r > 0, ∃ C : ℝ≥0, ∀ A ⊆ ball p r, σ A ≤ C * (μH[2].restrict S) A
lemma riem_measure_locally_dominated (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ i j, ContDiff ℝ ⊤ fun p => G p i j) :
    True := trivial -- real statement: LocallyDominated (surface measure of G) S ; uses G pos.def.

/-! ## 3. BV / W^{1,1} in the plane (not in Mathlib) -/
/-- test fields -/
def TestFields (Ω : Set E2) (m : ℕ) : Set (E2 → (Fin m → E2)) :=
  {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x i, ‖φ x i‖ ≤ 1}
def divergence {m} (φ : E2 → (Fin m → E2)) (x : E2) : Fin m → ℝ := fun i =>
  ∑ j : Fin 2, fderiv ℝ (fun y => φ y i j) x (EuclideanSpace.single j 1)
/-- total variation `|Du|(Ω)` -/
def totalVar {m} (u : E2 → (Fin m → ℝ)) (Ω : Set E2) : ℝ≥0∞ :=
  ⨆ φ ∈ TestFields Ω m, ENNReal.ofReal (∫ x, ∑ i, u x i * divergence φ x i)
def IsBVLoc {m} (u : E2 → (Fin m → ℝ)) (Ω : Set E2) : Prop :=
  IsOpen Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ Ω', IsOpen Ω' ∧ K ⊆ Ω' ∧ Ω' ⊆ Ω ∧
    LocallyIntegrableOn u Ω ∧ totalVar u Ω' < ∞
def IsW11Loc {m} (u : E2 → (Fin m → ℝ)) (Ω : Set E2) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧ ∃ G : E2 → (Fin m → E2 →L[ℝ] ℝ) , LocallyIntegrableOn G Ω ∧
    ∀ φ : E2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ i j,
      ∫ x, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) =
        - ∫ x, G x i (EuclideanSpace.single j 1) * φ x
/-- `ν ∈ BV_loc(S)`: through `C²` local parametrisations -/
def IsBVLocOnSurface (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ (ψ : E2 → E3) (Ω : Set E2), IsOpen Ω → ContDiffOn ℝ 2 ψ Ω → InjOn ψ Ω →
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)) → ψ '' Ω ⊆ S →
    IsBVLoc (fun x i => ν (ψ x) i) Ω
def IsW11LocOnSurface (S : Set E3) (ν : E3 → E3) : Prop :=
  ∀ (ψ : E2 → E3) (Ω : Set E2), IsOpen Ω → ContDiffOn ℝ 2 ψ Ω → InjOn ψ Ω →
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ ψ x)) → ψ '' Ω ⊆ S →
    IsW11Loc (fun x i => ν (ψ x) i) Ω

/-! ## 4. Standard facts used as axioms (not proved in the paper) -/
/-- composition with a `C¹` diffeo with bounded derivatives preserves BV  (AFP Thm 3.16) -/
axiom BV_comp {m} (u : E2 → (Fin m → ℝ)) (Ω Ω' : Set E2) (Φ : E2 → E2)
  (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hΦ' : Φ '' Ω = Ω')
  (hinv : ContDiffOn ℝ 1 (Function.invFunOn Φ Ω) Ω') :
  IsBVLoc u Ω' → IsBVLoc (u ∘ Φ) Ω
axiom W11_comp {m} (u : E2 → (Fin m → ℝ)) (Ω Ω' : Set E2) (Φ : E2 → E2)
  (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hΦ' : Φ '' Ω = Ω')
  (hinv : ContDiffOn ℝ 1 (Function.invFunOn Φ Ω) Ω') :
  IsW11Loc u Ω' → IsW11Loc (u ∘ Φ) Ω
/-- multiplication by a `C¹` function preserves BV_loc / W^{1,1}_loc -/
axiom BV_mul_smooth {m} (u : E2 → (Fin m → ℝ)) (Ω : Set E2) (a : E2 → ℝ)
  (ha : ContDiff ℝ 1 a) : IsBVLoc u Ω → IsBVLoc (fun x i => a x * u x i) Ω
axiom W11_mul_smooth {m} (u : E2 → (Fin m → ℝ)) (Ω : Set E2) (a : E2 → ℝ)
  (ha : ContDiff ℝ 1 a) : IsW11Loc u Ω → IsW11Loc (fun x i => a x * u x i) Ω

/-! ## 5. Planar field and normal form (Sections 2–3) -/
/-- `V = (-g_x - y/2, -g_y + x/2)` -/
def Vfield (g : E2 → ℝ) (z : E2) : E2 :=
  !₂[-(fderiv ℝ g z (EuclideanSpace.single 0 1)) - z 1 / 2,
     -(fderiv ℝ g z (EuclideanSpace.single 1 1)) + z 0 / 2]
/-- (2.3) -/
lemma curl_V (g : E2 → ℝ) (hg : ContDiff ℝ 2 g) (z : E2) :
    fderiv ℝ (fun w => Vfield g w 1) z (EuclideanSpace.single 0 1)
    - fderiv ℝ (fun w => Vfield g w 0) z (EuclideanSpace.single 1 1) = 1 := sorry

/-- implicit function: a `C^{2,α}` surface near a characteristic point translated to 0 is a graph -/
lemma graph_rep {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S f U} (hf : IsDefFn α S f U) (p) (hp : p ∈ U) :
    ∃ g : E2 → ℝ, ∃ O : Set E2, IsOpen O ∧ IsCkAlphaOn 2 α g O ∧ ∃ U' ⊆ U, IsOpen U' ∧ p ∈ U' ∧
      S ∩ U' = {q ∈ U' | ∃ h : (!₂[q 0, q 1] ∈ O), q 2 = g !₂[q 0, q 1]} := sorry
/-- invariance: `|H|` and `ν` up to sign / left translations -/
lemma defining_fn_change {α S f f' U U'} (hf : IsDefFn α S f U) (hf' : IsDefFn α S f' U') :
    ∀ p ∈ S ∩ U ∩ U', W f p ≠ 0 → |hmc f p| = |hmc f' p| := sorry
lemma lt_invariance (q : E3) (f : E3 → ℝ) (p : E3) :
    X1 (f ∘ lt q) p = X1 f (lt q p) ∧ X2 (f ∘ lt q) p = X2 f (lt q p) := sorry

/-- Lemma 3.1 -/
lemma normal_form (V : E2 → E2) (hV : IsCkAlphaOn 1 α V Ω) (hΩ : IsOpen Ω) (h0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω, fderiv ℝ (fun w => V w 1) z (EuclideanSpace.single 0 1)
      - fderiv ℝ (fun w => V w 0) z (EuclideanSpace.single 1 1) = 1) :
    ∃ (Ω₀ : Set E2) (R : E2 ≃ₗᵢ[ℝ] E2) (Φ : E2 → E2) (b : E2 → ℝ) (Ω₁ : Set E2),
      IsOpen Ω₀ ∧ (0:E2) ∈ Ω₀ ∧ Ω₀ ⊆ Ω ∧ IsCkAlphaOn 1 α Φ Ω₀ ∧ InjOn Φ Ω₀ ∧ Φ '' Ω₀ = Ω₁ ∧
      IsOpen Ω₁ ∧ IsCkAlphaOn 1 α (Function.invFunOn Φ Ω₀) Ω₁ ∧ IsCkAlphaOn 1 α b Ω₁ ∧
      b 0 = 0 ∧ (∃ C, ∀ z ∈ Ω₀, ‖fderiv ℝ Φ z‖ ≤ C) ∧
      ∀ w ∈ Ω₁, R (V (Function.invFunOn Φ Ω₀ w)) = !₂[w 0, b w] := sorry

/-! ## 6. Normal form analysis (Sections 4–5) -/
/-- `N = (x,b)/|(x,b)|` -/
def Nfield (b : E2 → ℝ) (z : E2) : E2 := (Real.sqrt (z 0 ^ 2 + b z ^ 2))⁻¹ • !₂[z 0, b z]
def trace (b : E2 → ℝ) (y : ℝ) : ℝ := b !₂[0, y]

/-- Lemma 4.1 -/
lemma pointwise_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsCkAlphaOn 1 α b (Metric.closedBall 0 r₀ : Set E2)) :
    ∃ C, ∀ z : E2, z ∈ Metric.ball 0 r₀ → (z 0 ≠ 0 ∨ b z ≠ 0) →
      ‖fderiv ℝ (Nfield b) z‖ ≤ C * (|trace b (z 1)| + |z 0| ^ (1 + (α:ℝ))
         + |z 0| * |deriv (trace b) (z 1)|) / (z 0 ^ 2 + trace b (z 1) ^ 2) := sorry
-- (use sup-box `Icc (-r₀) r₀ ×ˢ Icc (-r₀) r₀` coordinates in the actual file)

/-- Lemma 5.1 -/
lemma log_integral {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (h : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hh : IsCkAlphaOn 1 α h (Icc (-r₀) r₀)) (h0 : h 0 = 0) :
    ∃ C, ∀ r ∈ Ioc 0 r₀,
      ∫ y in -r..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry
-- sub-lemmas: (i) F_r scaling  ∫_{-Lr}^{Lr} F_r^p = c_p r;
-- (ii) change of variables `∫_{I} |h'| F(h) = ∫_{h(I)} F` for h monotone on I (Mathlib: integral_image_eq_integral_abs_deriv_smul);
-- (iii) countable decomposition of the open set {h' ≠ 0} into intervals (`IsOpen.exists_...`/ `Set.PairwiseDisjoint` of `ConnectedComponents`), Hölder & summation.

/-- (5.4) -/
lemma DN_integral_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b} {r₀} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hb : IsCkAlphaOn 1 α b (Metric.closedBall 0 r₀ : Set E2)) (h0 : b 0 = 0) :
    ∃ C, ∀ r ∈ Ioc 0 r₀,
      ∫⁻ z in {z : E2 | |z 0| < r ∧ |z 1| < r}, ENNReal.ofReal ‖fderiv ℝ (Nfield b) z‖ ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 7. BV structure (Proposition 7.1) -/
def Q (r : ℝ) : Set E2 := {z | |z 0| < r ∧ |z 1| < r}
def zeroSet (b : E2 → ℝ) : Set ℝ := {y | trace b y = 0}
def Nplus (b : E2 → ℝ) (y : ℝ) : E2 := (Real.sqrt (1 + (fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1))^2))⁻¹ •
    !₂[1, fderiv ℝ b !₂[0,y] (EuclideanSpace.single 0 1)]
/-- one–sided limits at the line `x = 0` -/
lemma N_traces {b : E2 → ℝ} (hb : ContDiff ℝ 1 b) (y) (hy : y ∈ zeroSet b) :
    Filter.Tendsto (fun x : ℝ => Nfield b !₂[x, y]) (𝓝[>] 0) (𝓝 (Nplus b y)) ∧
    Filter.Tendsto (fun x : ℝ => Nfield b !₂[x, y]) (𝓝[<] 0) (𝓝 (-Nplus b y)) := sorry
/-- (7.1) in integrated form: for every `C¹_c` function `φ` on `Q_{r₀}` and `j ∈ {0,1}`,
 ∫ N ∂_jφ = - ∫ DN_{·j} φ  - [j=0] 2∫_{E} N⁺(y) φ(0,y) dy  (Fubini + 1-D FTC on each side of x=0;
  needs `DN ∈ L¹` from (5.4) and `N` `C¹` off `{0}×E`). -/
lemma N_ibp : True := trivial
lemma N_bv {b : E2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hb : ContDiff ℝ 1 b) : IsBVLoc (fun z i => Nfield b z i) (Q r₀) := sorry
-- bound |ΔN| ≤ ∫|DN| + 2 vol¹(E) (no need for the ε-regularisation / lsc / AFP trace theory)
lemma N_W11_iff {b : E2 → ℝ} {r : ℝ} (hb : ContDiff ℝ 1 b) : IsW11Loc (fun z i => Nfield b z i) (Q r) ↔ volume (zeroSet b ∩ Ioo (-r) r) = 0 := sorry
-- (⇐) from N_ibp; (⇒) test with φ = η(x/δ)χ(y), δ → 0.

/-! ## 8. Main theorem -/
theorem main_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (σ : Measure E3) (hσ : LocallyDominated σ S)
    {f U} (hf : IsDefFn α S f U) :
    σ (charSet α S) = 0 ∧ ∀ p ∈ S ∩ U, ∃ C : ℝ, ∃ rp > 0, ∀ r ∈ Ioo 0 rp,
      ∫⁻ q in S ∩ ball p r, ENNReal.ofReal |hmc f q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry
theorem main_b {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsSurface α S)
    {f U} (hf : IsDefFn α S f U) :
    IsBVLocOnSurface (S ∩ U) (hnormal f) ∧
    (IsW11LocOnSurface (S ∩ U) (hnormal f) ↔ μH[1] (charSet α S ∩ U) = 0) := sorry
end HeisHMC
