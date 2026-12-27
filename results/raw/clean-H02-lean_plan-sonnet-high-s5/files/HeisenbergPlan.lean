import Mathlib
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace HeisenbergCurv

/-! ## 0. Ambient spaces, Hölder classes -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P  := ℝ × ℝ                       -- planar coordinates (x,y); norms are written by hand

/-- Euclidean norm on the plane `ℝ × ℝ` (the Mathlib norm on a product is the sup norm). -/
def enorm2 (a : P) : ℝ := Real.sqrt (a.1 ^ 2 + a.2 ^ 2)
def Q (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r
/-- partial derivatives on the plane -/
def pdx (φ : P → ℝ) (z : P) : ℝ := fderiv ℝ φ z (1, 0)
def pdy (φ : P → ℝ) (z : P) : ℝ := fderiv ℝ φ z (0, 1)
/-- Frobenius norm of the Jacobian of a planar map -/
def fnorm (N : P → P) (z : P) : ℝ :=
  Real.sqrt (pdx (fun w => (N w).1) z ^ 2 + pdy (fun w => (N w).1) z ^ 2 +
             pdx (fun w => (N w).2) z ^ 2 + pdy (fun w => (N w).2) z ^ 2)

/-- `f ∈ C^{1,α}(U)` (locally Hölder derivative), `U` open. -/
def C1Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 1 f U ∧ ∀ p ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 p, HolderOnWith K α (fderiv ℝ f) V
/-- `f ∈ C^{2,α}(U)`. -/
def C2Alpha {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ p ∈ U, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 p, HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) V

/-! ## 1. Heisenberg group: vector fields, `W`, `ν`, `H` -/
def X1 (p : E3) : E3 := !₂[1, 0, -p 1 / 2]
def X2 (p : E3) : E3 := !₂[0, 1, p 0 / 2]
/-- `X₀ = X1`, `X₁ = X2` -/
def Xv : Fin 2 → E3 → E3 := ![X1, X2]
/-- horizontal derivative `X_i g` -/
def hder (i : Fin 2) (g : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ g p (Xv i p)
def Wf (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (hder 0 f p ^ 2 + hder 1 f p ^ 2)
/-- components of the horizontal unit normal, `ν = ν₀ X1 + ν₁ X2` -/
def nuc (f : E3 → ℝ) (i : Fin 2) (p : E3) : ℝ := hder i f p / Wf f p
/-- `ν` as a vector of `ℝ³` -/
def nuVec (f : E3 → ℝ) (p : E3) : E3 := nuc f 0 p • X1 p + nuc f 1 p • X2 p
/-- horizontal mean curvature `H = X1(X1 f/W) + X2(X2 f/W)` -/
def hmc (f : E3 → ℝ) (p : E3) : ℝ := hder 0 (nuc f 0) p + hder 1 (nuc f 1) p

/-! ## 2. Surfaces -/
structure IsDefiningFn (α : ℝ≥0) (S U : Set E3) (f : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  c2a : C2Alpha α U f
  zero : S ∩ U = {p | p ∈ U ∧ f p = 0}
  nondeg : ∀ p ∈ U, fderiv ℝ f p ≠ 0

/-- embedded `C^{2,α}` surface without boundary (local regular level sets) -/
def IsC2AlphaSurface (α : ℝ≥0) (S : Set E3) : Prop :=
  ∀ p ∈ S, ∃ U f, p ∈ U ∧ IsDefiningFn α S U f

def horizPlane (p : E3) : Set E3 := (Submodule.span ℝ {X1 p, X2 p} : Submodule ℝ E3)
/-- characteristic set, intrinsically: `T_pS = D_p` (tangent cone ⊆ D_p). -/
def charSet (S : Set E3) : Set E3 := {p ∈ S | tangentConeAt ℝ S p ⊆ horizPlane p}

/-- Class of admissible surface measures: Borel measures on `E3` carried by `S` and locally
dominated by `μH[2]` on `S`.  Contains the Riemannian area measure of every smooth metric. -/
def IsSurfaceMeasure (S : Set E3) (σ : Measure E3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ p ∈ S, ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, σ.restrict U ≤ C • (μH[2] : Measure E3).restrict S

/-! ## 3. BV and W^{1,1} on planar domains (not in Mathlib), scalar valued;
vector valued = componentwise -/
structure IsTestFn (Ω : Set P) (φ : P → ℝ) : Prop where
  c1 : ContDiff ℝ 1 φ
  cpt : HasCompactSupport φ
  sub : tsupport φ ⊆ Ω

def IsBV (Ω : Set P) (u : P → ℝ) : Prop :=
  IsOpen Ω ∧ IntegrableOn u Ω ∧ ∃ M : ℝ, ∀ φ₁ φ₂ : P → ℝ, IsTestFn Ω φ₁ → IsTestFn Ω φ₂ →
    (∀ z, φ₁ z ^ 2 + φ₂ z ^ 2 ≤ 1) → ∫ z in Ω, u z * (pdx φ₁ z + pdy φ₂ z) ≤ M
def HasWeakGrad (Ω : Set P) (u g₁ g₂ : P → ℝ) : Prop :=
  IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ ∀ φ, IsTestFn Ω φ →
    (∫ z in Ω, u z * pdx φ z = -∫ z in Ω, g₁ z * φ z) ∧
    (∫ z in Ω, u z * pdy φ z = -∫ z in Ω, g₂ z * φ z)
def IsW11 (Ω : Set P) (u : P → ℝ) : Prop := IsOpen Ω ∧ IntegrableOn u Ω ∧ ∃ g₁ g₂, HasWeakGrad Ω u g₁ g₂
def IsBVloc (Ω : Set P) (u : P → ℝ) : Prop :=
  IsOpen Ω ∧ ∀ O, IsOpen O → IsCompact (closure O) → closure O ⊆ Ω → IsBV O u
def IsW11loc (Ω : Set P) (u : P → ℝ) : Prop :=
  IsOpen Ω ∧ ∀ O, IsOpen O → IsCompact (closure O) → closure O ⊆ Ω → IsW11 O u

/-- `C²` parametrisation of an open piece of `S` -/
structure IsC2Chart (S : Set E3) (W : Set P) (φ : P → E3) : Prop where
  isOpen : IsOpen W
  c2 : ContDiffOn ℝ 2 φ W
  imm : ∀ z ∈ W, Function.Injective (fderiv ℝ φ z)
  inj : InjOn φ W
  emb : IsInducing (W.domRestrict φ)                        -- topological embedding
  open_in_S : ∃ O : Set E3, IsOpen O ∧ φ '' W = S ∩ O

/-- ν ∈ BV_loc(S ∩ U) / W^{1,1}_loc(S ∩ U) through `C²` charts (∃-version; see Lemma 7.4 for ∀). -/
def IsBVlocOn (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ W φ, IsC2Chart S W φ ∧ p ∈ φ '' W ∧ φ '' W ⊆ U ∧
    ∀ k : Fin 3, IsBVloc W (fun z => ν (φ z) k)
def IsW11locOn (S U : Set E3) (ν : E3 → E3) : Prop :=
  ∀ p ∈ S ∩ U, ∃ W φ, IsC2Chart S W φ ∧ p ∈ φ '' W ∧ φ '' W ⊆ U ∧
    ∀ k : Fin 3, IsW11loc W (fun z => ν (φ z) k)

/-! ## 4. THEOREM 1.1 -/
theorem theorem_1_1a {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {S : Set E3} (hS : IsC2AlphaSurface α S)
    {σ : Measure E3} (hσ : IsSurfaceMeasure S σ) :
    σ (charSet S) = 0 ∧
    ∀ (U : Set E3) (f : E3 → ℝ), IsDefiningFn α S U f → ∀ p ∈ S ∩ U,
      ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
        ∫⁻ x in S ∩ ball p r, ‖hmc f x‖ₑ ∂σ ≤ ENNReal.ofReal (C * r) := sorry

theorem theorem_1_1b {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {S : Set E3} (hS : IsC2AlphaSurface α S)
    {U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S U f) :
    IsBVlocOn S U (nuVec f) ∧ (IsW11locOn S U (nuVec f) ↔ μH[1] (charSet S ∩ U) = 0) := sorry

/-! ## 5. Section 2: reduction to the plane -/
/-- Lemma 2.0 (used silently in the paper, §1/§2): H, ν depend on the defining function only
up to sign. -/
theorem hmc_abs_eq {α : ℝ≥0} {S U U' : Set E3} {f f' : E3 → ℝ}
    (hf : IsDefiningFn α S U f) (hf' : IsDefiningFn α S U' f') {p : E3}
    (hp : p ∈ S ∩ U ∩ U') (hW : Wf f p ≠ 0) : |hmc f p| = |hmc f' p| := sorry
theorem mem_charSet_iff {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S U f)
    {p : E3} (hp : p ∈ S ∩ U) : p ∈ charSet S ↔ Wf f p = 0 := sorry

/-- planar field `V = (−g_x − y/2, −g_y + x/2)` of (2.1) and its normalisation -/
def Vg (g : P → ℝ) (z : P) : P := (-pdx g z - z.2 / 2, -pdy g z + z.1 / 2)
def Nof (V : P → P) (z : P) : P := (enorm2 (V z))⁻¹ • V z
theorem curl_Vg {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) {z : P} (hz : z ∈ Ω) :
    pdx (fun w => (Vg g w).2) z - pdy (fun w => (Vg g w).1) z = 1 := sorry     -- (2.3)

/-- Graph lemma: near a characteristic point, `S` is the graph `t = g(x,y)`, `g ∈ C^{2,α}`,
(implicit function theorem in Hölder classes: `g_x = -f_x/f_t` etc.; needs `f_t ≠ 0`). -/
theorem exists_graph {α : ℝ≥0} {S U : Set E3} {f : E3 → ℝ} (hf : IsDefiningFn α S U f)
    {p : E3} (hp : p ∈ charSet S ∩ U) :
    ∃ (D : Set P) (g : P → ℝ) (O : Set E3), IsOpen D ∧ IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      C2Alpha α D g ∧ S ∩ O = {q ∈ O | (q 0, q 1) ∈ D ∧ q 2 = g (q 0, q 1)} ∧
      ∀ q ∈ S ∩ O, nuc f 0 q = (if 0 < fderiv ℝ f q !₂[0,0,1] then 1 else -1) * (Nof (Vg g) (q 0, q 1)).1 ∧
                   nuc f 1 q = (if 0 < fderiv ℝ f q !₂[0,0,1] then 1 else -1) * (Nof (Vg g) (q 0, q 1)).2 := sorry
/-- for `f₀ = t − g`: `|H| = |div N|`, `|H|² ≤ 2|DN|²` (2.2) -/
theorem hmc_graph_le {g : P → ℝ} {D : Set P} (hD : IsOpen D) (hg : ContDiffOn ℝ 2 g D) {z : P}
    (hz : z ∈ D) (hV : Vg g z ≠ 0) :
    |hmc (fun q : E3 => q 2 - g (q 0, q 1)) !₂[z.1, z.2, g z]|
      ≤ Real.sqrt 2 * fnorm (Nof (Vg g)) z := sorry

/-! ## 6. Section 3: normal form -/
theorem normal_form {α : ℝ≥0} (hα : 0 < α) {V : P → P} {Ω₀ : Set P} (hΩ : IsOpen Ω₀) (h0 : (0:P) ∈ Ω₀)
    (hV : C1Alpha α Ω₀ V) (hV0 : V 0 = 0)
    (hcurl : ∀ z ∈ Ω₀, pdx (fun w => (V w).2) z - pdy (fun w => (V w).1) z = 1) :
    ∃ (R : P →L[ℝ] P) (Φ : PartialHomeomorph P P) (r₀ : ℝ),
      (∀ a, (R a).1 ^ 2 + (R a).2 ^ 2 = a.1 ^ 2 + a.2 ^ 2) ∧ 0 < r₀ ∧
      (0:P) ∈ Φ.source ∧ Φ.source ⊆ Ω₀ ∧ Φ 0 = 0 ∧ Q r₀ ⊆ Φ.target ∧
      C1Alpha α Φ.source Φ ∧ C1Alpha α Φ.target Φ.symm ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      ∃ b : P → ℝ, C1Alpha α (Q r₀) b ∧ b 0 = 0 ∧
        ∀ z ∈ Q r₀, R (V (Φ.symm z)) = (z.1, b z) := sorry

/-! ## 7. Section 4–5: the planar estimate for `V = (x, b)` -/
def Vb (b : P → ℝ) (z : P) : P := (z.1, b z)
def hb (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)

/-- Lemma 4.1 -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr : 0 < r₀)
    (hb1 : C1Alpha α (Q r₀) b) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, Vb b z ≠ 0 →
      fnorm (Nof (Vb b)) z ≤
        C * (|hb b z.2| + |z.1| ^ (1 + (α:ℝ)) + |z.1| * |deriv (hb b) z.2|) / (z.1 ^ 2 + hb b z.2 ^ 2) := sorry

/-- Lemma 5.1 (logarithmic integral). -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {h : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) (hHold : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀))
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ →
      ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (|deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2))
        ≤ ENNReal.ofReal (C * r) := sorry

/-- (4.3) then (5.4) -/
theorem planar_L1_bound {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hb1 : C1Alpha α (Q r₀) b) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r, 0 < r → r ≤ r₀ → ∫⁻ z in Q r, ENNReal.ofReal (fnorm (Nof (Vb b)) z) ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 8. Section 7: BV structure of `N = (x,b)/|(x,b)|` -/
def Eset (b : P → ℝ) (r₀ : ℝ) : Set ℝ := {y | y ∈ Ioo (-r₀) r₀ ∧ hb b y = 0}
/-- one-sided traces `N^±(y)` of (7.2), for `y ∈ E` -/
def Nplus (b : P → ℝ) (y : ℝ) : P :=
  (1 + pdx b (0, y) ^ 2).sqrt⁻¹ • (1, pdx b (0, y))
def Nminus (b : P → ℝ) (y : ℝ) : P := -Nplus b y

/-- Proposition 7.1, in the "weak form" in which it is actually proved.  For all test functions
`φ ∈ C¹_c(Q r₀)`, with `N = (N₁,N₂)`, `N^± = (N^±₁, N^±₂)`:
`∫ N_i ∂_xφ = −∫ ∂_xN_i φ − ∫_E (N^+_i − N^-_i) φ(0,y) dy`,  `∫ N_i ∂_yφ = −∫ ∂_yN_i φ`. -/
theorem prop_7_1_weak {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hb1 : C1Alpha α (Q r₀) b) (hb0 : b 0 = 0) :
    IntegrableOn (fun z => fnorm (Nof (Vb b)) z) (Q r₀) ∧
    ∀ φ, IsTestFn (Q r₀) φ →
      (∫ z in Q r₀, (Nof (Vb b) z).1 * pdx φ z =
         -(∫ z in Q r₀, pdx (fun w => (Nof (Vb b) w).1) z * φ z)
         - ∫ y in Eset b r₀, ((Nplus b y).1 - (Nminus b y).1) * φ (0, y)) ∧
      (∫ z in Q r₀, (Nof (Vb b) z).2 * pdx φ z =
         -(∫ z in Q r₀, pdx (fun w => (Nof (Vb b) w).2) z * φ z)
         - ∫ y in Eset b r₀, ((Nplus b y).2 - (Nminus b y).2) * φ (0, y)) ∧
      (∫ z in Q r₀, (Nof (Vb b) z).1 * pdy φ z = -(∫ z in Q r₀, pdy (fun w => (Nof (Vb b) w).1) z * φ z)) ∧
      (∫ z in Q r₀, (Nof (Vb b) z).2 * pdy φ z = -(∫ z in Q r₀, pdy (fun w => (Nof (Vb b) w).2) z * φ z))
    := sorry

theorem planar_BV {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hb1 : C1Alpha α (Q r₀) b) (hb0 : b 0 = 0) :
    IsBV (Q r₀) (fun z => (Nof (Vb b) z).1) ∧ IsBV (Q r₀) (fun z => (Nof (Vb b) z).2) := sorry

theorem planar_W11_iff {α : ℝ≥0} (hα : 0 < α ∧ α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr : 0 < r₀) (hr₁ : r₀ ≤ 1)
    (hb1 : C1Alpha α (Q r₀) b) (hb0 : b 0 = 0) {r : ℝ} (hr' : 0 < r) (hrr : r ≤ r₀) :
    (IsW11 (Q r) (fun z => (Nof (Vb b) z).1) ∧ IsW11 (Q r) (fun z => (Nof (Vb b) z).2)) ↔
      volume (Eset b r₀ ∩ Ioo (-r) r) = 0 := sorry

/-! ## 9. Standard results from the literature, taken as axioms -/
/-- AFP Thm 3.16 / Ziemer Thm 2.2.2: BV_loc and W^{1,1}_loc are invariant under C¹ diffeomorphisms of
open sets of `ℝ²` (the Piola-type transformation of test functions needs `C²`, so this is
proved via mollification in the literature). -/
axiom isBVloc_comp {Ω Ω' : Set P} {Φ : P → P} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hdet : ∀ z ∈ Ω, (fderiv ℝ Φ z).det ≠ 0)
    (himg : Φ '' Ω = Ω') {u : P → ℝ} (hu : IsBVloc Ω' u) : IsBVloc Ω (u ∘ Φ)
axiom isW11loc_comp {Ω Ω' : Set P} {Φ : P → P} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hinj : InjOn Φ Ω) (hdet : ∀ z ∈ Ω, (fderiv ℝ Φ z).det ≠ 0)
    (himg : Φ '' Ω = Ω') {u : P → ℝ} (hu : IsW11loc Ω' u) : IsW11loc Ω (u ∘ Φ)

/-- `C¹` function is `BV_loc` and `W^{1,1}_loc` (genuinely provable from
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`). -/
theorem c1_isW11loc {Ω : Set P} {u : P → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) : IsW11loc Ω u := sorry
theorem isW11loc.isBVloc {Ω : Set P} {u : P → ℝ} (h : IsW11loc Ω u) : IsBVloc Ω u := sorry

/-! ## 10. Examples (§8) -/
def gEx (h : ℝ → ℝ) (z : P) : ℝ := -z.1 ^ 2 / 2 - z.1 * z.2 / 2 - ∫ s in (0:ℝ)..z.2, h s
theorem Vg_gEx {h : ℝ → ℝ} (hh : Continuous h) (z : P) : Vg (gEx h) z = (z.1, z.1 + h z.2) := sorry

end HeisenbergCurv
