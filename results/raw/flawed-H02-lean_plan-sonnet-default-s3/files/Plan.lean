import Mathlib
open MeasureTheory Set Filter Topology NNReal ENNReal
noncomputable section
namespace HeisenbergCurvature

/-! ## 0. Basic objects -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P := ℝ × ℝ

def nrm (a : P) : ℝ := Real.sqrt (a.1 ^ 2 + a.2 ^ 2)       -- Euclidean norm on the plane
def dx (u : P → ℝ) (z : P) : ℝ := fderiv ℝ u z (1, 0)
def dy (u : P → ℝ) (z : P) : ℝ := fderiv ℝ u z (0, 1)
def Q (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r
/-- `|DN|`, Frobenius norm of the Jacobian of a planar map. -/
def gradNorm (N : P → P) (z : P) : ℝ :=
  Real.sqrt (dx (fun w => (N w).1) z ^ 2 + dy (fun w => (N w).1) z ^ 2 +
             dx (fun w => (N w).2) z ^ 2 + dy (fun w => (N w).2) z ^ 2)

/-- `C^{1,α}` on a set (α is the Hölder exponent). -/
def IsC1Hol (α : ℝ≥0) (u : P → ℝ) (Ω : Set P) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ u) Ω
/-- local `C^{2,α}` on an open subset of `ℝ³`. -/
def IsC2Hol (α : ℝ≥0) (f : E3 → ℝ) (U : Set E3) : Prop :=
  ContDiffOn ℝ 2 f U ∧ ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0,
    HolderOnWith K α (fderiv ℝ (fderiv ℝ f)) V

/-! ## 1. Heisenberg group: horizontal frame, normal, mean curvature (1.1)-(1.2) -/
def X1 (p : E3) : E3 := !₂[1, 0, -(p 1) / 2]
def X2 (p : E3) : E3 := !₂[0, 1, (p 0) / 2]
def Xd (X : E3 → E3) (φ : E3 → ℝ) (p : E3) : ℝ := fderiv ℝ φ p (X p)
def W (f : E3 → ℝ) (p : E3) : ℝ := Real.sqrt (Xd X1 f p ^ 2 + Xd X2 f p ^ 2)
def hnormal (f : E3 → ℝ) (p : E3) : E3 :=
  (Xd X1 f p / W f p) • X1 p + (Xd X2 f p / W f p) • X2 p
def hmc (f : E3 → ℝ) (p : E3) : ℝ :=
  Xd X1 (fun q => Xd X1 f q / W f q) p + Xd X2 (fun q => Xd X2 f q / W f q) p

/-- A local defining function of class `C^{2,α}` with nonvanishing gradient. -/
structure DefFun (α : ℝ≥0) (S : Set E3) (p : E3) where
  U : Set E3
  f : E3 → ℝ
  isOpen : IsOpen U
  mem : p ∈ U
  hol : IsC2Hol α f U
  zero : S ∩ U = {q ∈ U | f q = 0}
  reg : ∀ q ∈ U, fderiv ℝ f q ≠ 0

/-- embedded `C^{2,α}` surface without boundary. -/
def IsEmbeddedSurface (α : ℝ≥0) (S : Set E3) : Prop := ∀ p ∈ S, Nonempty (DefFun α S p)
/-- characteristic set (`W = 0` for a, equivalently every, defining function). -/
def charSet (α : ℝ≥0) (S : Set E3) : Set E3 := {p ∈ S | ∃ d : DefFun α S p, W d.f p = 0}

/-- independence of the defining function (implicit function thm. / chain rule). -/
theorem charSet_iff_forall {α S} (p : E3) (hp : p ∈ S) (d d' : DefFun α S p) :
    W d.f p = 0 ↔ W d'.f p = 0 := sorry
/-- two defining functions: `hnormal` agrees up to a locally constant sign; `|hmc|` agrees. -/
theorem hnormal_unique {α S} (p : E3) (d d' : DefFun α S p) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ V ∈ 𝓝 p, ∀ q ∈ V ∩ S, W d.f q ≠ 0 →
      hnormal d'.f q = s • hnormal d.f q := sorry

/-- σ: a measure on `S` locally comparable to `ℋ²` (this is what is used of "surface measure of a
smooth Riemannian metric"; deriving it for such metrics is a separate, routine lemma). -/
def LocComparable (σ : Measure E3) (S : Set E3) : Prop :=
  σ Sᶜ = 0 ∧ ∀ K : Set E3, IsCompact K → ∃ c : ℝ≥0, 0 < c ∧ ∀ A ⊆ K, MeasurableSet A →
    (c : ℝ≥0∞)⁻¹ * μH[2] (A ∩ S) ≤ σ A ∧ σ A ≤ c * μH[2] (A ∩ S)

/-! ## 2. BV and W^{1,1} on open planar sets (Mathlib has neither) -/
def divF (φ : P → P) (z : P) : ℝ := dx (fun w => (φ w).1) z + dy (fun w => (φ w).2) z
/-- `u ∈ BV_loc(Ω)` (scalar): tested against `C¹_c` fields of sup-norm ≤ 1. -/
def LocBV (Ω : Set P) (u : P → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ φ : P → P,
    ContDiff ℝ 1 φ → tsupport φ ⊆ K → (∀ z, ‖φ z‖ ≤ 1) → |∫ z, u z * divF φ z| ≤ C
/-- `u ∈ W^{1,1}_loc(Ω)`: a weak gradient `G ∈ L¹_loc`. -/
def LocW11 (Ω : Set P) (u : P → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ G : P → P, LocallyIntegrableOn G Ω ∧
    ∀ φ : P → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z, u z * dx φ z = -∫ z, (G z).1 * φ z) ∧ (∫ z, u z * dy φ z = -∫ z, (G z).2 * φ z)

/-! ## 3. Section 2: reduction to a planar field -/
def planarV (g : P → ℝ) (z : P) : P := (-(dx g z) - z.2 / 2, -(dy g z) + z.1 / 2)
def planarN (V : P → P) (z : P) : P := (nrm (V z))⁻¹ • V z

/-- (2.3) -/
theorem curl_planarV {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ z ∈ Ω, dx (fun w => (planarV g w).2) z - dy (fun w => (planarV g w).1) z = 1 := sorry

/-- (2.2): for `f = t - g`, `ν = N₁X₁+N₂X₂`, `H = ∂ₓN₁+∂_yN₂`, hence `|H| ≤ √2 |DN|`. -/
theorem hmc_graph {g : P → ℝ} {Ω : Set P} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) (z : P)
    (hz : z ∈ Ω) (hV : planarV g z ≠ 0) :
    let f : E3 → ℝ := fun q => q 2 - g (q 0, q 1)
    let p : E3 := !₂[z.1, z.2, g z]
    hnormal f p = (planarN (planarV g) z).1 • X1 p + (planarN (planarV g) z).2 • X2 p ∧
    |hmc f p| ≤ Real.sqrt 2 * gradNorm (planarN (planarV g)) z := sorry

/-- Local graph representation at a characteristic point, after a left translation
(left translations are affine, preserve `X_i`, `W`, `ν`, `H`, `charSet`). -/
theorem leftTranslation_invariance : True := trivial  -- statements: Xd/hnormal/hmc/charSet commute
theorem graph_at_char {α S} (hα : 0 < α) (p : E3) (d : DefFun α S p) (hp : p ∈ S) (hW : W d.f p = 0) :
    ∃ (g : P → ℝ) (Ω : Set P), IsOpen Ω ∧ (p 0, p 1) ∈ Ω ∧ ContDiffOn ℝ 2 g Ω ∧
      (∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ g)) Ω) ∧
      ∃ U ⊆ d.U, IsOpen U ∧ p ∈ U ∧ S ∩ U = {q ∈ U | (q 0, q 1) ∈ Ω ∧ q 2 = g (q 0, q 1)} := sorry
    -- (needs: implicit function theorem + Hölder regularity of the implicit function; see toolbox)

/-! ## 4. Section 3: normal form -/
theorem normal_form {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {V : P → P} {Ω₀ : Set P}
    (hΩ₀ : IsOpen Ω₀) (h0 : (0 : P) ∈ Ω₀) (hV0 : V 0 = 0)
    (h1 : IsC1Hol α (fun z => (V z).1) Ω₀) (h2 : IsC1Hol α (fun z => (V z).2) Ω₀)
    (hcurl : ∀ z ∈ Ω₀, dx (fun w => (V w).2) z - dy (fun w => (V w).1) z = 1) :
    ∃ (R : P ≃ₗ[ℝ] P) (Φ : OpenPartialHomeomorph P P) (b : P → ℝ),
      (∀ a, nrm (R a) = nrm a) ∧ 0 ∈ Φ.source ∧ Φ.source ⊆ Ω₀ ∧ Φ 0 = 0 ∧
      IsC1Hol α (fun z => (Φ z).1) Φ.source ∧ IsC1Hol α (fun z => (Φ z).2) Φ.source ∧
      IsC1Hol α (fun z => (Φ.symm z).1) Φ.target ∧ IsC1Hol α (fun z => (Φ.symm z).2) Φ.target ∧
      (∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) ∧ (∃ M, ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M) ∧
      IsC1Hol α b Φ.target ∧ b 0 = 0 ∧ ∀ z ∈ Φ.target, R (V (Φ.symm z)) = (z.1, b z) := sorry

/-- zero set of `V = (x, b)`:  `{0} × E`, `E = {h = 0}`, `h(y) = b(0,y)`. -/
def hTrace (b : P → ℝ) (y : ℝ) : ℝ := b (0, y)
def Ezero (b : P → ℝ) : Set ℝ := {y | hTrace b y = 0}

/-! ## 5. Section 4: pointwise bound (Lemma 4.1) -/
theorem pointwise_bound {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1Hol α b (Q r₀)) :
    ∃ C : ℝ, ∀ z ∈ Q r₀, (z.1, b z) ≠ 0 →
      gradNorm (planarN fun w => (w.1, b w)) z ≤
        C * (|hTrace b z.2| + |z.1| ^ (1 + (α : ℝ)) + |z.1| * |deriv (hTrace b) z.2|) /
          (z.1 ^ 2 + hTrace b z.2 ^ 2) := sorry

/-- Elementary 1D integrals: `∫ |h|/(x²+h²) ≤ π`, `∫ |x|/(x²+h²) = log(1+r²/h²)`. -/
theorem int_arctan_bound (r h : ℝ) (hh : h ≠ 0) :
    ∫ x in (-r)..r, |h| / (x ^ 2 + h ^ 2) ≤ Real.pi := sorry
theorem int_log (r h : ℝ) (hh : h ≠ 0) (hr : 0 ≤ r) :
    ∫ x in (-r)..r, |x| / (x ^ 2 + h ^ 2) = Real.log (1 + r ^ 2 / h ^ 2) := sorry

/-- (4.3): Fubini + the two integrals above. -/
theorem integral_DN_le {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1Hol α b (Q r₀)) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫⁻ z in Q r, ENNReal.ofReal (gradNorm (planarN fun w => (w.1, b w)) z) ≤
      ENNReal.ofReal (C * (2 * Real.pi * r + 4 / α * r ^ (1 + (α : ℝ)) +
        ∫ y in (-r)..r, |deriv (hTrace b) y| * Real.log (1 + r ^ 2 / hTrace b y ^ 2))) := sorry

/-! ## 6. Section 5: the logarithmic integral -/
def Fr (r τ : ℝ) : ℝ := Real.log (1 + r ^ 2 / τ ^ 2)
/-- (5.2): scaling `τ = r s`. -/
theorem Fr_Lp {p : ℝ} (hp : 1 ≤ p) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, ∀ r > 0, (∫ τ in (-L * r)..(L * r), Fr r τ ^ p) ^ (1 / p) = c * r ^ (1 / p) := sorry
/-- decomposition of an open subset of `ℝ` into countably many disjoint open intervals, each with
an endpoint outside it (Mathlib: `connectedComponentIn`, `PairwiseDisjoint.countable_of_isOpen`). -/
theorem open_set_intervals (A : Set ℝ) (hA : IsOpen A) :
    ∃ (a b : ℕ → ℝ), (∀ n, a n < b n) ∧ (A = ⋃ n, Ioo (a n) (b n)) ∧
      Pairwise (Function.onFun Disjoint fun n => Ioo (a n) (b n)) ∧
      ∀ n, a n ∉ A ∨ b n ∉ A := sorry   -- (index set may be finite: use `Set.Countable`)
/-- (5.3): change of variables for strictly monotone `C¹` `h` on an interval. -/
theorem cov_interval {h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hmono : StrictMonoOn h (Ioo a b) ∨ StrictAntiOn h (Ioo a b)) (F : ℝ → ℝ) (hF : 0 ≤ F) :
    ∫⁻ y in Ioo a b, ENNReal.ofReal (|deriv h y| * F (h y)) =
      ∫⁻ τ in h '' Ioo a b, ENNReal.ofReal (F τ) := sorry
/-- Lemma 5.1. -/
theorem log_integral {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc (-r₀) r₀)) (hH : ∃ K : ℝ≥0, HolderOnWith K α (deriv h) (Icc (-r₀) r₀))
    (h0 : h 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫ y in (-r)..r, |deriv h y| * Real.log (1 + r ^ 2 / h y ^ 2) ≤ C * r := sorry
/-- (5.4) -/
theorem main_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1Hol α b (Q r₀)) (hb0 : b 0 = 0) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 r₀, ∫⁻ z in Q r, ENNReal.ofReal (gradNorm (planarN fun w => (w.1, b w)) z)
      ≤ ENNReal.ofReal (C * r) := sorry

/-! ## 7. Section 6: Theorem 1.1(a) -/
/-- (3.3) via `lintegral_image_eq_lintegral_abs_det_fderiv_mul`. -/
theorem integral_DN_change_of_variables : True := trivial
/-- `σ(C(S)) = 0`; the planar projection of `C(S)` lies in a `C¹` curve. -/
theorem charSet_null {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsEmbeddedSurface α S)
    {σ : Measure E3} (hσ : LocComparable σ S) : σ (charSet α S) = 0 := sorry
theorem main_a {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsEmbeddedSurface α S)
    {σ : Measure E3} (hσ : LocComparable σ S) (p : E3) (hp : p ∈ S) (d : DefFun α S p) :
    ∃ C rp : ℝ, 0 < rp ∧ ∀ r, 0 < r → r < rp →
      ∫⁻ q in S ∩ Metric.ball p r, ENNReal.ofReal |hmc d.f q| ∂σ ≤ ENNReal.ofReal (C * r) := sorry
-- `H ∈ L¹_loc(S,σ)` follows from `main_a` by a covering argument (S second countable).

/-! ## 8. Section 7: BV and jump structure of N -/
/-- one-sided limits (7.2), `y ∈ E`. -/
def Npm (b : P → ℝ) (s : ℝ) (y : ℝ) : P :=
  (s / Real.sqrt (1 + dx b (0, y) ^ 2)) • (1, dx b (0, y))

/-- Pointwise convergence `N(x,y) → N^±(y)` as `x → 0^±`, `y ∈ E`. -/
theorem N_onesided_limit {b : P → ℝ} {r₀ : ℝ} (hb : ContDiffOn ℝ 1 b (Q r₀)) {y : ℝ}
    (hy : y ∈ Ezero b) (hy' : |y| < r₀) :
    Tendsto (fun x => planarN (fun w => (w.1, b w)) (x, y)) (𝓝[>] 0) (𝓝 (Npm b 1 y)) ∧
    Tendsto (fun x => planarN (fun w => (w.1, b w)) (x, y)) (𝓝[<] 0) (𝓝 (Npm b (-1) y)) := sorry

/-- regularisation `N_ε`; `|∂N_ε| ≤ |∂N|`. -/
def Neps (b : P → ℝ) (ε : ℝ) (z : P) : P :=
  (Real.sqrt (z.1 ^ 2 + b z ^ 2 + ε ^ 2))⁻¹ • (z.1, b z)

/-- Proposition 7.1, BV part (lower semicontinuity is a direct dominated-convergence argument
with the definition of `LocBV`; no appeal to BV theory is needed). -/
theorem N_BV {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1Hol α b (Q r₀)) (hb0 : b 0 = 0) :
    LocBV (Q r₀) (fun z => (planarN (fun w => (w.1, b w)) z).1) ∧
    LocBV (Q r₀) (fun z => (planarN (fun w => (w.1, b w)) z).2) := sorry

/-- Proposition 7.1, formula (7.1) stated as an explicit integration-by-parts identity
(avoids the trace theory of [AFP 3.8]; proof: Fubini, 1D FTC on each side of `{x = 0}`, `N_onesided_limit`). -/
theorem N_distributional_derivative {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hb : IsC1Hol α b (Q r₀)) (hb0 : b 0 = 0) (φ : P → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ Q r₀) (i : Fin 2) :
    let N : P → ℝ := fun z => if i = 0 then (planarN (fun w => (w.1, b w)) z).1
                                else (planarN (fun w => (w.1, b w)) z).2
    let jump : ℝ → ℝ := fun y => if i = 0 then (Npm b 1 y - Npm b (-1) y).1
                                  else (Npm b 1 y - Npm b (-1) y).2
    (∫ z, N z * dx φ z = -∫ z, dx N z * φ z - ∫ y in Ezero b, jump y * φ (0, y)) ∧
    (∫ z, N z * dy φ z = -∫ z, dy N z * φ z) := sorry

/-- `Ñ ∈ W^{1,1}_loc(Q r)` iff `|E ∩ (-r,r)| = 0` (test with `χ_k(x)ψ(y)`, `χ_k(0)=1`, supp `χ_k ⊆ (-1/k,1/k)`,
dominated convergence, uniqueness of weak derivatives
[`ae_eq_zero_of_integral_contDiff_smul_eq_zero`]; the first component of the jump is `2/√(1+b_x²) > 0`). -/
theorem N_W11_iff {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {b : P → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hb : IsC1Hol α b (Q r₀)) (hb0 : b 0 = 0) {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
    (LocW11 (Q r) (fun z => (planarN (fun w => (w.1, b w)) z).1) ∧
     LocW11 (Q r) (fun z => (planarN (fun w => (w.1, b w)) z).2)) ↔
    volume (Ezero b ∩ Ioo (-r) r) = 0 := sorry

/-! ## 9. Standard facts NOT in Mathlib, allowed as axioms -/
/-- BV and W^{1,1} are invariant under `C¹` diffeos with bounded derivatives (both ways)
[AFP Thm 3.16, Ziemer 2.2.2; proof by mollification / Meyers–Serrin]. -/
axiom locBV_comp_diffeo {Ω Ω' : Set P} (Φ : OpenPartialHomeomorph P P)
    (hΩ : IsOpen Ω) (hΦ : Ω ⊆ Φ.source) (himg : Φ '' Ω = Ω')
    (hΦ1 : ContDiffOn ℝ 1 Φ Φ.source) (hΦ2 : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb1 : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb2 : ∃ M, ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M)
    (u : P → ℝ) : LocBV Ω' u → LocBV Ω (u ∘ Φ)
axiom locW11_comp_diffeo {Ω Ω' : Set P} (Φ : OpenPartialHomeomorph P P)
    (hΩ : IsOpen Ω) (hΦ : Ω ⊆ Φ.source) (himg : Φ '' Ω = Ω')
    (hΦ1 : ContDiffOn ℝ 1 Φ Φ.source) (hΦ2 : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hb1 : ∃ M, ∀ z ∈ Φ.source, ‖fderiv ℝ Φ z‖ ≤ M) (hb2 : ∃ M, ∀ z ∈ Φ.target, ‖fderiv ℝ Φ.symm z‖ ≤ M)
    (u : P → ℝ) : LocW11 Ω' u → LocW11 Ω (u ∘ Φ)
/-- locality (partition of unity) and stability under multiplication by `C¹` functions
and under finite linear combinations: provable, listed for planning. -/
theorem locBV_local {Ω : Set P} (hΩ : IsOpen Ω) {u : P → ℝ}
    (h : ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, LocBV (V ∩ Ω) u) : LocBV Ω u := sorry
theorem locBV_smul {Ω : Set P} {a u : P → ℝ} (ha : ContDiffOn ℝ 1 a Ω) (hΩ : IsOpen Ω)
    (hu : LocBV Ω u) : LocBV Ω (a * u) := sorry
theorem locW11_local {Ω : Set P} (hΩ : IsOpen Ω) {u : P → ℝ}
    (h : ∀ z ∈ Ω, ∃ V ∈ 𝓝 z, LocW11 (V ∩ Ω) u) : LocW11 Ω u := sorry

/-! ## 10. Section 7: Theorem 1.1(b) -/
/-- `C²` chart of `S`: `ψ : ℝ² → ℝ³`, an embedding onto a relatively open piece of `S`. -/
structure Chart (S : Set E3) where
  Ω : Set P
  ψ : P → E3
  open_Ω : IsOpen Ω
  smooth : ContDiffOn ℝ 2 ψ Ω
  inj : InjOn ψ Ω
  immersion : ∀ z ∈ Ω, Function.Injective (fderiv ℝ ψ z)
  embedding : Topology.IsEmbedding (Ω.domRestrict ψ)
  openInS : ∃ O : Set E3, IsOpen O ∧ ψ '' Ω = S ∩ O

/-- `ν ∈ BV_loc(S ∩ U; ℝ³)`: every component of `ν∘ψ` is `LocBV` for every chart in `U`. -/
def NuLocBV (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop :=
  ∀ c : Chart S, c.ψ '' c.Ω ⊆ U →
    ∀ i : Fin 3, LocBV c.Ω (fun z => hnormal f (c.ψ z) i)
-- (ν is only defined off C(S): in the final statement ν is extended by 0 on the null set C(S);
--  ν is bounded, so this is harmless — add `if W f q = 0 then 0 else …` to `hnormal`.)

def NuLocW11 (S : Set E3) (U : Set E3) (f : E3 → ℝ) : Prop :=
  ∀ c : Chart S, c.ψ '' c.Ω ⊆ U → ∀ i : Fin 3, LocW11 c.Ω (fun z => hnormal f (c.ψ z) i)

theorem main_b_BV {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsEmbeddedSurface α S)
    (U : Set E3) (hU : IsOpen U) (f : E3 → ℝ) (hf : IsC2Hol α f U)
    (hzero : S ∩ U = {q ∈ U | f q = 0}) (hreg : ∀ q ∈ U, fderiv ℝ f q ≠ 0) :
    NuLocBV S U f := sorry
theorem main_b_W11_iff {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {S : Set E3} (hS : IsEmbeddedSurface α S)
    (U : Set E3) (hU : IsOpen U) (f : E3 → ℝ) (hf : IsC2Hol α f U)
    (hzero : S ∩ U = {q ∈ U | f q = 0}) (hreg : ∀ q ∈ U, fderiv ℝ f q ≠ 0) :
    NuLocW11 S U f ↔ μH[1] (charSet α S ∩ U) = 0 := sorry

/-! ## 11. Section 8: examples -/
def gEx (h : ℝ → ℝ) (z : P) : ℝ := -z.1 ^ 2 / 2 - z.1 * z.2 / 2 - ∫ s in (0 : ℝ)..z.2, h s
theorem example_V (h : ℝ → ℝ) (hh : Continuous h) (z : P) (hd : ∀ s, HasDerivAt (fun t => ∫ u in (0:ℝ)..t, h u) (h s) s) :
    planarV (gEx h) z = (z.1, z.1 + h z.2) := sorry
theorem example_8_2 :
    ∀ E : Set ℝ, IsCompact E → E ⊆ Icc 0 1 → ∃ h : ℝ → ℝ, ContDiff ℝ ⊤ h ∧ (∀ y, 0 ≤ h y) ∧ h ⁻¹' {0} = E := sorry
end HeisenbergCurvature
