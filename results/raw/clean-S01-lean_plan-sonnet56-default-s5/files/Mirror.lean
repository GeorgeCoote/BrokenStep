/-
Formalisation skeleton for Theorem 1.1 of
"Mirroring the sign patterns of the derivatives of a polynomial with real roots".

`sorry` = still to be proved (see PLAN.md).  No `axiom` is declared.
The assembly steps (how the lemmas give Theorem 1.1) are proved.
-/
import Mathlib

open Polynomial Set MeasureTheory Filter Topology

namespace Mirror

variable {n : ℕ} {a b : ℝ}

/-! ## 0. Definitions -/

/-- `ω(X) = ∏ (X - xᵢ)`. -/
noncomputable def rootPoly (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- `a < x₁ < ⋯ < xₙ < b`. -/
def Admissible (a b : ℝ) (x : Fin n → ℝ) : Prop := StrictMono x ∧ ∀ i, x i ∈ Ioo a b

/-- `ω⁽ˢ⁾(t)`. -/
noncomputable def omegaD (x : Fin n → ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  (derivative^[s] (rootPoly x)).eval t

/-- `Ω⁽ʲ⁾` on `[a,b]` (one-sided at the endpoints). For `j = n` it is meaningful a.e. -/
noncomputable abbrev D (a b : ℝ) (j : ℕ) (Ω : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin j Ω (Icc a b)

/-- `Ω ∈ W^{n,1}(a,b)`, for `n ≥ 1`. -/
structure MemW (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ (n - 1 : ℕ) Ω (Icc a b)
  ac : AbsolutelyContinuousOnInterval (D a b (n - 1) Ω) a b

/-- (1.1) -/
def VanishesAtEnds (n : ℕ) (a b : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ j < n, D a b j Ω a = 0 ∧ D a b j Ω b = 0

/-- (1.2) for `s = 0`, required a.e. -/
def SignTop (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1) ^ n * D a b n Ω t * omegaD x 0 t

/-- A mirror of `ω` on `[a,b]`. -/
structure IsMirror (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop where
  mem : MemW n a b Ω
  ends : VanishesAtEnds n a b Ω
  signTop : SignTop a b x Ω
  sign : ∀ s, 1 ≤ s → s ≤ n → ∀ t ∈ Icc a b,
    0 ≤ (-1) ^ (n - s) * D a b (n - s) Ω t * omegaD x s t

def HasNonzeroMirror (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ Ω, IsMirror a b x Ω ∧ ¬ EqOn Ω 0 (Icc a b)

def OnlyZeroMirror (a b : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ Ω, IsMirror a b x Ω → EqOn Ω 0 (Icc a b)

/-! ## 1. Scaling and reflection -/

lemma isMirror_scale {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (h : IsMirror (-1) 1 x Ω) :
    IsMirror (-T) T (fun i => T * x i) (fun t => Ω (t / T)) := by
  sorry

lemma onlyZero_of_scaled {T : ℝ} (hT : 0 < T) {x : Fin n → ℝ}
    (h : OnlyZeroMirror (-T) T (fun i => T * x i)) : OnlyZeroMirror (-1) 1 x := by
  intro Ω hΩ t ht
  have key := h _ (isMirror_scale hT hΩ) (x := T * t)
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  simpa [hT.ne'] using key

def reflectRoots (x : Fin n → ℝ) : Fin n → ℝ := fun i => -x i.rev

lemma reflectRoots_reflectRoots (x : Fin n → ℝ) : reflectRoots (reflectRoots x) = x := by
  funext i; simp [reflectRoots]

lemma admissible_reflect {x : Fin n → ℝ} (hx : Admissible (-1) 1 x) :
    Admissible (-1) 1 (reflectRoots x) := by
  refine ⟨fun i j hij => neg_lt_neg (hx.1 (Fin.rev_lt_rev.2 hij)), fun i => ?_⟩
  have := hx.2 i.rev
  exact ⟨neg_lt_neg this.2, by have := neg_lt_neg this.1; simpa [reflectRoots] using this⟩

lemma isMirror_reflect {x : Fin n → ℝ} {Ω : ℝ → ℝ} (h : IsMirror (-1) 1 x Ω) :
    IsMirror (-1) 1 (reflectRoots x) (fun t => Ω (-t)) := by
  sorry

lemma hasNonzeroMirror_reflect {x : Fin n → ℝ} (h : HasNonzeroMirror (-1) 1 x) :
    HasNonzeroMirror (-1) 1 (reflectRoots x) := by
  obtain ⟨Ω, hΩ, h0⟩ := h
  refine ⟨_, isMirror_reflect hΩ, fun hz => h0 fun t ht => ?_⟩
  simpa using hz (x := -t) ⟨neg_le_neg ht.2, by simpa using neg_le_neg ht.1⟩

/-! ## 2. Linear conditions and certificates -/

/-- Rolle: `ω⁽ˢ⁾` is a positive multiple of an admissible polynomial of degree `n - s`. -/
lemma iterate_derivative_rootPoly {x : Fin n → ℝ} (hx : Admissible a b x) {s : ℕ} (hs : s ≤ n) :
    ∃ z : Fin (n - s) → ℝ, Admissible a b z ∧
      derivative^[s] (rootPoly x) = C (n.descFactorial s : ℝ) * rootPoly z := by
  sorry

/-- The zeros of `ω⁽ˢ⁺¹⁾` interlace those of `ω⁽ˢ⁾`. -/
lemma roots_interlace {x : Fin n → ℝ} (hx : Admissible a b x) {s : ℕ} (hs : s < n)
    {z : Fin (n - s) → ℝ} (hz : StrictMono z) (hzr : ∀ i, omegaD x s (z i) = 0)
    {w : Fin (n - (s + 1)) → ℝ} (hw : StrictMono w) (hwr : ∀ i, omegaD x (s + 1) (w i) = 0)
    (i : Fin (n - (s + 1))) :
    z ⟨i, by omega⟩ < w i ∧ w i < z ⟨i + 1, by omega⟩ := by
  sorry

/-- Condition (ii) of Proposition 2.1. -/
def LinearConds (a b : ℝ) (x : Fin n → ℝ) (Ω : ℝ → ℝ) : Prop :=
  ∀ s, 1 ≤ s → s < n → ∀ c, omegaD x s c = 0 → D a b (n - s) Ω c = 0

/-- Proposition 2.1 -/
theorem prop_2_1 (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible a b x)
    {Ω : ℝ → ℝ} (hW : MemW n a b Ω) (hends : VanishesAtEnds n a b Ω) :
    IsMirror a b x Ω ↔ SignTop a b x Ω ∧ LinearConds a b x Ω := by
  sorry

/-- `u₊ᵏ`, with `u₊⁰` the indicator of `u > 0`. -/
noncomputable def truncPow (k : ℕ) (u : ℝ) : ℝ := if 0 < u then u ^ k else 0

/-- `S_ω`, definition (2.1). -/
noncomputable def S (x : Fin n → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k < n, f = fun t => t ^ k} ∪
     {f | ∃ s c, 1 ≤ s ∧ s < n ∧ omegaD x s c = 0 ∧ f = fun t => truncPow (s - 1) (c - t)})

/-- Identity (2.2): Taylor with integral remainder. -/
lemma integral_truncPow_mul_top (hab : a < b) {Ω : ℝ → ℝ} (hW : MemW n a b Ω)
    (hends : VanishesAtEnds n a b Ω) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ t in a..b, truncPow (s - 1) (c - t) * D a b n Ω t
      = (s - 1).factorial * D a b (n - s) Ω c := by
  sorry

/-- Members of `S_ω` can be integrated against `Ω⁽ⁿ⁾`. -/
lemma intervalIntegrable_S_mul_top (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ} {Ω : ℝ → ℝ}
    (hW : MemW n a b Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x) :
    IntervalIntegrable (fun t => Φ t * D a b n Ω t) volume a b := by
  sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible a b x)
    {Ω : ℝ → ℝ} (hΩ : IsMirror a b x Ω) {Φ : ℝ → ℝ} (hΦ : Φ ∈ S x) :
    ∫ t in a..b, Φ t * D a b n Ω t = 0 := by
  sorry

/-- A function in `W^{n,1}` with zero data at `a` and `Ω⁽ⁿ⁾ = 0` a.e. vanishes. -/
lemma eqOn_zero_of_top_ae_zero (hab : a < b) (hn : 1 ≤ n) {Ω : ℝ → ℝ} (hW : MemW n a b Ω)
    (hends : VanishesAtEnds n a b Ω) (h : ∀ᵐ t ∂volume.restrict (Icc a b), D a b n Ω t = 0) :
    EqOn Ω 0 (Icc a b) := by
  sorry

def IsCertificate (a b : ℝ) (x : Fin n → ℝ) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S x ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ Icc a b \ F, 0 < Φ t * omegaD x 0 t

/-- Corollary 2.3 -/
theorem corollary_2_3 (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Admissible a b x)
    {Φ : ℝ → ℝ} (hΦ : IsCertificate a b x Φ) : OnlyZeroMirror a b x := by
  sorry

/-! ## 3. Degrees one, two, three -/

/-- `k`-fold primitive based at `a`. -/
noncomputable def prim (a : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, w => w
  | k + 1, w => fun t => ∫ u in a..t, prim a k w u

/-- The single constructor used in all three degrees: `Ω = prim a (n-1) w`, `w` Lipschitz. -/
lemma hasNonzeroMirror_of_profile (hab : a < b) (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : Admissible a b x) {w : ℝ → ℝ} {K : NNReal} (hw : LipschitzWith K w)
    (hwa : w a = 0) (hwb : ∀ k < n, prim a k w b = 0)
    (hsign : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ (-1) ^ n * deriv w t * omegaD x 0 t)
    (hlin : ∀ s, 1 ≤ s → s < n → ∀ c, omegaD x s c = 0 → prim a (s - 1) w c = 0)
    (hne : ∃ t ∈ Icc a b, w t ≠ 0) :
    HasNonzeroMirror a b x := by
  sorry

/-- Hat function: 1 at `q`, supported on `[p, r]`. -/
noncomputable def hat (p q r t : ℝ) : ℝ := max 0 (min ((t - p) / (q - p)) ((r - t) / (r - q)))

lemma hat_lipschitz {p q r : ℝ} (hpq : p < q) (hqr : q < r) :
    ∃ K, LipschitzWith K (hat p q r) := by
  sorry

lemma integral_hat {p q r : ℝ} (hpq : p < q) (hqr : q < r) :
    ∫ t in p..r, hat p q r t = (r - p) / 2 := by
  sorry

/-- (3.1) -/
lemma integral_id_mul_hat {p q r : ℝ} (hpq : p < q) (hqr : q < r) :
    ∫ t in p..r, t * hat p q r t = (p + q + r) * (r - p) / 6 := by
  sorry

theorem degree_one (x : Fin 1 → ℝ) (hx : Admissible (-1) 1 x) : HasNonzeroMirror (-1) 1 x := by
  sorry

theorem degree_two (x : Fin 2 → ℝ) (hx : Admissible (-1) 1 x) : HasNonzeroMirror (-1) 1 x := by
  sorry

/-- Zero of `ω''` for a cubic. -/
noncomputable def mu3 (x : Fin 3 → ℝ) : ℝ := (x 0 + x 1 + x 2) / 3

lemma cubic_critical_points {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) :
    ∃ σ > 0,
      derivative (rootPoly x) = C 3 * ((X - C (mu3 x - σ)) * (X - C (mu3 x + σ))) ∧
      x 0 < mu3 x - σ ∧ mu3 x - σ < x 1 ∧ x 1 < mu3 x + σ ∧ mu3 x + σ < x 2 := by
  sorry

/-- The properties required of `v = Ω''`. -/
structure IsProfile3 (x : Fin 3 → ℝ) (σ : ℝ) (v : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K v
  left : v (-1) = 0
  right : v 1 = 0
  root_minus : v (mu3 x - σ) = 0
  root_plus : v (mu3 x + σ) = 0
  int_left : ∫ t in (-1)..(mu3 x), v t = 0
  int_right : ∫ t in (mu3 x)..1, v t = 0
  moment : ∫ t in (-1 : ℝ)..1, (t - mu3 x) * v t = 0
  mono₁ : MonotoneOn v (Icc (-1) (x 0))
  anti₁ : AntitoneOn v (Icc (x 0) (x 1))
  mono₂ : MonotoneOn v (Icc (x 1) (x 2))
  anti₂ : AntitoneOn v (Icc (x 2) 1)
  ne : ∃ t ∈ Icc (-1 : ℝ) 1, v t ≠ 0

/-- The class `𝓑` with `m₁ = m`, `x₂ = z`, `m₂ = M`. -/
structure IsBump (m z M : ℝ) (B : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K B
  nonneg : ∀ t, 0 ≤ B t
  supp : ∀ t ∉ Ioo m M, B t = 0
  mono : MonotoneOn B (Icc m z)
  anti : AntitoneOn B (Icc z M)
  ne : ∃ t, B t ≠ 0

/-- `B₁`, `B₃` -/
noncomputable def B1 (x : Fin 3 → ℝ) (η : ℝ) (t : ℝ) : ℝ :=
  η⁻¹ * hat (x 0 - η) (x 0) (x 0 + η) t
noncomputable def B3 (x : Fin 3 → ℝ) (η : ℝ) (t : ℝ) : ℝ :=
  4 / 3 * η⁻¹ * hat (x 2 - η) (x 2) (x 2 + η / 2) t

/-- `v_B = p B₁ - B + q B₃` -/
noncomputable def vB (x : Fin 3 → ℝ) (σ η : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ u in (mu3 x - σ)..(mu3 x), B u) * B1 x η t - B t
    + (∫ u in (mu3 x)..(mu3 x + σ), B u) * B3 x η t

/-- `M(B) = ∫ (t - μ) v_B` -/
noncomputable def Mfun (x : Fin 3 → ℝ) (σ η : ℝ) (B : ℝ → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (t - mu3 x) * vB x σ η B t

structure SmallEta (x : Fin 3 → ℝ) (σ η : ℝ) : Prop where
  pos : 0 < η
  left₁ : -1 < x 0 - η
  right₁ : x 0 + η < mu3 x - σ
  left₃ : mu3 x + σ < x 2 - η
  right₃ : x 2 + η < 1

lemma exists_smallEta {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) {σ : ℝ}
    (h₁ : x 0 < mu3 x - σ) (h₃ : mu3 x + σ < x 2) : ∃ η, SmallEta x σ η := by
  sorry

/-- Everything about `v_B` except the moment condition. -/
lemma vB_profile {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) {σ η : ℝ} (hσ : 0 < σ)
    (h₂ : mu3 x - σ < x 1) (h₂' : x 1 < mu3 x + σ) (hη : SmallEta x σ η)
    {B : ℝ → ℝ} (hB : IsBump (mu3 x - σ) (x 1) (mu3 x + σ) B) (hM : Mfun x σ η B = 0) :
    IsProfile3 x σ (vB x σ η B) := by
  sorry

/-- `M` is affine on segments and `𝓑` is convex. -/
lemma isBump_segment {m z M : ℝ} {B B' : ℝ → ℝ} (h : IsBump m z M B) (h' : IsBump m z M B')
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsBump m z M (fun t => (1 - θ) * B t + θ * B' t) := by
  sorry

lemma Mfun_segment {x : Fin 3 → ℝ} {σ η m z M : ℝ} {B B' : ℝ → ℝ}
    (h : IsBump m z M B) (h' : IsBump m z M B') (θ : ℝ) :
    Mfun x σ η (fun t => (1 - θ) * B t + θ * B' t)
      = (1 - θ) * Mfun x σ η B + θ * Mfun x σ η B' := by
  sorry

/-- The bump `B'`; this is where `x₂ ≥ μ` is used. -/
lemma exists_bump_pos {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) {σ η : ℝ} (hσ : 0 < σ)
    (h₂ : mu3 x - σ < x 1) (h₂' : x 1 < mu3 x + σ) (hη : SmallEta x σ η)
    (hμ : mu3 x ≤ x 1) :
    ∃ B, IsBump (mu3 x - σ) (x 1) (mu3 x + σ) B ∧ 0 < Mfun x σ η B := by
  sorry

/-- The trapezoid `B''`. -/
lemma exists_bump_neg {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) {σ η : ℝ} (hσ : 0 < σ)
    (h₂ : mu3 x - σ < x 1) (h₂' : x 1 < mu3 x + σ) (hη : SmallEta x σ η)
    (hμ : mu3 x ≤ x 1) :
    ∃ B, IsBump (mu3 x - σ) (x 1) (mu3 x + σ) B ∧ Mfun x σ η B < 0 := by
  sorry

lemma hasNonzeroMirror_of_profile3 {x : Fin 3 → ℝ} (hx : Admissible (-1) 1 x) {σ : ℝ}
    (hω' : derivative (rootPoly x) = C 3 * ((X - C (mu3 x - σ)) * (X - C (mu3 x + σ))))
    {v : ℝ → ℝ} (hv : IsProfile3 x σ v) : HasNonzeroMirror (-1) 1 x := by
  sorry

lemma degree_three_of_le (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x) (hμ : mu3 x ≤ x 1) :
    HasNonzeroMirror (-1) 1 x := by
  obtain ⟨σ, hσ, hω', h₁, h₂, h₂', h₃⟩ := cubic_critical_points hx
  obtain ⟨η, hη⟩ := exists_smallEta hx h₁ h₃
  obtain ⟨B, hB, hpos⟩ := exists_bump_pos hx hσ h₂ h₂' hη hμ
  obtain ⟨B', hB', hneg⟩ := exists_bump_neg hx hσ h₂ h₂' hη hμ
  set p := Mfun x σ η B
  set q := Mfun x σ η B'
  have hpq : 0 < p - q := by linarith
  set θ := p / (p - q) with hθdef
  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hpos.le hpq.le, (div_le_one hpq).2 (by linarith)⟩
  have hM : Mfun x σ η (fun t => (1 - θ) * B t + θ * B' t) = 0 := by
    rw [Mfun_segment hB hB']
    change (1 - θ) * p + θ * q = 0
    rw [hθdef]; field_simp; ring
  exact hasNonzeroMirror_of_profile3 hx hω'
    (vB_profile hx hσ h₂ h₂' hη (isBump_segment hB hB' hθ) hM)

theorem degree_three (x : Fin 3 → ℝ) (hx : Admissible (-1) 1 x) : HasNonzeroMirror (-1) 1 x := by
  rcases le_or_gt (mu3 x) (x 1) with h | h
  · exact degree_three_of_le x hx h
  · have hμ : mu3 (reflectRoots x) ≤ reflectRoots x 1 := by
      have e : (Fin.rev (1 : Fin 3)) = 1 := by decide
      have e0 : (Fin.rev (0 : Fin 3)) = 2 := by decide
      have e2 : (Fin.rev (2 : Fin 3)) = 0 := by decide
      simp only [mu3, reflectRoots, e, e0, e2] at h ⊢
      linarith
    have := hasNonzeroMirror_reflect (degree_three_of_le _ (admissible_reflect hx) hμ)
    rwa [reflectRoots_reflectRoots] at this

/-! ## 4. The certificate in degree four (interval `[-64, 64]`) -/

def tau : Fin 4 → ℝ := ![-61, 11, 15, 35]

/-- `Ψ` with breakpoints `μ + σ`, `μ - σ`, `μ`; see (4.3), (5.1). -/
noncomputable def Psi (μ σ t : ℝ) : ℝ :=
  (t - 35) * ((t - 34) ^ 2 + 71) + 1440 * truncPow 1 (μ + σ - t)
    - 171393 / 40 * truncPow 1 (μ - σ - t) + 249 * truncPow 2 (μ - t)

noncomputable def Phi0 : ℝ → ℝ := Psi 0 21

lemma omegaD_tau (t : ℝ) : omegaD tau 0 t = (t + 61) * (t - 11) * (t - 15) * (t - 35) := by
  simp [omegaD, rootPoly, tau, Fin.prod_univ_four]

lemma admissible_tau : Admissible (-64) 64 tau := by
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> norm_num [tau]
  · fin_cases i <;> norm_num [tau]

/-- (4.4), four pieces. -/
lemma Phi0_piece₁ {t : ℝ} (h : t ≤ -21) :
    Phi0 t = (t + 61) * ((t + 64) * (t + 21) - 3087 / 40) := by
  rcases h.lt_or_eq with h | rfl
  · unfold Phi0 Psi truncPow
    rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]; ring
  · norm_num [Phi0, Psi, truncPow]

lemma Phi0_piece₂ {t : ℝ} (h₁ : -21 ≤ t) (h₂ : t ≤ 0) :
    Phi0 t = t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 := by
  rcases h₂.lt_or_eq with h₂ | rfl
  · unfold Phi0 Psi truncPow
    rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · norm_num [Phi0, Psi, truncPow]

lemma Phi0_piece₃ {t : ℝ} (h₁ : 0 ≤ t) (h₂ : t ≤ 21) :
    Phi0 t = (t - 11) * (t - 15) * (t - 77) := by
  rcases h₂.lt_or_eq with h₂ | rfl
  · unfold Phi0 Psi truncPow
    rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
  · norm_num [Phi0, Psi, truncPow]

lemma Phi0_piece₄ {t : ℝ} (h : 21 ≤ t) : Phi0 t = (t - 35) * ((t - 34) ^ 2 + 71) := by
  unfold Phi0 Psi truncPow
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring

/-- Proposition 4.1, positivity (holds on all of `ℝ` away from the roots, for `t ≥ -64`). -/
lemma Phi0_mul_pos {t : ℝ} (ht : -64 ≤ t) (hr : t ∉ range tau) : 0 < Phi0 t * omegaD tau 0 t := by
  have r0 : t + 61 ≠ 0 := fun h => hr ⟨0, show (-61 : ℝ) = t by linarith⟩
  have r1 : t - 11 ≠ 0 := fun h => hr ⟨1, show (11 : ℝ) = t by linarith⟩
  have r2 : t - 15 ≠ 0 := fun h => hr ⟨2, show (15 : ℝ) = t by linarith⟩
  have r3 : t - 35 ≠ 0 := fun h => hr ⟨3, show (35 : ℝ) = t by linarith⟩
  rw [omegaD_tau]
  rcases le_or_gt t (-21) with h₁ | h₁
  · rw [Phi0_piece₁ h₁]
    have hA : (t + 64) * (t + 21) - 3087 / 40 < 0 := by nlinarith
    have hB : (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    have := mul_pos_of_neg_of_neg hA hB
    have := mul_pos (sq_pos_of_ne_zero r0) this
    linear_combination this
  rcases le_or_gt t 0 with h₂ | h₂
  · rw [Phi0_piece₂ h₁.le h₂]
    have hP : t ^ 3 + 146 * t ^ 2 + 2167 * t - 12705 < 0 := by
      nlinarith [mul_nonneg (neg_nonneg.2 h₂) (by linarith : (0 : ℝ) ≤ t + 21)]
    have hw : (t + 61) * (t - 11) * (t - 15) * (t - 35) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith))
        (by linarith)
    exact mul_pos_of_neg_of_neg hP hw
  rcases le_or_gt t 21 with h₃ | h₃
  · rw [Phi0_piece₃ h₂.le h₃]
    have hA : 0 < (t - 77) * (t - 35) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hB : 0 < ((t - 11) * (t - 15)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero r1 r2)
    have := mul_pos (mul_pos hB hA) (by linarith : (0 : ℝ) < t + 61)
    linear_combination this
  · rw [Phi0_piece₄ h₃.le]
    have hA : 0 < (t - 34) ^ 2 + 71 := by positivity
    have hB : 0 < (t + 61) * (t - 11) * (t - 15) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have := mul_pos (mul_pos (sq_pos_of_ne_zero r3) hA) hB
    linear_combination this

/-- The centre and half-width in (4.1). -/
noncomputable def muY (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sigmaY (y : Fin 4 → ℝ) : ℝ := √((∑ i, (y i - muY y) ^ 2) / 12)

/-- (4.1) -/
lemma quartic_derivatives (y : Fin 4 → ℝ) (t : ℝ) :
    omegaD y 3 t = 24 * (t - muY y) ∧
    omegaD y 2 t = 12 * ((t - muY y) ^ 2 - sigmaY y ^ 2) := by
  sorry

/-- (4.2), packaged: `Ψ` minus any cubic lies in `S_y`. -/
lemma Psi_sub_cubic_mem (y : Fin 4 → ℝ) {p : ℝ[X]} (hp : p.degree < 4) :
    (fun t => Psi (muY y) (sigmaY y) t - p.eval t) ∈ S y := by
  sorry

lemma muY_tau : muY tau = 0 := by
  norm_num [muY, tau, Fin.sum_univ_four]

lemma sigmaY_tau : sigmaY tau = 21 := by
  rw [sigmaY, muY_tau, show (∑ i, (tau i - 0) ^ 2) / 12 = (21 : ℝ) ^ 2 by
    norm_num [tau, Fin.sum_univ_four]]
  exact Real.sqrt_sq (by norm_num)

/-! ## 5. Stability -/

/-- The corrected certificate `Φ_y = Ψ_y - p_y`. -/
noncomputable def PhiY (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  Psi (muY y) (sigmaY y) t
    - (Lagrange.interpolate Finset.univ y
        (fun i => Psi (muY y) (sigmaY y) (y i))).eval t

lemma PhiY_mem {y : Fin 4 → ℝ} (hy : Function.Injective y) : PhiY y ∈ S y := by
  refine Psi_sub_cubic_mem y ?_
  simpa using Lagrange.degree_interpolate_lt (s := Finset.univ)
    (fun i => Psi (muY y) (sigmaY y) (y i)) hy.injOn

/-- Joint continuity in roots and variable (near `τ`, where interpolation is nonsingular). -/
lemma continuousAt_PhiY (t : ℝ) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℝ => PhiY p.1 p.2) (tau, t) := by
  sorry

lemma PhiY_tau : PhiY tau = Phi0 := by
  sorry

/-- Near a root: `Φ_y(t) = (t - yᵢ) Q(y,t)` with `Q(τ,τᵢ) = Φ₀'(τᵢ)`. -/
lemma PhiY_factor (i : Fin 4) :
    ∃ Q : (Fin 4 → ℝ) × ℝ → ℝ, ContinuousAt Q (tau, tau i) ∧
      Q (tau, tau i) = deriv Phi0 (tau i) ∧
      ∀ᶠ p in 𝓝 (tau, tau i), PhiY p.1 p.2 = (p.2 - p.1 i) * Q p := by
  sorry

/-- (4.5): the sign agreement of the derivatives at the roots. -/
lemma deriv_Phi0_mul_pos (i : Fin 4) :
    0 < deriv Phi0 (tau i) * (derivative (rootPoly tau)).eval (tau i) := by
  sorry

/-- Positivity near each point of `[-64,64]`, uniformly in `y`. -/
lemma eventually_pos_local {t₀ : ℝ} (ht : t₀ ∈ Icc (-64 : ℝ) 64) :
    ∀ᶠ p in 𝓝 (tau, t₀),
      p.2 ∉ range p.1 → 0 < PhiY p.1 p.2 * omegaD p.1 0 p.2 := by
  sorry

lemma eventually_admissible : ∀ᶠ y in 𝓝 tau, Admissible (-64) 64 y := by
  have h₁ : ∀ᶠ y : Fin 4 → ℝ in 𝓝 tau, ∀ i j, i < j → y i < y j := by
    simp only [eventually_all]
    intro i j hij
    exact (continuous_apply i).continuousAt.eventually_lt (continuous_apply j).continuousAt
      (admissible_tau.1 hij)
  have h₂ : ∀ᶠ y : Fin 4 → ℝ in 𝓝 tau, ∀ i, y i ∈ Ioo (-64 : ℝ) 64 := by
    rw [eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (admissible_tau.2 i))
  filter_upwards [h₁, h₂] with y hy hy' using ⟨fun i j => hy i j, hy'⟩

/-- Proposition 5.1 -/
theorem prop_5_1 : ∀ᶠ y in 𝓝 tau,
    Admissible (-64) 64 y ∧ OnlyZeroMirror (-64) 64 y := by
  have hpos : ∀ᶠ y in 𝓝 tau, ∀ t ∈ Icc (-64 : ℝ) 64,
      t ∉ range y → 0 < PhiY y t * omegaD y 0 t :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => eventually_pos_local ht
  filter_upwards [hpos, eventually_admissible] with y hy hadm
  refine ⟨hadm, corollary_2_3 (by norm_num) (by norm_num) hadm
    ⟨PhiY_mem hadm.1.injective, range y, finite_range y, fun t ht => hy t ht.1 ht.2⟩⟩

/-! ## 6. Theorem 1.1 -/

theorem theorem_1_1_a (hn : 1 ≤ n) (hn3 : n ≤ 3) (x : Fin n → ℝ) (hx : Admissible (-1) 1 x) :
    HasNonzeroMirror (-1) 1 x := by
  interval_cases n
  · exact degree_one x hx
  · exact degree_two x hx
  · exact degree_three x hx

theorem theorem_1_1_b :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
      ![-61 / 64, 11 / 64, 15 / 64, 35 / 64] ∈ U ∧
      ∀ x ∈ U, Admissible (-1) 1 x ∧ OnlyZeroMirror (-1) 1 x := by
  have hc : Continuous (fun x : Fin 4 → ℝ => fun i => 64 * x i) := by fun_prop
  have he : (fun i => 64 * (![-61 / 64, 11 / 64, 15 / 64, 35 / 64] : Fin 4 → ℝ) i) = tau := by
    funext i; fin_cases i <;> simp [tau] <;> ring
  have h := (he ▸ hc.tendsto ![-61 / 64, 11 / 64, 15 / 64, 35 / 64]).eventually prop_5_1
  obtain ⟨U, hU, hUo, hmem⟩ := eventually_nhds_iff.1 h
  refine ⟨U, hUo, hmem, fun x hx => ?_⟩
  obtain ⟨hadm, hzero⟩ := hU x hx
  refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, onlyZero_of_scaled (by norm_num) hzero⟩
  · have := hadm.1 hij; simp only at this; linarith
  · have := hadm.2 i; exact ⟨by linarith [this.1], by linarith [this.2]⟩

end Mirror
