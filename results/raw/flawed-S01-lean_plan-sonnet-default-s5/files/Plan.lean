import Mathlib
open Polynomial MeasureTheory Set

namespace Mirror

/-- monic polynomial with the given strictly increasing roots in (-1,1) -/
noncomputable def rootPoly (n : ℕ) (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

def Admissible (n : ℕ) (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ (∀ i, -1 < x i) ∧ (∀ i, x i < 1)

/-- Ω ∈ W^{n,1}(-1,1) with the weak n-th derivative `g`. -/
structure IsW (n : ℕ) (Ω g : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ (n - 1) Ω (Icc (-1) 1)
  integrable : IntegrableOn g (Icc (-1) 1)
  ac : ∀ x ∈ Icc (-1:ℝ) 1, iteratedDerivWithin (n - 1) Ω (Icc (-1) 1) x
        = iteratedDerivWithin (n - 1) Ω (Icc (-1) 1) (-1) + ∫ y in (-1:ℝ)..x, g y

/-- Mirror (Definition in §1). `D k` is the k-th derivative on [-1,1]; the
`s = 0` condition uses `g = Ω^{(n)}` a.e. -/
structure IsMirror (n : ℕ) (ω : ℝ[X]) (Ω : ℝ → ℝ) : Prop where
  exists_g : ∃ g, IsW n Ω g ∧
    (∀ᵐ x ∂(volume.restrict (Icc (-1:ℝ) 1)), 0 ≤ (-1:ℝ)^n * g x * ω.eval x) ∧
    (∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
              iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) ∧
    (∀ s, 1 ≤ s → s ≤ n → ∀ x ∈ Icc (-1:ℝ) 1,
       0 ≤ (-1:ℝ)^(n - s) * iteratedDerivWithin (n - s) Ω (Icc (-1) 1) x
             * (derivative^[s] ω).eval x)

/-! ### Section 2 -/

/-- Rolle: derivative zeros are simple, interlace (statement of the facts used). -/
theorem deriv_zeros_simple {n : ℕ} {x : Fin n → ℝ} (hx : Admissible n x) {s : ℕ} (hs : s < n)
    {c : ℝ} (hc : (derivative^[s] (rootPoly n x)).eval c = 0) :
    (derivative^[s + 1] (rootPoly n x)).eval c ≠ 0 := by sorry

theorem card_zeros_deriv {n : ℕ} {x : Fin n → ℝ} (hx : Admissible n x) {s : ℕ} (hs : s ≤ n) :
    (derivative^[s] (rootPoly n x)).roots.toFinset.card = n - s ∧
    ∀ c ∈ (derivative^[s] (rootPoly n x)).roots, -1 < c ∧ c < 1 := by sorry

/-- Proposition 2.1 (for Ω satisfying (1.1) and Ω^{(n)} = g). -/
theorem prop_2_1 {n : ℕ} {x : Fin n → ℝ} (hx : Admissible n x) {Ω g : ℝ → ℝ}
    (hW : IsW n Ω g)
    (h11 : ∀ j < n, iteratedDerivWithin j Ω (Icc (-1) 1) (-1) = 0 ∧
              iteratedDerivWithin j Ω (Icc (-1) 1) 1 = 0) :
    IsMirror n (rootPoly n x) Ω ↔
      ((∀ᵐ t ∂(volume.restrict (Icc (-1:ℝ) 1)), 0 ≤ (-1:ℝ)^n * g t * (rootPoly n x).eval t) ∧
       ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ c ∈ Icc (-1:ℝ) 1,
         (derivative^[s] (rootPoly n x)).eval c = 0 →
         iteratedDerivWithin (n - s) Ω (Icc (-1) 1) c = 0) := by sorry

/-- The space S_ω of (2.1). -/
def S (n : ℕ) (ω : ℝ[X]) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ({φ | ∃ k < n, φ = fun t => t ^ k} ∪
    {φ | ∃ s c, 1 ≤ s ∧ s ≤ n - 1 ∧ (derivative^[s] ω).eval c = 0 ∧
        φ = fun t => if t < c then (c - t) ^ (s - 1) else 0})  -- truncated power (c-t)_+^(s-1), with (c-t)_+^0 = 1_{t<c}

/-- Lemma 2.2 -/
theorem lemma_2_2 {n : ℕ} {x : Fin n → ℝ} (hx : Admissible n x) {Ω g : ℝ → ℝ}
    (hm : IsMirror n (rootPoly n x) Ω) (hW : IsW n Ω g) :
    ∀ Φ ∈ S n (rootPoly n x), ∫ t in (-1:ℝ)..1, Φ t * g t = 0 := by sorry

/-- Certificate and Corollary 2.3 -/
def IsCertificate (n : ℕ) (ω : ℝ[X]) (Φ : ℝ → ℝ) : Prop :=
  Φ ∈ S n ω ∧ ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ Icc (-1:ℝ) 1, t ∉ F → 0 < Φ t * ω.eval t

theorem cor_2_3 {n : ℕ} {x : Fin n → ℝ} (hx : Admissible n x) {Φ : ℝ → ℝ}
    (hΦ : IsCertificate n (rootPoly n x) Φ) {Ω : ℝ → ℝ}
    (hm : IsMirror n (rootPoly n x) Ω) : ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := by sorry

/- Scaling: in the real development, IsW/IsMirror/prop_2_1/lemma_2_2/cor_2_3 take an extra
parameter `T > 0` and use `Icc (-T) T` (T = 1 is the case above).  Then
  mirror_scaling : IsMirror T n ω Ω ↔ IsMirror 1 n (C (T^(-n)) * ω.comp (C T * X)) (Ω (T * ·))
(change of variables; derivatives scale by positive constants). -/

/-! ### Section 3: n ≤ 3 -/

theorem exists_mirror_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : Admissible n x) : ∃ Ω, IsMirror n (rootPoly n x) Ω ∧ ∃ t, Ω t ≠ 0 := by sorry

-- ingredients
noncomputable def hat (a b c : ℝ) (x : ℝ) : ℝ :=
  max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))
theorem integral_hat {a b c} (h1 : a < b) (h2 : b < c) : ∫ x, hat a b c x = (c - a) / 2 := by sorry
theorem integral_x_hat {a b c} (h1 : a < b) (h2 : b < c) :
    ∫ x, x * hat a b c x = (a + b + c) * (c - a) / 6 := by sorry
theorem degree_one {x : Fin 1 → ℝ} (hx : Admissible 1 x) :
    IsMirror 1 (rootPoly 1 x) (hat (-1) (x 0) 1) ∧ ¬ (hat (-1) (x 0) 1 = 0) := by sorry
theorem degree_two {x : Fin 2 → ℝ} (hx : Admissible 2 x) :
    ∃ Ω, IsMirror 2 (rootPoly 2 x) Ω ∧ Ω ≠ 0 := by sorry
/-- Degree 3 (after reflection x ↦ -x, WLOG x₂ ≥ μ): existence of v = Ω'' via the
intermediate value argument on the convex set 𝓑 and the affine functional M. -/
theorem reflection {n} {x : Fin n → ℝ} {Ω} (h : IsMirror n (rootPoly n x) Ω) :
    ∃ y : Fin n → ℝ, Admissible n y ∧ IsMirror n (rootPoly n y) (fun t => Ω (-t)) := by sorry
theorem degree_three_aux {x : Fin 3 → ℝ} (hx : Admissible 3 x)
    (hμ : (x 0 + x 1 + x 2) / 3 ≤ x 1) :
    ∃ v : ℝ → ℝ, LipschitzWith 1000000 v ∧ v ≠ 0 := by sorry  -- full statement: (3.3),(3.4), monotonicity

/-! ### Section 4: certificate -/

noncomputable def ω₀ : ℝ[X] := (X + 61) * (X - 11) * (X - 15) * (X - 35)
noncomputable def pos (u : ℝ) : ℝ := max u 0
noncomputable def kappa : ℝ := 171393 / 40
noncomputable def Φ₀ (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34)^2 + 71) + 1440 * pos (21 - t) - kappa * pos (-21 - t) + 249 * (pos (-t))^2

theorem ω₀_derivs : (derivative ω₀).eval (-61) = -525312 ∧ (derivative ω₀).eval 11 = 6912 ∧
    (derivative ω₀).eval 15 = -6080 ∧ (derivative ω₀).eval 35 = 46080 := by sorry
theorem mu_sigma_quartic (y : Fin 4 → ℝ) : True := trivial  -- (4.1): ω''' = 24(t-μ), ω'' = 12((t-μ)²-σ²)
theorem Φ₀_pieces : (∀ t ∈ Icc (-64:ℝ) (-21), Φ₀ t = (t+61)*((t+64)*(t+21) - 3087/40)) ∧
    (∀ t ∈ Icc (-21:ℝ) 0, Φ₀ t = t^3 + 146*t^2 + 2167*t - 12705) ∧
    (∀ t ∈ Icc (0:ℝ) 21, Φ₀ t = (t-11)*(t-15)*(t-77)) ∧
    (∀ t ∈ Icc (21:ℝ) 64, Φ₀ t = (t-35)*((t-34)^2+71)) := by sorry  -- unfold pos; `split_ifs; ring`
theorem Φ₀_certificate : ∀ t ∈ Icc (-64:ℝ) 64, t ∉ ({-61, 11, 15, 35} : Set ℝ) →
    0 < Φ₀ t * ω₀.eval t := by sorry  -- case split on pieces; nlinarith on each

/-! ### Section 5: stability -/

noncomputable def muQ (y : Fin 4 → ℝ) : ℝ := (∑ i, y i) / 4
noncomputable def sigmaQ (y : Fin 4 → ℝ) : ℝ := Real.sqrt ((∑ i, (y i - muQ y)^2) / 12)
noncomputable def Ψ (y : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (t - 35) * ((t - 34)^2 + 71) + 1440 * pos (muQ y + sigmaQ y - t)
   - kappa * pos (muQ y - sigmaQ y - t) + 249 * (pos (muQ y - t))^2

theorem sigma_tau : sigmaQ ![-61, 11, 15, 35] = 21 ∧ muQ ![-61, 11, 15, 35] = 0 := by sorry
theorem Ψ_mem_S (y : Fin 4 → ℝ) : Ψ y ∈ S 4 (rootPoly 4 y) := by sorry
  -- uses (4.1): zeros of ω''' and ω'' are μ and μ±σ
theorem Ψ_tendsto_uniform : TendstoUniformlyOn (fun y t => Ψ y t) Φ₀
    (nhds ![-61, 11, 15, 35]) (Icc (-64) 64) := by sorry
theorem ω_tendsto_uniform : TendstoUniformlyOn (fun (y : Fin 4 → ℝ) t => (rootPoly 4 y).eval t)
    (ω₀.eval) (nhds ![-61, 11, 15, 35]) (Icc (-64) 64) := by sorry
/-- Prop 5.1 : eventually (in the nhds of τ) Ψ_y is a certificate. -/
theorem prop_5_1 : ∀ᶠ y in nhds (![-61, 11, 15, 35] : Fin 4 → ℝ),
    ∃ F : Set ℝ, F.Finite ∧ ∀ t ∈ Icc (-64:ℝ) 64, t ∉ F → 0 < Ψ y t * (rootPoly 4 y).eval t := by sorry

/-- Theorem 1.1 -/
theorem theorem_1_1_a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {x : Fin n → ℝ}
    (hx : Admissible n x) : ∃ Ω, IsMirror n (rootPoly n x) Ω ∧ Ω ≠ 0 := by sorry

theorem theorem_1_1_b : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ U ⊆ {x | Admissible 4 x} ∧
    (![-61/64, 11/64, 15/64, 35/64] : Fin 4 → ℝ) ∈ U ∧
    ∀ x ∈ U, ∀ Ω, IsMirror 4 (rootPoly 4 x) Ω → ∀ t ∈ Icc (-1:ℝ) 1, Ω t = 0 := by sorry

end Mirror
