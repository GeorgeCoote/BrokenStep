import Mathlib
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters of a one-hidden-layer network, normalised as in (1.1). -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Params.eval {d N} (P : Params d N) (x : E d) : ℝ :=
  ∑ i, P.a i * relu (inner ℝ (P.w i) x + P.b i) + P.c

/-- N_N : a.e. equal on Ω to a network (as in the paper). -/
def NN (d N : ℕ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ P : Params d N, u =ᵐ[volume.restrict Ω] P.eval

/-- z_θ, H_θ -/
def z {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b
def H {d} (w : E d) (b : ℝ) : Set (E d) := {x | z w b x = 0}

/-- affine functions A ≅ E d × ℝ (topology = product topology = "coefficientwise"). -/
def Aff (d : ℕ) := E d × ℝ
def Aff.eval {d} (l : E d × ℝ) (x : E d) : ℝ := inner ℝ l.1 x + l.2

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)

/-- weak gradient on an open set U (Mathlib has no Sobolev spaces) -/
def HasWeakGrad {d} (U : Set (E d)) (f : E d → ℝ) (g : E d → E d) : Prop :=
  IntegrableOn f U ∧ IntegrableOn g U ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i : Fin d, ∫ x in U, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = - ∫ x in U, g x i * φ x

def W11 {d} (U : Set (E d)) (f : E d → ℝ) : Prop := ∃ g, HasWeakGrad U f g
/-- W^{1,1}_loc(Ω): in W^{1,1}(U) for every open U ⋐ Ω -/
def W11loc {d} (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω → W11 U f

/-! ### §2 -/
/-- (2.1) -/
lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h]

/-- (2.2): an affine function with v ≠ 0 is one neuron on Ω -/
lemma affine_one_neuron {d} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (v : E d) (hv : v ≠ 0) (q : ℝ) :
  ∃ ρ : ℝ, ∀ x ∈ Ω, Aff.eval (v, q) x =
     ‖v‖ * relu (inner ℝ (‖v‖⁻¹ • v) x + ρ) + (q - ‖v‖ * ρ) := sorry

lemma lemma_2_1 {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (l : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => eLpNorm ((fun x => Aff.eval (l n) x) - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ l0, Tendsto l atTop (𝓝 l0) ∧ g =ᵐ[volume.restrict K] Aff.eval l0 := sorry

lemma lemma_2_2 {d} (B : Set (E d)) (x0 : E d) (r : ℝ) (hB : B = Metric.ball x0 r)
    (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (hH : (H w b ∩ B).Nonempty) (q : E d × ℝ)
    (hq : W11 B (fun x => if 0 < z w b x then Aff.eval q x else 0)) :
    ∃ A : ℝ, ∀ x, Aff.eval q x = A * z w b x := sorry

/-! ### §3 sorting. `P n` are the parameters of u_n. -/
/-- Output of Proposition 3.1.  `cls i = none` : neuron i is affine on Ω (absorbed in ℓ_n);
`cls i = some k` : neuron i lies in cluster C_k. `ε i = ±1` is the sign change. -/
structure Sorting {d N : ℕ} (Ω : Set (E d)) (P : ℕ → Params d N) (L : ℕ) where
  cls : Fin N → Option (Fin L)
  ε : Fin N → ℝ
  hε : ∀ i, ε i = 1 ∨ ε i = -1
  wθ : Fin L → E d
  bθ : Fin L → ℝ
  hwθ : ∀ k, ‖wθ k‖ = 1
  ℓ : ℕ → E d × ℝ
  nonempty : ∀ k, ∃ i, cls i = some k
  distinct : ∀ k k', k ≠ k' → ¬ (wθ k = wθ k' ∧ bθ k = bθ k') ∧ ¬ (wθ k = -wθ k' ∧ bθ k = -bθ k')
  decomp : ∀ n, ∀ x ∈ Ω, (P n).eval x =
     ∑ k, ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
        (P n).a i * relu (inner ℝ (ε i • (P n).w i) x + ε i * (P n).b i) + Aff.eval (ℓ n) x
  conv : ∀ i k, cls i = some k →
     Tendsto (fun n => (ε i • (P n).w i, ε i * (P n).b i)) atTop (𝓝 (wθ k, bθ k))

/-- K = {k | H_θ(k) ∩ Ω ≠ ∅} -/
def Sorting.Kset {d N L} {Ω : Set (E d)} {P : ℕ → Params d N} (S : Sorting Ω P L) : Set (Fin L) :=
  {k | (H (S.wθ k) (S.bθ k) ∩ Ω).Nonempty}

/-- cluster function v_{k,n} -/
def Sorting.v {d N L} {Ω : Set (E d)} {P : ℕ → Params d N} (S : Sorting Ω P L) (k : Fin L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.cls i = some k),
        (P n).a i * relu (inner ℝ (S.ε i • (P n).w i) x + S.ε i * (P n).b i)

/-- (4.1) -/
def Sorting.Pk {d N L} {Ω : Set (E d)} {P : ℕ → Params d N} (S : Sorting Ω P L) (k : Fin L) (n : ℕ) : E d × ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => S.cls i = some k),
     (P n).a i • (S.ε i • (P n).w i, S.ε i * (P n).b i)

/-- Proposition 3.1 (Ω open, bounded, connected; subsequence `φ`) -/
theorem prop_3_1 {d N : ℕ} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (P : ℕ → Params d N) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (L : ℕ) (hL : L ≤ N) (S : Sorting Ω (P ∘ φ) L),
      (∀ k ∉ S.Kset, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) ∧
      ((Finset.univ.filter (· ∈ S.Kset)).card = N → ∀ n, (S.ℓ n).1 = 0) := sorry

/-! ### §4 -/
theorem prop_4_1 {d N L} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {P : ℕ → Params d N} (S : Sorting Ω P L) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => (P n).eval) u) (hu : W11loc Ω u) (k : Fin L) (hk : k ∈ S.Kset) :
    ∃ A : ℝ, Tendsto (S.Pk k) atTop (𝓝 (A • (S.wθ k, S.bθ k))) := sorry

/-! ### §5 -/
theorem prop_5_1 {d N L} {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) {P : ℕ → Params d N} (S : Sorting Ω P L) (u : E d → ℝ)
    (hconv : TendstoL1loc Ω (fun n => (P n).eval) u) (hu : W11loc Ω u)
    (hout : ∀ k ∉ S.Kset, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0) :
    ∃ (A : Fin L → ℝ) (l : E d × ℝ), Tendsto S.ℓ atTop (𝓝 l) ∧
      u =ᵐ[volume.restrict Ω] fun x => ∑ k ∈ Finset.univ.filter (· ∈ S.Kset), A k * relu (z (S.wθ k) (S.bθ k) x) + Aff.eval l x := sorry

/-- Theorem 1.1, first part -/
theorem theorem_1_1 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (hu : ∀ n, NN d N Ω (u n)) (hconv : TendstoL1loc Ω u u₀) (hW : W11loc Ω u₀) :
    NN d N Ω u₀ := sorry

/-! ### Weak convergence statement (second part) -/
/-- Standard result (Rellich–Kondrachov on a ball), not in Mathlib: W^{1,1}(B)-bounded
sequences have L¹(B)-convergent subsequences. -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (x0 : E d) (r : ℝ) (hB : B = Metric.ball x0 r) (hr : 0 < r)
  (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hg : ∀ n, HasWeakGrad B (f n) (g n))
  (hbdd : ∃ M : ℝ, ∀ n, ∫ x in B, (|f n x| + ‖g n x‖) ≤ M) :
  ∃ (φ : ℕ → ℕ) (v : E d → ℝ), StrictMono φ ∧ Integrable v (volume.restrict B) ∧
    Tendsto (fun n => eLpNorm (f (φ n) - v) 1 (volume.restrict B)) atTop (𝓝 0)

/-- weak convergence in W^{1,p}(Ω), 1 ≤ p < ∞: u_n ⇀ u and ∇u_n ⇀ ∇u weakly in L^p
(via the isometric embedding W^{1,p} ↪ L^p × (L^p)^d and Hahn–Banach). -/
def WeakW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  (∀ n, HasWeakGrad Ω (un n) (gn n)) ∧ HasWeakGrad Ω u g ∧
  ∀ (ψ : E d → ℝ) (χ : Fin d → E d → ℝ), MemLp ψ p.conjExponent (volume.restrict Ω) →
    (∀ i, MemLp (χ i) p.conjExponent (volume.restrict Ω)) →
    Tendsto (fun n => ∫ x in Ω, (un n x * ψ x + ∑ i, gn n x i * χ i x)) atTop
      (𝓝 (∫ x in Ω, (u x * ψ x + ∑ i, g x i * χ i x)))

theorem theorem_1_1_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hu : ∀ n, NN d N Ω (un n)) (hw : WeakW1p Ω p un gn u g) : NN d N Ω u := sorry
-- (p = ∞: same with weak-* convergence, test functions in L¹; omitted)

/-! ### §6 -/
/-- W^{1,p}-norm: ‖f‖_p + ‖∇f‖_p (with a chosen weak gradient). -/
def sobNorm {d} (Ω : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) (g : E d → E d) : ℝ≥0∞ :=
  eLpNorm f p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω)

/-- Corollary 6.1 (1 < p < ∞; p = ∞ analogous with weak-*).  `Ev f g` is the energy of f with
weak gradient g. Hypotheses: coercive + weakly sequentially l.s.c. -/
theorem corollary_6_1 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p ≠ ⊤)
    (Ev : (E d → ℝ) → (E d → E d) → EReal)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ f g, HasWeakGrad Ω f g → Ev f g ≤ M → sobNorm Ω p f g ≤ R)
    (hlsc : ∀ un gn u g, WeakW1p Ω p un gn u g → Ev u g ≤ liminf (fun n => Ev (un n) (gn n)) atTop) :
    ∃ u g, NN d N Ω u ∧ HasWeakGrad Ω u g ∧
      ∀ v g', NN d N Ω v → HasWeakGrad Ω v g' → Ev u g ≤ Ev v g' := sorry

theorem corollary_6_2 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (φ : E d → ℝ)
    (hφ : ∀ x ∈ Ω, 0 < φ x) (hφL : ∀ K ⊆ Ω, IsCompact K → ∃ C, LipschitzOnWith C φ K)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (hu : ∀ n, ∃ v, NN d N Ω v ∧ ∀ x ∈ Ω, u n x = φ x * v x)
    (hconv : TendstoL1loc Ω u u₀) (hW : W11loc Ω u₀) :
    ∃ v, NN d N Ω v ∧ ∀ x ∈ Ω, u₀ x = φ x * v x := sorry

end ShallowReLU
