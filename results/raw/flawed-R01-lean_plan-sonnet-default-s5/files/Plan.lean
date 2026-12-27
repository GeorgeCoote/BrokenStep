import Mathlib
open MeasureTheory Filter Topology Set Classical
open scoped ENNReal
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- a plain (pointwise on Ω) network (1.1) with N neurons -/
def IsNet {d : ℕ} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
    ∀ x ∈ Ω, u x = ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- N_N : a.e. on Ω -/
def NN {d : ℕ} (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ v, IsNet Ω N v ∧ u =ᵐ[volume.restrict Ω] v}

/-- convergence in L¹_loc(Ω) -/
def L1locConv {d : ℕ} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, ‖u n x - v x‖) atTop (𝓝 0)

/-- g is a weak gradient of u on the open set Ω -/
def HasWeakGrad {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

def InW11loc {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- affine maps -/
abbrev Aff (d : ℕ) := E d →ᵃ[ℝ] ℝ   -- or (E d × ℝ) via x ↦ ⟪v,x⟫+q, finite-dim normed

def zfun {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b

/-! ### §2 -/
/-- Lemma 2.1 -/
lemma affine_L1_limit {d : ℕ} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (v : ℕ → E d) (q : ℕ → ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖(inner ℝ (v n) x + q n) - g x‖) atTop (𝓝 0)) (hg : IntegrableOn g K) :
    ∃ v₀ q₀, Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = inner ℝ v₀ x + q₀ := sorry

/-- Lemma 2.2 -/
lemma affine_times_halfspace {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (hHB : ∃ x ∈ B, zfun w b x = 0)
    (v : E d) (q : ℝ)
    (h : InW11loc B (fun x => if 0 < zfun w b x then inner ℝ v x + q else 0))
    (hint : IntegrableOn (fun x => if 0 < zfun w b x then inner ℝ v x + q else 0) B) :
    ∃ A : ℝ, ∀ x, inner ℝ v x + q = A * zfun w b x := sorry

/-! ### §3 -/
structure Param (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Param.eval {d N} (p : Param d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- Proposition 3.1 -/
theorem sorting {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℕ → Param d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (I : Finset (Fin N)) (κ : Fin N → Fin L)
      (w' : Fin N → ℕ → E d) (b' : Fin N → ℕ → ℝ) (θw : Fin L → E d) (θb : Fin L → ℝ) (ℓv : ℕ → E d) (ℓq : ℕ → ℝ),
      (∀ k, ∃ i ∈ I, κ i = k) ∧
      (∀ i n, ‖w' i n‖ = 1) ∧ (∀ k, ‖θw k‖ = 1) ∧
      (∀ k k', k ≠ k' → (θw k ≠ θw k' ∨ θb k ≠ θb k') ∧ (θw k ≠ -θw k' ∨ θb k ≠ -θb k')) ∧
      (∀ i ∈ I, Tendsto (fun n => w' i n) atTop (𝓝 (θw (κ i))) ∧
                Tendsto (fun n => b' i n) atTop (𝓝 (θb (κ i)))) ∧
      (∀ n, ∀ x ∈ Ω, (p (φ n)).eval x =
          ∑ i ∈ I, (p (φ n)).a i * relu (inner ℝ (w' i n) x + b' i n) + (inner ℝ (ℓv n) x + ℓq n)) ∧
      -- (i)
      (∀ k, (∀ x ∈ Ω, zfun (θw k) (θb k) x ≠ 0) → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ i ∈ I, κ i = k → ∀ x ∈ D,
          (p (φ n)).a i * relu (inner ℝ (w' i n) x + b' i n) = 0) ∧
      -- (ii)
      ((Finset.univ.filter (fun k => ∃ x ∈ Ω, zfun (θw k) (θb k) x = 0)).card = N → ∀ n, ℓv n = 0) := sorry

/-! ### §4 -/
-- Proposition 4.1 (stated after Prop 3.1; `P k n = ∑_{i∈C_k} a_{i,n} z_{i,n}` as (vector, scalar)) -/
-- Pk,n ↦ (∑ a_i • w_i , ∑ a_i * b_i) ; conclusion: converges to A • (θw k, θb k).
-- (statement depends on the output of `sorting`; best packaged as a structure `Sorted`.)

/-! ### §5 -/
-- Final structure: limit representation (5.1) -/
-- u =ᵐ ∑_{k∈K} A k * relu (zfun (θw k) (θb k)) + ℓ

/-- Theorem 1.1, first part -/
theorem main {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (u : ℕ → E d → ℝ) (v : E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N)
    (hconv : L1locConv Ω u v) (hv : InW11loc Ω v) : v ∈ NN Ω N := sorry

/-- Rellich–Kondrachov (axiom, ball version, W^{1,1}(B) ⊂⊂ L¹(B)) -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (f : ℕ → E d → ℝ) (g : ℕ → E d → E d) (hg : ∀ n, HasWeakGrad B (f n) (g n))
    (M : ℝ) (hM : ∀ n, ∫ x in B, (‖f n x‖ + ‖g n x‖) ≤ M)
    (hi : ∀ n, IntegrableOn (f n) B ∧ IntegrableOn (g n) B) :
    ∃ (φ : ℕ → ℕ) (h : E d → ℝ), StrictMono φ ∧ IntegrableOn h B ∧
      Tendsto (fun n => ∫ x in B, ‖f (φ n) x - h x‖) atTop (𝓝 0)

/-- weak W^{1,p} convergence, 1 ≤ p < ∞ -/
def WeakW1p {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (v : E d → ℝ) (gv : E d → E d) : Prop :=
  ∀ q : ℝ≥0∞, p.HolderConjugate q → ∀ ψ : E d → ℝ, MemLp ψ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * ψ x) atTop (𝓝 (∫ x in Ω, v x * ψ x)) ∧
    ∀ e : E d, Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) e * ψ x) atTop (𝓝 (∫ x in Ω, inner ℝ (gv x) e * ψ x))

theorem main_weak {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (v : E d → ℝ) (gv)
    (hu : ∀ n, u n ∈ NN Ω N) (hg : ∀ n, HasWeakGrad Ω (u n) (g n)) (hv : HasWeakGrad Ω v gv)
    (hw : WeakW1p Ω p u g v gv) : v ∈ NN Ω N := sorry

theorem cor_mul {d N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hlip : LocallyLipschitzOn Ω φ)
    (u : ℕ → E d → ℝ) (v : E d → ℝ) (hu : ∀ n, ∃ f ∈ NN Ω N, u n =ᵐ[volume.restrict Ω] fun x => φ x * f x)
    (hconv : L1locConv Ω u v) (hv : InW11loc Ω v) : ∃ f ∈ NN Ω N, v =ᵐ[volume.restrict Ω] fun x => φ x * f x := sorry
end ShallowReLU
