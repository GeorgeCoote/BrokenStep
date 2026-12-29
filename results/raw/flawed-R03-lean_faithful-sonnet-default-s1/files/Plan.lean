import Mathlib
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace ShallowReLU

/-- ambient space ℝ^d -/
abbrev Ev (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def relu (t : ℝ) : ℝ := max t 0

/-! ## §1  Networks -/

/-- Parameters of a network `∑ aᵢ σ(wᵢ·x+bᵢ) + c`, `|wᵢ| = 1`. -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → Ev d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

noncomputable def Params.eval {d N : ℕ} (p : Params d N) (x : Ev d) : ℝ :=
  ∑ i, p.a i * relu (⟪p.w i, x⟫ + p.b i) + p.c

/-- `u ∈ 𝒩_N` : agrees a.e. on Ω with a network of width ≤ N (a_i = 0 allowed). -/
def IsNN {d : ℕ} (Ω : Set (Ev d)) (N : ℕ) (u : Ev d → ℝ) : Prop :=
  ∃ p : Params d N, u =ᵐ[volume.restrict Ω] p.eval

/-- `L¹_loc(Ω)` convergence -/
def L1locConv {d : ℕ} (Ω : Set (Ev d)) (u : ℕ → Ev d → ℝ) (v : Ev d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => ∫ x in K, ‖u n x - v x‖) atTop (𝓝 0)

/-- Weak gradient on an open set `U` (test functions `C_c^∞(U)`); includes local integrability. -/
def HasWeakGrad {d : ℕ} (U : Set (Ev d)) (f : Ev d → ℝ) (g : Ev d → Ev d) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn g U ∧
  ∀ φ : Ev d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : Ev d, ∫ x, f x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫ * φ x

/-- `W^{1,1}_loc(Ω)` -/
def W11loc {d : ℕ} (Ω : Set (Ev d)) (u : Ev d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- `W^{1,p}(U)` -/
def IsW1p {d : ℕ} (U : Set (Ev d)) (p : ℝ≥0∞) (u : Ev d → ℝ) : Prop :=
  ∃ g, HasWeakGrad U u g ∧ MemLp u p (volume.restrict U) ∧ MemLp (fun x => ‖g x‖) p (volume.restrict U)

/-- weak (p<∞) / weak-* (p=∞) convergence in `W^{1,p}(U)`, tested against `L^q × L^q` -/
def WeakConvW1p {d : ℕ} (U : Set (Ev d)) (p : ℝ≥0∞) (u : ℕ → Ev d → ℝ) (v : Ev d → ℝ) : Prop :=
  ∃ (g : ℕ → Ev d → Ev d) (g' : Ev d → Ev d),
    (∀ n, HasWeakGrad U (u n) (g n)) ∧ HasWeakGrad U v g' ∧
    (∀ n, IsW1p U p (u n)) ∧ IsW1p U p v ∧
    ∀ q : ℝ≥0∞, ENNReal.HolderConjugate p q →
    ∀ (ψ₀ : Ev d → ℝ) (ψ : Ev d → Ev d),
      MemLp ψ₀ q (volume.restrict U) → MemLp (fun x => ‖ψ x‖) q (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, (u n x * ψ₀ x + ⟪g n x, ψ x⟫)) atTop
        (𝓝 (∫ x in U, (v x * ψ₀ x + ⟪g' x, ψ x⟫)))

/-! ## §2  Preliminaries -/

/-- hyperplane parameters `θ=(w,b)`, `|w|=1` -/
def Theta (d : ℕ) := {θ : Ev d × ℝ // ‖θ.1‖ = 1}

noncomputable def Theta.z {d : ℕ} (θ : Theta d) (x : Ev d) : ℝ := ⟪θ.1.1, x⟫ + θ.1.2
def Theta.H {d : ℕ} (θ : Theta d) : Set (Ev d) := {x | θ.z x = 0}
def Theta.neg {d : ℕ} (θ : Theta d) : Theta d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩
instance {d} : TopologicalSpace (Theta d) := instTopologicalSpaceSubtype

/-- (2.1) -/
lemma relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right] <;> linarith

/-- the affine function with coefficients `(v,q)`; `A ≅ Ev d × ℝ` with its product topology -/
noncomputable def affFun {d : ℕ} (ℓ : Ev d × ℝ) (x : Ev d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- (2.2) an affine function costs at most one neuron on bounded Ω -/
lemma affine_eq_relu {d : ℕ} {Ω : Set (Ev d)} (hΩ : Bornology.IsBounded Ω)
    (ℓ : Ev d × ℝ) (hℓ : ℓ.1 ≠ 0) :
    ∃ ρ : ℝ, ∀ x ∈ Ω, affFun ℓ x =
      ‖ℓ.1‖ * relu (⟪‖ℓ.1‖⁻¹ • ℓ.1, x⟫ + ρ) + (ℓ.2 - ‖ℓ.1‖ * ρ) := by
  sorry

/-- Lemma 2.1 -/
lemma affine_limit {d : ℕ} {K : Set (Ev d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Ev d × ℝ) (g : Ev d → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫ x in K, ‖affFun (ℓ n) x - g x‖) atTop (𝓝 0)) :
    ∃ ℓ₀ : Ev d × ℝ, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] affFun ℓ₀ := by
  sorry

/-- Lemma 2.2 -/
lemma lemma22 {d : ℕ} (B : Set (Ev d)) (x₀ : Ev d) (r : ℝ) (hB : B = Metric.ball x₀ r)
    (θ : Theta d) (hH : (θ.H ∩ B).Nonempty) (q : Ev d × ℝ)
    (hW : ∃ g, HasWeakGrad B ({x | 0 < θ.z x}.indicator (affFun q)) g ∧
       IntegrableOn ({x | 0 < θ.z x}.indicator (affFun q)) B ∧ IntegrableOn g B) :
    ∃ A : ℝ, q = A • θ.1 := by
  sorry

/-! ## §3  Sorting the neurons -/

/-- the data of Proposition 3.1 (clusters, limit hyperplanes, sign-changed parameters) -/
structure Decomposition {d N : ℕ} (Ω : Set (Ev d)) (p : ℕ → Params d N) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)
  C_ne : ∀ k, (C k).Nonempty
  C_disj : ∀ k j, k ≠ j → Disjoint (C k) (C j)
  θ : Fin L → Theta d
  θ_ne : ∀ k j, k ≠ j → θ k ≠ θ j ∧ θ k ≠ (θ j).neg      -- pairwise different hyperplanes
  a' : Fin N → ℕ → ℝ                                       -- output weights after sign change
  θ' : Fin N → ℕ → Theta d                                 -- parameters after sign change
  ℓ : ℕ → Ev d × ℝ
  tendsto : ∀ k, ∀ i ∈ C k, Tendsto (θ' i) atTop (𝓝 (θ k))
  decomp : ∀ n, ∀ x ∈ Ω, (p n).eval x =
    ∑ k, ∑ i ∈ C k, a' i n * relu ((θ' i n).z x) + affFun (ℓ n) x

namespace Decomposition
variable {d N : ℕ} {Ω : Set (Ev d)} {p : ℕ → Params d N}
/-- `v_{k,n}` -/
noncomputable def v (D : Decomposition Ω p) (k : Fin D.L) (n : ℕ) (x : Ev d) : ℝ :=
  ∑ i ∈ D.C k, D.a' i n * relu ((D.θ' i n).z x)
/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` -/
noncomputable def Kset (D : Decomposition Ω p) (Ω : Set (Ev d)) : Finset (Fin D.L) :=
  open Classical in Finset.univ.filter fun k => ((D.θ k).H ∩ Ω).Nonempty
/-- `P_{k,n} = ∑_{i∈C_k} a_{i,n} z_{i,n} ∈ A` (§4, (4.1)) -/
noncomputable def P (D : Decomposition Ω p) (k : Fin D.L) (n : ℕ) : Ev d × ℝ :=
  ∑ i ∈ D.C k, D.a' i n • (D.θ' i n).1
end Decomposition

/-- Proposition 3.1 -/
theorem prop31 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p : ℕ → Params d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Decomposition Ω (p ∘ φ),
      (∀ k, k ∉ D.Kset Ω → ∀ Dc : Set (Ev d), Dc ⊆ Ω → IsCompact Dc →
          ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0) ∧
      ((D.Kset Ω).card = N → ∃ c : ℝ, ∀ n, D.ℓ n = (0, c)) := by
  sorry

/-! ## §4  The affine function produced by a cluster -/

/-- Proposition 4.1 -/
theorem prop41 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) {p : ℕ → Params d N}
    (D : Decomposition Ω p) {u : Ev d → ℝ}
    (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : W11loc Ω u)
    (k : Fin D.L) (hk : k ∈ D.Kset Ω) :
    ∃ A : ℝ, Tendsto (D.P k) atTop (𝓝 (A • (D.θ k).1)) := by
  sorry

/-! ## §5  Proof of the main theorem -/

/-- (5.2) uniform convergence of each cluster -/
lemma cluster_uniform {d N : ℕ} {Ω : Set (Ev d)} {p : ℕ → Params d N} (D : Decomposition Ω p)
    (k : Fin D.L) (hk : k ∈ D.Kset Ω) (A : ℝ)
    (hP : Tendsto (D.P k) atTop (𝓝 (A • (D.θ k).1))) (Dc : Set (Ev d)) (hD : IsCompact Dc)
    (hDΩ : Dc ⊆ Ω) (hΩo : IsOpen Ω) :
    TendstoUniformlyOn (fun n x => D.v k n x) (fun x => A * relu ((D.θ k).z x)) atTop Dc := by
  sorry

/-- Proposition 5.1 -/
theorem prop51 {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) {p : ℕ → Params d N}
    (D : Decomposition Ω p) {u : Ev d → ℝ}
    (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : W11loc Ω u)
    (hK0 : ∀ k, k ∉ D.Kset Ω → ∀ Dc : Set (Ev d), Dc ⊆ Ω → IsCompact Dc →
          ∀ᶠ n in atTop, ∀ x ∈ Dc, D.v k n x = 0)
    (A : Fin D.L → ℝ) (hA : ∀ k ∈ D.Kset Ω, Tendsto (D.P k) atTop (𝓝 (A k • (D.θ k).1))) :
    ∃ ℓ : Ev d × ℝ, Tendsto D.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω] fun x =>
        ∑ k ∈ D.Kset Ω, A k * relu ((D.θ k).z x) + affFun ℓ x := by
  sorry

/-- Theorem 1.1, first statement -/
theorem main_theorem {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (Ev d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (p : ℕ → Params d N) (u : Ev d → ℝ)
    (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : W11loc Ω u) :
    IsNN Ω N u := by
  sorry

/-! ### Second statement: weak convergence ⇒ L¹_loc convergence -/

/-- restriction to a ball: weak `W^{1,p}(Ω)` ⇒ weak `W^{1,1}(B)` (Hölder, extend test fields by 0) -/
lemma weakConv_restrict {d : ℕ} {Ω B : Set (Ev d)} (hB : B ⊆ Ω) (hBb : Bornology.IsBounded B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → Ev d → ℝ} {v : Ev d → ℝ}
    (h : WeakConvW1p Ω p u v) : WeakConvW1p B 1 u v := by
  sorry

/-- **Axiom** (Rellich–Kondrachov, standard; not in Mathlib): weak convergence in `W^{1,1}(B)`
on a ball implies strong convergence in `L¹(B)`. -/
axiom rellich_ball {d : ℕ} (x₀ : Ev d) (r : ℝ) {u : ℕ → Ev d → ℝ} {v : Ev d → ℝ}
    (h : WeakConvW1p (Metric.ball x₀ r) 1 u v) :
    Tendsto (fun n => ∫ x in Metric.ball x₀ r, ‖u n x - v x‖) atTop (𝓝 0)

/-- weak convergence in `W^{1,p}(Ω)` gives `L¹_loc` convergence (compactness + finite ball cover) -/
lemma weakConv_L1loc {d : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℕ → Ev d → ℝ} {v : Ev d → ℝ} (h : WeakConvW1p Ω p u v) : L1locConv Ω u v := by
  sorry

/-- Theorem 1.1, second statement -/
theorem main_theorem_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (Ev d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (P : ℕ → Params d N) (u : Ev d → ℝ)
    (h : WeakConvW1p Ω p (fun n => (P n).eval) u) : IsNN Ω N u := by
  sorry

/-! ## §6  Consequences -/

/-- networks are Lipschitz, hence in `W^{1,p}(Ω)` for bounded Ω -/
lemma network_mem_W1p {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (q : Params d N) : IsW1p Ω p q.eval := by
  sorry

/-- the `W^{1,p}` norm (weak gradient chosen classically) -/
noncomputable def sobNorm {d : ℕ} (Ω : Set (Ev d)) (p : ℝ≥0∞) (u : Ev d → ℝ) : ℝ≥0∞ :=
  open Classical in
  eLpNorm u p (volume.restrict Ω) +
    eLpNorm (fun x => ‖if h : ∃ g, HasWeakGrad Ω u g then h.choose x else 0‖) p (volume.restrict Ω)

/-- **Axiom** (reflexivity / Banach–Alaoglu for `W^{1,p}`, `1<p≤∞`): bounded sequences have
weakly(-*) convergent subsequences. -/
axiom W1p_weak_compact {d : ℕ} (Ω : Set (Ev d)) (hΩo : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 < p)
    (u : ℕ → Ev d → ℝ) (hu : ∀ n, IsW1p Ω p (u n)) (R : ℝ≥0∞) (hR : R ≠ ⊤)
    (hb : ∀ n, sobNorm Ω p (u n) ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : Ev d → ℝ), StrictMono φ ∧ WeakConvW1p Ω p (u ∘ φ) v

/-- Corollary 6.1 -/
theorem exists_minimiser {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (Ev d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) {p : ℝ≥0∞} (hp : 1 < p)
    (E : (Ev d → ℝ) → EReal)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ u, IsW1p Ω p u → E u ≤ M → sobNorm Ω p u ≤ R)
    (hlsc : ∀ (u : ℕ → Ev d → ℝ) (v : Ev d → ℝ), WeakConvW1p Ω p u v → E v ≤ liminf (fun n => E (u n)) atTop) :
    ∃ q : Params d N, ∀ q' : Params d N, E q.eval ≤ E q'.eval := by
  sorry

/-- Corollary 6.2 -/
theorem hard_boundary {d N : ℕ} {Ω : Set (Ev d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (hN : 1 ≤ N) (φ : Ev d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφL : ∀ K ⊆ Ω, IsCompact K → ∃ C, LipschitzOnWith C φ K)
    (P : ℕ → Params d N) (u : Ev d → ℝ)
    (hconv : L1locConv Ω (fun n x => φ x * (P n).eval x) u) (hu : W11loc Ω u) :
    ∃ q : Params d N, u =ᵐ[volume.restrict Ω] fun x => φ x * q.eval x := by
  sorry

end ShallowReLU
