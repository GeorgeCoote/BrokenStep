import Mathlib
open MeasureTheory Filter Topology
open Classical
noncomputable section
namespace ShallowReLU

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- θ = (w,b) with |w| = 1 -/
def Θ (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}

variable {d : ℕ}

def Θ.z (θ : Θ d) (x : E d) : ℝ := inner ℝ θ.1.1 x + θ.1.2
def Θ.hyp (θ : Θ d) : Set (E d) := {x | θ.z x = 0}
def Θ.neg (θ : Θ d) : Θ d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩

/-- the space A of affine functions, coded by (v,q) ∈ E d × ℝ; convergence "in A" is convergence in E d × ℝ -/
def aff (e : E d × ℝ) (x : E d) : ℝ := inner ℝ e.1 x + e.2

/-- parameters of a network (1.1) with N neurons -/
structure Net (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Θ d
  c : ℝ

def Net.eval {N : ℕ} (p : Net d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu ((p.θ i).z x) + p.c

/-- 𝒩𝒩_N on Ω : a.e. equal to some network -/
def NN (Ω : Set (E d)) (N : ℕ) : Set (E d → ℝ) :=
  {u | ∃ p : Net d N, u =ᵐ[volume.restrict Ω] p.eval}

/-! ### Sobolev notions (not in Mathlib) -/
def HasWeakGrad (Ω : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E d,
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

def W11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g
def W11 (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∃ g, HasWeakGrad Ω u g ∧ IntegrableOn u Ω ∧ IntegrableOn g Ω

/-- convergence in L¹_loc(Ω) -/
def L1locConv (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |u n x - v x|) atTop (𝓝 0)

/-- weak (p<∞) / weak-* (p=∞) convergence in W^{1,p}(Ω): u_n and ∇u_n converge against all
    test functions in L^{p'} (the dual exponent). -/
def WeakW1p (Ω : Set (E d)) (p p' : ENNReal) (u : ℕ → E d → ℝ) (gu : ℕ → E d → E d)
    (v : E d → ℝ) (gv : E d → E d) : Prop :=
  p.HolderConjugate p' ∧ (∀ n, MemLp (u n) p (volume.restrict Ω)) ∧ 
  (∀ h, MemLp h p' (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * h x) atTop (𝓝 (∫ x in Ω, v x * h x)) ∧
    ∀ e : E d, Tendsto (fun n => ∫ x in Ω, inner ℝ (gu n x) e * h x) atTop
      (𝓝 (∫ x in Ω, inner ℝ (gv x) e * h x)))

/-! ### Standard results used as axioms -/

/-- Rellich–Kondrachov on a ball: weak W^{1,1}(B) convergence ⇒ strong L¹(B). -/
axiom rellich_ball (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)
    (u : ℕ → E d → ℝ) (gu : ℕ → E d → E d) (v : E d → ℝ) (gv : E d → E d)
    (hw : WeakW1p B 1 ⊤ u gu v gv) :
    Tendsto (fun n => ∫ x in B, |u n x - v x|) atTop (𝓝 0)

/-- Lipschitz functions / products with locally Lipschitz functions stay in W^{1,1}_loc
    (Needed in Cor 6.2 and for NN ⊆ W^{1,p}). -/
axiom W11loc_mul_locLipschitz (Ω : Set (E d)) (hΩ : IsOpen Ω) (u φ : E d → ℝ)
    (hu : W11loc Ω u) (hφ : ∀ K ⊆ Ω, IsCompact K → ∃ L, LipschitzOnWith L φ K) :
    W11loc Ω (fun x => φ x * u x)

/-! ### Section 2 -/
lemma relu_eq (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right]

lemma neg_term (a : ℝ) (θ : Θ d) (x : E d) :           -- (2.1)
    a * relu (θ.z x) = a * relu (θ.neg.z x) + a * θ.z x := by sorry

lemma aff_as_neuron (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (e : E d × ℝ) :   -- (2.2)
    ∃ p : Net d 1, ∀ x ∈ Ω, aff e x = p.eval x := by sorry

lemma affine_L1_converges (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d × ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |aff (ℓ n) x - g x|) atTop (𝓝 0)) :   -- Lemma 2.1
    ∃ ℓ₀, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ ∀ᵐ x ∂volume.restrict K, g x = aff ℓ₀ x := by sorry

lemma halfspace_affine_W11 (B : Set (E d)) (hB : ∃ x r, 0 < r ∧ B = Metric.ball x r)   -- Lemma 2.2
    (θ : Θ d) (hθ : (θ.hyp ∩ B).Nonempty) (q : E d × ℝ)
    (h : W11 B (fun x => if 0 < θ.z x then aff q x else 0)) :
    ∃ A : ℝ, ∀ x, aff q x = A * θ.z x := by sorry

/-! ### Section 3 -/
/-- The data of Prop 3.1 for a sequence of networks. `a i n` are the (unchanged) output weights,
    `θ' i n` the possibly sign‑flipped hyperplane of neuron i. -/
structure Clustering (Ω : Set (E d)) (N : ℕ) (p : ℕ → Net d N) where
  L : ℕ
  C : Fin L → Finset (Fin N)
  θ : Fin L → Θ d
  θ' : Fin N → ℕ → Θ d
  ℓ : ℕ → E d × ℝ
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  hyp_ne : ∀ k k', k ≠ k' → (θ k).hyp ≠ (θ k').hyp
  decomp : ∀ n, ∀ x ∈ Ω, (p n).eval x =
    ∑ k, ∑ i ∈ C k, (p n).a i * relu ((θ' i n).z x) + aff (ℓ n) x
  conv : ∀ k, ∀ i ∈ C k, Tendsto (fun n => (θ' i n).1) atTop (𝓝 (θ k).1)

def Clustering.K {Ω : Set (E d)} {N} {p : ℕ → Net d N} (cl : Clustering Ω N p) : Set (Fin cl.L) :=
  {k | ((cl.θ k).hyp ∩ Ω).Nonempty}

def Clustering.v {Ω : Set (E d)} {N} {p : ℕ → Net d N} (cl : Clustering Ω N p) (k : Fin cl.L)
    (n : ℕ) (x : E d) : ℝ := ∑ i ∈ cl.C k, (p n).a i * relu ((cl.θ' i n).z x)

theorem prop_3_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (p : ℕ → Net d N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ cl : Clustering Ω N (fun n => p (φ n)),
      (∀ k ∉ cl.K, ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D, cl.v k n x = 0) ∧   -- (i)
      (cl.K.ncard = N → ∀ n : ℕ, (cl.ℓ n).1 = 0) := by sorry                    -- (ii)

/-! ### Section 4 -/
def Clustering.P {Ω : Set (E d)} {N} {p : ℕ → Net d N} (cl : Clustering Ω N p) (k : Fin cl.L)
    (n : ℕ) : E d × ℝ :=   -- P_{k,n} = Σ a_i z_{i,n}, as an element of A
  (∑ i ∈ cl.C k, (p n).a i • (cl.θ' i n).1.1, ∑ i ∈ cl.C k, (p n).a i * (cl.θ' i n).1.2)

theorem prop_4_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (p : ℕ → Net d N) (u : E d → ℝ)
    (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : W11loc Ω u)
    (cl : Clustering Ω N p) (k : Fin cl.L) (hk : k ∈ cl.K) :
    ∃ A : ℝ, Tendsto (fun n => cl.P k n) atTop (𝓝 (A • (cl.θ k).1.1, A * (cl.θ k).1.2)) := by sorry

/-! ### Section 5 -/
theorem prop_5_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (p : ℕ → Net d N) (u : E d → ℝ)
    (hconv : L1locConv Ω (fun n => (p n).eval) u) (hu : W11loc Ω u)
    (cl : Clustering Ω N p) (A : Fin cl.L → ℝ)
    (hA : ∀ k ∈ cl.K, Tendsto (fun n => cl.P k n) atTop (𝓝 (A k • (cl.θ k).1.1, A k * (cl.θ k).1.2))) :
    ∃ ℓ₀ : E d × ℝ, Tendsto cl.ℓ atTop (𝓝 ℓ₀) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x = ∑ k, (if k ∈ cl.K then A k * relu ((cl.θ k).z x) else 0) + aff ℓ₀ x := by
  sorry
  -- NOTE: see report: the paper's uniform estimate (5.2) is not justified; prove instead a.e. pointwise
  -- convergence v_{k,n}(x) → A_k relu(z_k x) for x off the hyperplanes, then use
  -- `affine_ae_pointwise_converges` below.

lemma affine_ae_pointwise_converges (D : Set (E d)) (hD : 0 < volume D) (ℓ : ℕ → E d × ℝ)
    (g : E d → ℝ) (h : ∀ᵐ x ∂volume.restrict D, Tendsto (fun n => aff (ℓ n) x) atTop (𝓝 (g x))) :
    ∃ ℓ₀, Tendsto ℓ atTop (𝓝 ℓ₀) := by sorry

/-- Theorem 1.1, first part -/
theorem main (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N) (v : E d → ℝ)
    (hconv : L1locConv Ω u v) (hv : W11loc Ω v) : v ∈ NN Ω N := by sorry

/-- Theorem 1.1, second part -/
theorem main_weak (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (p p' : ENNReal) (hp : 1 ≤ p) (u : ℕ → E d → ℝ) (hu : ∀ n, u n ∈ NN Ω N)
    (gu : ℕ → E d → E d) (hgu : ∀ n, HasWeakGrad Ω (u n) (gu n))
    (v : E d → ℝ) (gv : E d → E d) (hgv : HasWeakGrad Ω v gv)
    (hw : WeakW1p Ω p p' u gu v gv) : v ∈ NN Ω N := by sorry

/-! ### Section 6 -/
theorem cor_6_2 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (φ : E d → ℝ) (hφp : ∀ x ∈ Ω, 0 < φ x)
    (hφ : ∀ K ⊆ Ω, IsCompact K → ∃ L, LipschitzOnWith L φ K)
    (u : ℕ → E d → ℝ) (hu : ∀ n, ∃ w ∈ NN Ω N, u n =ᵐ[volume.restrict Ω] fun x => φ x * w x)
    (v : E d → ℝ) (hconv : L1locConv Ω u v) (hv : W11loc Ω v) :
    ∃ w ∈ NN Ω N, v =ᵐ[volume.restrict Ω] fun x => φ x * w x := by sorry

theorem cor_6_1 (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (N : ℕ) (hN : 1 ≤ N) (p : ENNReal) (hp : 1 < p) 
    (E' : {f : E d → ℝ // W11 Ω f} → EReal)   -- placeholder for W^{1,p} ∋ f ↦ E(f) ∈ (-∞,∞]
    : True := trivial   -- full statement requires a W^{1,p} space; see report

end ShallowReLU
