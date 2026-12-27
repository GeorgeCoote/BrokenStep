import Mathlib
open MeasureTheory Set Metric Filter Topology ENNReal
noncomputable section
namespace ReluClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def relu (t : ℝ) : ℝ := max t 0

/-- (1.1): a network with N neurons, as a function on all of ℝ^d. -/
def IsNet (d N : ℕ) (f : E d → ℝ) : Prop :=
  ∃ (a b : Fin N → ℝ) (w : Fin N → E d) (c : ℝ), (∀ i, ‖w i‖ = 1) ∧
    ∀ x, f x = ∑ i, a i * relu (inner ℝ (w i) x + b i) + c

/-- N_N : functions on Ω a.e. equal to a network. -/
def NN (d N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ f, IsNet d N f ∧ ∀ᵐ x ∂(volume.restrict Ω), u x = f x}

/-- z_θ and H_θ -/
def z {d} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b
def H {d} (w : E d) (b : ℝ) : Set (E d) := {x | z w b x = 0}

/-- Affine functions x ↦ v·x + q. -/
def aff {d} (v : E d) (q : ℝ) (x : E d) : ℝ := inner ℝ v x + q

/-! ### Sobolev notions (not in Mathlib): weak gradient on an open set -/

/-- g (i-th component g i) is the weak gradient of u on Ω. -/
def HasWeakGrad {d} (Ω : Set (E d)) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ (∀ i, LocallyIntegrableOn (g i) Ω) ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i, ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)
        = - ∫ x in Ω, g i x * φ x

def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- u ∈ W^{1,p}(Ω), p < ∞ -/
def InW1p {d} (Ω : Set (E d)) (p : ℝ≥0∞) (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ ∀ i, MemLp (g i) p (volume.restrict Ω)

/-- weak convergence in W^{1,p}(Ω), tested against L^q functions (1 ≤ p < ∞, 1/p+1/q=1),
and weak-* when p = ∞ (q = 1). -/
def WeakConvW1p {d} (Ω : Set (E d)) (p q : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → Fin d → E d → ℝ)
    (u : E d → ℝ) (g : Fin d → E d → ℝ) : Prop :=
  (∀ n, InW1p Ω p (un n) (gn n)) ∧ InW1p Ω p u g ∧
  ∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x)) ∧
    ∀ i, Tendsto (fun n => ∫ x in Ω, gn n i x * h x) atTop (𝓝 (∫ x in Ω, g i x * h x))

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => ∫ x in K, ‖un n x - u x‖) atTop (𝓝 0)

/-! ### Standard facts not in Mathlib, taken as axioms -/

/-- Weak W^{1,p} convergence (Banach–Steinhaus ⇒ bounded; Rellich–Kondrachov on balls
⋐ Ω, covering of compacts) implies L¹_loc convergence. Used only in the 2nd statement. -/
axiom weakW1p_tendstoL1loc {d} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p.HolderConjugate q ∨ (p = ⊤ ∧ q = 1)) 
    {un gn u g} (h : WeakConvW1p Ω p q un gn u g) : TendstoL1loc Ω un u

/-! ### Section 2 -/

/-- Lemma 2.1 -/
lemma affine_limit {d} {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (v : ℕ → E d) (q : ℕ → ℝ) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, ‖aff (v n) (q n) x - g x‖) atTop (𝓝 0)) :
    ∃ (v₀ : E d) (q₀ : ℝ), Tendsto v atTop (𝓝 v₀) ∧ Tendsto q atTop (𝓝 q₀) ∧
      ∀ᵐ x ∂(volume.restrict K), g x = aff v₀ q₀ x := by
  sorry

/-- (2.2): an affine function on Ω costs at most one neuron. -/
lemma affine_isNet {d} {Ω : Set (E d)} (hb : Bornology.IsBounded Ω) (v : E d) (q : ℝ) :
    ∃ f, IsNet d 1 f ∧ ∀ x ∈ Ω, aff v q x = f x := by
  sorry

/-- Lemma 2.2. B an open ball meeting H_θ; if q·1_{z>0} ∈ W^{1,1}(B) then q = A z_θ. -/
lemma halfspace_weakDiff {d} {B : Set (E d)} (hB : ∃ c r, B = ball c r)
    (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (hH : (H w b ∩ B).Nonempty) (v : E d) (q : ℝ)
    (hW : InW11loc B (fun x => if 0 < z w b x then aff v q x else 0)) :
    ∃ A : ℝ, ∀ x, aff v q x = A * z w b x := by
  sorry

/-! ### Section 3 -/

/-- Parameters of the networks u_n (3.1). -/
structure Params (d N : ℕ) where
  a : ℕ → Fin N → ℝ
  w : ℕ → Fin N → E d
  b : ℕ → Fin N → ℝ
  c : ℕ → ℝ
  hw : ∀ n i, ‖w n i‖ = 1

def Params.fn {d N} (P : Params d N) (n : ℕ) (x : E d) : ℝ :=
  ∑ i, P.a n i * relu (inner ℝ (P.w n i) x + P.b n i) + P.c n

/-- Conclusion of Proposition 3.1, for a subsequence φ.  `cl i = none` : neuron absorbed in ℓ_n;
`cl i = some k` : neuron in cluster C_k. `w' b'` are the sign-normalised parameters. -/
structure Decomp {d N} (Ω : Set (E d)) (P : Params d N) (φ : ℕ → ℕ) where
  L : ℕ
  cl : Fin N → Option (Fin L)
  θw : Fin L → E d
  θb : Fin L → ℝ
  w' : ℕ → Fin N → E d
  b' : ℕ → Fin N → ℝ
  lv : ℕ → E d
  lq : ℕ → ℝ
  hθ : ∀ k, ‖θw k‖ = 1
  nonempty : ∀ k, ∃ i, cl i = some k
  distinctH : ∀ k k', k ≠ k' → (θw k ≠ θw k' ∨ θb k ≠ θb k') ∧ (θw k ≠ -θw k' ∨ θb k ≠ -θb k')
  sign : ∀ n i, (w' n i = P.w (φ n) i ∧ b' n i = P.b (φ n) i) ∨
                (w' n i = -P.w (φ n) i ∧ b' n i = -P.b (φ n) i)
  conv : ∀ i k, cl i = some k → Tendsto (fun n => w' n i) atTop (𝓝 (θw k)) ∧
                                Tendsto (fun n => b' n i) atTop (𝓝 (θb k))
  /-- (3.2) -/
  repr : ∀ n, ∀ x ∈ Ω, P.fn (φ n) x =
    ∑ k, ∑ i ∈ Finset.univ.filter (fun i => cl i = some k),
        P.a (φ n) i * relu (inner ℝ (w' n i) x + b' n i) + aff (lv n) (lq n) x

/-- the index set K of Prop. 3.1 -/
def Decomp.Kset {d N Ω} {P : Params d N} {φ} (D : Decomp Ω P φ) : Set (Fin D.L) :=
  {k | (H (D.θw k) (D.θb k) ∩ Ω).Nonempty}

theorem prop_3_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (P : Params d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (D : Decomp Ω P φ),
      (∀ k, k ∉ D.Kset → ∀ Kc, IsCompact Kc → Kc ⊆ Ω → ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ Kc,
          ∑ i ∈ Finset.univ.filter (fun i => D.cl i = some k),
            P.a (φ n) i * relu (inner ℝ (D.w' n i) x + D.b' n i) = 0) ∧
      (D.Kset.ncard = N → ∀ n, D.lv n = 0) := by
  sorry

/-! ### Section 4 -/

/-- P_{k,n} -/
def Pkn {d N Ω} {P : Params d N} {φ} (D : Decomp Ω P φ) (k : Fin D.L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.cl i = some k),
    P.a (φ n) i * (inner ℝ (D.w' n i) x + D.b' n i)

/-- the coefficients (v,q) of P_{k,n} -/
def PknV {d N Ω} {P : Params d N} {φ} (D : Decomp Ω P φ) (k : Fin D.L) (n : ℕ) : E d :=
  ∑ i ∈ Finset.univ.filter (fun i => D.cl i = some k), P.a (φ n) i • D.w' n i
def PknQ {d N Ω} {P : Params d N} {φ} (D : Decomp Ω P φ) (k : Fin D.L) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.cl i = some k), P.a (φ n) i * D.b' n i

/-- Proposition 4.1 -/
theorem prop_4_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) {P : Params d N} {φ}
    (hφ : StrictMono φ) (D : Decomp Ω P φ) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => P.fn (φ n)) u) (hu : InW11loc Ω u)
    (k : Fin D.L) (hk : k ∈ D.Kset) :
    ∃ A : ℝ, Tendsto (PknV D k) atTop (𝓝 (A • D.θw k)) ∧
             Tendsto (PknQ D k) atTop (𝓝 (A * D.θb k)) := by
  sorry

/-! ### Section 5 -/

theorem prop_5_1 {d N} {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {P : Params d N} {φ} (hφ : StrictMono φ) (D : Decomp Ω P φ) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω (fun n => P.fn (φ n)) u) (hu : InW11loc Ω u)
    (A : Fin D.L → ℝ)
    (hA : ∀ k ∈ D.Kset, Tendsto (PknV D k) atTop (𝓝 (A k • D.θw k)) ∧
                         Tendsto (PknQ D k) atTop (𝓝 (A k * D.θb k))) :
    ∃ (v : E d) (q : ℝ), Tendsto D.lv atTop (𝓝 v) ∧ Tendsto D.lq atTop (𝓝 q) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ k ∈ (Set.toFinite D.Kset).toFinset, A k * relu (z (D.θw k) (D.θb k) x) + aff v q x := by
  sorry

/-- **Theorem 1.1 (first statement).** -/
theorem main_L1loc {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    {un : ℕ → E d → ℝ} (hun : ∀ n, un n ∈ NN d N Ω) {u : E d → ℝ}
    (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) : u ∈ NN d N Ω := by
  sorry

/-- **Theorem 1.1 (second statement).** -/
theorem main_weak {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p.HolderConjugate q ∨ (p = ⊤ ∧ q = 1))
    {un : ℕ → E d → ℝ} {gn} {u g} (hun : ∀ n, un n ∈ NN d N Ω)
    (h : WeakConvW1p Ω p q un gn u g) : u ∈ NN d N Ω := by
  have := weakW1p_tendstoL1loc hΩ hb hp hpq h
  exact main_L1loc hN hΩ hb hc hun this ⟨g, h.2.1.1⟩

/-! ### Section 6 -/

theorem cor_6_2 {d N : ℕ} (hN : 1 ≤ N) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (φ : E d → ℝ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    {un : ℕ → E d → ℝ} (hun : ∀ n, ∃ v ∈ NN d N Ω, ∀ x ∈ Ω, un n x = φ x * v x)
    {u : E d → ℝ} (hconv : TendstoL1loc Ω un u) (hu : InW11loc Ω u) :
    ∃ v ∈ NN d N Ω, ∀ x ∈ Ω, u x = φ x * v x := by
  sorry

end ReluClosed
