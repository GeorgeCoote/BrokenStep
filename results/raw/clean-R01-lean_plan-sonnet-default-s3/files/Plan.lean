import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
open scoped Classical
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- z_θ(x) = w·x + b, θ = (w,b) -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def Hyp {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}
def UnitParam (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}

/-- affine functions, as a (d+1)-dimensional space of coefficient pairs (v,q) -/
abbrev Aff (d : ℕ) := E d × ℝ
def Aff.eval {d} (l : Aff d) (x : E d) : ℝ := inner ℝ l.1 x + l.2

/-- Network (1.1), pointwise on Ω. -/
def IsNet {d} (N : ℕ) (Ω : Set (E d)) (f : E d → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → UnitParam d) (c : ℝ),
    ∀ x ∈ Ω, f x = ∑ i, a i * relu (z (θ i).1 x) + c

/-- N_N : up to a.e. equality on Ω. -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ g, IsNet N Ω g ∧ u =ᵐ[volume.restrict Ω] g}

/-! ### Sobolev notions (not in Mathlib) -/
def TestFn {d} (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
def pdv {d} (φ : E d → ℝ) (i : Fin d) (x : E d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- g is a weak i-th partial derivative of u on Ω -/
def IsWeakPartial {d} (Ω : Set (E d)) (u g : E d → ℝ) (i : Fin d) : Prop :=
  LocallyIntegrableOn g Ω ∧ ∀ φ, TestFn Ω φ → ∫ x in Ω, u x * pdv φ i x = - ∫ x in Ω, g x * φ x

/-- u ∈ W^{1,1}_loc(Ω) -/
def W11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ i, ∃ g, IsWeakPartial Ω u g i

/-- L¹_loc convergence on Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |un n x - u x|) atTop (𝓝 0)

/-! ### Standard facts used (axioms) -/
/-- Rellich–Kondrachov on a ball, W^{1,1}(B) ↪↪ L¹(B) (norms given by integrals). -/
axiom rellich_ball {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (v : ℕ → E d → ℝ)
  (g : ℕ → Fin d → E d → ℝ) (hg : ∀ n i, IsWeakPartial B (v n) (g n i) i)
  (hbd : ∃ M, ∀ n, ∫ x in B, |v n x| + ∑ i, ∫ x in B, |g n i x| ≤ M) :
  ∃ (φ : ℕ → ℕ) (w : E d → ℝ), StrictMono φ ∧ Tendsto (fun n => ∫ x in B, |v (φ n) x - w x|) atTop (𝓝 0)

/-! ### Section 2 -/
/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
  (l : ℕ → Aff d) (g : E d → ℝ)
  (h : Tendsto (fun n => ∫ x in K, |(l n).eval x - g x|) atTop (𝓝 0)) :
  ∃ l₀ : Aff d, Tendsto l atTop (𝓝 l₀) ∧ g =ᵐ[volume.restrict K] l₀.eval := sorry

/-- Lemma 2.2 -/
lemma halfspace_affine {d} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r) (θ : UnitParam d)
  (hne : (Hyp θ.1 ∩ B).Nonempty) (q : Aff d)
  (hW : W11loc B (fun x => if 0 < z θ.1 x then q.eval x else 0)) -- (W^{1,1}(B) since bounded)
  : ∃ A : ℝ, ∀ x, q.eval x = A * z θ.1 x := sorry

/-! ### Section 3 : clusters -/
structure Params (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → UnitParam d
  c : ℝ
def Params.eval {d N} (p : Params d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (z (p.θ i).1 x) + p.c

/-- Conclusion of Proposition 3.1 (data of the cluster decomposition, along a subsequence). -/
structure ClusterData (d N : ℕ) (Ω : Set (E d)) (p : ℕ → Params d N) (un : ℕ → E d → ℝ) where
  L : ℕ
  hL : L ≤ N
  κ : Fin N → Option (Fin L)           -- none = neuron folded into ℓ (hyperplane misses Ω)
  θk : Fin L → UnitParam d
  distinct : ∀ k k', k ≠ k' → θk k ≠ θk k' ∧ (θk k).1 ≠ (-(θk k').1.1, -(θk k').1.2)
  θ' : ℕ → Fin N → UnitParam d          -- sign-adjusted parameters, θ' n i = ± (p n).θ i
  sign : ∀ n i, (θ' n i).1 = ((p n).θ i).1 ∨ (θ' n i).1 = (-((p n).θ i).1.1, -((p n).θ i).1.2)
  ℓ : ℕ → Aff d
  conv : ∀ i k, κ i = some k → Tendsto (fun n => (θ' n i).1) atTop (𝓝 (θk k).1)
  decomp : ∀ n, ∀ x ∈ Ω, un n x =
     ∑ k, (∑ i with κ i = some k, (p n).a i * relu (z (θ' n i).1 x)) + (ℓ n).eval x

/-- the set K of clusters whose hyperplane meets Ω -/
def ClusterData.K {d N Ω p un} (D : ClusterData d N Ω p un) : Set (Fin D.L) :=
  {k | (Hyp (D.θk k).1 ∩ Ω).Nonempty}

theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (p : ℕ → Params d N) :
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : ClusterData d N Ω (p ∘ φ) (fun n => (p (φ n)).eval),
    -- (i) clusters missing Ω vanish on compacts eventually
    (∀ k ∉ D.K, ∀ C ⊆ Ω, IsCompact C → ∀ᶠ n in atTop, ∀ x ∈ C,
        ∑ i with D.κ i = some k, (p (φ n)).a i * relu (z (D.θ' n i).1 x) = 0) ∧
    -- (ii) if all N clusters meet Ω then ℓ_n are constant
    (D.K.ncard = N → ∀ n, ∃ c, ∀ x, (D.ℓ n).eval x = c) := sorry

/-! ### Section 4 -/
/-- P_{k,n} = Σ_{i∈C_k} a_i z_{i,n} -/
def ClusterData.P {d N Ω p un} (D : ClusterData d N Ω p un) (k : Fin D.L) (n : ℕ) : Aff d :=
  ∑ i with D.κ i = some k, ((p n).a i • (((D.θ' n i).1.1 : E d), ((D.θ' n i).1.2)))

theorem prop_4_1 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (p : ℕ → Params d N) (u : E d → ℝ) (hu : W11loc Ω u)
  (hconv : TendstoL1loc Ω (fun n => (p n).eval) u)
  (D : ClusterData d N Ω p (fun n => (p n).eval)) (k : Fin D.L) (hk : k ∈ D.K) :
  ∃ A : ℝ, Tendsto (fun n => D.P k n) atTop (𝓝 (A • (((D.θk k).1.1 : E d), (D.θk k).1.2))) := sorry

/-! ### Section 5 -/
theorem prop_5_1 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (p : ℕ → Params d N) (u : E d → ℝ) (hu : W11loc Ω u)
  (hconv : TendstoL1loc Ω (fun n => (p n).eval) u)
  (D : ClusterData d N Ω p (fun n => (p n).eval)) -- after prop 3.1
  (A : Fin D.L → ℝ)
  (hA : ∀ k ∈ D.K, Tendsto (fun n => D.P k n) atTop (𝓝 (A k • (((D.θk k).1.1 : E d), (D.θk k).1.2)))) :
  ∃ l : Aff d, Tendsto D.ℓ atTop (𝓝 l) ∧
    ∀ᵐ x ∂(volume.restrict Ω), u x = ∑ k ∈ Finset.univ.filter (· ∈ D.K), A k * relu (z (D.θk k).1 x) + l.eval x := sorry

/-- affine on Ω costs one neuron (2.2) -/
lemma affine_isNet {d} (Ω : Set (E d)) (hb : Bornology.IsBounded Ω) (l : Aff d) :
  IsNet 1 Ω l.eval := sorry

/-- Theorem 1.1, first statement -/
theorem main {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (N : ℕ) (hN : 1 ≤ N) (un : ℕ → E d → ℝ) (hn : ∀ n, un n ∈ NN N Ω) (u : E d → ℝ)
  (h1 : TendstoL1loc Ω un u) (h2 : W11loc Ω u) : u ∈ NN N Ω := sorry

/-- Weak convergence in W^{1,p}(Ω): u_n → u and ∂_i u_n → ∂_i u weakly in L^p. -/
def WeakW1p {d} (Ω : Set (E d)) (p : ENNReal) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∃ (gn : ℕ → Fin d → E d → ℝ) (g : Fin d → E d → ℝ),
    (∀ n i, IsWeakPartial Ω (un n) (gn n i) i) ∧ (∀ i, IsWeakPartial Ω u (g i) i) ∧
    (∀ ψ ∈ Lp ℝ (ENNReal.conjExponent p) (volume.restrict Ω), True) -- placeholder: ∫ (f_n - f) ψ → 0 for f ∈ {u, g i}, ψ ∈ L^{p'}

theorem main_weak {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (N : ℕ) (hN : 1 ≤ N) (p : ENNReal) (hp : 1 ≤ p) (un : ℕ → E d → ℝ) (hn : ∀ n, un n ∈ NN N Ω)
  (u : E d → ℝ) (h : WeakW1p Ω p un u) : u ∈ NN N Ω := sorry

/-- Corollary 6.2 -/
theorem main_phi {d} (Ω : Set (E d)) (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (N : ℕ) (hN : 1 ≤ N) (φ : E d → ℝ) (hφ0 : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitz φ)
  (un : ℕ → E d → ℝ) (hn : ∀ n, ∃ v ∈ NN N Ω, un n =ᵐ[volume.restrict Ω] fun x => φ x * v x)
  (u : E d → ℝ) (h1 : TendstoL1loc Ω un u) (h2 : W11loc Ω u) :
  ∃ v ∈ NN N Ω, u =ᵐ[volume.restrict Ω] fun x => φ x * v x := sorry

end ReLUClosed
