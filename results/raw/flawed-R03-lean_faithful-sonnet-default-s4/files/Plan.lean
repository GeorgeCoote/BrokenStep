import Mathlib
open MeasureTheory Set Metric Filter Topology
noncomputable section
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-! ## Definitions (Intro, §2) -/

/-- Parameters of a shallow network with N neurons: (a_i, w_i, b_i, c), |w_i| = 1. -/
structure Params (N d : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

/-- the affine function z_θ(x) = w·x + b -/
def z {d : ℕ} (w : E d) (b : ℝ) (x : E d) : ℝ := inner ℝ w x + b

def Params.eval {N d} (p : Params N d) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (z (p.w i) (p.b i) x) + p.c

/-- (1.1) with the a.e. convention: `u ∈ 𝓝𝓝_N`. -/
def IsNN {d} (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ p : Params N d, ∀ᵐ x ∂(volume.restrict Ω), u x = p.eval x

/-- the set `φ 𝓝𝓝_N` of Corollary 6.2 -/
def IsPhiNN {d} (Ω : Set (E d)) (φ : E d → ℝ) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ v, IsNN Ω N v ∧ ∀ x ∈ Ω, u x = φ x * v x

/-- Affine functions A ≅ E d × ℝ (dimension d+1). -/
structure Aff (d : ℕ) where
  v : E d
  q : ℝ

def Aff.eval {d} (ℓ : Aff d) (x : E d) : ℝ := inner ℝ ℓ.v x + ℓ.q

/-- Convergence in `A` is coefficientwise; use the product topology. -/
instance (d) : TopologicalSpace (Aff d) :=
  TopologicalSpace.induced (fun ℓ => (ℓ.v, ℓ.q)) inferInstance

def hyperplane {d} (w : E d) (b : ℝ) : Set (E d) := {x | z w b x = 0}

/-- Weak gradient on an open set `U` (test functions `C_c^∞(U)`). -/
def HasWeakGrad {d} (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x, u x * fderiv ℝ φ x v = - ∫ x, inner ℝ (g x) v * φ x

/-- `W^{1,1}(U)` -/
def InW11 {d} (U : Set (E d)) (u : E d → ℝ) : Prop :=
  IntegrableOn u U ∧ ∃ g, IntegrableOn g U ∧ HasWeakGrad U u g

/-- `W^{1,1}_loc(Ω)` -/
def InW11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g, LocallyIntegrableOn g Ω ∧ HasWeakGrad Ω u g

/-- `L¹_loc` convergence: L¹(K) convergence on every compact K ⊂ Ω -/
def TendstoL1loc {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫ x in K, |u n x - v x|) atTop (𝓝 0)

/-- Weak (p<∞) / weak-* (p=∞) convergence in `W^{1,p}(Ω)`, by duality with `L^q`, `q` conjugate. -/
def WeakConvW1p {d} (Ω : Set (E d)) (p : ENNReal) (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (v : E d → ℝ) (h : E d → E d) : Prop :=
  (∀ n, MemLp (u n) p (volume.restrict Ω) ∧ MemLp (g n) p (volume.restrict Ω) ∧
        HasWeakGrad Ω (u n) (g n)) ∧
  MemLp v p (volume.restrict Ω) ∧ MemLp h p (volume.restrict Ω) ∧ HasWeakGrad Ω v h ∧
  ∀ q, p.HolderConjugate q → ∀ ψ : E d → ℝ, ∀ χ : E d → E d,
    MemLp ψ q (volume.restrict Ω) → MemLp χ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, u n x * ψ x) atTop (𝓝 (∫ x in Ω, v x * ψ x)) ∧
    Tendsto (fun n => ∫ x in Ω, inner ℝ (g n x) (χ x)) atTop (𝓝 (∫ x in Ω, inner ℝ (h x) (χ x)))

/-! ## Standard results not in Mathlib (axioms) -/

/-- Rellich–Kondrachov on a ball, in the form used in the proof of Thm 1.1. -/
axiom rellich_ball {d : ℕ} (B : Set (E d)) (hB : ∃ c r, B = Metric.ball c r)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (v : E d → ℝ) (h : E d → E d) :
    WeakConvW1p B 1 u g v h → Tendsto (fun n => ∫ x in B, |u n x - v x|) atTop (𝓝 0)

/-- restriction of weak convergence in `W^{1,p}(Ω)` to a subdomain gives weak convergence
in `W^{1,1}(B)` (bounded domain, Hölder) -/
theorem weakConv_restrict {d} (Ω B : Set (E d)) (hB : B ⊆ Ω) (hBb : Bornology.IsBounded B)
    (hBo : IsOpen B) (p : ENNReal) (hp : 1 ≤ p)
    (u g v h) (H : WeakConvW1p Ω p u g v h) : WeakConvW1p B 1 u g v h := sorry

/-! ## §2 Preliminaries -/

/-- (2.1) -/
theorem relu_neg (t : ℝ) : relu t = relu (-t) + t := sorry

/-- (2.2) -/
theorem affine_one_neuron {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (ℓ : Aff d) (hv : ℓ.v ≠ 0) :
    ∀ x ∈ Ω, ℓ.eval x = ‖ℓ.v‖ * relu (inner ℝ (‖ℓ.v‖⁻¹ • ℓ.v) x + ⨆ y : Ω, ‖(y : E d)‖)
      + (ℓ.q - ‖ℓ.v‖ * ⨆ y : Ω, ‖(y : E d)‖) := sorry

/-- Lemma 2.1 -/
theorem lemma_2_1 {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫ x in K, |(ℓ n).eval x - g x|) atTop (𝓝 0)) :
    ∃ ℓ' : Aff d, Tendsto ℓ atTop (𝓝 ℓ') ∧ ∀ᵐ x ∂(volume.restrict K), g x = ℓ'.eval x := sorry

/-- Lemma 2.2 -/
theorem lemma_2_2 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (w : E d) (hw : ‖w‖ = 1) (b : ℝ) (hH : (B ∩ hyperplane w b).Nonempty) (q : Aff d)
    (hW : InW11 B (fun x => if 0 < z w b x then q.eval x else 0)) :
    ∃ A : ℝ, ∀ x, q.eval x = A * z w b x := sorry

/-! ## §3 Sorting the neurons -/

/-- Output of Prop 3.1: the clustered decomposition (3.2), packaged as a structure.
Here `p : ℕ → Params N d` is the (sub)sequence, `q` the sign-changed parameters. -/
structure Clustering {d} (Ω : Set (E d)) (N : ℕ) (p : ℕ → Params N d) where
  L : ℕ
  hL : L ≤ N
  C : Fin L → Finset (Fin N)                 -- clusters C_k
  C_ne : ∀ k, (C k).Nonempty
  C_disj : ∀ k k', k ≠ k' → Disjoint (C k) (C k')
  θw : Fin L → E d                           -- limit parameters θ^(k)
  θb : Fin L → ℝ
  θw_norm : ∀ k, ‖θw k‖ = 1
  distinct : ∀ k k', k ≠ k' → ¬ (θw k = θw k' ∧ θb k = θb k') ∧ ¬ (θw k = -θw k' ∧ θb k = -θb k')
  /-- sign-changed parameters θ_{i,n} (a_{i,n} unchanged) -/
  qw : ℕ → Fin N → E d
  qb : ℕ → Fin N → ℝ
  ℓ : ℕ → Aff d
  conv_w : ∀ k, ∀ i ∈ C k, Tendsto (fun n => qw n i) atTop (𝓝 (θw k))
  conv_b : ∀ k, ∀ i ∈ C k, Tendsto (fun n => qb n i) atTop (𝓝 (θb k))
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, (p n).eval x =
      ∑ k, ∑ i ∈ C k, (p n).a i * relu (z (qw n i) (qb n i) x) + (ℓ n).eval x
  /-- normalisation `z_{θ^(k)} < 0` on Ω when `H_k ∩ Ω = ∅` -/
  neg_of_empty : ∀ k, (hyperplane (θw k) (θb k) ∩ Ω = ∅) → ∀ x ∈ Ω, z (θw k) (θb k) x < 0

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` -/
def Clustering.K {d} {Ω : Set (E d)} {N} {p : ℕ → Params N d} (S : Clustering Ω N p) : Set (Fin S.L) :=
  {k | (hyperplane (S.θw k) (S.θb k) ∩ Ω).Nonempty}

/-- Proposition 3.1 (existence, after passing to a subsequence φ), with (i), (ii). -/
theorem prop_3_1 {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (p : ℕ → Params N d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : Clustering Ω N (p ∘ φ),
      (∀ k, k ∉ S.K → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ S.C k, (p (φ n)).a i * relu (z (S.qw n i) (S.qb n i) x) = 0) ∧
      (S.K.ncard = N → ∀ n, (S.ℓ n).v = 0) := sorry

/-! ## §4 The affine function produced by a cluster -/

/-- (4.1) -/
def Clustering.P {d} {Ω : Set (E d)} {N} {p : ℕ → Params N d} (S : Clustering Ω N p)
    (k : Fin S.L) (n : ℕ) : Aff d where
  v := ∑ i ∈ S.C k, (p n).a i • S.qw n i
  q := ∑ i ∈ S.C k, (p n).a i * S.qb n i

/-- Proposition 4.1 -/
theorem prop_4_1 {d} (Ω : Set (E d)) (hΩo : IsOpen Ω) (N : ℕ) (p : ℕ → Params N d)
    (S : Clustering Ω N p) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (p n).eval) u) (k : Fin S.L) (hk : k ∈ S.K) :
    ∃ A : ℝ, Tendsto (fun n => S.P k n) atTop
      (𝓝 ⟨A • S.θw k, A * S.θb k⟩) := sorry

/-! ## §5 Main theorem -/

/-- Proposition 5.1 -/
theorem prop_5_1 {d} (Ω : Set (E d)) (hΩo : IsOpen Ω) (N : ℕ) (p : ℕ → Params N d)
    (S : Clustering Ω N p) (u : E d → ℝ) (hu : InW11loc Ω u)
    (hconv : TendstoL1loc Ω (fun n => (p n).eval) u)
    (A : Fin S.L → ℝ) (hA : ∀ k ∈ S.K, Tendsto (fun n => S.P k n) atTop
      (𝓝 ⟨A k • S.θw k, A k * S.θb k⟩)) :
    ∃ ℓ : Aff d, Tendsto S.ℓ atTop (𝓝 ℓ) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        u x = ∑ᶠ k ∈ S.K, A k * relu (z (S.θw k) (S.θb k) x) + ℓ.eval x := sorry
  -- key step (5.2): uniform convergence of each cluster on compact D ⊂ Ω
  -- `v_{k,n} → A_k σ(z_k)` uniformly on D, via the monotonicity/sandwich argument.

/-- Theorem 1.1, first statement -/
theorem thm_1_1 {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hn : ∀ n, IsNN Ω N (u n)) (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) :
    IsNN Ω N v := sorry

/-- Theorem 1.1, second statement. -/
theorem thm_1_1_weak {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N) (p : ENNReal) (hp : 1 ≤ p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d) (v : E d → ℝ) (h : E d → E d)
    (hn : ∀ n, IsNN Ω N (u n)) (hw : WeakConvW1p Ω p u g v h) : IsNN Ω N v := sorry

/-! ## §6 Consequences -/

theorem networks_mem_W1p {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (N : ℕ) (p : ENNReal)
    (u : E d → ℝ) (hu : IsNN Ω N u) : ∃ g, MemLp u p (volume.restrict Ω) ∧
      MemLp g p (volume.restrict Ω) ∧ HasWeakGrad Ω u g := sorry

/-- Corollary 6.1 (abstract coercive + weakly lsc energy on pairs (u,∇u)). Needs
weak sequential compactness of bounded sets in `W^{1,p}`, p>1 (reflexivity / Banach–Alaoglu;
axiom). -/
axiom bounded_W1p_weakly_seq_compact {d} (Ω : Set (E d)) (p : ENNReal) (hp : 1 < p)
    (u : ℕ → E d → ℝ) (g : ℕ → E d → E d)
    (hb : ∃ M : ℝ, ∀ n, (∫ x in Ω, |u n x| ^ p.toReal) + (∫ x in Ω, ‖g n x‖ ^ p.toReal) ≤ M ∨ p = ⊤) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v h, WeakConvW1p Ω p (u ∘ φ) (g ∘ φ) v h
-- (the exact bound for p = ∞ would use essSup; to be refined during formalisation)

theorem cor_6_1 {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N) (p : ENNReal) (hp : 1 < p)
    -- E is a functional of the pair (u, ∇u)
    (Energy : (E d → ℝ) → (E d → E d) → EReal)
    (coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u g, HasWeakGrad Ω u g → Energy u g ≤ M →
        (∫ x in Ω, |u x| ^ p.toReal) + (∫ x in Ω, ‖g x‖ ^ p.toReal) ≤ R ∨ p = ⊤)
    (lsc : ∀ u g v h, WeakConvW1p Ω p u g v h →
        Energy v h ≤ liminf (fun n => Energy (u n) (g n)) atTop) :
    ∃ u, IsNN Ω N u ∧ ∀ w, IsNN Ω N w → ∀ gu gw, HasWeakGrad Ω u gu → HasWeakGrad Ω w gw →
      Energy u gu ≤ Energy w gw := sorry

/-- Corollary 6.2 -/
theorem cor_6_2 {d} (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x)
    (hφl : LocallyLipschitzOn Ω φ) (u : ℕ → E d → ℝ) (v : E d → ℝ)
    (hn : ∀ n, IsPhiNN Ω φ N (u n)) (hc : TendstoL1loc Ω u v) (hv : InW11loc Ω v) :
    IsPhiNN Ω φ N v := sorry

end ReLUClosed
