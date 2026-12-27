import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open Classical

namespace ShallowReLU

abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

/-! ## Definitions -/

noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- Unit-normalised hyperplane parameters `θ = (w, b)`, `‖w‖ = 1`
(the topology is the subspace topology of `Eucl d × ℝ`). -/
abbrev Theta (d : ℕ) := {θ : Eucl d × ℝ // ‖θ.1‖ = 1}

def Theta.neg (θ : Theta d) : Theta d := ⟨(-θ.1.1, -θ.1.2), by simp [θ.2]⟩

/-- `z_θ(x) = w ⬝ x + b`. -/
noncomputable def Theta.z (θ : Theta d) (x : Eucl d) : ℝ := ⟪θ.1.1, x⟫ + θ.1.2

/-- the hyperplane `H_θ`. -/
def Theta.H (θ : Theta d) : Set (Eucl d) := {x | θ.z x = 0}

/-- The space `A` of affine functions, as coefficients `(v, q)` ↦ `x ↦ v ⬝ x + q`;
convergence in `A` is coefficientwise (product topology). -/
abbrev Aff (d : ℕ) := Eucl d × ℝ
noncomputable def Aff.eval (ℓ : Aff d) (x : Eucl d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2

/-- `∑ aᵢ σ(z_{θᵢ}) + c`, for an arbitrary finite index type. -/
noncomputable def netFun {ι : Type*} [Fintype ι] (a : ι → ℝ) (θ : ι → Theta d) (c : ℝ)
    (x : Eucl d) : ℝ := ∑ i, a i * relu ((θ i).z x) + c

/-- `𝒩_N` of the paper (as a set of functions: "belongs to" means a.e. equal on `Ω`). -/
def NN (Ω : Set (Eucl d)) (N : ℕ) : Set (Eucl d → ℝ) :=
  {u | ∃ (a : Fin N → ℝ) (θ : Fin N → Theta d) (c : ℝ),
    u =ᵐ[volume.restrict Ω] netFun a θ c}

/-- `∇u = g` weakly on `Ω`, with `u, g` locally integrable (i.e. `u ∈ W^{1,1}_loc(Ω)`). -/
def HasWeakGrad (Ω : Set (Eucl d)) (u : Eucl d → ℝ) (g : Eucl d → Eucl d) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
  ∀ φ : Eucl d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : Eucl d,
    ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, ⟪g x, v⟫ * φ x

def InW11loc (Ω : Set (Eucl d)) (u : Eucl d → ℝ) : Prop := ∃ g, HasWeakGrad Ω u g

/-- convergence in `L¹_loc(Ω)`. -/
def TendstoL1loc (Ω : Set (Eucl d)) (u : ℕ → Eucl d → ℝ) (v : Eucl d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g`. -/
def InW1p (Ω : Set (Eucl d)) (p : ℝ≥0∞) (u : Eucl d → ℝ) (g : Eucl d → Eucl d) : Prop :=
  HasWeakGrad Ω u g ∧ MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω)

noncomputable def w1pNorm (Ω : Set (Eucl d)) (p : ℝ≥0∞) (u : Eucl d → ℝ) (g : Eucl d → Eucl d) :
    ℝ≥0∞ := eLpNorm u p (volume.restrict Ω) + eLpNorm g p (volume.restrict Ω)

/-- Weak convergence in `W^{1,p}(Ω)` (`p < ∞`), resp. weak-∗ (`p = ∞`): `uₙ → u₀` and
`gₙ → g₀` tested against the dual (resp. pre-dual) exponent `q`. -/
def WeakConvW1p (Ω : Set (Eucl d)) (p : ℝ≥0∞) (u : ℕ → Eucl d → ℝ) (g : ℕ → Eucl d → Eucl d)
    (u₀ : Eucl d → ℝ) (g₀ : Eucl d → Eucl d) : Prop :=
  ∀ q, p.HolderConjugate q →
    (∀ f : Eucl d → ℝ, MemLp f q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u n x * f x) atTop (𝓝 (∫ x in Ω, u₀ x * f x))) ∧
    (∀ F : Eucl d → Eucl d, MemLp F q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, ⟪g n x, F x⟫) atTop (𝓝 (∫ x in Ω, ⟪g₀ x, F x⟫)))

/-! ## Standard results used as axioms (not in Mathlib, not proved in the paper) -/

/-- Rellich–Kondrachov on a ball, `p = 1`: bounded sequences in `W^{1,1}(B)` have
`L¹(B)`-convergent subsequences. -/
axiom rellich_kondrachov_ball (B : Set (Eucl d)) (hB : ∃ x r, B = Metric.ball x r)
    (u : ℕ → Eucl d → ℝ) (g : ℕ → Eucl d → Eucl d) (hu : ∀ n, InW1p B 1 (u n) (g n))
    (hbd : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, w1pNorm B 1 (u n) (g n) ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : Eucl d → ℝ), StrictMono φ ∧ MemLp w 1 (volume.restrict B) ∧
      Tendsto (fun n => eLpNorm (u (φ n) - w) 1 (volume.restrict B)) atTop (𝓝 0)

/-- Sequential weak (`1 < p < ∞`) / weak-∗ (`p = ∞`) compactness of bounded sets in `L^p`,
for a finite measure on `ℝ^d` (it is separable, and `L^p` is reflexive, resp. a dual of the
separable space `L¹`). Stated for the pair `(u, g)`. -/
axiom bounded_seq_weakly_compact (Ω : Set (Eucl d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) (hp : 1 < p) (u : ℕ → Eucl d → ℝ) (g : ℕ → Eucl d → Eucl d)
    (hu : ∀ n, InW1p Ω p (u n) (g n)) (C : ℝ≥0∞) (hC : C < ⊤)
    (hbd : ∀ n, w1pNorm Ω p (u n) (g n) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u₀ : Eucl d → ℝ) (g₀ : Eucl d → Eucl d), StrictMono φ ∧
      MemLp u₀ p (volume.restrict Ω) ∧ MemLp g₀ p (volume.restrict Ω) ∧
      WeakConvW1p Ω p (u ∘ φ) (g ∘ φ) u₀ g₀

/-- Product rule: `W^{1,1}_loc · Lip_loc ⊆ W^{1,1}_loc` (Evans–Gariepy / Ziemer). -/
axiom InW11loc_mul_locLipschitz (Ω : Set (Eucl d)) (hΩ : IsOpen Ω) (u ψ : Eucl d → ℝ)
    (hu : InW11loc Ω u) (hψ : LocallyLipschitzOn Ω ψ) : InW11loc Ω (fun x => ψ x * u x)

/-! ## §2 Preliminaries -/

lemma relu_eq (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu; rcases le_total t 0 with h | h <;> simp [h, max_eq_left, max_eq_right]

/-- (2.1) -/
lemma Theta.relu_z_neg (θ : Theta d) (x : Eucl d) :
    relu (θ.z x) = relu (θ.neg.z x) + θ.z x := by
  have : θ.neg.z x = - θ.z x := by simp [Theta.neg, Theta.z, inner_neg_left]; ring
  rw [this]; exact relu_eq _

/-- (2.2): an affine function costs at most one neuron on `Ω ⊆ closedBall 0 R`. -/
lemma affine_as_neuron {Ω : Set (Eucl d)} {R : ℝ} (hR : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (v : Eucl d) (hv : v ≠ 0) (q : ℝ) :
    ∃ θ : Theta d, ∀ x ∈ Ω, ⟪v, x⟫ + q = ‖v‖ * relu (θ.z x) + (q - ‖v‖ * R) := by
  sorry -- θ = (‖v‖⁻¹ • v, R); argument ≥ 0 by Cauchy–Schwarz

/-- Lemma 2.1 -/
lemma aff_tendsto_of_L1 {K : Set (Eucl d)} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : Eucl d → ℝ)
    (h : Tendsto (fun n => eLpNorm ((ℓ n).eval - g) 1 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := by
  sorry
  -- Step 1: `Aff d → L¹(K)`, `ℓ ↦ ℓ.eval` is linear and injective (affine function vanishing
  --   a.e. on `K` vanishes on the open set `interior K` (`Continuous.ae_eq_iff_eq`/
  --   `Measure.eqOn_open_of_ae_eq`), hence is `0`: test on `x₀ + t eᵢ`).
  -- Step 2: `LinearMap.isClosedEmbedding_of_injective` (finite-dim domain) gives that
  --   a Cauchy sequence in the image converges in `Aff d`.

/-- Lemma 2.2 -/
lemma affine_indicator_sobolev {B : Set (Eucl d)} (hB : ∃ x r, B = Metric.ball x r)
    (θ : Theta d) (hHB : (θ.H ∩ B).Nonempty) (q : Aff d)
    (hq : InW11loc B (fun x => if 0 < θ.z x then q.eval x else 0)) :
    ∃ A : ℝ, q = A • θ.1 := by
  sorry
  -- Rotate/translate so that `θ = (e₁, 0)` (`LinearIsometryEquiv`, measure-preserving), split
  -- `ℝ^d = ℝ × ℝ^{d-1}` (`MeasureTheory.volume_preserving_piFinSuccAbove`), and avoid the surface
  -- measure `H^{d-1}`: with `φ = ψ(x) χ(m z(x))`, Fubini + 1-D FTC (`integral_eq_of_hasDerivAt…`)
  -- give `∫_{z>0} q ∂_w φ = -∫_{H} q ψ - ∫_{z>0} ∂_w q φ`, then dominated convergence `m → ∞`
  -- on the weak-derivative side shows `∫_{H∩B} q ψ = 0` for all `ψ ∈ C_c^1(B)`; so `q = 0` on
  -- `H ∩ B`; finally linear algebra: `q(x₁ + s e) = s ⟪v,e⟫` for `e ⊥ w` ⇒ `v ∥ w`.

/-! ## §3 Sorting the neurons -/

/-- The output of Proposition 3.1 (for a sequence of exact networks `F n`):
`κ i = some k` means neuron `i` belongs to the cluster `C_k`; `κ i = none` means neuron `i`
was absorbed into the affine part `ℓ n`. -/
structure Decomp (Ω : Set (Eucl d)) (N : ℕ) (F : ℕ → Eucl d → ℝ) where
  L : ℕ
  κ : Fin N → Option (Fin L)
  a : ℕ → Fin N → ℝ
  θ : ℕ → Fin N → Theta d
  θ₀ : Fin L → Theta d
  ℓ : ℕ → Aff d
  L_le : L ≤ N
  κ_surj : ∀ k : Fin L, ∃ i, κ i = some k            -- the `C_k` are non-empty (disjoint by def.)
  θ₀_ne : ∀ k k', k ≠ k' → θ₀ k ≠ θ₀ k' ∧ θ₀ k ≠ (θ₀ k').neg   -- pairwise different `H_k`
  tendsto_θ : ∀ i k, κ i = some k → Tendsto (fun n => θ n i) atTop (𝓝 (θ₀ k))
  eq : ∀ n, ∀ x ∈ Ω, F n x =
    ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => κ i = some k), a n i * relu ((θ n i).z x)
      + (ℓ n).eval x

namespace Decomp
variable {Ω : Set (Eucl d)} {N : ℕ} {F : ℕ → Eucl d → ℝ}

/-- `v_{k,n}` -/
noncomputable def v (D : Decomp Ω N F) (k : Fin D.L) (n : ℕ) (x : Eucl d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.κ i = some k), D.a n i * relu ((D.θ n i).z x)

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}` -/
def K (D : Decomp Ω N F) : Set (Fin D.L) := {k | ((D.θ₀ k).H ∩ Ω).Nonempty}

/-- `P_{k,n} = ∑_{i ∈ C_k} a_{i,n} z_{i,n} ∈ A` (4.1); note `(θ n i).1 : Aff d`. -/
noncomputable def P (D : Decomp Ω N F) (k : Fin D.L) (n : ℕ) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => D.κ i = some k), D.a n i • (D.θ n i).1

end Decomp

/-- Proposition 3.1 (existence), together with (i) and (ii). -/
theorem prop31 {Ω : Set (Eucl d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Theta d) (c : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ D : Decomp Ω N (fun n => netFun (a (φ n)) (θ (φ n)) (c (φ n))),
        -- (i)
        (∀ k : Fin D.L, k ∉ D.K → ∀ S ⊆ Ω, IsCompact S → ∀ᶠ n in atTop, ∀ x ∈ S, D.v k n x = 0) ∧
        -- (ii)
        (D.K.ncard = N → ∀ n, (D.ℓ n).1 = 0) := by
  sorry
  -- (a) pigeonhole subsequence so that for each `i`, "`H_{i,n} ∩ Ω ≠ ∅`" is constant in `n`
  --     (`Finite`-valued sequence has a constant subsequence);
  -- (b) if `H_{i,n} ∩ Ω = ∅`, `Ω` connected ⇒ `z_{i,n}` has constant sign (`IsPreconnected` +
  --     IVT: `IsPreconnected.intermediate_value`); fix the sign by a further subsequence;
  --     neuron is affine, goes into `ℓ n`;
  -- (c) if `H ∩ Ω ≠ ∅` then `|b| = |⟪w,x⟫| ≤ ρ`: params lie in a compact set of
  --     `Fin N → Theta d`; `IsCompact.tendsto_subseq` ⇒ `θ_{i,n} → θ_i`;
  -- (d) classes of `θ_i = ± θ_j` (`Setoid`), choose representatives, normalise sign when
  --     `H ∩ Ω = ∅`, flip signs via `Theta.relu_z_neg` (continuity of `Theta.neg`);
  -- (i): uniform convergence `z_{i,n} → z_{θ(k)} < 0` on `Ω` (bounded) ;
  -- (ii): `K.ncard = N` ⇒ all classes singletons, no neuron absorbed, no sign flipped.

/-! ## §4 The affine function produced by a cluster -/

/-- Proposition 4.1 -/
theorem prop41 {Ω : Set (Eucl d)} {N : ℕ} {F : ℕ → Eucl d → ℝ} (hΩo : IsOpen Ω)
    (D : Decomp Ω N F) (u : Eucl d → ℝ) (hF : TendstoL1loc Ω F u) (hu : InW11loc Ω u)
    (k : Fin D.L) (hk : k ∈ D.K) :
    ∃ A : ℝ, Tendsto (fun n => D.P k n) atTop (𝓝 (A • (D.θ₀ k).1)) := by
  sorry
  -- Local analysis near a point `x₀ ∈ H_k ∩ Ω` on no other `H_j`; ball `B`, `closure B ⊆ Ω`.
  -- `F n = v_{k,n} + m_n` on `B` for large `n` (other clusters affine on `B`: uniform
  -- convergence `z_{i,n} → z_j`, `|z_j| ≥ c > 0` on `closure B`).
  -- On compact `S ⊂ B⁻` with interior: `F n = m_n` ⇒ `m_n → m` (Lemma 2.1) and `u = m`
  -- a.e. on `B⁻`.  On `S ⊂ B⁺`: `P_{k,n} = F n − m_n → u − m`; so `P_{k,n} → q`.
  -- (Limits are of fixed sequences ⇒ independent of `S` automatically.)
  -- `u = m + q 1_{z_k>0}` on `B`, so Lemma 2.2 applies (`InW11loc` restricts to the ball).

/-! ## §5 Main theorem -/

/-- Proposition 5.1 -/
theorem prop51 {Ω : Set (Eucl d)} {N : ℕ} {F : ℕ → Eucl d → ℝ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (D : Decomp Ω N F)
    (hvan : ∀ k : Fin D.L, k ∉ D.K → ∀ S ⊆ Ω, IsCompact S → ∀ᶠ n in atTop, ∀ x ∈ S, D.v k n x = 0)
    (u : Eucl d → ℝ) (hF : TendstoL1loc Ω F u) (hu : InW11loc Ω u) :
    ∃ (A : Fin D.L → ℝ) (ℓ₀ : Aff d), Tendsto D.ℓ atTop (𝓝 ℓ₀) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ (Finset.univ.filter (· ∈ D.K)), A k * relu ((D.θ₀ k).z x) + ℓ₀.eval x := by
  sorry
  -- `S_ε = {x ∈ S : |z_k x| ≥ ε ∀ k ∈ K}`; (5.2): `v_{k,n} → A_k σ(z_k)` uniformly on `S_ε`
  -- (signs of `z_{i,n}` and `z_k` agree once `δ_n < ε`; use `prop41`);
  -- `ℓ n = F n − ∑ v_{k,n} → u − ∑ A_k σ(z_k)` in `L¹(S_ε)`; `S_ε` has interior for small ε
  -- (a finite union of hyperplanes has empty interior); Lemma 2.1 ⇒ `ℓ n → ℓ₀`.
  -- Exhaust `Ω \ ⋃ H_k` by countably many `S_ε` (e.g. `S = {dist(x,Ωᶜ) ≥ 1/m}`).

/-- Networks over any index type with `card ≤ N` lie in `NN N` (pad with zero neurons). -/
lemma mem_NN_of_card_le {Ω : Set (Eucl d)} {N : ℕ} {ι : Type} [Fintype ι]
    (hι : Fintype.card ι ≤ N) (a : ι → ℝ) (θ : ι → Theta d) (c : ℝ) :
    netFun a θ c ∈ NN Ω N := by
  sorry -- injection `ι ↪ Fin N` (`Function.Embedding` from `Fintype.card_le`), extend by `a = 0`

lemma tendstoL1loc_congr {Ω : Set (Eucl d)} {u u' : ℕ → Eucl d → ℝ} {v : Eucl d → ℝ}
    (h : ∀ n, u n =ᵐ[volume.restrict Ω] u' n) (hu : TendstoL1loc Ω u v) :
    TendstoL1loc Ω u' v := by
  sorry -- `eLpNorm_congr_ae` + `Measure.restrict_mono`

/-- **Theorem 1.1** (first statement). -/
theorem main {Ω : Set (Eucl d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N)
    (u : ℕ → Eucl d → ℝ) (hun : ∀ n, u n ∈ NN Ω N) (v : Eucl d → ℝ)
    (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) : v ∈ NN Ω N := by
  sorry
  -- choose `a n, θ n, c n` with `u n =ᵐ netFun …`; replace `u n` by `netFun` (`tendstoL1loc_congr`);
  -- `prop31` ⇒ `φ`, `D`; the subsequence still converges in `L¹_loc`; `prop51` ⇒ (5.1);
  -- case `K.ncard ≤ N-1`: `ℓ₀` costs ≤ 1 neuron (`affine_as_neuron`, or constant), total
  --   `K.card + 1 ≤ N` neurons (`mem_NN_of_card_le`, `ι = Option K`);
  -- case `K.ncard = N`: `(ℓ n).1 = 0` ⇒ `ℓ₀.1 = 0` (closedness of `{ℓ | ℓ.1 = 0}`), `K` has `N` neurons.

/-- Rellich step: weak convergence in `W^{1,p}(Ω)`, resp. weak-∗, gives `L¹_loc` convergence. -/
lemma tendstoL1loc_of_weakConv {Ω : Set (Eucl d)} (hΩo : IsOpen Ω) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (u : ℕ → Eucl d → ℝ) (g : ℕ → Eucl d → Eucl d) (u₀ : Eucl d → ℝ) (g₀ : Eucl d → Eucl d)
    (hu : ∀ n, InW1p Ω p (u n) (g n)) (hu₀ : InW1p Ω p u₀ g₀)
    (hw : WeakConvW1p Ω p u g u₀ g₀) : TendstoL1loc Ω u u₀ := by
  sorry
  -- (1) `p`-weak convergence ⇒ uniformly bounded in `W^{1,p}(Ω)` (Banach–Steinhaus,
  --     `banach_steinhaus`, applied to the functionals `f ↦ ∫ uₙ f` on `L^q`), hence in
  --     `W^{1,1}(B)` for each ball `B ⋐ Ω` (Hölder, `B` bounded);
  -- (2) subsequence argument: every subsequence has a sub-subsequence converging in `L¹(B)`
  --     (`rellich_kondrachov_ball`) to some `w`; testing with `f ∈ C_c(B) ⊂ L^q` identifies
  --     `w = u₀` (`ae_eq_of_forall_setIntegral_eq…`); `tendsto_of_subseq_tendsto`;
  -- (3) a compact set is covered by finitely many balls `B ⋐ Ω` (`IsCompact.elim_finite_subcover`).

/-- **Theorem 1.1** (second statement). -/
theorem main_weak {Ω : Set (Eucl d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (u : ℕ → Eucl d → ℝ) (g : ℕ → Eucl d → Eucl d) (u₀ : Eucl d → ℝ) (g₀ : Eucl d → Eucl d)
    (hun : ∀ n, u n ∈ NN Ω N) (hu : ∀ n, InW1p Ω p (u n) (g n)) (hu₀ : InW1p Ω p u₀ g₀)
    (hw : WeakConvW1p Ω p u g u₀ g₀) : u₀ ∈ NN Ω N :=
  main hΩo hΩb hΩc N hN u hun u₀ (tendstoL1loc_of_weakConv hΩo p hp u g u₀ g₀ hu hu₀ hw)
    ⟨g₀, hu₀.1⟩

/-! ## §6 Consequences -/

/-- Networks are in `W^{1,p}(Ω)` for every `p` (`Ω` bounded): weak gradient of `σ ∘ z_θ` is
`1_{z_θ>0} w` (mollify `σ`, dominated convergence). -/
lemma NN_subset_W1p {Ω : Set (Eucl d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (N : ℕ) (p : ℝ≥0∞) {u : Eucl d → ℝ} (hu : u ∈ NN Ω N) : ∃ g, InW1p Ω p u g := by
  sorry

/-- Corollary 6.1 -/
theorem exists_minimiser {Ω : Set (Eucl d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (p : ℝ≥0∞) (hp : 1 < p) (N : ℕ) (hN : 1 ≤ N)
    (E : (Eucl d → ℝ) → ℝ≥0∞)
    (hcoer : ∀ M : ℝ≥0∞, M < ⊤ → ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ u g, InW1p Ω p u g → E u ≤ M →
      w1pNorm Ω p u g ≤ R)
    (hlsc : ∀ (u : ℕ → Eucl d → ℝ) (g : ℕ → Eucl d → Eucl d) u₀ g₀,
      (∀ n, InW1p Ω p (u n) (g n)) → InW1p Ω p u₀ g₀ → WeakConvW1p Ω p u g u₀ g₀ →
      E u₀ ≤ liminf (fun n => E (u n)) atTop)
    (hE : ∀ u g u' , InW1p Ω p u g → u =ᵐ[volume.restrict Ω] u' → E u = E u') :
    ∃ u ∈ NN Ω N, ∀ w ∈ NN Ω N, E u ≤ E w := by
  sorry
  -- minimising sequence; bounded by `hcoer`; `bounded_seq_weakly_compact` gives weak limit
  -- `(u₀, g₀)`; `HasWeakGrad` passes to weak limits (test against `∇φ`, `φ ∈ C_c^∞`);
  -- `main_weak` gives `u₀ ∈ NN`; `hlsc`.

/-- Corollary 6.2 -/
theorem main_hard_bc {Ω : Set (Eucl d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (N : ℕ) (hN : 1 ≤ N) (φ : Eucl d → ℝ)
    (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)
    (u : ℕ → Eucl d → ℝ) (hun : ∀ n, ∃ w ∈ NN Ω N, u n =ᵐ[volume.restrict Ω] fun x => φ x * w x)
    (v : Eucl d → ℝ) (hconv : TendstoL1loc Ω u v) (hv : InW11loc Ω v) :
    ∃ w ∈ NN Ω N, v =ᵐ[volume.restrict Ω] fun x => φ x * w x := by
  sorry
  -- `1/φ` locally Lipschitz on `Ω`, bounded on compacts; `u n / φ → v / φ` in `L¹_loc`
  -- (`TendstoL1loc` with bounded multiplier); `v/φ ∈ W^{1,1}_loc` by `InW11loc_mul_locLipschitz`;
  -- apply `main`.

end ShallowReLU
