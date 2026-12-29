/-
Formalisation skeleton for Theorem 1.1 of
"Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces".

`sorry` marks a proof still to be written. The only `axiom` is Rellich–Kondrachov.
Numbers in doc-strings refer to the paper.
-/
import Mathlib

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace ShallowReLU

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-! ## 1. Neurons, affine functions, networks -/

def relu (t : ℝ) : ℝ := max t 0

/-- A neuron parameter `θ = (w, b)` with `‖w‖ = 1`. Negation `-θ` is inherited. -/
abbrev Param (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1 × ℝ

/-- The space `A` of affine functions, `(v, q) ↦ (x ↦ ⟪v, x⟫ + q)`.
Convergence in `A` is convergence in `E × ℝ`. -/
def aff (p : E × ℝ) (x : E) : ℝ := ⟪p.1, x⟫ + p.2

def Param.toAff (θ : Param E) : E × ℝ := ((θ.1 : E), θ.2)

/-- `z_θ` -/
def z (θ : Param E) (x : E) : ℝ := aff θ.toAff x

/-- `H_θ` -/
def hyp (θ : Param E) : Set E := {x | z θ x = 0}

/-- The network (1.1). -/
def network {N : ℕ} (a : Fin N → ℝ) (θ : Fin N → Param E) (c : ℝ) (x : E) : ℝ :=
  ∑ i, a i * relu (z (θ i) x) + c

/-- `u ∈ 𝒩_N`, as an element of `L¹_loc(Ω)`. -/
def IsNet (N : ℕ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (θ : Fin N → Param E) (c : ℝ), u =ᵐ[volume.restrict Ω] network a θ c

/-! ## 2. Convergence and Sobolev notions (not in Mathlib for domains) -/

/-- `uₙ → u` in `L¹_loc(Ω)`. Lower integrals avoid the junk value of the Bochner integral. -/
def TendstoL1Loc (Ω : Set E) (un : ℕ → E → ℝ) (u : E → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- `g` is the weak gradient of `u` on `Ω`. -/
def HasWeakGradOn (u : E → ℝ) (g : E → E) (Ω : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : E,
    ∫ x in Ω, u x * fderiv ℝ φ x v = -∫ x in Ω, ⟪g x, v⟫ * φ x

/-- `u ∈ W^{1,1}_loc(Ω)` -/
def MemW11Loc (Ω : Set E) (u : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ g : E → E, LocallyIntegrableOn g Ω ∧ HasWeakGradOn u g Ω

/-- `u ∈ W^{1,p}(Ω)` with weak gradient `g`. -/
def MemW1p (p : ℝ≥0∞) (Ω : Set E) (u : E → ℝ) (g : E → E) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGradOn u g Ω

/-- Weak (`p < ∞`) or weak-∗ (`p = ∞`) convergence in `W^{1,p}(Ω)`; `q` is the dual exponent. -/
structure TendstoWeakW1p (p q : ℝ≥0∞) (Ω : Set E)
    (un : ℕ → E → ℝ) (gn : ℕ → E → E) (u : E → ℝ) (g : E → E) : Prop where
  mem_seq : ∀ n, MemW1p p Ω (un n) (gn n)
  mem_lim : MemW1p p Ω u g
  fn : ∀ h : E → ℝ, MemLp h q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))
  grad : ∀ h : E → ℝ, MemLp h q (volume.restrict Ω) → ∀ v : E,
    Tendsto (fun n => ∫ x in Ω, ⟪gn n x, v⟫ * h x) atTop (𝓝 (∫ x in Ω, ⟪g x, v⟫ * h x))

/-! ## 3. Literature axiom -/

/-- Rellich–Kondrachov: `W^{1,1}(B)` embeds compactly into `L¹(B)` for a ball `B`. -/
axiom rellich_kondrachov_ball (x₀ : E) {r : ℝ} (hr : 0 < r)
    (u : ℕ → E → ℝ) (g : ℕ → E → E)
    (hu : ∀ n, IntegrableOn (u n) (ball x₀ r)) (hg : ∀ n, IntegrableOn (g n) (ball x₀ r))
    (hw : ∀ n, HasWeakGradOn (u n) (g n) (ball x₀ r))
    (M : ℝ) (hM : ∀ n, (∫ x in ball x₀ r, |u n x|) + (∫ x in ball x₀ r, ‖g n x‖) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ IntegrableOn v (ball x₀ r) ∧
      Tendsto (fun n => ∫⁻ x in ball x₀ r, ‖u (φ n) x - v x‖ₑ) atTop (𝓝 0)

/-! ## 4. Preliminaries (Section 2) -/

/-- (2.1) -/
lemma relu_eq_relu_neg_add (t : ℝ) : relu t = relu (-t) + t := by
  unfold relu
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma hyp_eq_iff (θ θ' : Param E) : hyp θ = hyp θ' ↔ θ' = θ ∨ θ' = -θ := by
  sorry

lemma volume_hyp (θ : Param E) : volume (hyp θ) = 0 := by
  sorry

/-- Lemma 2.1 -/
lemma tendsto_aff_of_tendsto_L1 {K : Set E} (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E × ℝ) (g : E → ℝ) (hg : IntegrableOn g K)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖aff (ℓ n) x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ l, Tendsto ℓ atTop (𝓝 l) ∧ g =ᵐ[volume.restrict K] aff l := by
  sorry

/-! ### Lemma 2.2, split so that no surface measure is needed -/

/-- The trace identity `∫_{H_θ} q ψ = 0`, with `H_θ` parametrised by `wᗮ`.
Proof: test with `ψ(x) χ(m z_θ(x))`, split `E = ℝw ⊕ wᗮ`, substitute `t = m s`, let `m → ∞`. -/
lemma trace_eq_zero (θ : Param E) (x₀ : E) (r : ℝ) (q : E × ℝ) (g : E → E)
    (hg : IntegrableOn g (ball x₀ r))
    (h : HasWeakGradOn ({x | 0 < z θ x}.indicator (aff q)) g (ball x₀ r))
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball x₀ r) :
    ∫ y : (ℝ ∙ (θ.1 : E))ᗮ,
      aff q ((y : E) - θ.2 • (θ.1 : E)) * ψ ((y : E) - θ.2 • (θ.1 : E)) = 0 := by
  sorry

/-- An affine function vanishing on a nonempty relatively open piece of `H_θ`
is a multiple of `z_θ`. -/
lemma aff_eq_smul_of_eqOn_zero (θ : Param E) (q : E × ℝ) {U : Set E} (hU : IsOpen U)
    (hne : (hyp θ ∩ U).Nonempty) (h : ∀ x ∈ hyp θ ∩ U, aff q x = 0) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-- Lemma 2.2 -/
lemma eq_smul_of_hasWeakGradOn_indicator (θ : Param E) (x₀ : E) (r : ℝ)
    (hne : (hyp θ ∩ ball x₀ r).Nonempty) (q : E × ℝ) (g : E → E)
    (hg : IntegrableOn g (ball x₀ r))
    (h : HasWeakGradOn ({x | 0 < z θ x}.indicator (aff q)) g (ball x₀ r)) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-! ## 5. Sorting the neurons (Section 3) -/

/-- The conclusion of Proposition 3.1, for parameter sequences `a, θ, c`. -/
structure Clustering {N : ℕ} (Ω : Set E)
    (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param E) (c : ℕ → ℝ) where
  /-- the subsequence -/
  sub : ℕ → ℕ
  sub_strictMono : StrictMono sub
  /-- number of clusters -/
  L : ℕ
  C : Fin L → Finset (Fin N)
  C_nonempty : ∀ k, (C k).Nonempty
  C_disjoint : Pairwise fun j k => Disjoint (C j) (C k)
  /-- limiting parameters `θ^(k)` -/
  lim : Fin L → Param E
  hyp_injective : Function.Injective fun k => hyp (lim k)
  /-- the parameters after the sign changes -/
  θ' : ℕ → Fin N → Param E
  θ'_sign : ∀ n i, θ' n i = θ (sub n) i ∨ θ' n i = -θ (sub n) i
  /-- the affine remainders -/
  ℓ : ℕ → E × ℝ
  /-- (3.2) -/
  decomp : ∀ n, ∀ x ∈ Ω, network (a (sub n)) (θ (sub n)) (c (sub n)) x
      = (∑ k, ∑ i ∈ C k, a (sub n) i * relu (z (θ' n i) x)) + aff (ℓ n) x
  tendsto_θ' : ∀ k, ∀ i ∈ C k, Tendsto (fun n => θ' n i) atTop (𝓝 (lim k))
  /-- sign convention for hyperplanes missing `Ω` -/
  neg_of_inactive : ∀ k, hyp (lim k) ∩ Ω = ∅ → ∀ x ∈ Ω, z (lim k) x < 0
  /-- Proposition 3.1(ii) -/
  const_of_full : {k | (hyp (lim k) ∩ Ω).Nonempty}.ncard = N → ∀ n, (ℓ n).1 = 0

namespace Clustering

variable {N : ℕ} {Ω : Set E} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param E} {c : ℕ → ℝ}
  (S : Clustering Ω a θ c)

/-- The set `K` of clusters whose limiting hyperplane meets `Ω`. -/
def active : Set (Fin S.L) := {k | (hyp (S.lim k) ∩ Ω).Nonempty}

/-- `v_{k,n}` -/
def v (k : Fin S.L) (n : ℕ) (x : E) : ℝ :=
  ∑ i ∈ S.C k, a (S.sub n) i * relu (z (S.θ' n i) x)

/-- `P_{k,n}`, (4.1) -/
def P (k : Fin S.L) (n : ℕ) : E × ℝ :=
  ∑ i ∈ S.C k, a (S.sub n) i • (S.θ' n i).toAff

/-- The networks along the subsequence. -/
def u_seq (_S : Clustering Ω a θ c) (n : ℕ) : E → ℝ :=
  network (a (_S.sub n)) (θ (_S.sub n)) (c (_S.sub n))

/-- On a compact set where `z_k ≠ 0`, the cluster is eventually exactly `P_{k,n}` or `0`.
This replaces the estimate near `H_k` used for (5.2), which is false. -/
lemma eventually_v_eq (k : Fin S.L) {D : Set E} (hD : IsCompact D)
    (hz : ∀ x ∈ D, z (S.lim k) x ≠ 0) :
    ∀ᶠ n in atTop, ∀ x ∈ D,
      S.v k n x = if 0 < z (S.lim k) x then aff (S.P k n) x else 0 := by
  sorry

/-- Proposition 3.1(i) -/
lemma eventually_v_eq_zero (hΩ : IsOpen Ω) {k : Fin S.L} (hk : k ∉ S.active)
    {D : Set E} (hD : IsCompact D) (hDΩ : D ⊆ Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ D, S.v k n x = 0 := by
  sorry

end Clustering

/-- Proposition 3.1 -/
theorem exists_clustering {N : ℕ} {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (a : ℕ → Fin N → ℝ) (θ : ℕ → Fin N → Param E) (c : ℕ → ℝ) :
    Nonempty (Clustering Ω a θ c) := by
  sorry

/-! ## 6. The affine function of a cluster (Section 4) -/

section
variable {N : ℕ} {Ω : Set E} {a : ℕ → Fin N → ℝ} {θ : ℕ → Fin N → Param E} {c : ℕ → ℝ}
  (S : Clustering Ω a θ c)

/-- A ball centred on `H_k` which misses every other limiting hyperplane. -/
lemma exists_isolating_ball (hΩ : IsOpen Ω) {k : Fin S.L} (hk : k ∈ S.active) :
    ∃ x₀ ∈ hyp (S.lim k), ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyp (S.lim j)) := by
  sorry

/-- (4.2), together with the convergence of `P_{k,n}`. -/
lemma local_representation {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    (hconv : TendstoL1Loc Ω S.u_seq u) (k : Fin S.L) (x₀ : E) (r : ℝ) (hr : 0 < r)
    (hx₀ : x₀ ∈ hyp (S.lim k)) (hB : closedBall x₀ r ⊆ Ω)
    (hiso : ∀ j ≠ k, Disjoint (closedBall x₀ r) (hyp (S.lim j))) :
    ∃ m q : E × ℝ, Tendsto (S.P k) atTop (𝓝 q) ∧
      u =ᵐ[volume.restrict (ball x₀ r)]
        fun x => aff m x + {x | 0 < z (S.lim k) x}.indicator (aff q) x := by
  sorry

/-- Proposition 4.1 -/
theorem tendsto_P (hΩ : IsOpen Ω) {u : E → ℝ} (hu : MemW11Loc Ω u)
    (hconv : TendstoL1Loc Ω S.u_seq u) {k : Fin S.L} (hk : k ∈ S.active) :
    ∃ A : ℝ, Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
  sorry

/-! ## 7. Passing to the limit (Section 5) -/

open Classical in
/-- The limit `∑_{k ∈ K} A_k σ(z_k) + ℓ` of (5.1). -/
def limitFun (A : Fin S.L → ℝ) (l : E × ℝ) (x : E) : ℝ :=
  (∑ k ∈ Finset.univ.filter (· ∈ S.active), A k * relu (z (S.lim k) x)) + aff l x

/-- Proposition 5.1. Repaired proof: take a closed ball `D ⊆ Ω` missing all `H_k`;
by `eventually_v_eq`, `ℓₙ = uₙ - ∑ v_{k,n}` converges in `L¹(D)`, so `ℓₙ → l` by Lemma 2.1.
The same limit identifies `u` on every such ball; these balls cover `Ω` up to a null set. -/
theorem limit_representation (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω) (hconv : TendstoL1Loc Ω S.u_seq u)
    (A : Fin S.L → ℝ)
    (hA : ∀ k ∈ S.active, Tendsto (S.P k) atTop (𝓝 (A k • (S.lim k).toAff))) :
    ∃ l : E × ℝ, Tendsto S.ℓ atTop (𝓝 l) ∧ u =ᵐ[volume.restrict Ω] limitFun S A l := by
  sorry

end

/-! ## 8. Counting neurons and the main theorem (proved from the statements above) -/

/-- At most `N` kinks, plus an affine function which is constant when there are exactly `N`,
form a network of width `N` on a bounded set. Uses (2.2). -/
lemma exists_network_of_kinks {ι : Type*} {N : ℕ} {Ω : Set E} (hΩb : Bornology.IsBounded Ω)
    (s : Finset ι) (hs : s.card ≤ N) (A : ι → ℝ) (θ : ι → Param E) (l : E × ℝ)
    (hfull : s.card = N → l.1 = 0) :
    ∃ (a : Fin N → ℝ) (θ' : Fin N → Param E) (c : ℝ),
      ∀ x ∈ Ω, network a θ' c x = (∑ k ∈ s, A k * relu (z (θ k) x)) + aff l x := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let θ₀ : Param E := (⟨e, by simpa using he⟩, 0)
  -- Pad a family indexed by a type of size `≤ N` with zero neurons.
  have pad : ∀ (β : Type _) [Fintype β], Fintype.card β ≤ N → ∀ (B : β → ℝ) (η : β → Param E),
      ∃ (a : Fin N → ℝ) (θ' : Fin N → Param E), ∀ x,
        ∑ i, a i * relu (z (θ' i) x) = ∑ b, B b * relu (z (η b) x) := by
    intro β _ hβ B η
    obtain ⟨f⟩ : Nonempty (β ↪ Fin N) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hβ)
    refine ⟨Function.extend f B 0, Function.extend f η (fun _ => θ₀), fun x => ?_⟩
    symm
    refine Fintype.sum_of_injective f f.injective _ _ (fun i hi => ?_) (fun b => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
    · rw [f.injective.extend_apply, f.injective.extend_apply]
  by_cases hl : l.1 = 0
  · obtain ⟨a, θ', h⟩ := pad s (by simpa using hs) (fun k => A k) (fun k => θ k)
    refine ⟨a, θ', l.2, fun x _ => ?_⟩
    have haff : aff l x = l.2 := by simp [aff, hl]
    rw [network, h x, haff, Finset.sum_coe_sort s (fun k => A k * relu (z (θ k) x))]
  · have hlt : s.card < N := lt_of_le_of_ne hs fun h => hl (hfull h)
    obtain ⟨ρ, hρ⟩ := hΩb.exists_norm_le
    let w : E := ‖l.1‖⁻¹ • l.1
    have hw : ‖w‖ = 1 := by simpa [w] using norm_smul_inv_norm (𝕜 := ℝ) hl
    let η₀ : Param E := (⟨w, by simpa using hw⟩, ρ)
    obtain ⟨a, θ', h⟩ := pad (Option s) (by simpa using hlt)
      (fun o => o.elim ‖l.1‖ (fun k => A k)) (fun o => o.elim η₀ (fun k => θ k))
    refine ⟨a, θ', l.2 - ‖l.1‖ * ρ, fun x hx => ?_⟩
    have hn : ‖l.1‖ ≠ 0 := norm_ne_zero_iff.mpr hl
    have hz : z η₀ x = ‖l.1‖⁻¹ * ⟪l.1, x⟫ + ρ := by
      simp [z, aff, Param.toAff, η₀, w, real_inner_smul_left]
    have hpos : 0 ≤ z η₀ x := by
      have h1 : |⟪w, x⟫| ≤ ρ := by
        refine (abs_real_inner_le_norm w x).trans ?_
        rw [hw, one_mul]; exact hρ x hx
      have h2 : z η₀ x = ⟪w, x⟫ + ρ := rfl
      rw [h2]; linarith [(abs_le.mp h1).1]
    have haff : ‖l.1‖ * relu (z η₀ x) + (l.2 - ‖l.1‖ * ρ) = aff l x := by
      rw [relu, max_eq_left hpos, hz, aff]; field_simp; ring
    rw [network, h x, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [Finset.sum_coe_sort s (fun k => A k * relu (z (θ k) x)), ← haff]
    ring

/-- Theorem 1.1, first statement. -/
theorem closed_L1loc {N : ℕ} {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsConnected Ω) (un : ℕ → E → ℝ) (hun : ∀ n, IsNet N Ω (un n))
    (u : E → ℝ) (hu : MemW11Loc Ω u) (hconv : TendstoL1Loc Ω un u) :
    IsNet N Ω u := by
  classical
  choose a θ c hrep using hun
  obtain ⟨S⟩ := exists_clustering hΩo hΩb hΩc a θ c
  have hconv' : TendstoL1Loc Ω S.u_seq u := by
    intro K hK hKc
    refine ((hconv K hK hKc).comp S.sub_strictMono.tendsto_atTop).congr fun n => ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK (hrep (S.sub n))] with x hx
    simp only [Clustering.u_seq, hx]
  have hA : ∀ k, ∃ A : ℝ, k ∈ S.active → Tendsto (S.P k) atTop (𝓝 (A • (S.lim k).toAff)) := by
    intro k
    by_cases hk : k ∈ S.active
    · obtain ⟨A, h⟩ := tendsto_P S hΩo hu hconv' hk
      exact ⟨A, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hA
  obtain ⟨l, hl, hlim⟩ := limit_representation S hΩo hΩc.nonempty hu.1 hconv' A hA
  set s := Finset.univ.filter (· ∈ S.active) with hs
  have hcard : s.card = S.active.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext k; simp [hs]
  -- the clusters are disjoint and non-empty, so there are at most `N` of them
  have hL : S.L ≤ N := by
    have h1 : ∑ k, (S.C k).card ≤ N := by
      rw [← Finset.card_biUnion fun j _ k _ h => S.C_disjoint h]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have h2 : ∑ _k : Fin S.L, 1 ≤ ∑ k, (S.C k).card :=
      Finset.sum_le_sum fun k _ => (S.C_nonempty k).card_pos
    simpa using h2.trans h1
  have hsN : s.card ≤ N := (Finset.card_le_univ s).trans (by simpa using hL)
  have hfull : s.card = N → l.1 = 0 := by
    intro h
    have h0 : ∀ n, (S.ℓ n).1 = 0 := S.const_of_full (hcard ▸ h)
    have h1 : Tendsto (fun n => (S.ℓ n).1) atTop (𝓝 l.1) := (continuous_fst.tendsto l).comp hl
    simp only [h0] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  obtain ⟨a', θ', c', h⟩ := exists_network_of_kinks hΩb s hsN A S.lim l hfull
  refine ⟨a', θ', c', ?_⟩
  filter_upwards [hlim, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
  rw [hx, h x hxΩ]
  rfl

/-! ## 9. Weak convergence (second statement of Theorem 1.1) -/

/-- Weak convergence in `W^{1,p}(Ω)` gives a uniform `W^{1,1}(B)` bound
(Banach–Steinhaus on `L^∞(B)`). -/
lemma bounded_W11_of_tendstoWeak {p q : ℝ≥0∞} [p.HolderConjugate q] {Ω : Set E}
    (hΩb : Bornology.IsBounded Ω) {un : ℕ → E → ℝ} {gn : ℕ → E → E} {u : E → ℝ} {g : E → E}
    (h : TendstoWeakW1p p q Ω un gn u g) {B : Set E} (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) :
    ∃ M : ℝ, ∀ n, (∫ x in B, |un n x|) + (∫ x in B, ‖gn n x‖) ≤ M := by
  sorry

/-- Uses `rellich_kondrachov_ball`, identification of the limit, and the subsequence principle. -/
lemma tendstoL1Loc_of_tendstoWeak {p q : ℝ≥0∞} [p.HolderConjugate q] {Ω : Set E}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {un : ℕ → E → ℝ} {gn : ℕ → E → E} {u : E → ℝ} {g : E → E}
    (h : TendstoWeakW1p p q Ω un gn u g) : TendstoL1Loc Ω un u := by
  sorry

lemma MemW1p.memW11Loc {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩb : Bornology.IsBounded Ω)
    {u : E → ℝ} {g : E → E} (h : MemW1p p Ω u g) : MemW11Loc Ω u := by
  sorry

/-- Theorem 1.1, "in particular": `1 ≤ p < ∞` weakly, and `p = ∞` weakly-∗. -/
theorem closed_weak_W1p {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 ≤ p) {N : ℕ} {Ω : Set E}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    {un : ℕ → E → ℝ} {gn : ℕ → E → E} {u : E → ℝ} {g : E → E}
    (hun : ∀ n, IsNet N Ω (un n)) (h : TendstoWeakW1p p q Ω un gn u g) :
    IsNet N Ω u :=
  closed_L1loc hΩo hΩb hΩc un hun u (h.mem_lim.memW11Loc hp hΩb)
    (tendstoL1Loc_of_tendstoWeak hΩo hΩb h)

/-! ## 10. Theorem 1.1 on `ℝ^d` -/

theorem theorem_1_1 {d N : ℕ} (hd : 1 ≤ d) (_hN : 1 ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (hun : ∀ n, IsNet N Ω (un n))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : MemW11Loc Ω u) (hconv : TendstoL1Loc Ω un u) :
    IsNet N Ω u := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact closed_L1loc hΩo hΩb hΩc un hun u hu hconv

/-! ## 11. Why (5.2) is false (fully proved)

`d = 1`, `N = 3`, one cluster with `θ_n = (1, 1/n), (1, 0), (1, -1/n)` and weights `n, -2n, n`.
Here `P_{1,n} = 0`, so `A_1 = 0`, but `v_{1,n}(0) = 1` for every `n`. -/

def hat (n : ℕ) (x : ℝ) : ℝ :=
  n * relu (x + 1 / n) + (-2 * n) * relu x + n * relu (x - 1 / n)

lemma hat_zero {n : ℕ} (hn : 0 < n) : hat n 0 = 1 := by
  have h : (0 : ℝ) < 1 / n := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [hat, relu, zero_add, zero_sub, max_self, mul_zero, add_zero]
  rw [max_eq_left h.le, max_eq_right (by linarith)]
  field_simp
  ring

lemma hat_eq_zero {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1 / (n : ℝ) ≤ |x|) : hat n x = 0 := by
  have h : (0 : ℝ) < 1 / n := by positivity
  rcases le_abs.mp hx with hx | hx
  · rw [hat, relu, relu, relu, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [hat, relu, relu, relu, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

lemma abs_hat_le_one {n : ℕ} (hn : 0 < n) (x : ℝ) : |hat n x| ≤ 1 := by
  have h : (0 : ℝ) < 1 / n := by positivity
  have h1 : (n : ℝ) * (1 / n) = 1 := by
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rcases le_or_gt (1 / (n : ℝ)) |x| with hx | hx
  · simp [hat_eq_zero hn hx]
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  have key : hat n x = 1 - n * |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [hat, relu, relu, relu, max_eq_left (by linarith), max_eq_left h0,
        max_eq_right (by linarith), abs_of_nonneg h0]
      linear_combination h1
    · rw [hat, relu, relu, relu, max_eq_left (by linarith), max_eq_right h0,
        max_eq_right (by linarith), abs_of_nonpos h0]
      linear_combination h1
  have h2 : (n : ℝ) * |x| ≤ 1 := h1 ▸ mul_le_mul_of_nonneg_left hx.le hn0
  have h3 : 0 ≤ (n : ℝ) * |x| := mul_nonneg hn0 (abs_nonneg x)
  rw [key, abs_le]; constructor <;> linarith

/-- The hypothesis of Theorem 1.1 holds: `hat n → 0` in `L¹(ℝ)`. -/
lemma tendsto_hat_L1 : Tendsto (fun n => ∫⁻ x, ‖hat n x‖ₑ) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop, ∫⁻ x, ‖hat n x‖ₑ ≤ ENNReal.ofReal (2 * (1 / n)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hle : ∀ x, ‖hat n x‖ₑ ≤ (Icc (-(1 / n : ℝ)) (1 / n)).indicator 1 x := by
      intro x
      by_cases hx : x ∈ Icc (-(1 / n : ℝ)) (1 / n)
      · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.mpr (abs_hat_le_one hn x)
      · rw [hat_eq_zero hn (le_of_lt (not_le.mp fun h => hx (abs_le.mp h)))]; simp
    refine (lintegral_mono hle).trans_eq ?_
    rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; ring_nf
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) hbound

/-- Yet `hat n` does not tend to `0` uniformly, contrary to (5.2). -/
lemma not_tendstoUniformlyOn_hat : ¬ TendstoUniformlyOn hat 0 atTop (Icc (-1) 1) := by
  intro h
  have h0 := h.tendsto_at (x := 0) (by norm_num)
  have h1 : Tendsto (fun n => hat n 0) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with n hn using (hat_zero hn).symm
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end ShallowReLU

#print axioms ShallowReLU.exists_network_of_kinks
#print axioms ShallowReLU.not_tendstoUniformlyOn_hat
#print axioms ShallowReLU.tendsto_hat_L1
#print axioms ShallowReLU.theorem_1_1
