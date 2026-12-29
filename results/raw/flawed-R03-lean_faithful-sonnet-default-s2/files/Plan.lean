import Mathlib
open MeasureTheory Set Metric Filter Topology
open scoped Classical ENNReal BigOperators RealInnerProductSpace

namespace ReluClosed

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- ReLU. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Parameters `θ = (w,b)` with `|w| = 1`. -/
abbrev Theta (d : ℕ) := {θ : E d × ℝ // ‖θ.1‖ = 1}

variable {d : ℕ}

/-- `z_θ(x) = w·x + b`. -/
noncomputable def z (θ : Theta d) (x : E d) : ℝ := ⟪θ.1.1, x⟫ + θ.1.2
/-- `-θ`. -/
def Theta.neg (θ : Theta d) : Theta d := ⟨(-θ.1.1, -θ.1.2), by simpa using θ.2⟩
/-- hyperplane `H_θ`. -/
def hyp (θ : Theta d) : Set (E d) := {x | z θ x = 0}

/-- Affine functions `x ↦ v·x + q`, as the pair `(v,q)`; the space `A ≅ ℝ^{d+1}`
(with its product topology: "convergence coefficientwise"). -/
abbrev Aff (d : ℕ) := E d × ℝ
noncomputable def Aff.eval (ℓ : Aff d) (x : E d) : ℝ := ⟪ℓ.1, x⟫ + ℓ.2
/-- `z_θ` as an element of `A`. -/
def Theta.toAff (θ : Theta d) : Aff d := θ.1

/-- Parameters of a one-hidden-layer network of width `N`, as in (1.1). -/
structure NetParams (d N : ℕ) where
  a : Fin N → ℝ
  θ : Fin N → Theta d
  c : ℝ

noncomputable def NetParams.eval {N} (p : NetParams d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (z (p.θ i) x) + p.c

/-- `NN_N(Ω)`: a.e. equal on `Ω` to a network of the form (1.1). -/
def IsNet (Ω : Set (E d)) (N : ℕ) (u : E d → ℝ) : Prop :=
  ∃ p : NetParams d N, u =ᵐ[volume.restrict Ω] p.eval

/-! ### Sobolev notions (not in Mathlib): via weak gradients -/

/-- `g` is a weak gradient of `u` on the open set `U`. -/
def HasWeakGrad (U : Set (E d)) (u : E d → ℝ) (g : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : E d, ∫ x in U, u x * fderiv ℝ φ x v = - ∫ x in U, ⟪g x, v⟫ * φ x

/-- `u ∈ W^{1,1}(U)`. -/
def InW11 (U : Set (E d)) (u : E d → ℝ) : Prop :=
  Integrable u (volume.restrict U) ∧
  ∃ g, Integrable g (volume.restrict U) ∧ HasWeakGrad U u g

/-- `u ∈ W^{1,1}_loc(Ω)`. -/
def InW11loc (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
  ∃ g, LocallyIntegrableOn g Ω volume ∧ HasWeakGrad Ω u g

/-- `u_n → u` in `L¹_loc(Ω)`. -/
def L1locConv (Ω : Set (E d)) (un : ℕ → E d → ℝ) (u : E d → ℝ) : Prop :=
  ∀ D : Set (E d), IsCompact D → D ⊆ Ω →
    Tendsto (fun n => ∫⁻ x in D, ‖un n x - u x‖ₑ) atTop (𝓝 0)

/-- Weak (`p<∞`) / weak-* (`p=∞`) convergence in `W^{1,p}(Ω)`, tested against `L^q`,
`q` the conjugate exponent (for `p = 1` this is weaker than true weak convergence,
which is all we need). Both `u_n` and weak gradients `g_n` converge. -/
def WeakW1pConv (Ω : Set (E d)) (p q : ℝ≥0∞) (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) : Prop :=
  (∀ n, MemLp (un n) p (volume.restrict Ω) ∧ MemLp (gn n) p (volume.restrict Ω) ∧
        HasWeakGrad Ω (un n) (gn n)) ∧
  MemLp u p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧ HasWeakGrad Ω u g ∧
  (∀ h : E d → ℝ, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, un n x * h x) atTop (𝓝 (∫ x in Ω, u x * h x))) ∧
  (∀ h : E d → E d, MemLp h q (volume.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, ⟪gn n x, h x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, h x⟫)))

/-! ### Standard results used as axioms -/

/-- Rellich–Kondrachov for `W^{1,1}` on a ball (plus uniform boundedness of weakly convergent
sequences): weak convergence of `u_n` and `∇u_n` (tested against `L^∞(B)`) in `W^{1,1}(B)`
implies strong `L¹(B)` convergence. -/
axiom rellich_W11_ball (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r)
    (un : ℕ → E d → ℝ) (gn : ℕ → E d → E d) (u : E d → ℝ) (g : E d → E d)
    (hn : ∀ n, Integrable (un n) (volume.restrict B) ∧ Integrable (gn n) (volume.restrict B) ∧
        HasWeakGrad B (un n) (gn n))
    (hu : Integrable u (volume.restrict B) ∧ Integrable g (volume.restrict B) ∧
        HasWeakGrad B u g)
    (h1 : ∀ h : E d → ℝ, MemLp h ∞ (volume.restrict B) →
      Tendsto (fun n => ∫ x in B, un n x * h x) atTop (𝓝 (∫ x in B, u x * h x)))
    (h2 : ∀ h : E d → E d, MemLp h ∞ (volume.restrict B) →
      Tendsto (fun n => ∫ x in B, ⟪gn n x, h x⟫) atTop (𝓝 (∫ x in B, ⟪g x, h x⟫))) :
    Tendsto (fun n => ∫⁻ x in B, ‖un n x - u x‖ₑ) atTop (𝓝 0)

-- Other standard facts used (all available in Mathlib, no axiom needed):
-- * Fubini / integration of a compactly supported C¹ function over a half-space (Lemma 2.2),
--   `integral_Ioi_of_hasDerivAt_of_tendsto`, `MeasureTheory.integral_prod`;
-- * dominated convergence `tendsto_integral_of_dominated_convergence`;
-- * a hyperplane has measure 0; two distinct hyperplanes meet in a set with empty interior
--   in each (affine algebra).

/-! ### Section 2 -/

/-- Lemma 2.1. -/
theorem affine_L1_limit (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → Aff d) (g : E d → ℝ) (hg : Integrable g (volume.restrict K))
    (h : Tendsto (fun n => ∫⁻ x in K, ‖(ℓ n).eval x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ ℓ₀ : Aff d, Tendsto ℓ atTop (𝓝 ℓ₀) ∧ g =ᵐ[volume.restrict K] ℓ₀.eval := by
  sorry

/-- Lemma 2.2. -/
theorem lemma_2_2 (B : Set (E d)) (hB : ∃ x r, B = Metric.ball x r) (θ : Theta d)
    (hne : (hyp θ ∩ B).Nonempty) (q : Aff d)
    (hq : InW11 B (Set.indicator {x | 0 < z θ x} q.eval)) :
    ∃ A : ℝ, q = A • θ.toAff := by
  sorry

/-- (2.2): an affine function on bounded `Ω` costs at most one neuron
(`ρ = sup_Ω |x|`); in particular it is a network with `N ≥ 1` neurons. -/
theorem affine_is_net (Ω : Set (E d)) (hΩ : Bornology.IsBounded Ω) (N : ℕ) (hN : 1 ≤ N)
    (ℓ : Aff d) : ∃ p : NetParams d N, ∀ x ∈ Ω, ℓ.eval x = p.eval x := by
  sorry

/-! ### Section 3 -/

section sec3
variable {N : ℕ} (Ω : Set (E d)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
  (hΩc : IsConnected Ω) (p : ℕ → NetParams d N)

/-- Output of Proposition 3.1.  `κ i = some k` means neuron `i ∈ C_k`, `κ i = none` means
the neuron was absorbed into `ℓ_n`; `s i` records whether `θ_{i,n}` was replaced by `-θ_{i,n}`
(the sign is independent of `n`). `φ` is the subsequence. -/
structure Cluster (L : ℕ) where
  φ : ℕ → ℕ
  φ_mono : StrictMono φ
  κ : Fin N → Option (Fin L)
  s : Fin N → Bool
  θk : Fin L → Theta d
  ℓ : ℕ → Aff d

/-- the (sign-corrected) parameter `θ_{i,n}` after the replacement. -/
def Cluster.θ' {L} (C : Cluster (N := N) (d := d) L) (p : ℕ → NetParams d N) (i : Fin N) (n : ℕ) :
    Theta d := if C.s i then (p (C.φ n)).θ i |>.neg else (p (C.φ n)).θ i

/-- `v_{k,n}`. -/
noncomputable def Cluster.v {L} (C : Cluster (N := N) (d := d) L) (p : ℕ → NetParams d N)
    (k : Fin L) (n : ℕ) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k),
    (p (C.φ n)).a i * relu (z (C.θ' p i n) x)

/-- `K = {k : H_{θ(k)} ∩ Ω ≠ ∅}`. -/
def Cluster.K {L} (C : Cluster (N := N) (d := d) L) (Ω : Set (E d)) : Set (Fin L) :=
  {k | (hyp (C.θk k) ∩ Ω).Nonempty}

/-- `P_{k,n} = Σ_{i∈C_k} a_{i,n} z_{i,n} ∈ A`  (4.1). -/
noncomputable def Cluster.P {L} (C : Cluster (N := N) (d := d) L) (p : ℕ → NetParams d N)
    (k : Fin L) (n : ℕ) : Aff d :=
  ∑ i ∈ Finset.univ.filter (fun i => C.κ i = some k), (p (C.φ n)).a i • (C.θ' p i n).toAff

/-- Proposition 3.1. -/
theorem prop_3_1 :
    ∃ (L : ℕ) (C : Cluster (N := N) (d := d) L), L ≤ N ∧
      -- every cluster is non-empty, hyperplanes pairwise different
      (∀ k, ∃ i, C.κ i = some k) ∧
      (∀ k k', k ≠ k' → C.θk k ≠ C.θk k' ∧ C.θk k ≠ (C.θk k').neg) ∧
      -- decomposition (3.2)
      (∀ n, ∀ x ∈ Ω, (p (C.φ n)).eval x = ∑ k, C.v p k n x + (C.ℓ n).eval x) ∧
      -- convergence of parameters
      (∀ i k, C.κ i = some k → Tendsto (fun n => C.θ' p i n) atTop (𝓝 (C.θk k))) ∧
      -- sign normalisation for hyperplanes missing Ω
      (∀ k, k ∉ C.K Ω → ∀ x ∈ Ω, z (C.θk k) x < 0) ∧
      -- (i)
      (∀ k, k ∉ C.K Ω → ∀ D, IsCompact D → D ⊆ Ω →
          ∀ᶠ n in atTop, ∀ x ∈ D, C.v p k n x = 0) ∧
      -- (ii)
      (Set.ncard (C.K Ω) = N → ∀ n, (C.ℓ n).1 = 0) := by
  /- Plan: (a) pass to a subsequence so that for each i, `H_{i,n} ∩ Ω ≠ ∅` for all n or for none
     (pigeonhole / `Filter.Frequently`/ finite product of `Bool`s; Ramsey-free: iterate over `Fin N`).
     (b) In the second case use `IsPreconnected.eq_of_sq_eq`-style: connected `Ω`, continuous
     `z_{i,n}` with no zero has constant sign (`IsPreconnected.constant`/IVT `intermediate_value`)
     so neuron is affine on Ω → absorbed into ℓ_n.
     (c) For the rest, `|b| ≤ ρ`, so `θ_{i,n}` lies in the compact `sphere × [-ρ,ρ]`;
     extract convergent subsequence (`IsCompact.tendsto_subseq`, iterated over `Fin N`).
     (d) Equivalence classes of `θ_i = ±θ_j`; sign changes via (2.1) [`relu_neg_add`].
     (e) (i): uniform convergence on `D` + `max_D z_k < 0` (compactness, `IsCompact.exists_isMaxOn`).
     (f) (ii): counting: `ncard K = N` ⇒ N classes ⇒ singletons, no sign change, no absorbed. -/
  sorry

end sec3

/-! ### Section 4 -/

section sec4
variable {N L : ℕ} {Ω : Set (E d)} (p : ℕ → NetParams d N) (C : Cluster (N := N) (d := d) L)
  (u : E d → ℝ)

/-- Hypotheses collected from Proposition 3.1 and Theorem 1.1 used in §4–§5. -/
structure Setting (Ω : Set (E d)) (p : ℕ → NetParams d N) (C : Cluster (N := N) (d := d) L)
    (u : E d → ℝ) : Prop where
  open_ : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  conn : IsConnected Ω
  decomp : ∀ n, ∀ x ∈ Ω, (p (C.φ n)).eval x = ∑ k, C.v p k n x + (C.ℓ n).eval x
  conv : ∀ i k, C.κ i = some k → Tendsto (fun n => C.θ' p i n) atTop (𝓝 (C.θk k))
  distinct : ∀ k k', k ≠ k' → C.θk k ≠ C.θk k' ∧ C.θk k ≠ (C.θk k').neg
  neg : ∀ k, k ∉ C.K Ω → ∀ x ∈ Ω, z (C.θk k) x < 0
  vanish : ∀ k, k ∉ C.K Ω → ∀ D, IsCompact D → D ⊆ Ω → ∀ᶠ n in atTop, ∀ x ∈ D, C.v p k n x = 0
  L1 : L1locConv Ω (fun n => (p (C.φ n)).eval) u
  sob : InW11loc Ω u

/-- Proposition 4.1. -/
theorem prop_4_1 (h : Setting Ω p C u) (k : Fin L) (hk : k ∈ C.K Ω) :
    ∃ A : ℝ, Tendsto (fun n => C.P p k n) atTop (𝓝 (A • (C.θk k).toAff)) := by
  /- Plan: pick x₀ ∈ H_k ∩ Ω on no other H_j (the H_j ∩ H_k are proper affine subspaces of H_k,
     a finite union of nowhere-dense sets can't cover the relatively open nonempty `H_k ∩ Ω`);
     ball B ⊂ Ω around x₀ missing H_j (j≠k); on B, `u_n = v_{k,n} + m_n`;
     on `B⁻` compact K: `u_n = m_n`, Lemma 2.1 ⇒ `m_n → m`; on `B⁺`: `P_{k,n} = u_n - m_n`
     ⇒ `P_{k,n} → q`; hence `u = m + q 1_{z_k>0}` a.e. on B; `u ∈ W^{1,1}(B)`, so is
     `q 1_{z_k>0}` (difference of W^{1,1} functions: weak gradient is linear); Lemma 2.2. -/
  sorry

end sec4

/-! ### Section 5 -/

section sec5
variable {N L : ℕ} {Ω : Set (E d)} {p : ℕ → NetParams d N} {C : Cluster (N := N) (d := d) L}
  {u : E d → ℝ}

/-- (5.2): uniform convergence of `v_{k,n}` on compact `D ⊆ Ω`. -/
theorem cluster_unif_conv (h : Setting Ω p C u) (k : Fin L) (hk : k ∈ C.K Ω) (A : ℝ)
    (hA : Tendsto (fun n => C.P p k n) atTop (𝓝 (A • (C.θk k).toAff)))
    (D : Set (E d)) (hD : IsCompact D) (hDΩ : D ⊆ Ω) :
    TendstoUniformlyOn (fun n x => C.v p k n x) (fun x => A * relu (z (C.θk k) x)) atTop D := by
  /- Plan: compact `D' ⊆ Ω` ⊇ nbhd of D (`exists_compact_between`); δ_n → 0 with
     |z_{i,n} - z_k| ≤ δ_n on D'; ε_n = sup_{D'}|P_{k,n} - A z_k|.
     Where |z_k| > δ_n all z_{i,n} have the sign of z_k ⇒ v = P or 0.
     Where |z_k| ≤ δ_n: compare with x^± = x ± 3δ_n w, monotonicity of each neuron along the segment
     (w_{i,n}·w → 1 > 0), get |v - A σ(z_k)| ≤ ε_n + 8|A| δ_n. -/
  sorry

/-- Proposition 5.1. -/
theorem prop_5_1 (h : Setting Ω p C u) (A : Fin L → ℝ)
    (hA : ∀ k ∈ C.K Ω, Tendsto (fun n => C.P p k n) atTop (𝓝 (A k • (C.θk k).toAff))) :
    ∃ ℓ : Aff d, Tendsto C.ℓ atTop (𝓝 ℓ) ∧
      u =ᵐ[volume.restrict Ω]
        fun x => ∑ k ∈ Finset.univ.filter (fun k => k ∈ C.K Ω), A k * relu (z (C.θk k) x) + ℓ.eval x := by
  /- Plan: for compact D with nonempty interior: ℓ_n = u_n - Σ v_{k,n} → u - Σ A_k σ(z_k) in L¹(D)
     (uses (5.2) + `vanish`); Lemma 2.1 gives ℓ; independence of D by uniqueness of limit
     (two D's: take union / a ball inside both, `Ω` open); `Ω` is a countable union of such D
     (`IsOpen.exists_iUnion_isClosed`/ `compactCovering`, with interiors nonempty after
     enlarging by balls), hence a.e. on Ω (`ae_restrict_iUnion_iff`). -/
  sorry

end sec5

/-! ### Theorem 1.1 -/

theorem theorem_1_1_first {N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (un : ℕ → E d → ℝ) (hun : ∀ n, IsNet Ω N (un n)) (u : E d → ℝ)
    (hL1 : L1locConv Ω un u) (hu : InW11loc Ω u) : IsNet Ω N u := by
  /- Plan: choose parameters p n with `un n =ᵐ (p n).eval` (a.e. on Ω; L¹loc convergence is
     unaffected by a.e. modification, and the decomposition (3.2) can be taken to hold on Ω
     for the representatives). Prop 3.1 ⇒ (L, C); `Setting`; Prop 4.1 gives A_k for k ∈ K;
     Prop 5.1 gives (5.1) `u = Σ_{k∈K} A_k σ(z_k) + ℓ`.
     Case |K| ≤ N-1: absorb `ℓ` using `affine_is_net` into one extra neuron
     (or `ℓ.1 = 0` constant) — total ≤ N neurons, pad with `a = 0`.
     Case |K| = N: `ℓ_n` constant by 3.1(ii), so `ℓ.1 = 0` as limit; N neurons.
     Padding: `Fin K.card ↪ Fin N`, `Finset.sum_subset`/`Fintype.sum_equiv`. -/
  sorry

/-- Theorem 1.1, second statement (`1 ≤ p ≤ ∞`, `q` conjugate exponent). -/
theorem theorem_1_1_weak {N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω) (p q : ℝ≥0∞) (hpq : p.HolderConjugate q)
    (un : ℕ → E d → ℝ) (hun : ∀ n, IsNet Ω N (un n)) (gn : ℕ → E d → E d)
    (u : E d → ℝ) (g : E d → E d) (hw : WeakW1pConv Ω p q un gn u g) : IsNet Ω N u := by
  /- Plan: for a ball `B` with `closure B ⊆ Ω`: restrict test functions (`L^q(B) ⊇ L^∞(B)` as
     `B` has finite measure) ⇒ hypotheses of `rellich_W11_ball`; `MemLp p ⇒ Integrable` on finite
     measure sets (`MemLp.integrable`), weak gradients restrict to `B` (test functions supported in B);
     get `un → u` in `L¹(B)`; cover compact `D ⊆ Ω` by finitely many balls
     (`IsCompact.elim_finite_subcover`) ⇒ `L1locConv`; `u ∈ W^{1,p} ⊂ W^{1,1}_loc`
     (`MemLp.locallyIntegrable`); apply `theorem_1_1_first`. -/
  sorry

/-! ### Consequences (Section 6) -/

/-- Corollary 6.2. -/
theorem corollary_6_2 {N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsConnected Ω)
    (φ : E d → ℝ) (hφpos : ∀ x ∈ Ω, 0 < φ x) (hφ : LocallyLipschitzOn Ω φ)  -- Mathlib name may differ
    (un : ℕ → E d → ℝ) (hun : ∀ n, ∃ v, IsNet Ω N v ∧ un n =ᵐ[volume.restrict Ω] φ * v)
    (u : E d → ℝ) (hL1 : L1locConv Ω un u) (hu : InW11loc Ω u) :
    ∃ v, IsNet Ω N v ∧ u =ᵐ[volume.restrict Ω] φ * v := by
  /- Plan: v_n = u_n/φ → u/φ in L¹loc (1/φ bounded on compacts); `u/φ ∈ W^{1,1}_loc`
     (product rule for weak gradients with the locally Lipschitz `1/φ`; needs a small lemma);
     apply `theorem_1_1_first`. -/
  sorry

end ReluClosed
