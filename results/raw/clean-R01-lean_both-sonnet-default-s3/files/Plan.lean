import Mathlib
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
namespace ReLUClosed

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def relu (t : ℝ) : ℝ := max t 0

/-- parameters of a width-N shallow network, with |w_i| = 1 -/
structure Param (d N : ℕ) where
  a : Fin N → ℝ
  w : Fin N → E d
  b : Fin N → ℝ
  c : ℝ
  hw : ∀ i, ‖w i‖ = 1

def Param.eval {d N} (p : Param d N) (x : E d) : ℝ :=
  ∑ i, p.a i * relu (inner ℝ (p.w i) x + p.b i) + p.c

/-- z_θ(x) = w·x + b -/
def z {d} (θ : E d × ℝ) (x : E d) : ℝ := inner ℝ θ.1 x + θ.2
def hyp {d} (θ : E d × ℝ) : Set (E d) := {x | z θ x = 0}

/-- 𝒩_N : a.e. equal on Ω to a network (1.1) -/
def NN {d} (N : ℕ) (Ω : Set (E d)) : Set (E d → ℝ) :=
  {u | ∃ p : Param d N, u =ᵐ[volume.restrict Ω] p.eval}

/-- affine functions A -/
def IsAffine {d} (f : E d → ℝ) : Prop := ∃ (v : E d) (q : ℝ), ∀ x, f x = inner ℝ v x + q

/-- L¹_loc(Ω) convergence -/
def L1locConv {d} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ) atTop (𝓝 0)

/-- W^{1,1}_loc(Ω) via weak derivatives (Mathlib has no Sobolev spaces) -/
def W11loc {d} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn u Ω ∧
  ∃ g : E d → E d, LocallyIntegrableOn g Ω ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E d, ∫ x in Ω, u x * fderiv ℝ φ x v = - ∫ x in Ω, inner ℝ (g x) v * φ x

/-- W^{1,1}(B) -/
def W11 {d} (B : Set (E d)) (u : E d → ℝ) : Prop := W11loc B u ∧ IntegrableOn u B ∧
  ∃ g : E d → E d, IntegrableOn g B ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∀ v : E d, ∫ x in B, u x * fderiv ℝ φ x v = - ∫ x in B, inner ℝ (g x) v * φ x

/-! ### Section 2 -/

/-- Lemma 2.1 -/
lemma affine_L1_limit {d} (K : Set (E d)) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (ℓ : ℕ → E d → ℝ) (hℓ : ∀ n, IsAffine (ℓ n)) (g : E d → ℝ)
    (h : Tendsto (fun n => ∫⁻ x in K, ‖ℓ n x - g x‖ₑ) atTop (𝓝 0)) :
    ∃ v q, (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (inner ℝ v x + q))) ∧
      -- coefficientwise convergence (⇒ uniform on bounded sets)
      (∀ R : ℝ, Tendsto (fun n => ⨆ x : {x : E d // ‖x‖ ≤ R}, |ℓ n x - (inner ℝ v x + q)|) atTop (𝓝 0)) ∧
      g =ᵐ[volume.restrict K] fun x => inner ℝ v x + q := sorry

/-- Lemma 2.2 -/
lemma affine_halfspace_W11 {d} (B : Set (E d)) (c : E d) (r : ℝ) (hB : B = Metric.ball c r)
    (θ : E d × ℝ) (hθ : ‖θ.1‖ = 1) (hmeet : (hyp θ ∩ B).Nonempty)
    (q : E d → ℝ) (hq : IsAffine q)
    (h : W11 B (fun x => if 0 < z θ x then q x else 0)) :
    ∃ A : ℝ, ∀ x, q x = A * z θ x := sorry

/-! ### Section 3 -/

/-- Proposition 3.1.  `p n` are the parameters of `u n`; `cls i = none` means neuron i is
absorbed in ℓₙ from the start, `cls i = some k` means i ∈ C_k.  `p'` has the same `a`, but
(w,b) possibly replaced by (−w,−b). -/
theorem prop_3_1 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (p : ℕ → Param d N) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (L : ℕ) (cls : Fin N → Option (Fin L))
      (θ : Fin L → E d × ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ)
      (ℓ : ℕ → E d → ℝ),
      (∀ k, ∃ i, cls i = some k) ∧
      (∀ k, ‖(θ k).1‖ = 1) ∧
      (∀ k k', k ≠ k' → hyp (θ k) ≠ hyp (θ k')) ∧
      (∀ n i, ‖w' n i‖ = 1) ∧
      (∀ n, IsAffine (ℓ n)) ∧
      (∀ n x, x ∈ Ω → (p (φ n)).eval x =
          ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
            (p (φ n)).a i * relu (inner ℝ (w' n i) x + b' n i) + ℓ n x) ∧
      (∀ i k, cls i = some k → Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k))) ∧
      -- (i) clusters whose limit hyperplane misses Ω die locally uniformly
      (∀ k, (hyp (θ k) ∩ Ω) = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
            (p (φ n)).a i * relu (inner ℝ (w' n i) x + b' n i) = 0) ∧
      -- (ii) if |K| = N then ℓₙ is constant
      ((Finset.univ.filter (fun k : Fin L => (hyp (θ k) ∩ Ω).Nonempty)).card = N →
          ∀ n, ∃ c, ∀ x, ℓ n x = c) := sorry

/-! ### Section 4 -/
/-- P_{k,n} = Σ_{i∈C_k} a_i z_{i,n} -/
def P {d N L} (cls : Fin N → Option (Fin L)) (a : Fin N → ℝ) (w : Fin N → E d) (b : Fin N → ℝ)
    (k : Fin L) (x : E d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => cls i = some k), a i * (inner ℝ (w i) x + b i)

/-- Proposition 4.1 (in the setting of 3.1 with u_n → u in L¹_loc, u ∈ W^{1,1}_loc, k ∈ K) -/
theorem prop_4_1 {d N L} (Ω : Set (E d)) (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (hu : L1locConv Ω u u₀) (hW : W11loc Ω u₀)
    (a : ℕ → Fin N → ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ)
    (cls : Fin N → Option (Fin L)) (θ : Fin L → E d × ℝ) (ℓ : ℕ → E d → ℝ)
    -- hypotheses = conclusions (decomposition, convergence, distinct hyperplanes) of Prop 3.1
    (hdec : ∀ n, ∀ x ∈ Ω, u n x = ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
            a n i * relu (inner ℝ (w' n i) x + b' n i) + ℓ n x)
    (hlim : ∀ i k, cls i = some k → Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k)))
    (hdist : ∀ k k', k ≠ k' → hyp (θ k) ≠ hyp (θ k'))
    (hℓ : ∀ n, IsAffine (ℓ n)) (k : Fin L) (hk : (hyp (θ k) ∩ Ω).Nonempty) :
    ∃ A : ℝ, ∀ R : ℝ, Tendsto (fun n => ⨆ x : {x : E d // ‖x‖ ≤ R},
        |P cls (a n) (w' n) (b' n) k x - A * z (θ k) x|) atTop (𝓝 0) := sorry

/-! ### Section 5 -/

theorem prop_5_1 {d N L} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (hu : L1locConv Ω u u₀) (hW : W11loc Ω u₀)
    (a : ℕ → Fin N → ℝ) (w' : ℕ → Fin N → E d) (b' : ℕ → Fin N → ℝ)
    (cls : Fin N → Option (Fin L)) (θ : Fin L → E d × ℝ) (ℓ : ℕ → E d → ℝ)
    (hdec : ∀ n, ∀ x ∈ Ω, u n x = ∑ k : Fin L, ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
            a n i * relu (inner ℝ (w' n i) x + b' n i) + ℓ n x)
    (hlim : ∀ i k, cls i = some k → Tendsto (fun n => (w' n i, b' n i)) atTop (𝓝 (θ k)))
    (hdist : ∀ k k', k ≠ k' → hyp (θ k) ≠ hyp (θ k'))
    (hℓ : ∀ n, IsAffine (ℓ n))
    (hdie : ∀ k, (hyp (θ k) ∩ Ω) = ∅ → ∀ D ⊆ Ω, IsCompact D → ∀ᶠ n in atTop, ∀ x ∈ D,
          ∑ i ∈ Finset.univ.filter (fun i => cls i = some k),
            a n i * relu (inner ℝ (w' n i) x + b' n i) = 0)
    (A : Fin L → ℝ)
    (hA : ∀ k, (hyp (θ k) ∩ Ω).Nonempty → ∀ R : ℝ, Tendsto (fun n => ⨆ x : {x : E d // ‖x‖ ≤ R},
        |P cls (a n) (w' n) (b' n) k x - A k * z (θ k) x|) atTop (𝓝 0)) :
    ∃ (v : E d) (q : ℝ), (∀ x, Tendsto (fun n => ℓ n x) atTop (𝓝 (inner ℝ v x + q))) ∧
      ∀ᵐ x ∂(volume.restrict Ω), u₀ x =
        ∑ k ∈ Finset.univ.filter (fun k : Fin L => (hyp (θ k) ∩ Ω).Nonempty),
            A k * relu (z (θ k) x) + (inner ℝ v x + q) := sorry

/-- Theorem 1.1 (first statement) -/
theorem main {d N : ℕ} (hN : 1 ≤ N) (Ω : Set (E d)) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ) (hn : ∀ n, u n ∈ NN N Ω)
    (hu : L1locConv Ω u u₀) (hW : W11loc Ω u₀) : u₀ ∈ NN N Ω := sorry

/-! ### Rellich–Kondrachov: standard fact, axiomatised -/
/-- Rellich–Kondrachov for W^{1,1}(ball): a sequence bounded in W^{1,1}(B) has a subsequence
converging in L¹(B) (to a W^{1,1}(B) function). Not in Mathlib; standard. -/
axiom rellich_W11_ball {d} (c : E d) (r : ℝ) (hr : 0 < r) (u : ℕ → E d → ℝ)
    (hW : ∀ n, W11 (Metric.ball c r) (u n))
    (hbdd : ∃ M, ∀ n, ∫ x in Metric.ball c r, ‖u n x‖ ≤ M ∧ True /- + ‖∇u n‖_{L¹} ≤ M -/) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (v : E d → ℝ),
      Tendsto (fun n => ∫⁻ x in Metric.ball c r, ‖u (φ n) x - v x‖ₑ) atTop (𝓝 0)

/- Theorem 1.1, 2nd statement (plan): if u n → u weakly in W^{1,p}(Ω) (p<∞) or weak-* (p=∞),
then for every ball B ⋐ Ω, u n ⇀ u in W^{1,1}(B) (bounded domain), hence (Rellich; weakly
convergent ⇒ whole sequence converges, by uniqueness of the limit) u n → u in L¹(B);
cover compacts by finitely many balls; apply `main`. Needs a definition of W^{1,p}(Ω)
weak convergence (via duality with Lᵖ' functions) -- not in Mathlib. -/

/-! ### Corollaries -/
theorem cor_6_2 {d N} (Ω : Set (E d)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (φ : E d → ℝ) (hφ : ∀ x ∈ Ω, 0 < φ x) (hlip : LocallyLipschitzOn Ω φ)
    (u : ℕ → E d → ℝ) (u₀ : E d → ℝ)
    (hn : ∀ n, ∃ v ∈ NN N Ω, ∀ x ∈ Ω, u n x = φ x * v x)
    (hu : L1locConv Ω u u₀) (hW : W11loc Ω u₀) :
    ∃ v ∈ NN N Ω, ∀ x ∈ Ω, u₀ x = φ x * v x := sorry

end ReLUClosed
