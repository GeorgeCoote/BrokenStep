import Mathlib
open scoped ENNReal ComplexConjugate InnerProductSpace
open Complex

noncomputable section
namespace NormalDilation

/-! ## 0. Basic notions -/

section Defs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `‖X‖₂²` in `[0,∞]`: sup over finite orthonormal families of `∑ ‖X e‖²`
(equals `∞` iff `X ∉ S₂`). -/
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (s : Finset E) (_ : Orthonormal ℂ (fun x : s => (x : E))), ∑ x ∈ s, ENNReal.ofReal (‖X x‖ ^ 2)

/-- `‖X‖₁ ∈ [0,∞]`: sup over finite orthonormal families `e_i`, `f_i` of `∑ |⟪X e_i, f_i⟫|`. -/
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ENNReal.ofReal ‖⟪f i, X (e i)⟫_ℂ‖

def IsHS (X : E →L[ℂ] F) : Prop := hsSq X < ∞
def IsTraceClass (X : E →L[ℂ] F) : Prop := traceNorm X < ∞

end Defs

/-- `T ⊕ S` on `H ⊕ K` (with the Hilbert-space structure `WithLp 2 (H × K)`). -/
def dsum {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H →L[ℂ] H) (S : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  sorry -- conjugate `T.prodMap S` by `WithLp.prodContinuousLinearEquiv`-type equivalence

/-- Finite Parseval frame in a finite-dimensional space. -/
def IsParseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (ψ : Fin n → H) : Prop :=
  ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- The frame error `d(A,B)` (1.2). -/
def frameError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧
    r = ∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)}

/-- (1.3) -/
theorem frameError_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (l : ℝ) :
    frameError ((l : ℂ) • A) ((l : ℂ) • B) = l ^ 2 * frameError A B := sorry
  -- proof: scale frames/labels by `l` (case `l = 0` separately: `d(0,0)=0`, orthonormal basis, labels 0)

theorem frameError_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : 0 ≤ frameError A B := sorry   -- `Real.sInf_nonneg`

/-- nonempty set: an orthonormal basis is a Parseval frame; needed for `csInf` lemmas. -/
theorem exists_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : ∃ (n : ℕ) (ψ : Fin n → H), IsParseval ψ := sorry

/-! ## 2. Frame errors and intertwiners -/

section Sec2
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 2.1 (i). -/
theorem lemma_2_1_i (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →ₗᵢ[ℂ] K) (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (hCD : Commute C D) :
    ENNReal.ofReal (frameError A B) ≤
      hsSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A) +
      hsSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B) := sorry
  -- Proof: (1) spectral projections case: `C = ∑ x_k E_k`, `D = ∑ y_k E_k`, frame `J* v_{k,l}`;
  -- (2) general case: joint spectral measure, partition into small boxes, δ → 0.
  -- Mathlib has no joint spectral measure for commuting pairs: use instead that
  -- `C + iD` is normal and approximate by `cfc`/ finite spectral decomposition (see §7 notes).

/-- Lemma 2.1 (ii): the isometry attached to a frame. -/
def frameIso {n : ℕ} (ψ : Fin n → H) (hψ : IsParseval ψ) : H →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  sorry -- `u ↦ (⟪u, ψ ν⟫)_ν`; isometry is `hψ`

theorem lemma_2_1_ii {n : ℕ} (A B : H →L[ℂ] H) (ψ : Fin n → H) (hψ : IsParseval ψ) (x y : Fin n → ℝ) :
    let J := (frameIso ψ hψ).toContinuousLinearMap
    let C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.diagonal fun ν => (x ν : ℂ))
    let D : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.diagonal fun ν => (y ν : ℂ))
    IsSelfAdjoint A → IsSelfAdjoint B →
    hsSq (C ∘L J - J ∘L A) + hsSq (D ∘L J - J ∘L B) =
      ENNReal.ofReal (∑ ν, (‖(A - (x ν : ℂ) • 1) (ψ ν)‖ ^ 2 + ‖(B - (y ν : ℂ) • 1) (ψ ν)‖ ^ 2)) := sorry

end Sec2

/-! ## 3. Block diagonal operators and Theorem 1.1(a) -/

section Sec3
variable {H : ℕ → Type} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

/-- `T` on `ℓ²-⨁ Hⱼ` is the block-diagonal operator with blocks `Rⱼ`. -/
def IsBlockDiag (R : ∀ j, H j →L[ℂ] H j) (T : lp H 2 →L[ℂ] lp H 2) : Prop :=
  ∀ j (x : H j), T (lp.single 2 j x) = lp.single 2 j (R j x)

/-- Existence of the block operator when `sup ‖Rⱼ‖ < ∞` (needed in (b)). -/
theorem exists_blockDiag (R : ∀ j, H j →L[ℂ] H j) (hR : ∃ c, ∀ j, ‖R j‖ ≤ c) :
    ∃ T : lp H 2 →L[ℂ] lp H 2, IsBlockDiag R T ∧ ‖T‖ ≤ sSup (Set.range fun j => ‖R j‖) := sorry
  -- define `(T x) j = R j (x j)`, check it is in `lp`, use `lp.of_norm_le`/`mem_lp_of_...`

variable (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j)) (hB : ∀ j, IsSelfAdjoint (B j))
  (T : lp H 2 →L[ℂ] lp H 2)
  (hT : IsBlockDiag (fun j => (A j) + Complex.I • (B j)) T)

/-- `ℓ²`-isometric inclusion of a block (`J_j`). -/
def blockIncl (j : ℕ) : H j →ₗᵢ[ℂ] lp H 2 := sorry

include hA hB hT in
/-- **Theorem 1.1(a), lower bound**. -/
theorem thm_a_lower (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)) (hM : IsStarNormal M) :
    ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (dsum T S - M) := sorry
  -- `C = Re M, D = Im M` commute; apply `lemma_2_1_i` to `J_j`; ranges of `J_j` orthogonal ⇒
  -- `∑ⱼ ‖X Jⱼ‖₂² ≤ ‖X‖₂²` (lemma `hsSq_sum_comp_le`).

/-- ‖X J_j‖₂² summed over orthogonal isometries is ≤ ‖X‖₂². -/
theorem hsSq_sum_comp_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (J : ∀ i, G i →ₗᵢ[ℂ] E) (hJ : ∀ i k, i ≠ k → ∀ x y, ⟪J i x, J k y⟫_ℂ = 0) (X : E →L[ℂ] F) :
    ∑' i, hsSq (X ∘L (J i).toContinuousLinearMap) ≤ hsSq X := sorry

include hA hB hT in
/-- **Theorem 1.1(a), upper bound** (with the extra properties). -/
theorem thm_a_upper (hsum : ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
      IsStarNormal M ∧
      hsSq (dsum T S - M) ≤ 2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ ∧
      IsTraceClass (⁅star S, S⁆) ∧
      (IsCompactOperator T → IsCompactOperator S ∧ IsCompactOperator M) := sorry
  -- Steps: choose near-optimal frames (3.1); `Cⱼ, Dⱼ` diagonal; norm bound (3.2);
  -- `M₀ = C + iD` normal bounded on `⨁ ℂ^{nⱼ}`; `J = ⨁ Jⱼ`; `F = CJ − JA`, `G = DJ − JB`;
  -- `Q = 1 − JJ*`, `K = ran Q`, `S = Q M₀|_K`, `W(u,v)=Ju+v` unitary, `M = W* M₀ W`;
  -- block matrix (3.4); parallelogram law; commutator `[S*,S]` from lower-right corner of `M₀*M₀=M₀M₀*`;
  -- compactness from `‖Cⱼ + iDⱼ‖ → 0`.

/-- **Theorem 1.1(a)** packaged. -/
theorem thm_a :
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)), IsStarNormal M →
        ∑' j, ENNReal.ofReal (frameError (A j) (B j)) ≤ hsSq (dsum T S - M)) ∧
    ((∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞) →
      ∀ δ > 0, ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
        IsStarNormal M ∧ hsSq (dsum T S - M) ≤
          2 * ∑' j, ENNReal.ofReal (frameError (A j) (B j)) + ENNReal.ofReal δ) := sorry

/-- Corollary: existence of `S, M` with `T ⊕ S − M ∈ S₂` iff `∑ d < ∞`. -/
theorem thm_a_iff :
    (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (lp H 2 × K) →L[ℂ] WithLp 2 (lp H 2 × K)),
        IsStarNormal M ∧ IsHS (dsum T S - M)) ↔
      ∑' j, ENNReal.ofReal (frameError (A j) (B j)) < ∞ := sorry

end Sec3

/-! ## 4. Signed shifts on a torus -/

section Torus
variable (L : ℕ) [NeZero L]

abbrev Torus := ZMod L × ZMod L
abbrev HL := EuclideanSpace ℂ (Torus L)

/-- the sign `s(p,q)`. -/
def sgn (p q : ZMod L) : ℝ := if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, i.e. `(U u)(p,q) = s(p-1,q) u(p-1,q)`. -/
def Ushift : HL L →L[ℂ] HL L := sorry
/-- `V e_{p,q} = e_{p,q+1}`. -/
def Vshift : HL L →L[ℂ] HL L := sorry

theorem Ushift_basis (p q : ZMod L) :
    Ushift L (EuclideanSpace.single (p, q) 1) = (sgn L p q : ℂ) • EuclideanSpace.single (p + 1, q) 1 := sorry
theorem Vshift_basis (p q : ZMod L) :
    Vshift L (EuclideanSpace.single (p, q) 1) = EuclideanSpace.single (p, q + 1) 1 := sorry
theorem Ushift_unitary : Ushift L ∈ unitary (HL L →L[ℂ] HL L) := sorry
theorem Vshift_unitary : Vshift L ∈ unitary (HL L →L[ℂ] HL L) := sorry

/-- `A_L = Re U`, `B_L = Re V`. -/
def AL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (Ushift L + star (Ushift L))
def BL : HL L →L[ℂ] HL L := (1 / 2 : ℂ) • (Vshift L + star (Vshift L))

theorem AL_selfAdjoint : IsSelfAdjoint (AL L) := sorry
theorem BL_selfAdjoint : IsSelfAdjoint (BL L) := sorry
theorem AL_norm_le : ‖AL L‖ ≤ 1 := sorry
theorem BL_norm_le : ‖BL L‖ ≤ 1 := sorry

/-- **Lemma 4.1**, for `L = 8m`. -/
theorem lemma_4_1 (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    hsSq (⁅Ushift L, Vshift L⁆) = 8 ∧ traceNorm (⁅AL L, BL L⁆) ≤ 4 := sorry
  -- `[U,V] e_{p,q} = (s(p,q+1) - s(p,q)) e_{p+1,q+1}`: two nonzero entries ±2.
  -- identities `[U,V*] = -V*[U,V]V*` etc. and `traceNorm` triangle inequality / unitary invariance
  -- (needs small API: `traceNorm_add_le`, `traceNorm_mul_le`, finite-rank computation).

/-- vertices of the loop `γ_r`: lattice boundary of `[-r, r+1]²`, mapped to the torus. -/
def loop (r : ℕ) : Finset (Torus L) :=
  (Finset.Icc (-(r : ℤ)) (r + 1) ×ˢ Finset.Icc (-(r : ℤ)) (r + 1)).image
      (fun ab => ((ab.1 : ZMod L), (ab.2 : ZMod L))) |>.filter fun _ => True
  -- NB: really the *boundary*: `ab.1 ∈ {-r, r+1} ∨ ab.2 ∈ {-r, r+1}` (filter on the integer pairs first)

def loopLen (r : ℕ) : ℕ := 4 * (2 * r + 1)

theorem loop_card (m r : ℕ) (hL : L = 8 * m) (hr : r < m) : (loop L r).card = loopLen r := sorry
theorem loop_disjoint (m : ℕ) (hL : L = 8 * m) {r s : ℕ} (hr : r < m) (hs : s < m) (h : r ≠ s) :
    Disjoint (loop L r) (loop L s) := sorry

/-- diagonal weights of `W_L = ∑ᵣ 4 ℓᵣ⁻² Pᵣ`. -/
def wt (m : ℕ) (v : Torus L) : ℝ := ∑ r ∈ Finset.range m, if v ∈ loop L r then 4 / (loopLen r : ℝ) ^ 2 else 0

theorem wt_nonneg (m : ℕ) (v) : 0 ≤ wt L m v := sorry

/-- (4.3) -/
theorem trace_WL (m : ℕ) (hm : 1 ≤ m) (hL : L = 8 * m) :
    ∑ v, wt L m v = ∑ r ∈ Finset.range m, (1 : ℝ) / (2 * r + 1) ∧
    (1 / 2) * Real.log (L / 4) ≤ ∑ v, wt L m v := sorry
  -- integral comparison `∑_{r<m} 1/(2r+1) ≥ ∫₀^m dt/(2t+1) = ½ log(2m+1)`

/-- **Lemma 4.2**. -/
theorem lemma_4_2 (m : ℕ) (hL : L = 8 * m) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    ∑ v, wt L m v * ‖u v‖ ^ 2 ≤ ‖(Ushift L - ζ • 1) u‖ ^ 2 + ‖(Vshift L - η • 1) u‖ ^ 2 := sorry
  -- (4.4): sum over edges `|u(b) - θ u(a)|²`; holonomy of `γ_r` is `-1` (sign edge on top side only);
  -- `R^ℓ = -1` ⇒ `2‖v‖ ≤ ℓ‖(1-R)v‖`; the loops are edge-disjoint.
  -- Auxiliary: `lemma_holonomy_neg_one`, `lemma_cycle_ineq`:
  --   (R : unitary on ℓ²(Fin ℓ) with R^ℓ = -1) → 4/ℓ² ‖v‖² ≤ ‖(1-R) v‖².

theorem lemma_cycle_ineq {ι : Type*} [NormedAddCommGroup ι] [InnerProductSpace ℂ ι] [CompleteSpace ι]
    (R : ι →L[ℂ] ι) (hR : R ∈ unitary (ι →L[ℂ] ι)) (l : ℕ) (hl : 0 < l) (hRl : R ^ l = -1) (v : ι) :
    4 / (l : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ ‖(1 - R) v‖ ^ 2 := sorry

end Torus

/-! ## 5. Logarithmic growth -/

section Log
/-- Smooth cut-off data: `f` on the circle with absolutely summable weighted Fourier series. -/
structure Cutoff where
  f : ℂ → ℝ
  c : ℤ → ℂ
  f_nonneg : ∀ z, 0 ≤ f z
  f_le_one : ∀ z, f z ≤ 1
  f_zero : ∀ z, ‖z‖ = 1 → z.im < 1 / 2 → f z = 0
  f_ne : ∃ z, ‖z‖ = 1 ∧ f z ≠ 0
  summable : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖
  fourier : ∀ z, ‖z‖ = 1 → HasSum (fun k : ℤ => c k * z ^ k) (f z)
  cont : Continuous f

theorem exists_cutoff : Nonempty Cutoff := sorry
  -- take a smooth bump on the circle; smooth ⇒ Fourier coefficients rapidly decaying
  -- (standard; if not in Mathlib, state as an axiom).

/-- Step 1: test operator criterion.  If `Y` is selfadjoint with (5.1) then `d ≥ Tr Y`. -/
theorem frameError_ge_trace (L : ℕ) [NeZero L] (Y : HL L →L[ℂ] HL L) (hY : IsSelfAdjoint Y)
    (h : ∀ (u : HL L) (x y : ℝ),
      (⟪Y u, u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2) :
    (LinearMap.trace ℂ (HL L) Y).re ≤ frameError (AL L) (BL L) := sorry

variable (L : ℕ) [NeZero L] (φ : Cutoff)

/-- `f(U)` via continuous functional calculus. -/
def fU (φ : Cutoff) : HL L →L[ℂ] HL L := cfc (fun z : ℂ => (φ.f z : ℂ)) (Ushift L)
def fV (φ : Cutoff) : HL L →L[ℂ] HL L := cfc (fun z : ℂ => (φ.f z : ℂ)) (Vshift L)

def Fop : HL L →L[ℂ] HL L := fU L φ ∘L fV L φ
def K1 : HL L →L[ℂ] HL L := ⁅AL L, fV L φ⁆
def K2 : HL L →L[ℂ] HL L := ⁅Vshift L, fU L φ⁆ ∘L fV L φ

/-- `Y_L` of (5.2), `W_L` = diagonal operator with weights `wt`. -/
def WL (m : ℕ) : HL L →L[ℂ] HL L := sorry
def YL (m : ℕ) : HL L →L[ℂ] HL L :=
  (1 / 32 : ℂ) • (star (Fop L φ) ∘L WL L m ∘L Fop L φ) - star (K1 L φ) ∘L K1 L φ
    - (1 / 16 : ℂ) • (star (K2 L φ) ∘L K2 L φ)

/-- Step 1: `Y_L` satisfies (5.1) (uses Lemma 4.2). -/
theorem YL_satisfies (m : ℕ) (hL : L = 8 * m) (u : HL L) (x y : ℝ) :
    (⟪YL L φ m u, u⟫_ℂ).re ≤ ‖(AL L - (x : ℂ) • 1) u‖ ^ 2 + ‖(BL L - (y : ℂ) • 1) u‖ ^ 2 := sorry
  -- reduce to `x,y ∈ [-1,1]` (clamping); `ζ, η` on the upper half circle;
  -- `|(z-ζ) f(z)| ≤ 4|Re z - x|`; spectral theorem via `cfc`; `(V-η)F = f(U)(V-η)f(V) + [V,f(U)]f(V)`.

theorem pointwise_circle (f : ℝ) (x : ℝ) (z ζ : ℂ) (hz : ‖z‖ = 1) (hζ : ‖ζ‖ = 1) (hζx : ζ.re = x)
    (h0 : 0 ≤ ζ.im) (hf : z.im < 1 / 2 → f = 0) (hf1 : 0 ≤ f ∧ f ≤ 1) :
    ‖(z - ζ) * f‖ ≤ 4 * |z.re - x| := sorry

/-- Step 2: commutator with `f(R)`. -/
theorem comm_fun_hs_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R X : E →L[ℂ] E) (hR : R ∈ unitary (E →L[ℂ] E)) (c : ℤ → ℂ) (f : ℂ → ℂ) 
    (hs : Summable fun k : ℤ => |(k : ℝ)| * ‖c k‖) :
    hsSq ⁅X, cfc f R⁆ ≤ ENNReal.ofReal ((∑' k : ℤ, |(k : ℝ)| * ‖c k‖) ^ 2) * hsSq ⁅X, R⁆ := sorry
  -- needs `hypothesis: f = ∑ c_k z^k on the spectrum`; `[X,R^k] = ∑ R^i [X,R] R^{k-1-i}`.

theorem comm_bounds (m : ℕ) (hL : L = 8 * m) :
    hsSq (K1 L φ) ≤ ENNReal.ofReal (8 * (∑' k : ℤ, |(k : ℝ)| * ‖φ.c k‖) ^ 2) ∧
    hsSq (K2 L φ) ≤ ENNReal.ofReal (8 * (∑' k : ℤ, |(k : ℝ)| * ‖φ.c k‖) ^ 2) := sorry

/-- Step 3: diagonal entries of `F F*` are `≥ g₀²/4` for `L ≥ L₀(f)`.  Here `g = |f|²`, `g₀` its mean. -/
def g0 (φ : Cutoff) : ℝ := sorry  -- the zeroth Fourier coefficient of `|f|²` (= `∑ k, c k * conj (c k)`)
theorem g0_pos : 0 < g0 φ := sorry
theorem main_term_diag : ∃ L₀ : ℕ, ∀ L [NeZero L], L₀ ≤ L → ∀ p q : ZMod L,
    g0 φ ^ 2 / 4 ≤ ‖star (Fop L φ) (EuclideanSpace.single (p, q) 1)‖ ^ 2 := sorry

/-- **Proposition 5.1**. -/
theorem prop_5_1 : ∃ c > 0, ∃ C₀ : ℝ, ∀ (m : ℕ) (L : ℕ) [NeZero L], L = 8 * m →
    c * Real.log L - C₀ ≤ frameError (AL L) (BL L) := sorry
  -- `d ≥ Tr Y_L ≥ (g₀²/256) log(L/4) - (17/2) N_f²` for `L ≥ L₀`; finitely many small `L` absorbed in `C₀`.

end Log

/-! ## 6. The compact example -/

section Example
def lam (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))
def Lseq (j : ℕ) : ℕ := 8 * 2 ^ (8 ^ j)

instance (j : ℕ) : NeZero (Lseq j) := ⟨by unfold Lseq; positivity⟩

/-- Blocks `H_j = ℂ^{L_j × L_j}` carry `λ_j (A_{L_j} + i B_{L_j})`. -/
abbrev Hblk (j : ℕ) : Type := HL (Lseq j)
-- (instances come from `EuclideanSpace`)

theorem blocks_not_summable :
    ¬ Summable fun j : ℕ => frameError ((lam j : ℂ) • AL (Lseq j)) ((lam j : ℂ) • BL (Lseq j)) := sorry
  -- by `frameError_smul` and `prop_5_1`: `≥ 4^{-j}(c log L_j - C₀) ≥ c 2^j log 2 - 4^{-j} C₀ → ∞`.

/-- **Theorem 1.1(b)**. -/
theorem thm_b :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H),
      IsCompactOperator T ∧ IsTraceClass ⁅star T, T⁆ ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (S : K →L[ℂ] K) (M : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)), IsStarNormal M →
        ¬ IsHS (dsum T S - M) := sorry
  -- H = lp Hblk 2, T from `exists_blockDiag`; compactness: blocks have norm ≤ 2λ_j → 0;
  -- `[T*,T] = 2i[A,B]` blockwise ⇒ `‖[T*,T]‖₁ ≤ 8 ∑ 4^{-j}`; conclude via `thm_a_iff`.

/-- Example 6.1 (optional). -/
def exA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def exB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem example_6_1 :
    frameError (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) exA)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) exB) = 2 := sorry

end Example
end NormalDilation
