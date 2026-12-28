import Mathlib
open scoped ENNReal InnerProductSpace
open Module
open scoped Classical

noncomputable section
namespace NormalDilation

/-! ## Norms (Mathlib has no Hilbert–Schmidt / trace class for general operators) -/
section norms
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- `‖T‖₂²` in `[0,∞]`: sup over finite orthonormal families of `∑ ‖T e‖²`. -/
def hsNormSq (T : H →L[ℂ] H') : ℝ≥0∞ :=
  ⨆ s : Finset H, if Orthonormal ℂ ((↑) : s → H) then ∑ x ∈ s, ENNReal.ofReal (‖T x‖ ^ 2) else 0

/-- `‖X‖₁ ∈ [0,∞]`: sup over finite orthonormal systems `e, f` of `∑ |⟨X eᵢ, fᵢ⟩|`. -/
def traceNorm (X : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i, ENNReal.ofReal ‖⟪f i, X (e i)⟫_ℂ‖

def IsHS (T : H →L[ℂ] H') : Prop := hsNormSq T < ∞
def IsTraceClass (X : H →L[ℂ] H) : Prop := traceNorm X < ∞
end norms

/-! ## Frame error (1.2) -/
section frame
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def IsParseval {n : ℕ} (ψ : Fin n → H) : Prop := ∀ u : H, ∑ ν, ‖⟪u, ψ ν⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2

/-- Cost of one frame with labels. -/
def frameCost (A B : H →L[ℂ] H) {n : ℕ} (ψ : Fin n → H) (x y : Fin n → ℝ) : ℝ :=
  ∑ ν, (‖A (ψ ν) - (x ν : ℂ) • ψ ν‖ ^ 2 + ‖B (ψ ν) - (y ν : ℂ) • ψ ν‖ ^ 2)

/-- `d(A,B)`, the frame error. -/
def frameError (A B : H →L[ℂ] H) : ℝ :=
  sInf {r | ∃ (n : ℕ) (ψ : Fin n → H) (x y : Fin n → ℝ), IsParseval ψ ∧ r = frameCost A B ψ x y}

end frame

/-! ## Block diagonal operators and direct sums -/
section blocks
variable {ι : Type} (H : ι → Type) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]

/-- Hilbert direct sum. -/
abbrev DSum := lp H 2

/-- `⊕ⱼ Tⱼ` for a uniformly bounded family (construction: sorry, routine). -/
def blockDiag (T : ∀ j, H j →L[ℂ] H j) (hT : ∃ C, ∀ j, ‖T j‖ ≤ C) : DSum H →L[ℂ] DSum H := sorry

/-- `T ⊕ S` on `WithLp 2 (E × F)`. -/
def opSum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] E) (S : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) := sorry

def IsNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (M : E →L[ℂ] E) : Prop :=
  M * ContinuousLinearMap.adjoint M = ContinuousLinearMap.adjoint M * M
end blocks

/-! ## Signed shifts on the torus -/
section torus
variable (L : ℕ) [NeZero L]
abbrev HL := EuclideanSpace ℂ (ZMod L × ZMod L)

def sgn (p q : ZMod L) : ℝ := if p.val = 0 ∧ 1 ≤ q.val ∧ q.val ≤ L / 2 then -1 else 1

/-- `U e_{p,q} = s(p,q) e_{p+1,q}`, i.e. `(U u)(p,q) = s(p-1,q) u(p-1,q)`. -/
def Ushift : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun pq => (sgn L (pq.1 - 1) pq.2 : ℂ) * u (pq.1 - 1, pq.2))
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
def Vshift : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun pq => u (pq.1, pq.2 - 1))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

def reOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) : E →L[ℂ] E :=
  (1/2 : ℂ) • (X + ContinuousLinearMap.adjoint X)
def AL : HL L →L[ℂ] HL L := reOp (Ushift L)
def BL : HL L →L[ℂ] HL L := reOp (Vshift L)

/-- loop `γ_r` as a finset of vertices: boundary of `[-r, r+1]²` -/
def loop (r : ℕ) : Finset (ZMod L × ZMod L) :=
  Finset.univ.filter fun v => ∃ a b : ℤ, ((a : ZMod L), (b : ZMod L)) = v ∧
    (-(r:ℤ) ≤ a ∧ a ≤ r+1 ∧ -(r:ℤ) ≤ b ∧ b ≤ r+1) ∧ (a = -r ∨ a = r+1 ∨ b = -r ∨ b = r+1)

end torus

/-! ## Key statements -/
section statements
variable (L : ℕ) [NeZero L]

theorem comm_UV_hs (hL : 8 ∣ L) :
    hsNormSq (Ushift L * Vshift L - Vshift L * Ushift L) = 8 := sorry
theorem comm_AB_trace (hL : 8 ∣ L) : traceNorm (AL L * BL L - BL L * AL L) ≤ 4 := sorry

/-- weights `w(v) = ∑_{r<L/8, v∈γ_r} 4/ℓ_r²`; `W_L` is multiplication by `w`. -/
def wt (v : ZMod L × ZMod L) : ℝ :=
  ∑ r ∈ Finset.range (L / 8), if v ∈ loop L r then 4 / ((4 * (2 * r + 1) : ℕ) : ℝ) ^ 2 else 0

def WL : HL L →L[ℂ] HL L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun v => (wt L v : ℂ) * u v)
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }

theorem trace_WL (hL : 8 ∣ L) : (1/2) * Real.log (L / 4) ≤ ∑ v, wt L v := sorry

/-- Lemma 4.2 -/
theorem lemma42 (hL : 8 ∣ L) (ζ η : ℂ) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u : HL L) :
    ‖Ushift L u - ζ • u‖ ^ 2 + ‖Vshift L u - η • u‖ ^ 2 ≥ ∑ v, wt L v * ‖u v‖ ^ 2 := sorry

/-- Proposition 5.1 -/
theorem prop51 : ∃ c > 0, ∃ C₀ : ℝ, ∀ (L : ℕ) [NeZero L], 8 ∣ L →
    frameError (AL L) (BL L) ≥ c * Real.log L - C₀ := sorry

end statements

section main
variable {ι : Type} (H : ι → Type) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)] [∀ j, CompleteSpace (H j)]

/-- Lemma 2.1(i). -/
theorem lemma21i {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A B : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] F) (C D : F →L[ℂ] F)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) (hCD : Commute C D) :
    frameError A B ≤ (hsNormSq (C ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L A)
      + hsNormSq (D ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L B)).toReal := sorry

/-- Theorem 1.1(a), two-sided estimate. -/
theorem thm_a (A B : ∀ j, H j →L[ℂ] H j) (hA : ∀ j, IsSelfAdjoint (A j))
    (hB : ∀ j, IsSelfAdjoint (B j)) (C : ℝ) (hC : ∀ j, ‖A j + Complex.I • B j‖ ≤ C) :
    let T := blockDiag H (fun j => A j + Complex.I • B j) ⟨C, hC⟩
    (ENNReal.ofReal (∑' j, frameError (A j) (B j)) ≤
      ⨅ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (DSum H × K) →L[ℂ] WithLp 2 (DSum H × K)) (_ : IsNormal M),
        hsNormSq (opSum T S - M)) ∧
    (Summable (fun j => frameError (A j) (B j)) → ∀ δ > 0,
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (S : K →L[ℂ] K) (M : WithLp 2 (DSum H × K) →L[ℂ] WithLp 2 (DSum H × K)),
        IsNormal M ∧ hsNormSq (opSum T S - M) ≤ ENNReal.ofReal (2 * ∑' j, frameError (A j) (B j) + δ)) := sorry
end main
end NormalDilation
